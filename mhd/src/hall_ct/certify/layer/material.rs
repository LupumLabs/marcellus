//! Bind the reference primitive to the prepared model, without changing it.

mod copies;
mod rounding;
mod walk;

use super::{CertifyError, kernel, number};
use crate::{
    certs::hall::primitive::{Drift, ProfileError, Sampling, refine},
    hall_ct::{HallCtBudget, HallCtError, HallCtModel},
};
use rounding::{Range, State};

/// Resistance discrepancies by connected component of the centered stencil.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MaterialChains {
    /// Separate single circuits anchored at nodes zero and one.
    Even {
        /// Nodes of even index, sampling odd material sites.
        even: Drift,
        /// Nodes of odd index, sampling even material sites.
        odd: Drift,
    },
    /// A single double circuit anchored at node zero.
    Odd(Drift),
}

/// Spatial comparison with the supplied profile. This is independent of
/// endpoint, time integration and continuum reconstruction errors.
///
/// The exact integrated resistance unit is `2 * dx / scale`. For each chain,
/// multiply `2 * peak + max(abs(lower), abs(upper))` by this unit to bound
/// the inverse pairing discrepancy for real zero-sum integrated loads of
/// unit ℓ¹ norm. The two discrete media use the live coefficients and the
/// exact two-cell integrals of any material enclosed by the profile.
/// With singleton input bands the signed interval spans at most three
/// whole units, independent of chain length. Wider input bands can
/// accumulate additional uncertainty on every link.
#[derive(Clone, Copy, Debug)]
#[non_exhaustive]
pub struct MaterialCertificate {
    /// Normal spacing as stored in the prepared model.
    pub dx: f64,
    /// Reciprocal denominator from the supplied profile.
    pub scale: u64,
    /// Outward bounds in integrated resistance units.
    pub chains: MaterialChains,
}

/// Inconclusive comparison. Rejection does not establish a large wave error.
#[derive(Debug, thiserror::Error)]
pub enum MaterialError {
    /// Unsupported model, control or numerical input.
    #[error(transparent)]
    Check(#[from] CertifyError),
    /// Cancellation or exhausted work credits.
    #[error(transparent)]
    Solver(#[from] HallCtError),
    /// Invalid profile registration.
    #[error(transparent)]
    Profile(#[from] ProfileError),
    /// The profile was registered on a different grid.
    #[error("expected {expected} normal sites, profile registered for {actual}")]
    Extent {
        /// Prepared normal extent.
        expected: usize,
        /// Registered extent.
        actual: usize,
    },
    /// A tangential copy differs from its layer's first coefficient.
    #[error("Hall coefficient varies within a layer at site {site}")]
    Tangential {
        /// Zero-based x-fastest site.
        site: usize,
    },
    /// A coefficient is nonpositive or its scaled reciprocal cannot be enclosed.
    #[error("cannot enclose the scaled Hall reciprocal at material site {site}")]
    Reciprocal {
        /// Normal material index.
        site: usize,
    },
    /// Some prefix exceeds the supplied uncertainty budget.
    #[error("chain from node {start} requires a prefix bound of {peak}, limit {limit}")]
    Prefix {
        /// Chain anchor.
        start: usize,
        /// Maximum absolute prefix bound, including the total.
        peak: u128,
        /// Permitted maximum in the same units.
        limit: u128,
    },
}

// The checked witness is exact unless the denominator exceeds 2^96.
// Beyond that point even the largest scale gives less than one fine unit.
fn live_range(x: kernel::number::Number, scale: u64) -> Option<Range> {
    let c = u128::try_from(x.coefficient).ok()?;
    let s = u128::from(scale);
    let power = 1_u128.checked_shl(x.exponent.unsigned_abs());
    let (low, high, den) = if x.exponent < 0 {
        // An overflowing numerator divided by a 53-bit coefficient cannot fit u64.
        let num = s.checked_mul(power?)?;
        (num, num, c)
    } else {
        const LIMIT: u128 = 1 << 96;
        match power.and_then(|p| c.checked_mul(p)) {
            Some(d) if d <= LIMIT => (s, s, d),
            _ => (0, s, LIMIT),
        }
    };
    if !kernel::ratio::check(x, scale, low, high, den) {
        return None;
    }
    let (lower, upper) = refine(low, high, den);
    Some(Range { lower, upper })
}

fn report(state: State) -> Drift {
    let rounding::Bounds { lower, upper, peak } = state.bounds;
    Drift { lower, upper, peak }
}

pub(in crate::hall_ct) fn check_material(
    model: &HallCtModel,
    unforced: bool,
    sampling: Sampling<'_>,
    limit: u128,
    budget: &mut HallCtBudget,
) -> Result<MaterialCertificate, MaterialError> {
    budget.check_cancellation()?;
    if model.resistivity() != 0.0 {
        return Err(CertifyError::NonzeroResistivity.into());
    }
    if !unforced {
        return Err(CertifyError::NonzeroExternalEmf.into());
    }
    compare_layers(
        model,
        sampling,
        limit,
        budget,
        HallCtBudget::check_cancellation,
    )
}

fn compare_layers(
    model: &HallCtModel,
    sampling: Sampling<'_>,
    limit: u128,
    budget: &mut HallCtBudget,
    check: impl Fn(&HallCtBudget) -> Result<(), HallCtError>,
) -> Result<MaterialCertificate, MaterialError> {
    let nx = model.extents()[0];
    if sampling.sites() != nx {
        return Err(MaterialError::Extent {
            expected: nx,
            actual: sampling.sites(),
        });
    }
    let material = model.hall_coefficient();
    let line = &material[..nx];
    budget.charge(u64::try_from(material.len()).map_err(|_| HallCtError::SiteCountOverflow)?)?;
    let mismatch = copies::copies(nx, material.len(), |site, normal| {
        if site.is_multiple_of(1024) {
            check(budget)?;
        }
        Ok::<_, HallCtError>((material[site].to_bits(), line[normal].to_bits()))
    })?;
    if let Some(site) = mismatch {
        return Err(MaterialError::Tangential { site });
    }

    let scale = sampling.scale();
    let step = |state, i: usize, site: usize| {
        if i.is_multiple_of(1024) {
            check(budget)?;
        }
        let x = number(line[site])?;
        let live = live_range(x, scale).ok_or(MaterialError::Reciprocal { site })?;
        let (lower, upper) = sampling.fine_link(site)?;
        Ok(rounding::push(state, live, Range { lower, upper }))
    };
    let finish = |start, state: State| {
        let peak = state.bounds.peak;
        if peak > limit {
            return Err(MaterialError::Prefix { start, peak, limit });
        }
        Ok(())
    };
    let chains = match walk::walk(nx, rounding::zero(), step, finish)? {
        walk::WalkResult::Even(even, odd) => MaterialChains::Even {
            even: report(even),
            odd: report(odd),
        },
        walk::WalkResult::Odd(state) => MaterialChains::Odd(report(state)),
    };
    check(budget)?;
    Ok(MaterialCertificate {
        dx: model.spacing()[0],
        scale: sampling.scale(),
        chains,
    })
}

#[cfg(test)]
mod tests;
