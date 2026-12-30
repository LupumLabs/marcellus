//! Real-valued implications in Mhd.Hall.HallFrozenStencil. The native
//! residual, current enclosures and the outward arithmetic here are trusted.

use super::{
    CertifyError,
    geometry::{Geometry, square},
    scaled_bounds::{one_minus_down, scaled_to_f64_up, sqrt_scaled_val_up, u64_to_scaled_up},
};
use crate::hall_ct::{
    HallCtBudget, HallCtModel, HallCtReceipt,
    arith::{ScaledPairErr, ScaledVal, exact_sum_pair},
    operator::{exact_guide_flux, transverse_sum_exact},
};

/// The two sufficient conditions have different continuation guarantees.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FrozenCriterion {
    /// Uniqueness for every step through the requested duration, anchored at zero.
    InitialFluctuation,
    /// Global uniqueness at the requested duration only, using the trial current.
    MidpointCurrent,
}

/// Outward bounds on the unforced, pure-Hall discrete solve.
#[derive(Debug, Clone, Copy, PartialEq)]
#[non_exhaustive]
pub struct FrozenCertificate {
    /// Sufficient condition that passed.
    pub criterion: FrozenCriterion,
    /// Upper bound on the frozen magnetic factor iteration's error ratio.
    pub contraction_upper: f64,
    /// Unweighted Euclidean error bound over all endpoint face densities in tesla.
    pub endpoint_l2_error_tesla: f64,
}

/// A refused bound does not establish nonuniqueness.
#[derive(Debug, thiserror::Error)]
pub enum FrozenError {
    /// Model, control, budget or arithmetic failure.
    #[error(transparent)]
    Check(#[from] CertifyError),
    /// The sufficient strict contraction test did not pass.
    #[error("frozen contraction factor {upper} reaches or exceeds one")]
    NotContractive {
        /// Outward upper bound on the factor.
        upper: f64,
    },
    /// The measured residual is too large to certify the chosen current ball.
    #[error("midpoint residual does not fit the frozen current ball")]
    ResidualTooLarge,
}

fn gap(q: f64) -> Result<ScaledVal, FrozenError> {
    if q >= 1.0 {
        return Err(FrozenError::NotContractive { upper: q });
    }
    Ok(ScaledVal::from_f64(one_minus_down(q)?))
}

fn fluctuation(
    initial: &[[f64; 3]],
    inverse_area: [ScaledVal; 3],
    budget: &mut HallCtBudget,
) -> Result<ScaledVal, CertifyError> {
    let sites = initial.len() as u64;
    budget.charge(sites)?;
    // Any constant guide is admissible, including the rounded mean.
    let guide = exact_guide_flux(initial)?;
    budget.charge(sites)?;
    let mut sum = ScaledVal::ZERO;
    for row in initial {
        for a in 0..3 {
            let delta = ScaledPairErr::from_pair(exact_sum_pair(row[a], -guide[a]));
            sum = sum.add_abs_up(square(delta.abs_up().mul_abs_up(inverse_area[a])));
        }
    }
    Ok(sqrt_scaled_val_up(sum))
}

fn weighted_current(
    model: &HallCtModel,
    raw: &[[ScaledPairErr; 3]],
    scale: [ScaledVal; 3],
    budget: &mut HallCtBudget,
) -> Result<ScaledVal, CertifyError> {
    budget.charge(model.site_count() as u64)?;
    let mut peak = ScaledVal::ZERO;
    for (site, &k) in model.hall_coefficient().iter().enumerate() {
        if k == 0.0 {
            continue;
        }
        let sum = transverse_sum_exact(model, raw, site, true);
        let mut norm_sq = ScaledVal::ZERO;
        for a in 0..3 {
            norm_sq = norm_sq.add_abs_up(square(sum[a].abs_up().mul_abs_up(scale[a])));
        }
        peak = peak.max_abs(norm_sq.mul_abs_up(square(ScaledVal::from_f64(k))));
    }
    Ok(sqrt_scaled_val_up(peak))
}

pub(in crate::hall_ct) fn check_frozen(
    model: &HallCtModel,
    initial: &[[f64; 3]],
    current: &[[ScaledPairErr; 3]],
    unforced: bool,
    receipt: &HallCtReceipt,
    criterion: FrozenCriterion,
    budget: &mut HallCtBudget,
) -> Result<FrozenCertificate, FrozenError> {
    let geometry = Geometry::new(model, unforced, receipt.duration())?;
    let Geometry {
        inverse_area,
        curl_sq,
        half,
        slope,
        ..
    } = geometry;
    let weight = inverse_area
        .map(square)
        .into_iter()
        .fold(ScaledVal::ZERO, ScaledVal::add_abs_up);
    let count = u64_to_scaled_up(model.site_count() as u64);
    let residual = ScaledVal::from_f64(receipt.max_faraday_residual())
        .mul_abs_up(sqrt_scaled_val_up(weight.mul_abs_up(count)));
    let (q, margin) = match criterion {
        FrozenCriterion::InitialFluctuation => {
            let radius = fluctuation(initial, inverse_area, budget)?;
            let q = scaled_to_f64_up(slope.mul_abs_up(radius))?;
            (q, gap(q)?)
        }
        FrozenCriterion::MidpointCurrent => {
            let peak = weighted_current(model, current, geometry.current_scale(), budget)?;
            let base = half
                .mul_abs_up(sqrt_scaled_val_up(curl_sq))
                .mul_abs_up(peak);
            let g = gap(scaled_to_f64_up(base)?)?;
            // Radius R/g for full Faraday residual R. The midpoint defect
            // is half as large, so g <= 2(1-q) closes the ball.
            let radius = residual.div_abs_up(g);
            let q = scaled_to_f64_up(base.add_abs_up(slope.mul_abs_up(radius)))?;
            let margin = gap(q)?;
            if !g.abs_up_le_f64(margin.scale_exp(1).to_f64()) {
                return Err(FrozenError::ResidualTooLarge);
            }
            (q, margin)
        }
    };
    let endpoint_l2_error_tesla = scaled_to_f64_up(residual.div_abs_up(margin))?;
    budget.check_cancellation().map_err(CertifyError::from)?;
    Ok(FrozenCertificate {
        criterion,
        contraction_upper: q,
        endpoint_l2_error_tesla,
    })
}
