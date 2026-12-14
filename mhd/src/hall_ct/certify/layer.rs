//! Bind a periodic line to an unforced pure Hall transition in face flux units.

mod kernel;
pub(super) mod material;

use super::{
    CertifyError,
    scaled_bounds::{scaled_to_f64_up, sqrt_scaled_val_up, u64_to_scaled_up},
};
use crate::{
    certs::hall::layer::{Bounds, Layer, Parameters, Rejection, produce},
    hall_ct::{
        HallCtBudget, HallCtError, HallCtState, arith::ScaledVal, energy_replay::dyadic_parts,
    },
};
use kernel::{
    geometry::{self, Grid},
    number::{Number, normalize},
};

/// Untrusted periodic line and proposed units for a prepared transition.
///
/// Density and material units are `F = 2^density_exponent` and
/// `K = 2^material_exponent`. Use the total transverse densities in the
/// line, with the constant normal density in `parameters.guide`. The step
/// ratio is `duration K F / (8 dx²)`. Every initial face flux must equal
/// its density times the exact transverse face area.
///
/// The proposed endpoint is twice the line midpoint minus the initial
/// field. An allowance of zero requires exact agreement on every face.
/// A positive allowance also permits candidates without layer symmetry.
/// Face checks fail closed if the exact area significand times an integer
/// endpoint limit exceeds signed 128-bit range. Even a valid witness can
/// then yield [`LayerError::Flux`].
#[derive(Clone, Copy, Debug)]
pub struct LayerWitness<'a> {
    /// One entry per x coordinate, starting at x = 0.
    pub line: &'a [Layer],
    /// Normalized step, guide and aspect bound.
    pub parameters: Parameters,
    /// Binary exponent of the density unit.
    pub density_exponent: i16,
    /// Binary exponent of the material unit.
    pub material_exponent: i16,
    /// Maximum absolute discrepancy per endpoint density component in units of F.
    pub allowance: u32,
}

/// Uniqueness of the full discrete endpoint and a counting-norm bound
/// for the prepared candidate. No time-discretization error is included.
#[derive(Clone, Copy, Debug)]
#[non_exhaustive]
pub struct LayerCertificate {
    /// Exact bounds for the represented line, before candidate mismatch.
    pub line: Bounds,
    /// Outward bound in tesla including all tangential copies and candidate mismatch.
    pub endpoint_l2_error_tesla: f64,
}

/// A refusal leaves uniqueness undecided.
#[derive(Debug, thiserror::Error)]
pub enum LayerError {
    /// Unsupported model or control, nonfinite input or readout overflow.
    #[error(transparent)]
    Check(#[from] CertifyError),
    /// Cancellation or unavailable work credits.
    #[error(transparent)]
    Solver(#[from] HallCtError),
    /// The periodic line does not cover the normal axis.
    #[error("expected {expected} normal layers, received {actual}")]
    Length {
        /// Normal grid extent.
        expected: usize,
        /// Supplied line length.
        actual: usize,
    },
    /// The step ratio or aspect bound does not match the physical grid.
    #[error("layer step ratio or grid aspect could not be established exactly")]
    Geometry,
    /// The correction bound failed.
    #[error(transparent)]
    Correction(#[from] Rejection),
    /// The material at this site does not match its layer.
    #[error("Hall coefficient differs from its encoded layer at site {site}")]
    Material {
        /// Zero-based x-fastest site index.
        site: usize,
    },
    /// The initial flux or the candidate enclosure failed for this face.
    #[error("layer flux check failed at site {site}, axis {axis}")]
    Flux {
        /// Zero-based x-fastest site index.
        site: usize,
        /// Face normal, numbered from x = 0.
        axis: usize,
    },
}

fn number(x: f64) -> Result<Number, CertifyError> {
    let (coefficient, exponent) = dyadic_parts(x.to_bits()).ok_or(CertifyError::NonFiniteField)?;
    Ok(Number {
        coefficient: i128::from(coefficient),
        exponent,
    })
}

fn error_bound(
    witness: LayerWitness<'_>,
    radius: u64,
    copies: u64,
    sites: u64,
) -> Result<f64, CertifyError> {
    let q = ScaledVal::from_f64(f64::from(witness.parameters.denominator));
    let line = u64_to_scaled_up(radius)
        .div_abs_up(q)
        .scale_exp(1)
        .mul_abs_up(sqrt_scaled_val_up(u64_to_scaled_up(copies)));
    let components = u64_to_scaled_up(sites).mul_abs_up(ScaledVal::from_f64(3.0));
    let mismatch = sqrt_scaled_val_up(components)
        .mul_abs_up(ScaledVal::from_f64(f64::from(witness.allowance)));
    scaled_to_f64_up(
        line.add_abs_up(mismatch)
            .scale_exp(i32::from(witness.density_exponent)),
    )
}

pub(in crate::hall_ct) fn check_layered(
    state: &HallCtState,
    candidate: &[[f64; 3]],
    duration: f64,
    unforced: bool,
    witness: LayerWitness<'_>,
    budget: &mut HallCtBudget,
) -> Result<LayerCertificate, LayerError> {
    budget.check_cancellation()?;
    let model = state.model();
    if model.resistivity() != 0.0 {
        return Err(CertifyError::NonzeroResistivity.into());
    }
    if !unforced {
        return Err(CertifyError::NonzeroExternalEmf.into());
    }
    let [nx, _, _] = model.extents();
    if witness.line.len() != nx {
        return Err(LayerError::Length {
            expected: nx,
            actual: witness.line.len(),
        });
    }
    if candidate.len() != model.site_count() {
        return Err(CertifyError::FieldShape {
            expected: model.site_count(),
            actual: candidate.len(),
        }
        .into());
    }
    let [dx, dy, dz] = model.spacing();
    let p = witness.parameters;
    let units = geometry::check(Grid {
        dx: normalize(number(dx)?),
        dy: normalize(number(dy)?),
        dz: normalize(number(dz)?),
        duration: normalize(number(duration)?),
        density: witness.density_exponent,
        material: witness.material_exponent,
        numerator: p.numerator,
        denominator: p.denominator,
        aspect: p.aspect,
    })
    .ok_or(LayerError::Geometry)?;

    let sites = u64::try_from(model.site_count()).map_err(|_| HallCtError::SiteCountOverflow)?;
    let layers = u64::try_from(nx).map_err(|_| HallCtError::SiteCountOverflow)?;
    budget.charge(layers)?;
    let line = produce(p, witness.line)?;
    budget.charge(sites)?;
    for (site, after) in candidate.iter().enumerate() {
        if site % 1024 == 0 {
            budget.check_cancellation()?;
        }
        let row = witness.line[site % nx];
        if !kernel::exact(
            units.k,
            i32::from(row.material),
            number(model.hall_coefficient()[site])?,
        ) {
            return Err(LayerError::Material { site });
        }
        let before = state.flux()[site];
        let faces = [
            (units.x, p.guide, p.guide),
            (units.y, row.initial_y, row.trial_y),
            (units.z, row.initial_z, row.trial_z),
        ];
        for (axis, (unit, initial, trial)) in faces.into_iter().enumerate() {
            if !kernel::axis(
                unit,
                initial,
                trial,
                witness.allowance,
                number(before[axis])?,
                number(after[axis])?,
            ) {
                return Err(LayerError::Flux { site, axis });
            }
        }
    }
    budget.check_cancellation()?;
    let endpoint_l2_error_tesla = error_bound(witness, line.radius, sites / layers, sites)?;
    Ok(LayerCertificate {
        line,
        endpoint_l2_error_tesla,
    })
}

#[cfg(test)]
mod tests;
