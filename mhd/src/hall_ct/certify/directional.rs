//! Outward premises for Mhd.HallMidpoint.directional_ball_endpoint.

use super::{
    CertifyError,
    geometry::{Geometry, square},
    measure::measure,
    scaled_bounds::{one_minus_down, scaled_to_f64_up, sqrt_scaled_val_up},
};
use crate::hall_ct::{
    HallCtBudget, HallCtModel,
    arith::{ScaledPairErr, ScaledVal},
};

/// Sufficient bounds for one discrete, unforced pure-Hall step.
#[derive(Debug, Clone, Copy, PartialEq)]
#[non_exhaustive]
pub struct DirectionalCertificate {
    /// Lower bound on the symmetric midpoint Jacobian on curl displacements.
    pub coercivity_lower: f64,
    /// Contraction bound for the proof's implicit correction map.
    pub contraction_upper: f64,
    /// Unweighted Euclidean norm bound on the Faraday defect in density units.
    pub residual_l2_tesla: f64,
    /// Unweighted Euclidean distance bound to the unique exact endpoint.
    pub endpoint_l2_error_tesla: f64,
}

/// A failed sufficient condition leaves the number of roots undecided.
#[derive(Debug, thiserror::Error)]
pub enum DirectionalError {
    /// Unsupported model or control, exhausted budget, cancellation or arithmetic failure.
    #[error(transparent)]
    Check(#[from] CertifyError),
    /// First differences did not establish a positive coercivity margin.
    #[error("weighted current stress loss {loss} reaches or exceeds one")]
    Stress {
        /// Outward upper bound on the dimensionless loss.
        loss: f64,
    },
    /// The defect is too large to certify a unique root.
    #[error("directional correction factor {upper} reaches or exceeds one")]
    Residual {
        /// Outward upper bound on the correction factor.
        upper: f64,
    },
}

pub(in crate::hall_ct) fn check_directional(
    model: &HallCtModel,
    duration: f64,
    unforced: bool,
    current: &[[ScaledPairErr; 3]],
    faraday: &[[ScaledPairErr; 3]],
    weighted: &mut [[ScaledPairErr; 3]],
    budget: &mut HallCtBudget,
) -> Result<DirectionalCertificate, DirectionalError> {
    let geometry = Geometry::new(model, unforced, duration)?;
    let sample = measure(model, &geometry, current, faraday, weighted, budget)?;
    let loss = scaled_to_f64_up(geometry.half.mul_abs_up(sample.stress).scale_exp(-1))?;
    if loss >= 1.0 {
        return Err(DirectionalError::Stress { loss });
    }
    let coercivity_lower = one_minus_down(loss)?;
    let alpha = ScaledVal::from_f64(coercivity_lower);
    // Projection onto the initial affine curl sector preserves current.
    // U bounds residual amplification from the discarded normal component.
    let l = geometry
        .half
        .mul_abs_up(sqrt_scaled_val_up(geometry.curl_sq))
        .mul_abs_up(sample.current);
    let u = sqrt_scaled_val_up(ScaledVal::from_f64(1.0).add_abs_up(square(l)));
    let projected = u.mul_abs_up(sample.residual).div_abs_up(alpha);
    let contraction_upper = scaled_to_f64_up(
        geometry
            .slope
            .mul_abs_up(projected)
            .scale_exp(-1)
            .div_abs_up(alpha),
    )?;
    if contraction_upper >= 1.0 {
        return Err(DirectionalError::Residual {
            upper: contraction_upper,
        });
    }
    let error = sqrt_scaled_val_up(square(sample.residual).add_abs_up(square(projected)));
    Ok(DirectionalCertificate {
        coercivity_lower,
        contraction_upper,
        residual_l2_tesla: scaled_to_f64_up(sample.residual)?,
        endpoint_l2_error_tesla: scaled_to_f64_up(error)?,
    })
}
