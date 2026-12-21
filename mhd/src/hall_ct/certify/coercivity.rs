//! Mesh-uniform resistive Hall midpoint coercivity certification.

use super::super::{
    HallCtBudget, HallCtModel,
    arith::{ScaledPairErr, ScaledVal},
    operator::{backward_curl_weighted_scaled, transverse_sum_exact},
};
use super::{
    CertifyError,
    scaled_bounds::{
        alloc_buf, fill_scaled_field, one_minus_down, scaled_to_f64_up, sqrt_scaled_up,
        validate_field, volume_lower_bound,
    },
};

/// Mesh-uniform resistive Hall midpoint nonsingularity and inverse-norm certificate.
///
/// In the discrete Hodge inner product `<u, v>_W = (1 / V) sum_{q,a} h_a^2 u_a[q] v_a[q]`
/// (with orthonormalization `D_2 = diag(h_a / sqrt(V))`), the linearized Hall operator splits
/// into an exactly skew-symmetric whistler term `M_1` (`<y, M_1 y> = 0`) and a shear term `M_2`
/// bounded by `|<y, M_2 y>| <= L ||K y||_2 ||y||_2`. Completing the square against resistive
/// dissipation `(dt / 2) eta ||K y||_2^2` certifies
/// `sigma_min(D_2 dF(m) D_2^{-1}) >= coercivity_margin = 1 - (dt / 2) L^2 / (4 eta) > 0`
/// independently of grid extents.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct ResistiveCoercivityCertificate {
    /// Outward-rounded upper bound on the Hall shear constant `L` (in `m / s`).
    pub shear_bound: f64,
    /// Outward-rounded upper bound on the dimensionless coercivity deficit `(dt / 2) L^2 / (4 eta)`.
    pub coercivity_deficit: f64,
    /// Guaranteed strictly positive lower bound on `sigma_min(D_2 dF(m) D_2^{-1})`.
    pub coercivity_margin: f64,
    /// Guaranteed upper bound on `||(D_2 dF(m) D_2^{-1})^{-1}||_2 <= 1 / coercivity_margin`.
    pub hodge_inverse_bound: f64,
    /// Guaranteed upper bound on `||dF(m)^{-1}||_2 <= (h_max / h_min) / coercivity_margin`.
    pub euclidean_inverse_bound: f64,
}

fn evaluate_coercivity_from_current(
    model: &HallCtModel,
    j_raw: &[[ScaledPairErr; 3]],
    timestep: f64,
    mut budget: Option<&mut HallCtBudget>,
) -> Result<ResistiveCoercivityCertificate, CertifyError> {
    let eta = model.resistivity();
    if !(eta.is_finite() && eta > 0.0) {
        return Err(CertifyError::ZeroResistivity);
    }
    if !(timestep.is_finite() && timestep > 0.0) {
        return Err(CertifyError::InvalidTimestep);
    }
    if let Some(b) = budget.as_deref_mut() {
        b.check_cancellation()?;
    }

    let spacing = model.spacing();
    let h_min = spacing[0].min(spacing[1]).min(spacing[2]);
    let h_max = spacing[0].max(spacing[1]).max(spacing[2]);
    let aniso_up = ScaledVal::from_f64(h_max).div_abs_up(ScaledVal::from_f64(h_min));

    if model.hall_coeff_sup() == 0.0 {
        let euclidean_inverse_bound = scaled_to_f64_up(aniso_up)?;
        return Ok(ResistiveCoercivityCertificate {
            shear_bound: 0.0,
            coercivity_deficit: 0.0,
            coercivity_margin: 1.0,
            hodge_inverse_bound: 1.0,
            euclidean_inverse_bound,
        });
    }

    if let Some(b) = budget.as_deref_mut() {
        b.charge(model.site_count() as u64)?;
    }

    let h_sv = spacing.map(ScaledVal::from_f64);
    let coeff = model.hall_coefficient();
    let mut max_num_sq = ScaledVal::ZERO;

    for (site, &k_q) in coeff.iter().enumerate() {
        if site != 0
            && site.is_multiple_of(1024)
            && let Some(b) = budget.as_deref()
        {
            b.check_cancellation()?;
        }
        if k_q == 0.0 {
            continue;
        }
        let j_cell = transverse_sum_exact(model, j_raw, site, true);
        let mut norm_sq = ScaledVal::ZERO;
        for b in 0..3 {
            let comp = j_cell[b].abs_up().mul_abs_up(h_sv[b]);
            norm_sq = norm_sq.add_abs_up(comp.mul_abs_up(comp));
        }
        let k_sv = ScaledVal::from_f64(k_q);
        let k_sq = k_sv.mul_abs_up(k_sv);
        max_num_sq = max_num_sq.max_abs(k_sq.mul_abs_up(norm_sq));
    }

    if let Some(b) = budget {
        b.check_cancellation()?;
    }

    // L^2 <= (1 / 16) * max_q (k_q^2 * ||diag(h) T_+ j_raw[q]||_2^2) / V^4.
    let v_lo = volume_lower_bound(model);
    let v2_lo = v_lo.mul_abs_down(v_lo);
    let v4_lo = v2_lo.mul_abs_down(v2_lo);
    let l_sq_up = max_num_sq.scale_exp(-4).div_abs_up(v4_lo);

    // Deficit = (dt / 2) * L^2 / (4 * eta) = dt * L^2 / (8 * eta).
    let deficit_up = l_sq_up
        .scale_exp(-3)
        .mul_abs_up(ScaledVal::from_f64(timestep))
        .div_abs_up(ScaledVal::from_f64(eta));

    let shear_bound = sqrt_scaled_up(l_sq_up)?;
    let coercivity_deficit = scaled_to_f64_up(deficit_up)?;
    if coercivity_deficit >= 1.0 {
        return Err(CertifyError::CoercivityBoundFailed {
            shear_bound,
            coercivity_deficit,
        });
    }

    let coercivity_margin = one_minus_down(coercivity_deficit)?;
    let margin_sv = ScaledVal::from_f64(coercivity_margin);
    let hodge_inverse_bound = scaled_to_f64_up(ScaledVal::new(1.0, 0).div_abs_up(margin_sv))?;
    let euclidean_inverse_bound = scaled_to_f64_up(aniso_up.div_abs_up(margin_sv))?;

    Ok(ResistiveCoercivityCertificate {
        shear_bound,
        coercivity_deficit,
        coercivity_margin,
        hodge_inverse_bound,
        euclidean_inverse_bound,
    })
}

/// Pre-commit resistive coercivity check reusing the exact midpoint current
/// already assembled during [`crate::hall_ct::HallCtState::prepare`].
///
/// Works identically for unforced and externally forced steps because a
/// step-constant external EMF drops out of the midpoint Jacobian `dF(m)`.
pub(in crate::hall_ct) fn check_resistive_coercivity(
    model: &HallCtModel,
    current: &[[ScaledPairErr; 3]],
    timestep: f64,
    budget: &mut HallCtBudget,
) -> Result<ResistiveCoercivityCertificate, CertifyError> {
    evaluate_coercivity_from_current(model, current, timestep, Some(budget))
}

/// Certify mesh-uniform nonsingularity and inverse-norm bounds of the resistive Hall
/// midpoint Jacobian `dF(midpoint_flux)` in `O(N)` time.
///
/// Exploits exact skew-symmetry of the whistler linearization `M_1` in the discrete Hodge
/// metric `<u, v>_W` (`<y, M_1 y> = 0`) and bounds the Hall shear linearization `M_2` by
/// `|<y, M_2 y>| <= L ||K y||_2 ||y||_2` with
/// `L = (1 / 4) max_q (|k_q| / V^2 * ||diag(h_x, h_y, h_z) (T_+ C^*(H_2 m))[q]||_2)`.
/// When the sufficient deficit bound `(dt / 2) L^2 / (4 eta) < 1`, returns guaranteed outward
/// bounds on `sigma_min`, `||(D_2 dF D_2^{-1})^{-1}||_2`, and `||dF^{-1}||_2`.
pub fn certify_resistive_midpoint_coercivity(
    model: &HallCtModel,
    midpoint_flux: &[[f64; 3]],
    timestep: f64,
) -> Result<ResistiveCoercivityCertificate, CertifyError> {
    let eta = model.resistivity();
    if !(eta.is_finite() && eta > 0.0) {
        return Err(CertifyError::ZeroResistivity);
    }
    if !(timestep.is_finite() && timestep > 0.0) {
        return Err(CertifyError::InvalidTimestep);
    }
    let sites = model.site_count();
    validate_field(midpoint_flux, sites)?;

    if model.hall_coeff_sup() == 0.0 {
        return evaluate_coercivity_from_current(model, &[], timestep, None);
    }

    let mut mid_scaled = alloc_buf(sites, [ScaledPairErr::ZERO; 3])?;
    fill_scaled_field(midpoint_flux, &mut mid_scaled);
    let mut j_raw = alloc_buf(sites, [ScaledPairErr::ZERO; 3])?;
    backward_curl_weighted_scaled(model, &mid_scaled, &mut j_raw);

    evaluate_coercivity_from_current(model, &j_raw, timestep, None)
}
