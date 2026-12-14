/// Parameters for the exact `U512` vertical-damping, parametric radii-polynomial
/// continuation, and transversality gate on dyadic grid `2^-grid_shift` (`grid_shift <= 64`).
///
/// Nonnegative bound parameters are represented as unsigned `u128` numerators scaled by
/// `2^grid_shift`, making negative bound parameters unrepresentable by type; strictly positive
/// quantities (`nu_scaled`, `radius`, `n_vert`) and the quadratic vertical-damping coefficient
/// (`quad_coeff >= 5`) are checked explicitly.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ParametricContinuationGateInput {
    /// Dyadic grid shift `G` (`G <= 64`).
    pub grid_shift: u32,
    /// Viscosity lower bound numerator `nu = nu_scaled / 2^G` (`nu_scaled > 0`).
    pub nu_scaled: u128,
    /// Horizontal gradient upper bound numerator `G_bound = g_bound / 2^G`.
    pub g_bound: u128,
    /// Positive vertical wavenumber cutoff `N >= 1`.
    pub n_vert: u64,
    /// Quadratic vertical-damping coefficient (`>= 5`; use `5` for sharpened full-`nu`
    /// absorption `(pi^2 / 2) < 5`, or `10` for `nu/2`-split absorption `pi^2 < 10`).
    pub quad_coeff: u64,
    /// Continuation parameter upper bound `eps = eps_scaled / 2^G`.
    pub eps_scaled: u128,
    /// Strictly positive contraction ball radius `r = radius / 2^G` (`radius > 0`).
    pub radius: u128,
    /// Base residual bound `Y_0 = y0 / 2^G`.
    pub y0: u128,
    /// Parameter-linear residual sensitivity `Y_eps = y_eps / 2^G`.
    pub y_eps: u128,
    /// Base linear defect bound `Z_0 = z0 / 2^G`.
    pub z0: u128,
    /// Parameter-linear defect sensitivity `Z_eps = z_eps / 2^G`.
    pub z_eps: u128,
    /// Quadratic nonlinearity bound `Z_2 = z2 / 2^G`.
    pub z2: u128,
    /// Base transversality margin `beta_0 = beta0 / 2^G`.
    pub beta0: u128,
    /// Radius transversality sensitivity `beta_r = beta_r / 2^G`.
    pub beta_r: u128,
    /// Parameter transversality sensitivity `beta_eps = beta_eps / 2^G`.
    pub beta_eps: u128,
}

fn pcg_check_vertical_damping(input: &ParametricContinuationGateInput) -> HomStatus {
    let nu_sq = match u512_mul_u128(u512_from_u128(input.nu_scaled), input.nu_scaled) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    let n_u128 = input.n_vert as u128;
    let n_sq = n_u128 * n_u128;
    let lhs = match u512_mul_u128(nu_sq, n_sq) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    let nu_g = match u512_mul_u128(u512_from_u128(input.nu_scaled), input.g_bound) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    let g_sq = match u512_mul_u128(u512_from_u128(input.g_bound), input.g_bound) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    let q_g_sq = match u512_mul_u64(g_sq, input.quad_coeff) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    let rhs = match u512_add(nu_g, q_g_sq) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    if u512_cmp(lhs, rhs) <= 0 {
        HomStatus::BracketFailed
    } else {
        HomStatus::Ok
    }
}

fn pcg_check_radii_and_lip(input: &ParametricContinuationGateInput) -> HomStatus {
    let g = input.grid_shift;
    let g2 = g * 2;
    let y0_g = match u512_shl(u512_from_u128(input.y0), g) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    let yeps_e = match u512_mul_u128(u512_from_u128(input.y_eps), input.eps_scaled) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    let y_sum = match u512_add(y0_g, yeps_e) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    let y_term = match u512_shl(y_sum, g) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    let z0_g = match u512_shl(u512_from_u128(input.z0), g) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    let zeps_e = match u512_mul_u128(u512_from_u128(input.z_eps), input.eps_scaled) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    let z_sum = match u512_add(z0_g, zeps_e) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    let z_r_term = match u512_mul_u128(z_sum, input.radius) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    let r_sq = match u512_mul_u128(u512_from_u128(input.radius), input.radius) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    let z2_r2_term = match u512_mul_u128(r_sq, input.z2) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    let yz = match u512_add(y_term, z_r_term) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    let lhs_rad = match u512_add(yz, z2_r2_term) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    let rhs_rad = match u512_shl(u512_from_u128(input.radius), g2) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    if u512_cmp(lhs_rad, rhs_rad) >= 0 {
        return HomStatus::BracketFailed;
    }

    let z2_r = match u512_mul_u128(u512_from_u128(input.z2), input.radius) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    let two_z2_r = match u512_shl(z2_r, 1) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    let lhs_lip = match u512_add(z_sum, two_z2_r) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    let one_g2 = match u512_shl(u512_from_u128(1), g2) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    if u512_cmp(lhs_lip, one_g2) >= 0 {
        return HomStatus::BracketFailed;
    }
    HomStatus::Ok
}

fn pcg_check_transversality(input: &ParametricContinuationGateInput) -> HomStatus {
    let br_r = match u512_mul_u128(u512_from_u128(input.beta_r), input.radius) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    let beps_e = match u512_mul_u128(u512_from_u128(input.beta_eps), input.eps_scaled) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    let lhs_tr = match u512_add(br_r, beps_e) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    let rhs_tr = match u512_shl(u512_from_u128(input.beta0), input.grid_shift) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    if u512_cmp(lhs_tr, rhs_tr) >= 0 {
        HomStatus::BracketFailed
    } else {
        HomStatus::Ok
    }
}

/// Exact division-free `U512` verifier for the coupled vertical-damping, parametric
/// radii-polynomial continuation, and transversality gate on dyadic grid `2^-grid_shift`.
///
/// Returning [`HomStatus::Ok`] certifies:
/// 1. Domain guards: `grid_shift <= 64`, `nu > 0`, `r > 0`, `N >= 1`, `quad_coeff >= 5`.
/// 2. Vertical damping: `nu^2 * N^2 > nu * G_bound + quad_coeff * G_bound^2`.
/// 3. Strict parametric invariance: `(Y_0 + Y_eps * eps) + (Z_0 + Z_eps * eps) * r + Z_2 * r^2 < r`.
/// 4. Strict parametric contraction: `(Z_0 + Z_eps * eps) + 2 * Z_2 * r < 1`.
/// 5. Strict transversality: `beta_0 - beta_r * r - beta_eps * eps > 0`.
pub fn check_parametric_continuation_gate(input: &ParametricContinuationGateInput) -> HomStatus {
    if input.grid_shift > 64
        || input.nu_scaled == 0
        || input.radius == 0
        || input.n_vert == 0
        || input.quad_coeff < 5
    {
        return HomStatus::InvalidScale;
    }
    let s_vert = pcg_check_vertical_damping(input);
    match s_vert {
        HomStatus::Ok => {}
        _ => return s_vert,
    }
    let s_rad = pcg_check_radii_and_lip(input);
    match s_rad {
        HomStatus::Ok => {}
        _ => return s_rad,
    }
    pcg_check_transversality(input)
}
