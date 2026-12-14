/// Parameters for mixed-norm terminal dual pricing plus min-form quadratic pressure radius
/// on dyadic grid `2^-grid_shift`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MixedDualBoundInput {
    /// Grid shift `G` (`G <= 64`).
    pub grid_shift: u32,
    /// Terminal `L^2` radius numerator `r0` (`R_0 = r0 / 2^G`).
    pub r0: u128,
    /// Terminal `H^1` radius numerator `r1` (`R_1 = r1 / 2^G`).
    pub r1: u128,
    /// Terminal `H^2` radius numerator `r2` (`R_2 = r2 / 2^G`).
    pub r2: u128,
    /// Nonnegative mixed-norm weight `alpha_0`.
    pub alpha0: u64,
    /// Nonnegative mixed-norm weight `alpha_1`.
    pub alpha1: u64,
    /// Nonnegative mixed-norm weight `alpha_2`.
    pub alpha2: u64,
    /// Mixed dual squared-norm upper bound numerator `dual_sq_num` (`D_mix^2 <= dual_sq_num / dual_sq_den`)
    /// for the complete linearized terminal-traction functional `L_v(e)` (viscous stress traction
    /// plus the first-order reference-error pressure cross term).
    pub dual_sq_num: u128,
    /// Mixed dual squared-norm upper bound denominator `dual_sq_den > 0`.
    pub dual_sq_den: u128,
    /// Candidate linear terminal-traction radius witness `e_lin` (`E_lin = e_lin / 2^G`),
    /// bounding `|L_v(e)|` (both viscous traction and the first-order reference-error pressure cross term).
    pub e_lin: u128,
    /// Patch pressure prefactor numerator `area_g_num` (`A |g.n| <= area_g_num / area_g_den`).
    pub area_g_num: u128,
    /// Patch pressure prefactor denominator `area_g_den > 0`.
    pub area_g_den: u128,
    /// Certified quadratic pressure coefficient numerator `p_coeff_num`.
    ///
    /// Under the checker's fixed `1/2` prefactor (`E_p >= (1/2) * (A |g.n|) * (p_coeff_num / p_coeff_den) * R_prod`),
    /// `p_coeff_num / p_coeff_den` must be an independently certified upper bound on the
    /// terminal pressure constant for the selected branch: for the diagonal Wiener-space
    /// pressure theorem (`||p||_{A(T^3)} <= (1/2) ||e||_{A(T^3)}^2`), a squared Sobolev-Wiener
    /// embedding constant `C_{W,2}^2` (`use_agmon_branch == false`) or squared Agmon-Wiener
    /// constant `C_{W,A}^2` (`use_agmon_branch == true`) bounding the Wiener norm of the same
    /// solenoidal, mean-zero terminal error (or `2 * C_{patch,p}` for a sharper direct trace
    /// bound). Callers must not substitute a strain-tightened bilinear constant `C_2^2` here.
    pub p_coeff_num: u128,
    /// Certified quadratic pressure coefficient denominator `p_coeff_den > 0`.
    pub p_coeff_den: u128,
    /// Branch selector for min-form quadratic pressure: `false` checks `(1/2) * (A |g.n|) * P_coeff * R_2^2`,
    /// `true` checks `(1/2) * (A |g.n|) * P_coeff * R_1 * R_2`.
    pub use_agmon_branch: bool,
    /// Candidate quadratic pressure radius witness `e_p` (`E_p = e_p / 2^G`).
    pub e_p: u128,
    /// Candidate total terminal radius witness `e_tot` (`e_tot >= e_lin + e_p`).
    pub e_tot: u128,
}

fn mixed_dual_check_linear(input: &MixedDualBoundInput) -> HomStatus {
    let r0_sq = match u512_mul_u128(u512_from_u128(input.r0), input.r0) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    let r1_sq = match u512_mul_u128(u512_from_u128(input.r1), input.r1) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    let r2_sq = match u512_mul_u128(u512_from_u128(input.r2), input.r2) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    let w0 = match u512_mul_u64(r0_sq, input.alpha0) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    let w1 = match u512_mul_u64(r1_sq, input.alpha1) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    let w2 = match u512_mul_u64(r2_sq, input.alpha2) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    let w01 = match u512_add(w0, w1) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    let weighted_r_sq = match u512_add(w01, w2) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    let rhs_lin = match u512_mul_u128(weighted_r_sq, input.dual_sq_num) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    let elin_sq = match u512_mul_u128(u512_from_u128(input.e_lin), input.e_lin) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    let lhs_lin = match u512_mul_u128(elin_sq, input.dual_sq_den) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    if u512_cmp(lhs_lin, rhs_lin) < 0 {
        return HomStatus::BracketFailed;
    }
    HomStatus::Ok
}

fn mixed_dual_check_pressure(input: &MixedDualBoundInput) -> HomStatus {
    let r_prod = if input.use_agmon_branch {
        match u512_mul_u128(u512_from_u128(input.r1), input.r2) {
            Some(v) => v,
            None => return HomStatus::WidthLimit,
        }
    } else {
        match u512_mul_u128(u512_from_u128(input.r2), input.r2) {
            Some(v) => v,
            None => return HomStatus::WidthLimit,
        }
    };
    let p_num = match u512_mul_u128(u512_from_u128(input.area_g_num), input.p_coeff_num) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    let rhs_p = match u512_mul(p_num, r_prod) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    let p_den = match u512_mul_u128(u512_from_u128(input.area_g_den), input.p_coeff_den) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    let ep_den = match u512_mul_u128(p_den, input.e_p) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    let lhs_p = match u512_shl(ep_den, input.grid_shift + 1) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    if u512_cmp(lhs_p, rhs_p) < 0 {
        return HomStatus::BracketFailed;
    }
    HomStatus::Ok
}

/// Verifier-only Tier-1 checker for mixed-norm terminal dual pricing and min-form quadratic
/// pressure with zero division and zero square roots.
///
/// Returning [`HomStatus::Ok`] verifies only the exact integer inequalities on the supplied
/// operands:
/// 1. `E_lin^2 >= (dual_sq_num / dual_sq_den) * (alpha0 R_0^2 + alpha1 R_1^2 + alpha2 R_2^2)`,
/// 2. `E_p >= (1/2) * (area_g_num / area_g_den) * (p_coeff_num / p_coeff_den) * R_prod`,
///    where `R_prod = R_1 * R_2` if `use_agmon_branch` else `R_2^2`, and
/// 3. `E_tot >= E_lin + E_p`.
///
/// Analytic premises for interpreting `E_tot` as an upper bound on the terminal-traction
/// difference `|J_g(v + e) - J_g(v)|`:
/// - `E_lin` bounds the complete linearized terminal-traction functional
///   `L_v(e) = J_g^{visc}(e) + J_g^{p,lin}(v, e)`, combining the viscous stress traction and
///   the first-order reference-error pressure cross term (`-Delta p_{lin} = 2 div(div(v otimes e))`),
///   with `dual_sq_num / dual_sq_den` certified as an upper bound on `||L_v||_*^2` in the
///   `(alpha0, alpha1, alpha2)` mixed Hilbert norm.
/// - `E_p` bounds specifically the quadratic error-error pressure term `J_g^{p,quad}(e, e)`
///   (`-Delta p_{quad} = div(div(e otimes e))`); the fixed `1/2` factor in (2) is sound only
///   under the periodic diagonal pressure theorem (or an equivalent direct pressure-trace
///   theorem scaled by `2`), requiring the caller to certify independently that:
///   - the terminal velocity error `e` is solenoidal and spatially mean-zero in the relevant
///     Wiener/Sobolev space,
///   - `p_coeff_num / p_coeff_den` bounds the squared Wiener norm (or twice the direct patch
///     pressure trace constant) of that same terminal error in terms of `R_2^2` or `R_1 * R_2`,
///     and
///   - the reference and exact solutions share a common certified pressure gauge (for example,
///     spatial mean zero on the periodic torus) or the observed functional is pressure-gauge
///     invariant; if the two pressure gauges can differ by a spatial constant, the caller must
///     bound that constant pressure shift separately and include it in the total traction budget.
pub fn check_mixed_dual_terminal_bound(input: &MixedDualBoundInput) -> HomStatus {
    if input.dual_sq_den == 0
        || input.area_g_den == 0
        || input.p_coeff_den == 0
        || input.grid_shift > 64
    {
        return HomStatus::InvalidScale;
    }
    let s_lin = mixed_dual_check_linear(input);
    if s_lin != HomStatus::Ok {
        return s_lin;
    }
    let s_p = mixed_dual_check_pressure(input);
    if s_p != HomStatus::Ok {
        return s_p;
    }
    let e_sum = match u512_add(u512_from_u128(input.e_lin), u512_from_u128(input.e_p)) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    if u512_cmp(u512_from_u128(input.e_tot), e_sum) < 0 {
        return HomStatus::BracketFailed;
    }
    HomStatus::Ok
}

/// Parameters for verifying an exact signed DWR terminal-traction margin on a common integer scale.
///
/// The caller must independently certify the enclosure premise
/// `|J_g(u(T)) - (j_ref + defect_correction)| <= e_adj + e_nl + e_term + e_p` on the common
/// integer scale (including proving that any initial-state mismatch vanishes, or folding its
/// certified contribution into `defect_correction` or one of the remainder bounds).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DwrSignedMarginInput {
    /// Reference terminal traction `J_g(v(T))` on the common integer scale.
    pub j_ref: I256,
    /// Signed DWR defect correction `C` on the common integer scale.
    pub defect_correction: I256,
    /// Nonnegative adjoint residual remainder upper bound `E_adj`.
    pub e_adj: [u64; 4],
    /// Nonnegative nonlinear transport remainder upper bound `E_nl` (e.g. `sigma_psi R_0^2`).
    pub e_nl: [u64; 4],
    /// Nonnegative terminal mismatch upper bound `E_term`.
    pub e_term: [u64; 4],
    /// Nonnegative quadratic pressure upper bound `E_p`.
    pub e_p: [u64; 4],
    /// Signed target threshold on the common integer scale.
    pub target_margin: I256,
    /// Direction selector for the integer enclosure check: if `true`, checks
    /// `(j_ref + defect_correction) + E_total <= target_margin` (implying `J_g(u(T)) <= target_margin`
    /// under the caller's certified enclosure premise); if `false`, checks
    /// `(j_ref + defect_correction) - E_total >= target_margin` (implying `J_g(u(T)) >= target_margin`).
    pub require_upper: bool,
}

/// Exact signed fixed-width verifier for a DWR terminal-traction sign/margin claim.
///
/// Returning [`HomStatus::Ok`] verifies only the exact integer inequality
/// `(j_ref + defect_correction) + E_total <= target_margin` (when `require_upper`) or
/// `(j_ref + defect_correction) - E_total >= target_margin` (otherwise), where
/// `E_total = e_adj + e_nl + e_term + e_p`, with zero division.
///
/// Concluding the corresponding bound on the exact terminal traction `J_g(u(T))` requires
/// the caller to independently establish the enclosure premise
/// `|J_g(u(T)) - (j_ref + defect_correction)| <= E_total` on the same scale, including
/// proving that any initial-state mismatch vanishes or including its certified contribution
/// in `defect_correction` or the remainder bounds.
pub fn check_dwr_signed_margin(input: &DwrSignedMarginInput) -> HomStatus {
    if !i256_is_canonical(input.j_ref)
        || !i256_is_canonical(input.defect_correction)
        || !i256_is_canonical(input.target_margin)
    {
        return HomStatus::InvalidWord;
    }
    let j_corr = match i256_add(input.j_ref, input.defect_correction) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    let e01 = match add_mag4(input.e_adj, input.e_nl) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    let e012 = match add_mag4(e01, input.e_term) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    let e_tot_mag = match add_mag4(e012, input.e_p) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    let e_tot = I256 {
        negative: false,
        limbs: e_tot_mag,
    };
    if input.require_upper {
        let upper = match i256_add(j_corr, e_tot) {
            Some(v) => v,
            None => return HomStatus::WidthLimit,
        };
        if i256_cmp(upper, input.target_margin) > 0 {
            return HomStatus::BracketFailed;
        }
    } else {
        let lower = match i256_sub(j_corr, e_tot) {
            Some(v) => v,
            None => return HomStatus::WidthLimit,
        };
        if i256_cmp(lower, input.target_margin) < 0 {
            return HomStatus::BracketFailed;
        }
    }
    HomStatus::Ok
}
