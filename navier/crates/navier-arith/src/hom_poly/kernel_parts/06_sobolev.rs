/// Parameters for one coupled `(L^2, H^2)` Sobolev continuous-time constant-cap comparison
/// substep on dyadic grid `2^-grid_shift` with substep duration `tau = 1 / m_steps`.
///
/// Here `p_prev`/`p_cap`/`d0` measure the `L^2` error norm and defect, while
/// `z_prev`/`z_cap`/`d2` measure the homogeneous second-derivative seminorm `||D^2 e||_{L^2}`
/// (equivalently `||Delta e||_{L^2}` on the periodic torus) and its homogeneous defect, so
/// spatially constant modes have zero `z` seminorm. If a caller instead uses an inhomogeneous
/// full `H^2` norm for `z_prev`/`z_cap`/`d2`, positive `damping_2` requires the same
/// independently certified spectral-gap premise as `damping_0` (otherwise pass `damping_2 = 0`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SobolevSubstepInput {
    /// Grid shift `G` (`G <= 64`, so `G^2 <= 2^128`).
    pub grid_shift: u32,
    /// Inverse substep duration `m_steps = 1 / tau > 0`.
    pub m_steps: u64,
    /// Previous `L^2` cap numerator `p_prev` (`P_prev = p_prev / 2^G`).
    pub p_prev: u128,
    /// Previous homogeneous `H^2` seminorm cap numerator `z_prev` (`Z_prev = z_prev / 2^G`).
    pub z_prev: u128,
    /// Candidate `L^2` cap numerator `p_cap` (`p_cap >= p_prev`).
    pub p_cap: u128,
    /// Candidate homogeneous `H^2` seminorm cap numerator `z_cap` (`z_cap >= z_prev`).
    pub z_cap: u128,
    /// Producer-supplied upper witness `s_cap` for `sqrt(p_cap * z_cap)` (`s_cap^2 >= p_cap * z_cap`).
    pub s_cap: u128,
    /// Reference strain bound numerator `s_v` (`S_v = s_v / 2^G`).
    pub s_v: u128,
    /// Viscous `L^2` damping numerator `damping_0` (`nu * b^2`, scaled by `2^G`).
    ///
    /// Positive `L^2` damping requires an independently certified spectral gap on the
    /// error itself (on a periodic slab, including preservation of zero spatial mean
    /// throughout the slab); callers must pass `damping_0 = 0` when that premise is unavailable.
    pub damping_0: u128,
    /// Viscous homogeneous-`H^2` damping numerator `damping_2` (`0 <= damping_2 / 2^G <= (nu - eps) * b^2`).
    ///
    /// Must be bounded above by `(nu - eps) * b^2` for a Young-absorption parameter satisfying
    /// `0 < eps <= nu` and a certified spectral gap `b > 0` on nonzero Fourier modes (so
    /// residual viscosity `nu - eps >= 0` is nonnegative even when `damping_2 = 0`); for an
    /// inhomogeneous full `H^2` norm, callers must pass `damping_2 = 0` unless an independently
    /// certified zero-mean spectral gap holds across the slab.
    pub damping_2: u128,
    /// Reference Hessian bound numerator `v2` (`V_2 = v2 / 2^G`).
    pub v2: u128,
    /// Reference 3rd-derivative bound numerator `v3` (`V_3 = v3 / 2^G`).
    pub v3: u128,
    /// Slab `L^2` defect numerator `d0` (`D_0 = d0 / 2^G`).
    pub d0: u128,
    /// Slab homogeneous-`H^2` defect numerator `d2` (`D_2 = d2 / 2^G`).
    pub d2: u128,
    /// Certified cubic self-advection upper-bound numerator `c3_num`
    /// (`c3_num / c3_den >= 9 C_sigma^2 / (4 eps)`).
    ///
    /// The caller must independently certify `0 < eps <= nu` for the Young-absorption parameter
    /// `eps` (even when `damping_2 = 0`, since setting `damping_2 = 0` cannot discard negative
    /// residual viscosity `nu - eps < 0`) and round `c3_num / c3_den` upward.
    pub c3_num: u128,
    /// Certified cubic self-advection upper-bound denominator `c3_den > 0`.
    pub c3_den: u128,
}

/// Continuous-time ODE comparison check for `Y'(t) + D * Y(t) <= G` on `[0, 1/m]`
/// given `Y(0) <= Y_prev <= Y_cap`, `D >= 0`, and `G >= 0`.
///
/// Accepts iff either:
/// - conservative no-damping-credit step bound `cap_step >= prev_step + growth`, or
/// - exact Nagumo invariant-barrier bound `damp_cap >= growth` (since `Y_cap >= Y_prev`
///   is already verified by the caller, `Y'(t) <= G - D * Y(t) <= 0` at `Y = Y_cap`).
fn check_continuous_cap_balance(
    cap_step: U512,
    prev_step: U512,
    damp_cap: U512,
    growth: U512,
) -> HomStatus {
    if u512_cmp(damp_cap, growth) >= 0 {
        return HomStatus::Ok;
    }
    let rhs = match u512_add(prev_step, growth) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    if u512_cmp(cap_step, rhs) < 0 {
        return HomStatus::BracketFailed;
    }
    HomStatus::Ok
}

fn check_sobolev_l2_balance(input: &SobolevSubstepInput) -> HomStatus {
    let g = input.grid_shift;
    let m = input.m_steps;
    let m_pcap = match u512_mul_u64(u512_from_u128(input.p_cap), m) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    let cap_step = match u512_shl(m_pcap, g) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    let damp_cap = match u512_mul_u128(u512_from_u128(input.damping_0), input.p_cap) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    let m_pprev = match u512_mul_u64(u512_from_u128(input.p_prev), m) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    let prev_step = match u512_shl(m_pprev, g) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    let sv_pcap = match u512_mul_u128(u512_from_u128(input.s_v), input.p_cap) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    let g_d0 = match u512_shl(u512_from_u128(input.d0), g) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    let growth = match u512_add(sv_pcap, g_d0) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    check_continuous_cap_balance(cap_step, prev_step, damp_cap, growth)
}

fn sobolev_h2_lin_terms(input: &SobolevSubstepInput) -> Option<U512> {
    let sv_zcap = match u512_mul_u128(u512_from_u128(input.s_v), input.z_cap) {
        Some(v) => v,
        None => return None,
    };
    let t_sv = match u512_mul_u64(sv_zcap, 3) {
        Some(v) => v,
        None => return None,
    };
    let v2_scap = match u512_mul_u128(u512_from_u128(input.v2), input.s_cap) {
        Some(v) => v,
        None => return None,
    };
    let t_v2 = match u512_mul_u64(v2_scap, 3) {
        Some(v) => v,
        None => return None,
    };
    let t_v3 = match u512_mul_u128(u512_from_u128(input.v3), input.p_cap) {
        Some(v) => v,
        None => return None,
    };
    let lin_pre = match u512_add(t_sv, t_v2) {
        Some(v) => v,
        None => return None,
    };
    let lin_sum = match u512_add(lin_pre, t_v3) {
        Some(v) => v,
        None => return None,
    };
    u512_shl(lin_sum, input.grid_shift)
}

fn sobolev_h2_growth(input: &SobolevSubstepInput) -> Option<U512> {
    let g2 = input.grid_shift * 2;
    let lin_g = match sobolev_h2_lin_terms(input) {
        Some(v) => v,
        None => return None,
    };
    let g2_d2 = match u512_shl(u512_from_u128(input.d2), g2) {
        Some(v) => v,
        None => return None,
    };
    let lin_d2 = match u512_add(lin_g, g2_d2) {
        Some(v) => v,
        None => return None,
    };
    let lin_scaled = match u512_mul_u128(lin_d2, input.c3_den) {
        Some(v) => v,
        None => return None,
    };
    let z_sq = match u512_mul_u128(u512_from_u128(input.z_cap), input.z_cap) {
        Some(v) => v,
        None => return None,
    };
    let z_cubed = match u512_mul_u128(z_sq, input.z_cap) {
        Some(v) => v,
        None => return None,
    };
    let cubic_term = match u512_mul_u128(z_cubed, input.c3_num) {
        Some(v) => v,
        None => return None,
    };
    u512_add(lin_scaled, cubic_term)
}

fn check_sobolev_h2_balance(input: &SobolevSubstepInput) -> HomStatus {
    let g = input.grid_shift;
    let g2 = g * 2;
    let m = input.m_steps;
    let m_zcap = match u512_mul_u64(u512_from_u128(input.z_cap), m) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    let m_g2_zcap = match u512_shl(m_zcap, g2) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    let cap_step = match u512_mul_u128(m_g2_zcap, input.c3_den) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    let m_zprev = match u512_mul_u64(u512_from_u128(input.z_prev), m) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    let m_g2_zprev = match u512_shl(m_zprev, g2) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    let prev_step = match u512_mul_u128(m_g2_zprev, input.c3_den) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    let damp2_zcap = match u512_mul_u128(u512_from_u128(input.damping_2), input.z_cap) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    let g_damp2_zcap = match u512_shl(damp2_zcap, g) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    let damp_cap = match u512_mul_u128(g_damp2_zcap, input.c3_den) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    let growth = match sobolev_h2_growth(input) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    check_continuous_cap_balance(cap_step, prev_step, damp_cap, growth)
}

/// Verifier-only Tier-1 checker for one coupled `(L^2, H^2)` Sobolev constant-cap barrier
/// substep with zero division and zero square roots.
///
/// Certifies continuous-time comparison bounds on `[0, 1/m]`:
/// 1. `p_cap >= p_prev`, `z_cap >= z_prev`, and `s_cap^2 >= p_cap * z_cap`.
/// 2. `L^2` balance: either `m * 2^G * p_cap >= m * 2^G * p_prev + (s_v * p_cap + 2^G * d0)`
///    (conservative no-damping-credit step) or `damping_0 * p_cap >= s_v * p_cap + 2^G * d0`
///    (exact Nagumo invariant barrier).
/// 3. `H^2` balance: either `c3_den * m * 2^(2G) * z_cap >= c3_den * m * 2^(2G) * z_prev + G_h2`
///    or `c3_den * 2^G * damping_2 * z_cap >= G_h2`, where
///    `G_h2 = c3_den * (2^G * (3 * s_v * z_cap + 3 * v2 * s_cap + v3 * p_cap) + 2^(2G) * d2) + c3_num * z_cap^3`.
pub fn check_sobolev_barrier_substep(input: &SobolevSubstepInput) -> HomStatus {
    if input.m_steps == 0 || input.c3_den == 0 || input.grid_shift > 64 {
        return HomStatus::InvalidScale;
    }
    if input.p_cap < input.p_prev || input.z_cap < input.z_prev {
        return HomStatus::BracketFailed;
    }
    // Reject `z_cap == 0` whenever the non-Lipschitz `3 * v2 * sqrt(P * Z)` coupling
    // can be active (`v2 > 0` and `p_cap > 0`): evaluating `sqrt(P * Z)` at `z_cap = 0`
    // vanishes even though `Z(t) = t^2` satisfies `Z' + Z <= 3 sqrt(P * Z)` from `Z(0) = 0`.
    if input.z_cap == 0 && input.v2 > 0 && input.p_cap > 0 {
        return HomStatus::BracketFailed;
    }
    let s_sq = match u512_mul_u128(u512_from_u128(input.s_cap), input.s_cap) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    let pz = match u512_mul_u128(u512_from_u128(input.p_cap), input.z_cap) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    if u512_cmp(s_sq, pz) < 0 {
        return HomStatus::BracketFailed;
    }
    let l2_status = check_sobolev_l2_balance(input);
    match l2_status {
        HomStatus::Ok => {}
        _ => return l2_status,
    }
    check_sobolev_h2_balance(input)
}
