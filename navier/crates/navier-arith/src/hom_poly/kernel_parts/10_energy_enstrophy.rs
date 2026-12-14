/// Parameters for one coupled `(L^2, H^1, H^2)` energy-enstrophy small-`H^1` viscous-absorption
/// substep on dyadic grid `2^-grid_shift` with substep duration `tau = 1 / m_steps`.
///
/// Here `p_prev`/`p_cap`/`d0` measure the `L^2` error norm `||e||_{L^2}` and defect,
/// `q_prev`/`q_cap`/`d1` measure the homogeneous `H^1` seminorm `||nabla e||_{L^2}` and
/// its homogeneous defect, `z_prev`/`z_cap`/`d2` measure the homogeneous `H^2` seminorm
/// `||Delta e||_{L^2}` (equivalently `||D^2 e||_{L^2}` on the periodic torus) and its
/// homogeneous defect, and `i2_cap` bounds the substep integrated squared homogeneous `H^2`
/// dissipation `int ||Delta e(t)||_{L^2}^2 dt`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EnergyEnstrophySubstepInput {
    /// Grid shift `G` (`G <= 64`).
    pub grid_shift: u32,
    /// Inverse substep duration `m_steps = 1 / tau > 0`.
    pub m_steps: u64,
    /// Previous `L^2` cap numerator `p_prev` (`R_0_prev = p_prev / 2^G`).
    pub p_prev: u128,
    /// Previous homogeneous `H^1` seminorm (`||nabla e||_{L^2}`) cap numerator `q_prev` (`R_1_prev = q_prev / 2^G`).
    pub q_prev: u128,
    /// Previous homogeneous `H^2` seminorm (`||Delta e||_{L^2}`) cap numerator `z_prev` (`R_2_prev = z_prev / 2^G`).
    pub z_prev: u128,
    /// Candidate `L^2` cap numerator `p_cap` (`p_cap >= p_prev`).
    pub p_cap: u128,
    /// Candidate homogeneous `H^1` seminorm (`||nabla e||_{L^2}`) cap numerator `q_cap` (`q_cap >= q_prev`).
    pub q_cap: u128,
    /// Candidate homogeneous `H^2` seminorm (`||Delta e||_{L^2}`) cap numerator `z_cap` (`z_cap >= z_prev`).
    pub z_cap: u128,
    /// Exact viscosity or certified lower bound scaled by `2^G` (`0 < nu_scaled / 2^G <= nu`).
    ///
    /// Callers must round downward when encoding a non-dyadic viscosity; rounding upward
    /// can falsely certify small-`H^1` viscous absorption or damping.
    pub nu_scaled: u128,
    /// Certified Poincare spectral-gap lower bound numerator `kmin_sq_num`
    /// (`|k_min|^2 >= kmin_sq_num / kmin_sq_den`, applied to damping rates in cap balances;
    /// raw viscosity `nu` is retained for absorption and integrated homogeneous `H^2` dissipation).
    ///
    /// Positive `L^2` damping requires an independently certified spectral gap on the error
    /// itself (on a periodic slab, including preservation of zero spatial mean throughout the
    /// slab); callers must pass `kmin_sq_num = 0` whenever that premise is unavailable.
    pub kmin_sq_num: u128,
    /// Certified Poincare spectral-gap lower bound denominator `kmin_sq_den > 0`.
    pub kmin_sq_den: u128,
    /// Signed `L^2` strain bound `a_-` scaled by `2^G` (`a_- = sup lambda_max(-S(v))`).
    pub a_minus: u128,
    /// Independently certified upper bound `c_1` on the `H^1` strain growth rate over the
    /// whole slab, scaled by `2^G` (when using the trace-free Frobenius estimate, an upward
    /// dyadic enclosure of the slab supremum `sup sqrt(2/3) ||S(v)||_F`).
    pub c1_strain: u128,
    /// Reference `H^2` strain bound `s_v` scaled by `2^G`.
    pub s_v: u128,
    /// Reference Hessian bound `V_2 = A[2](v)` scaled by `2^G`.
    pub v2: u128,
    /// Reference 3rd-derivative bound `V_3 = A[3](v)` scaled by `2^G`.
    pub v3: u128,
    /// Slab `L^2` defect `D_0` scaled by `2^G`.
    pub d0: u128,
    /// Slab homogeneous `H^1` defect `D_1` scaled by `2^G`.
    pub d1: u128,
    /// Slab homogeneous `H^2` defect `D_2` scaled by `2^G`.
    pub d2: u128,
    /// Independently certified, upward-rounded Sobolev-Wiener constant numerator `c2_num`
    /// (`c2_num / c2_den >= C_2`).
    pub c2_num: u128,
    /// Independently certified Sobolev-Wiener constant denominator `c2_den > 0`.
    pub c2_den: u128,
    /// Independently certified, upward-rounded directional strain constant numerator `c_sigma_num`
    /// (`c_sigma_num / c_sigma_den >= C_sigma`).
    pub c_sigma_num: u128,
    /// Independently certified directional strain constant denominator `c_sigma_den > 0`.
    pub c_sigma_den: u128,
    /// Substep integrated squared homogeneous `H^2` dissipation witness `i2_cap`, bounding
    /// `int ||Delta e(t)||_{L^2}^2 dt <= i2_cap / 2^(2G)` over the substep.
    pub i2_cap: u128,
}

fn ee_check_l2_balance(input: &EnergyEnstrophySubstepInput) -> HomStatus {
    let g = input.grid_shift;
    let m = input.m_steps;
    let m_pcap = match u512_mul_u64(u512_from_u128(input.p_cap), m) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    let m_g_pcap = match u512_shl(m_pcap, g) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    let cap_step = match u512_mul_u128(m_g_pcap, input.kmin_sq_den) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    let nu_pcap = match u512_mul_u128(u512_from_u128(input.nu_scaled), input.p_cap) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    let damp_cap = match u512_mul_u128(nu_pcap, input.kmin_sq_num) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    let m_pprev = match u512_mul_u64(u512_from_u128(input.p_prev), m) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    let m_g_pprev = match u512_shl(m_pprev, g) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    let prev_step = match u512_mul_u128(m_g_pprev, input.kmin_sq_den) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    let am_pcap = match u512_mul_u128(u512_from_u128(input.a_minus), input.p_cap) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    let g_d0 = match u512_shl(u512_from_u128(input.d0), g) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    let growth_raw = match u512_add(am_pcap, g_d0) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    let growth = match u512_mul_u128(growth_raw, input.kmin_sq_den) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    check_continuous_cap_balance(cap_step, prev_step, damp_cap, growth)
}

fn ee_h1_force_sum(input: &EnergyEnstrophySubstepInput) -> Option<U512> {
    let c1_qcap = match u512_mul_u128(u512_from_u128(input.c1_strain), input.q_cap) {
        Some(v) => v,
        None => return None,
    };
    let v2_pcap = match u512_mul_u128(u512_from_u128(input.v2), input.p_cap) {
        Some(v) => v,
        None => return None,
    };
    let g_d1 = match u512_shl(u512_from_u128(input.d1), input.grid_shift) {
        Some(v) => v,
        None => return None,
    };
    let pre = match u512_add(c1_qcap, v2_pcap) {
        Some(v) => v,
        None => return None,
    };
    u512_add(pre, g_d1)
}

fn ee_check_h1_balance(input: &EnergyEnstrophySubstepInput, mu1: U512) -> HomStatus {
    let g = input.grid_shift;
    let m = input.m_steps;
    let m_qcap = match u512_mul_u64(u512_from_u128(input.q_cap), m) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    let m_g_qcap = match u512_shl(m_qcap, g) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    let cap_step_c2 = match u512_mul_u128(m_g_qcap, input.c2_den) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    let cap_step = match u512_mul_u128(cap_step_c2, input.kmin_sq_den) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    let mu1_qcap = match u512_mul_u128(mu1, input.q_cap) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    let damp_cap = match u512_mul_u128(mu1_qcap, input.kmin_sq_num) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    let m_qprev = match u512_mul_u64(u512_from_u128(input.q_prev), m) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    let m_g_qprev = match u512_shl(m_qprev, g) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    let prev_step_c2 = match u512_mul_u128(m_g_qprev, input.c2_den) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    let prev_step = match u512_mul_u128(prev_step_c2, input.kmin_sq_den) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    let force_h1 = match ee_h1_force_sum(input) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    let force_h1_c2 = match u512_mul_u128(force_h1, input.c2_den) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    let growth = match u512_mul_u128(force_h1_c2, input.kmin_sq_den) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    check_continuous_cap_balance(cap_step, prev_step, damp_cap, growth)
}

fn ee_h2_force_sum(input: &EnergyEnstrophySubstepInput) -> Option<U512> {
    let sv_zcap = match u512_mul_u128(u512_from_u128(input.s_v), input.z_cap) {
        Some(v) => v,
        None => return None,
    };
    let three_sv_zcap = match u512_mul_u64(sv_zcap, 3) {
        Some(v) => v,
        None => return None,
    };
    let v2_qcap = match u512_mul_u128(u512_from_u128(input.v2), input.q_cap) {
        Some(v) => v,
        None => return None,
    };
    let three_v2_qcap = match u512_mul_u64(v2_qcap, 3) {
        Some(v) => v,
        None => return None,
    };
    let v3_pcap = match u512_mul_u128(u512_from_u128(input.v3), input.p_cap) {
        Some(v) => v,
        None => return None,
    };
    let g_d2 = match u512_shl(u512_from_u128(input.d2), input.grid_shift) {
        Some(v) => v,
        None => return None,
    };
    let a = match u512_add(three_sv_zcap, three_v2_qcap) {
        Some(v) => v,
        None => return None,
    };
    let b = match u512_add(a, v3_pcap) {
        Some(v) => v,
        None => return None,
    };
    u512_add(b, g_d2)
}

fn ee_check_h2_balance(input: &EnergyEnstrophySubstepInput, mu2: U512) -> HomStatus {
    let g = input.grid_shift;
    let m = input.m_steps;
    let m_zcap = match u512_mul_u64(u512_from_u128(input.z_cap), m) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    let m_g_zcap = match u512_shl(m_zcap, g) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    let cap_step_cs = match u512_mul_u128(m_g_zcap, input.c_sigma_den) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    let cap_step = match u512_mul_u128(cap_step_cs, input.kmin_sq_den) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    let mu2_zcap = match u512_mul_u128(mu2, input.z_cap) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    let damp_cap = match u512_mul_u128(mu2_zcap, input.kmin_sq_num) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    let m_zprev = match u512_mul_u64(u512_from_u128(input.z_prev), m) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    let m_g_zprev = match u512_shl(m_zprev, g) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    let prev_step_cs = match u512_mul_u128(m_g_zprev, input.c_sigma_den) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    let prev_step = match u512_mul_u128(prev_step_cs, input.kmin_sq_den) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    let h2_force = match ee_h2_force_sum(input) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    let h2_force_cs = match u512_mul_u128(h2_force, input.c_sigma_den) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    let growth = match u512_mul_u128(h2_force_cs, input.kmin_sq_den) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    check_continuous_cap_balance(cap_step, prev_step, damp_cap, growth)
}

fn ee_check_i2_budget(input: &EnergyEnstrophySubstepInput, mu1: U512) -> HomStatus {
    let g = input.grid_shift;
    let m = input.m_steps;
    let m_mu1 = match u512_mul_u64(mu1, m) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    let two_m_mu1 = match u512_shl(m_mu1, 1) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    let lhs_i2 = match u512_mul_u128(two_m_mu1, input.i2_cap) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    let qprev_sq = match u512_mul_u128(u512_from_u128(input.q_prev), input.q_prev) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    let m_qprev_sq = match u512_mul_u64(qprev_sq, m) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    let m_g_qprev_sq = match u512_shl(m_qprev_sq, g) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    let force_h1 = match ee_h1_force_sum(input) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    let force_q = match u512_mul_u128(force_h1, input.q_cap) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    let two_force_q = match u512_shl(force_q, 1) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    let rhs_i2_inner = match u512_add(m_g_qprev_sq, two_force_q) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    let rhs_i2 = match u512_mul_u128(rhs_i2_inner, input.c2_den) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    if u512_cmp(lhs_i2, rhs_i2) < 0 {
        return HomStatus::BracketFailed;
    }
    HomStatus::Ok
}

/// Verifier-only Tier-1 checker for one coupled `(L^2, H^1, H^2)` small-`H^1` viscous-absorption
/// substep with zero division and zero square roots.
///
/// Returning [`HomStatus::Ok`] verifies only the exact integer arithmetic inequalities on the
/// supplied operands:
/// 1. Monotone caps `p_cap >= p_prev`, `q_cap >= q_prev`, `z_cap >= z_prev`.
/// 2. Strict absorption inequalities `(c2_num / c2_den) * R_1 < nu_scaled / 2^G` and
///    `3 * (c_sigma_num / c_sigma_den) * R_1 < nu_scaled / 2^G`.
/// 3. The signed `L^2` balance, homogeneous `H^1` balance, homogeneous `H^2` balance, and
///    the substep integrated homogeneous `H^2` dissipation inequality for `i2_cap`.
///
/// Analytic premises: interpreting [`HomStatus::Ok`] as a PDE continuation certificate requires
/// the caller to supply independently certified, upward-rounded upper bounds for the Sobolev
/// and strain constants (`c2_num / c2_den >= C_2`, `c_sigma_num / c_sigma_den >= C_sigma`),
/// reference strain/derivative/defect inputs (`a_minus`, `c1_strain`, `s_v`, `v2`, `v3`,
/// `d0`, `d1`, `d2`), and downward-rounded lower bounds for viscosity (`nu_scaled / 2^G <= nu`)
/// and spectral gap (`kmin_sq_num / kmin_sq_den <= |k_min|^2`, or `0` when unavailable).
pub fn check_energy_enstrophy_substep(input: &EnergyEnstrophySubstepInput) -> HomStatus {
    if input.m_steps == 0
        || input.nu_scaled == 0
        || input.kmin_sq_den == 0
        || input.c2_den == 0
        || input.c_sigma_den == 0
        || input.grid_shift > 64
    {
        return HomStatus::InvalidScale;
    }
    if input.p_cap < input.p_prev || input.q_cap < input.q_prev || input.z_cap < input.z_prev {
        return HomStatus::BracketFailed;
    }

    let c2_q = match u512_mul_u128(u512_from_u128(input.c2_num), input.q_cap) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    let nu_c2den = match u512_mul_u128(u512_from_u128(input.nu_scaled), input.c2_den) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    if u512_cmp(c2_q, nu_c2den) >= 0 {
        return HomStatus::BracketFailed;
    }
    let mu1 = u512_sub_ge(nu_c2den, c2_q);

    let cs_q = match u512_mul_u128(u512_from_u128(input.c_sigma_num), input.q_cap) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    let three_cs_q = match u512_mul_u64(cs_q, 3) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    let nu_csden = match u512_mul_u128(u512_from_u128(input.nu_scaled), input.c_sigma_den) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    if u512_cmp(three_cs_q, nu_csden) >= 0 {
        return HomStatus::BracketFailed;
    }
    let mu2 = u512_sub_ge(nu_csden, three_cs_q);

    let s_l2 = ee_check_l2_balance(input);
    match s_l2 {
        HomStatus::Ok => {}
        _ => return s_l2,
    }
    let s_h1 = ee_check_h1_balance(input, mu1);
    match s_h1 {
        HomStatus::Ok => {}
        _ => return s_h1,
    }
    let s_h2 = ee_check_h2_balance(input, mu2);
    match s_h2 {
        HomStatus::Ok => {}
        _ => return s_h2,
    }
    ee_check_i2_budget(input, mu1)
}
