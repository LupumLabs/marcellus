//! Nonlocal graph-conduction subshock cut-barrier kernels.

#![allow(clippy::question_mark, clippy::too_many_arguments)]

use crate::exact_limbs::{u256_from_u128, u256_mul_u128};
use crate::outward_log::kernel::{ARG_CAP, LogPrecision, LogRatioOutcome, log_ratio};

use super::{CUT_PARAM_CAP, CertReject, I256, MAX_CUT_EDGES, MAX_CUT_NODES};

/// Oriented heat-flux edge `(u, v, heat)` (`u < v`) carrying signed flux `heat` from `u` to `v`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OrientedHeatEdge {
    u: usize,
    v: usize,
    heat: i64,
}

impl OrientedHeatEdge {
    /// Construct a validated oriented heat edge with `u < v` and `|heat| <= CUT_PARAM_CAP`.
    pub const fn new(u: usize, v: usize, heat: i64) -> Option<Self> {
        let cap = CUT_PARAM_CAP as i64;
        if u >= v || heat < -cap || heat > cap {
            None
        } else {
            Some(Self { u, v, heat })
        }
    }

    /// Lower node index `u < v`.
    pub const fn u(self) -> usize {
        self.u
    }

    /// Upper node index `v > u`.
    pub const fn v(self) -> usize {
        self.v
    }

    /// Signed integrated heat flux `H_{uv}` oriented `u -> v`.
    pub const fn heat(self) -> i64 {
        self.heat
    }
}

/// Input contract for [`verify_nonlocal_subshock_cut`](super::super::verify_nonlocal_subshock_cut).
///
/// Callers must satisfy all premises documented on [`verify_nonlocal_subshock_cut`](super::super::verify_nonlocal_subshock_cut): independently
/// establish `|T_e(i) - T_*| <= eps` for **every** in-layer endpoint
/// `i in [layer_start, layer_end]` of a nonzero edge leaving or entering the layer (not merely the
/// boundary nodes `layer_start` and `layer_end`), supply every nonzero crossing/bypassing edge,
/// independently confirm that the advective electron entropy deficit equals `m R_e ln(r_sub)`,
/// and bind all scalar parameters here to that same physical state.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NonlocalCutParams {
    /// Total node count `num_nodes` (`2 <= num_nodes <= MAX_CUT_NODES`).
    pub num_nodes: usize,
    /// Inclusive left layer index `layer_start`.
    pub layer_start: usize,
    /// Inclusive right layer index `layer_end` (`layer_start <= layer_end < num_nodes`).
    pub layer_end: usize,
    /// Positive reference electron trace temperature numerator (`T_* = t_star_num / t_star_den`,
    /// `<= CUT_PARAM_CAP`).
    pub t_star_num: u64,
    /// Positive reference electron trace temperature denominator (`<= CUT_PARAM_CAP`).
    pub t_star_den: u64,
    /// Nonnegative trace-temperature deviation numerator (`eps = eps_num / eps_den < T_*`,
    /// `<= CUT_PARAM_CAP`) bounding `|T_e(i) - T_*| <= eps` at every in-layer endpoint `i` of a
    /// nonzero edge leaving or entering `[layer_start, layer_end]`.
    pub eps_num: u64,
    /// Positive trace-temperature deviation denominator (`<= CUT_PARAM_CAP`).
    pub eps_den: u64,
    /// Signed electron entropy source numerator (`S_e^Q = source_num / source_den`).
    pub source_num: i64,
    /// Positive electron entropy source denominator.
    pub source_den: u64,
    /// Positive advective coefficient numerator (`m R_e = mass_flux_num / mass_flux_den`).
    pub mass_flux_num: u64,
    /// Positive advective coefficient denominator.
    pub mass_flux_den: u64,
    /// Strictly compressive local subshock ratio numerator (`r_sub = r_sub_num / r_sub_den > 1`,
    /// requiring `r_sub_num > r_sub_den`).
    pub r_sub_num: u64,
    /// Positive local subshock compression denominator (`r_sub_den < r_sub_num < ARG_CAP`).
    pub r_sub_den: u64,
    /// Fixed-point log precision (`Bits64`, `Bits96`, or `Bits128`).
    pub precision: LogPrecision,
}

/// Three-valued outward-interval verdict for [`verify_nonlocal_subshock_cut`](super::super::verify_nonlocal_subshock_cut).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NonlocalCutVerdict {
    /// Strictly certified `[q] / T_* - S_e^Q - |R_I| >= m R_e ln(r_sub)`.
    Certified,
    /// Strictly refuted even under optimistic trace remainder `[q] / T_* - S_e^Q + |R_I| < m R_e ln(r_sub)`.
    Refuted,
    /// Trace deviation `eps` or outward log width straddles the threshold.
    Inconclusive,
}

/// Cut diagnostics from [`NonlocalCutReceipt::summary`](super::super::NonlocalCutReceipt::summary).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NonlocalCutSummary {
    /// Three-valued verdict (`Certified`, `Refuted`, or `Inconclusive`).
    pub verdict: NonlocalCutVerdict,
    /// Exact nonlocal left cut flux `q_{layer_start - 1/2} = sum_{u < layer_start <= v} H_{uv}`.
    pub q_left: i128,
    /// Exact nonlocal right cut flux `q_{layer_end + 1/2} = sum_{u <= layer_end < v} H_{uv}`.
    pub q_right: i128,
    /// Exact cut jump `[q] = q_right - q_left`.
    pub q_jump: i128,
    /// Sum of `|H_{uv}|` over all edges with exactly one endpoint inside `[layer_start, layer_end]`.
    pub crossing_abs_sum: u128,
}

/// Evaluate the exact nonlocal conducting-subshock cut inequality with approximate-trace
/// remainder `|R_I| <= [eps / (T_* (T_* - eps))] * sum_{cross} |H_{uv}|`, reusing
/// [`crate::outward_log::log_ratio`] in exact division-free `I256` arithmetic.
///
/// Requires strict compression `r_sub_num > r_sub_den` (with `r_sub_num, r_sub_den < ARG_CAP`).
/// Callers must independently establish `|T_e(i) - T_*| <= eps` for **every** in-layer endpoint
/// `i in [layer_start, layer_end]` of a nonzero edge leaving or entering the layer, supply every
/// nonzero oriented heat-flux edge crossing either cut (`u < layer_start <= v` or
/// `u <= layer_end < v`, including layer-bypassing edges with `u < layer_start` and
/// `v > layer_end`), verify that the advective electron entropy jump reduces to `m R_e ln(r_sub)`
/// (e.g., isothermal electron jump `T_{e,-} = T_{e,+}` in the monatomic model), and bind `params`
/// (`T_*`, `eps`, `S_e^Q`, `m R_e`, `r_sub`) to that same physical state. Under those premises, `NonlocalCutVerdict::Certified` establishes the supplied
/// remainder-adjusted entropy cut inequality; `Ok` is returned for all three verdicts
/// (`Certified`, `Refuted`, `Inconclusive`), so callers must check
/// `summary.verdict == NonlocalCutVerdict::Certified` before accepting.
pub const fn verify_nonlocal_subshock_cut(
    params: NonlocalCutParams,
    edges: &[OrientedHeatEdge],
) -> Result<NonlocalCutSummary, CertReject> {
    if params.num_nodes < 2
        || params.num_nodes > MAX_CUT_NODES
        || params.layer_start > params.layer_end
        || params.layer_end >= params.num_nodes
        || edges.len() > MAX_CUT_EDGES
    {
        return Err(CertReject::Shape);
    }
    let cap = CUT_PARAM_CAP;
    let cap_i64 = CUT_PARAM_CAP as i64;
    if params.t_star_num == 0
        || params.t_star_num > cap
        || params.t_star_den == 0
        || params.t_star_den > cap
        || params.eps_num > cap
        || params.eps_den == 0
        || params.eps_den > cap
        || params.source_num < -cap_i64
        || params.source_num > cap_i64
        || params.source_den == 0
        || params.source_den > cap
        || params.mass_flux_num == 0
        || params.mass_flux_num > cap
        || params.mass_flux_den == 0
        || params.mass_flux_den > cap
        || params.r_sub_num == 0
        || params.r_sub_num >= ARG_CAP
        || params.r_sub_den == 0
        || params.r_sub_den >= ARG_CAP
        || params.r_sub_num <= params.r_sub_den
    {
        return Err(CertReject::Domain);
    }

    // Strict trace positivity precondition: eps < T_* <=> eps_num * t_star_den < t_star_num * eps_den.
    let t_ed = (params.t_star_num as u128) * (params.eps_den as u128);
    let e_td = (params.eps_num as u128) * (params.t_star_den as u128);
    if e_td >= t_ed {
        return Err(CertReject::Domain);
    }
    let margin_den = t_ed - e_td; // 1 <= margin_den < 2^36

    // Validate canonical strictly sorted edges and accumulate exact nonlocal cuts + crossing sum.
    let mut q_left = 0_i128;
    let mut q_right = 0_i128;
    let mut crossing_abs_sum = 0_u128;
    let mut idx = 0_usize;
    while idx < edges.len() {
        let e = edges[idx];
        if e.u >= e.v || e.v >= params.num_nodes || e.heat < -cap_i64 || e.heat > cap_i64 {
            return Err(CertReject::BadEdgeOrder);
        }
        if idx > 0 {
            let prev = edges[idx - 1];
            let strictly_after = prev.u < e.u || (prev.u == e.u && prev.v < e.v);
            if !strictly_after {
                return Err(CertReject::BadEdgeOrder);
            }
        }
        let h = e.heat as i128;
        if e.u < params.layer_start && e.v >= params.layer_start {
            q_left += h;
        }
        if e.u <= params.layer_end && e.v > params.layer_end {
            q_right += h;
        }
        let u_in = e.u >= params.layer_start && e.u <= params.layer_end;
        let v_in = e.v >= params.layer_start && e.v <= params.layer_end;
        if u_in ^ v_in {
            crossing_abs_sum += e.heat.unsigned_abs() as u128;
        }
        idx += 1;
    }
    let q_jump = q_right - q_left;

    // Outward log bracket for ln(r_sub_num / r_sub_den) in 2^-p units.
    let log_b = match log_ratio(params.r_sub_num, params.r_sub_den, params.precision) {
        LogRatioOutcome::Accepted(b) => b,
        LogRatioOutcome::Rejected(_) => return Err(CertReject::Domain),
    };
    let p_bits = params.precision.bits();

    // Clear positive common denominator D_raw = t_star_num * margin_den * source_den * mass_flux_den:
    //   q_jump_term = q_jump * t_star_den * margin_den * source_den * mass_flux_den
    //   src_term    = source_num * t_star_num * margin_den * mass_flux_den
    //   rem_term    = crossing_abs_sum * eps_num * t_star_den^2 * source_den * mass_flux_den
    //   rhs_scale   = mass_flux_num * t_star_num * margin_den * source_den
    let sd_md = (params.source_den as u128) * (params.mass_flux_den as u128);
    let td_margin = (params.t_star_den as u128) * margin_den;
    let Some(q_coeff) = u256_mul_u128(u256_from_u128(td_margin), sd_md) else {
        return Err(CertReject::Overflow);
    };
    let Some(q_term) = I256::from_parts(false, q_coeff).checked_mul_u128(q_jump.unsigned_abs())
    else {
        return Err(CertReject::Overflow);
    };
    let q_signed = if q_jump < 0 { q_term.neg() } else { q_term };

    let tn_margin = (params.t_star_num as u128) * margin_den;
    let Some(src_coeff) = u256_mul_u128(u256_from_u128(tn_margin), params.mass_flux_den as u128)
    else {
        return Err(CertReject::Overflow);
    };
    let Some(src_signed) = I256::from_parts(false, src_coeff).checked_mul_i64(params.source_num)
    else {
        return Err(CertReject::Overflow);
    };

    let en_td2 =
        (params.eps_num as u128) * (params.t_star_den as u128) * (params.t_star_den as u128);
    let Some(rem_coeff) = u256_mul_u128(u256_from_u128(en_td2), sd_md) else {
        return Err(CertReject::Overflow);
    };
    let Some(rem_pos) = I256::from_parts(false, rem_coeff).checked_mul_u128(crossing_abs_sum)
    else {
        return Err(CertReject::Overflow);
    };

    let Some(base_lhs) = q_signed.checked_sub(src_signed) else {
        return Err(CertReject::Overflow);
    };
    let Some(lhs_lo_unshifted) = base_lhs.checked_sub(rem_pos) else {
        return Err(CertReject::Overflow);
    };
    let Some(lhs_hi_unshifted) = base_lhs.checked_add(rem_pos) else {
        return Err(CertReject::Overflow);
    };
    let Some(lhs_lo) = lhs_lo_unshifted.checked_shl(p_bits) else {
        return Err(CertReject::Overflow);
    };
    let Some(lhs_hi) = lhs_hi_unshifted.checked_shl(p_bits) else {
        return Err(CertReject::Overflow);
    };

    // Scale outward log interval [log_lo, log_hi] by positive rhs_scale.
    let mn_sd = (params.mass_flux_num as u128) * (params.source_den as u128);
    let Some(rhs_scale) = u256_mul_u128(u256_from_u128(tn_margin), mn_sd) else {
        return Err(CertReject::Overflow);
    };
    // Since rhs_scale < 2^90, it fits in u128!
    if rhs_scale[2] != 0 || rhs_scale[3] != 0 {
        return Err(CertReject::Overflow);
    }
    let rhs_scale_u128 = (rhs_scale[0] as u128) | ((rhs_scale[1] as u128) << 64);

    let Some(r_lo_mag) = u256_mul_u128(log_b.abs_lo(), rhs_scale_u128) else {
        return Err(CertReject::Overflow);
    };
    let Some(r_hi_mag) = u256_mul_u128(log_b.abs_hi(), rhs_scale_u128) else {
        return Err(CertReject::Overflow);
    };
    let (rhs_lo, rhs_hi) = if log_b.is_negative() {
        (
            I256::from_parts(true, r_hi_mag),
            I256::from_parts(true, r_lo_mag),
        )
    } else {
        (
            I256::from_parts(false, r_lo_mag),
            I256::from_parts(false, r_hi_mag),
        )
    };

    let verdict = if rhs_hi.le(lhs_lo) {
        NonlocalCutVerdict::Certified
    } else if lhs_hi.lt(rhs_lo) {
        NonlocalCutVerdict::Refuted
    } else {
        NonlocalCutVerdict::Inconclusive
    };

    Ok(NonlocalCutSummary {
        verdict,
        q_left,
        q_right,
        q_jump,
        crossing_abs_sum,
    })
}
