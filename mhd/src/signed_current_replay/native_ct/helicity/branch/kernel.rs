//! Fixed-width checked arithmetic for implicit Hall midpoint branch certificates.
//!
//! Kept allocation-free with explicit control flow for Charon/Aeneas extraction.

/// Why a single contraction-slab arithmetic check was refused.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum SlabKernelError {
    /// A positive denominator or radius was zero.
    InvalidScale,
    /// The contraction cap `gamma_num / contraction_den` is not strictly below one.
    NotContractive,
    /// The radii-polynomial self-map inequality `beta + gamma * radius <= radius` failed.
    InclusionMargin,
    /// The sharpened endpoint error exceeds the verified uniqueness radius.
    EndpointOutsideTube,
    /// An intermediate integer operation overflowed fixed-width storage.
    ArithmeticLimit,
}

/// Sign verdict for an outward closed scalar readout interval.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ReadoutSign {
    /// Lower endpoint is strictly positive.
    Positive,
    /// Upper endpoint is strictly negative.
    Negative,
    /// Both endpoints equal zero exactly.
    Zero,
    /// The interval contains zero together with a nonzero value (or straddles zero).
    Unresolved,
}

/// Outward closed readout interval in the caller's declared integer unit, with its sign verdict.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ReadoutInterval {
    /// Included lower endpoint.
    pub lower: i128,
    /// Included upper endpoint.
    pub upper: i128,
    /// Sign classification of `[lower, upper]`.
    pub sign: ReadoutSign,
}

// Positive divisor required. Avoids overflow near u128::MAX.
fn ceil_div_u128(n: u128, d: u128) -> u128 {
    if n == 0 { 0 } else { (n - 1) / d + 1 }
}

// Positive divisor required. Rust's signed division truncates toward zero.
fn floor_div_i128(n: i128, d: i128) -> i128 {
    let q = n / d;
    if n % d < 0 { q - 1 } else { q }
}

fn ceil_div_i128(n: i128, d: i128) -> i128 {
    let q = n / d;
    if n % d > 0 { q + 1 } else { q }
}

/// Check the radii-polynomial contraction inequalities on one closed slab and return the exact
/// rational endpoint error `(endpoint_residual * contraction_den, contraction_den - gamma_num)`.
#[allow(clippy::question_mark)] // Keep control flow explicit for Charon/Aeneas extraction.
pub(super) fn verify_slab_rational(
    beta: u128,
    gamma_num: u64,
    contraction_den: u64,
    radius: u128,
    endpoint_residual: u128,
    strict_margin: bool,
) -> Result<(u128, u128), SlabKernelError> {
    if contraction_den == 0 || radius == 0 {
        return Err(SlabKernelError::InvalidScale);
    }
    if gamma_num >= contraction_den {
        return Err(SlabKernelError::NotContractive);
    }
    let lim = SlabKernelError::ArithmeticLimit;
    let den = contraction_den as u128;
    let beta_scaled = beta.checked_mul(den).ok_or(lim)?;
    let gamma_radius = (gamma_num as u128).checked_mul(radius).ok_or(lim)?;
    let lhs = beta_scaled.checked_add(gamma_radius).ok_or(lim)?;
    let rhs = radius.checked_mul(den).ok_or(lim)?;
    if (strict_margin && lhs >= rhs) || (!strict_margin && lhs > rhs) {
        return Err(SlabKernelError::InclusionMargin);
    }
    let res_scaled = endpoint_residual.checked_mul(den).ok_or(lim)?;
    let err_den = (contraction_den - gamma_num) as u128;
    if ceil_div_u128(res_scaled, err_den) > radius {
        return Err(SlabKernelError::EndpointOutsideTube);
    }
    Ok((res_scaled, err_den))
}

/// Check the radii-polynomial contraction inequalities on one closed slab and return the
/// outward integer ceiling of the sharpened endpoint coordinate error `r_end / (1 - gamma)`.
pub(super) fn verify_slab(
    beta: u128,
    gamma_num: u64,
    contraction_den: u64,
    radius: u128,
    endpoint_residual: u128,
    strict_margin: bool,
) -> Result<u128, SlabKernelError> {
    let (n, d) = verify_slab_rational(
        beta,
        gamma_num,
        contraction_den,
        radius,
        endpoint_residual,
        strict_margin,
    )?;
    Ok(ceil_div_u128(n, d))
}

/// Check strict or closed ball containment `center_gap + inner_radius <= outer_radius`
/// WITHOUT a zero-gap nesting shortcut (required whenever only the outer ball is a
/// fixed-`h` uniqueness ball, as when attaching a transverse fold chart's `s_lo` root).
pub(super) fn ball_contained(
    center_gap: u128,
    inner_radius: u128,
    outer_radius: u128,
    strict: bool,
) -> Option<bool> {
    if outer_radius == 0 {
        return None;
    }
    if center_gap > outer_radius {
        return Some(false);
    }
    let remaining = outer_radius - center_gap;
    Some(if strict {
        inner_radius < remaining
    } else {
        inner_radius <= remaining
    })
}

/// Check whether a certified incoming root enclosure glues into the outgoing uniqueness ball.
///
/// When `center_gap == 0`, the two balls share the exact same center and nest automatically
/// regardless of their radii. Otherwise checks `center_gap + prev_endpoint_error <= next_radius`
/// (strictly `<` when `strict` is true) via subtraction to avoid addition overflow.
pub(super) fn glues_seam(
    center_gap: u128,
    prev_endpoint_error: u128,
    next_radius: u128,
    strict: bool,
) -> Option<bool> {
    if next_radius == 0 {
        return None;
    }
    if center_gap == 0 {
        return Some(true);
    }
    ball_contained(center_gap, prev_endpoint_error, next_radius, strict)
}

/// Check cross-chart (`h`-to-`s`) Lipschitz seam containment:
/// `center_gap + (1 + lipschitz_num / lipschitz_den) * incoming_error <= target_radius`.
#[allow(clippy::question_mark)]
pub(super) fn glues_chart_change(
    center_gap: u128,
    incoming_error: u128,
    lipschitz_num: u64,
    lipschitz_den: u64,
    target_radius: u128,
    strict: bool,
) -> Option<bool> {
    if lipschitz_den == 0 || target_radius == 0 {
        return None;
    }
    let lden = lipschitz_den as u128;
    let one_plus_l = lden.checked_add(lipschitz_num as u128)?;
    let lhs = center_gap
        .checked_mul(lden)?
        .checked_add(one_plus_l.checked_mul(incoming_error)?)?;
    let rhs = target_radius.checked_mul(lden)?;
    Some(if strict { lhs < rhs } else { lhs <= rhs })
}

/// Outward physical endpoint error `ceil(2 * (lift_num / lift_den) * midpoint_coord_error)`.
///
/// The factor of two reflects `z_1 = 2 m - z_0` at fixed initial fluctuation `z_0`.
#[allow(clippy::question_mark)]
pub(super) fn physical_endpoint_error(
    midpoint_coord_error: u128,
    lift_num: u64,
    lift_den: u64,
) -> Option<u128> {
    if lift_den == 0 {
        return None;
    }
    let num = midpoint_coord_error
        .checked_mul(2)?
        .checked_mul(lift_num as u128)?;
    Some(ceil_div_u128(num, lift_den as u128))
}

/// Classify a closed signed interval `[lower, upper]` into its strict sign verdict.
pub(super) fn classify_readout(lower: i128, upper: i128) -> Option<ReadoutSign> {
    if lower > upper {
        return None;
    }
    if lower > 0 {
        Some(ReadoutSign::Positive)
    } else if upper < 0 {
        Some(ReadoutSign::Negative)
    } else if lower == 0 && upper == 0 {
        Some(ReadoutSign::Zero)
    } else {
        Some(ReadoutSign::Unresolved)
    }
}

/// Outward closed interval for the direct helicity increment `2 h <E_k(g + P x), g>` in the
/// caller's work unit, expanding around chart center `c` with regular chart error `coord_eps / coord_den`.
///
/// `work_center` is `<E_k(g + P c), g>` in work units, `slope_bound` and `quad_bound` bound the
/// linear and quadratic perturbations of `x -> <E_k(g + P x), g>` in the regular chart norm
/// `|x - c|_X`, and `h = step_num / step_den`.
#[allow(clippy::question_mark)]
pub(super) fn outward_direct_readout(
    work_center: i128,
    slope_bound: u128,
    quad_bound: u128,
    coord_eps: u128,
    coord_den: u64,
    step_num: u64,
    step_den: u64,
) -> Option<ReadoutInterval> {
    if coord_den == 0 || step_den == 0 {
        return None;
    }
    if step_num == 0 {
        return Some(ReadoutInterval {
            lower: 0,
            upper: 0,
            sign: ReadoutSign::Zero,
        });
    }
    let two_h_num = 2_i128 * step_num as i128;
    let sden = step_den as i128;
    let (center_scaled, pert_u, den) = if coord_eps == 0 || (slope_bound == 0 && quad_bound == 0) {
        (work_center, 0_u128, sden)
    } else if quad_bound == 0 {
        let cden = coord_den as i128;
        let pert = slope_bound.checked_mul(coord_eps)?;
        (
            work_center.checked_mul(cden)?,
            pert,
            sden.checked_mul(cden)?,
        )
    } else {
        let cden_u = coord_den as u128;
        let Ok(cden_sq) = i128::try_from(cden_u.checked_mul(cden_u)?) else {
            return None;
        };
        let lin_num = if slope_bound == 0 {
            0
        } else {
            slope_bound.checked_mul(coord_eps)?.checked_mul(cden_u)?
        };
        let quad_num = quad_bound.checked_mul(coord_eps.checked_mul(coord_eps)?)?;
        (
            work_center.checked_mul(cden_sq)?,
            lin_num.checked_add(quad_num)?,
            sden.checked_mul(cden_sq)?,
        )
    };
    let Ok(pert) = i128::try_from(pert_u) else {
        return None;
    };
    let lower = floor_div_i128(
        center_scaled.checked_sub(pert)?.checked_mul(two_h_num)?,
        den,
    );
    let upper = ceil_div_i128(
        center_scaled.checked_add(pert)?.checked_mul(two_h_num)?,
        den,
    );
    let sign = classify_readout(lower, upper)?;
    Some(ReadoutInterval { lower, upper, sign })
}

/// Outward Neumann inverse bound `ceil(y_bound * contraction_den / (contraction_den - z0_num))`.
///
/// Refuses whenever `contraction_den == 0` or `z0_num >= contraction_den`.
#[allow(clippy::question_mark)]
pub(super) fn neumann_inverse_bound(
    y_bound: u128,
    z0_num: u64,
    contraction_den: u64,
) -> Option<u128> {
    if contraction_den == 0 || z0_num >= contraction_den {
        return None;
    }
    let num = y_bound.checked_mul(contraction_den as u128)?;
    Some(ceil_div_u128(num, (contraction_den - z0_num) as u128))
}

/// Check the 2x2 block-splitting contraction condition:
/// `d_ff < den`, `d_tt < den`, and `d_ft * d_tf < (den - d_ff) * (den - d_tt)`.
#[allow(clippy::question_mark)]
pub(super) fn block_split_contractive(
    d_ff: u64,
    d_ft: u64,
    d_tf: u64,
    d_tt: u64,
    den: u64,
) -> Option<bool> {
    if den == 0 {
        return None;
    }
    if d_ff >= den || d_tt >= den {
        return Some(false);
    }
    let lhs = (d_ft as u128).checked_mul(d_tf as u128)?;
    let rhs = ((den - d_ff) as u128).checked_mul((den - d_tt) as u128)?;
    Some(lhs < rhs)
}

/// Why a Woodbury inverse reducer check failed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum WoodburyKernelError {
    /// A required positive scale or coercivity margin was zero.
    InvalidScale,
    /// The Schur core defect `q` is not strictly below one.
    NotContractive,
    /// Fixed-width integer arithmetic overflowed.
    ArithmeticLimit,
}

fn gcd_u128(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

/// Outward Woodbury inverse norm bound (Proposition 3).
///
/// All norm magnitudes (`alpha`, `norm_u`, `norm_v0`, `residual_eps`, `norm_r`, and the
/// returned inverse cap) share one positive `norm_scale`. `core_defect_num / norm_scale`
/// bounds `||I - R H_0||`. Requires `alpha > 0` and strict Schur contraction `q < 1`.
#[allow(clippy::too_many_arguments, clippy::question_mark)]
pub(super) fn woodbury_inverse_bound(
    alpha: u128,
    norm_u: u128,
    norm_v0: u128,
    residual_eps: u128,
    norm_r: u128,
    core_defect_num: u128,
    norm_scale: u128,
) -> Result<u128, WoodburyKernelError> {
    if alpha == 0 || norm_scale == 0 {
        return Err(WoodburyKernelError::InvalidScale);
    }
    let lim = WoodburyKernelError::ArithmeticLimit;
    // Exact rational Schur defect q = (core_defect * alpha * S + r * u * eps) / (alpha * S^2).
    let s2 = norm_scale.checked_mul(norm_scale).ok_or(lim)?;
    let q_den = alpha.checked_mul(s2).ok_or(lim)?;
    let ru = norm_r.checked_mul(norm_u).ok_or(lim)?;
    let ca = core_defect_num.checked_mul(alpha).ok_or(lim)?;
    let q_t1 = ca.checked_mul(norm_scale).ok_or(lim)?;
    let q_num = q_t1
        .checked_add(ru.checked_mul(residual_eps).ok_or(lim)?)
        .ok_or(lim)?;
    if q_num >= q_den {
        return Err(WoodburyKernelError::NotContractive);
    }
    let q_margin = q_den - q_num;
    // Exact rational inverse bound in S-units:
    //   S^2 / alpha + (v_num * r * u * S) / (alpha * q_margin)
    let va = norm_v0.checked_mul(alpha).ok_or(lim)?;
    let v_num = va
        .checked_add(residual_eps.checked_mul(norm_scale).ok_or(lim)?)
        .ok_or(lim)?;
    if ru == 0 || v_num == 0 {
        return Ok(ceil_div_u128(s2, alpha));
    }
    // Cancel common factors before multiplying so fine scales (e.g. S = 10^8) avoid S^5 overflow.
    let g1 = gcd_u128(v_num, alpha);
    let (v1, a1) = (v_num / g1, alpha / g1);
    let g2 = gcd_u128(ru, q_margin);
    let (ru1, q1) = (ru / g2, q_margin / g2);
    let g3 = gcd_u128(norm_scale, q1);
    let (s1, q2) = (norm_scale / g3, q1 / g3);
    let g4 = gcd_u128(v1, q2);
    let (v2, q3) = (v1 / g4, q2 / g4);
    let corr_num = v2.checked_mul(ru1).ok_or(lim)?.checked_mul(s1).ok_or(lim)?;
    let corr_den = a1.checked_mul(q3).ok_or(lim)?;
    let g_den = gcd_u128(alpha, corr_den);
    let a_step = alpha / g_den;
    let c_step = corr_den / g_den;
    let lcm_den = a_step.checked_mul(corr_den).ok_or(lim)?;
    let num = s2
        .checked_mul(c_step)
        .ok_or(lim)?
        .checked_add(corr_num.checked_mul(a_step).ok_or(lim)?)
        .ok_or(lim)?;
    Ok(ceil_div_u128(num, lcm_den))
}

/// Check the quadratic radii-polynomial contraction inequalities (Theorem 1):
/// `gamma = (z0_num + z1_rho_num) / contraction_den < 1` and
/// `beta + (z0 + z1_rho / 2) * radius <= radius` (strict `<` when `strict_margin` is true).
///
/// Returns the outward certified endpoint coordinate error
/// `min(radius, ceil(endpoint_residual / (1 - gamma)))`.
#[allow(clippy::too_many_arguments, clippy::question_mark)]
pub(super) fn verify_quadratic_slab(
    beta: u128,
    z0_num: u64,
    z1_rho_num: u64,
    contraction_den: u64,
    radius: u128,
    endpoint_residual: u128,
    strict_margin: bool,
) -> Result<u128, SlabKernelError> {
    if contraction_den == 0 || radius == 0 {
        return Err(SlabKernelError::InvalidScale);
    }
    let Some(gamma_num) = z0_num.checked_add(z1_rho_num) else {
        return Err(SlabKernelError::NotContractive);
    };
    if gamma_num >= contraction_den {
        return Err(SlabKernelError::NotContractive);
    }
    let lim = SlabKernelError::ArithmeticLimit;
    let den = contraction_den as u128;
    let two_den = den.checked_mul(2).ok_or(lim)?;
    let beta_scaled = beta.checked_mul(two_den).ok_or(lim)?;
    // 2 * z0 + z1_rho fits in u128 because both operands are u64.
    let quad_coeff = 2_u128 * (z0_num as u128) + (z1_rho_num as u128);
    let quad_radius = quad_coeff.checked_mul(radius).ok_or(lim)?;
    let lhs = beta_scaled.checked_add(quad_radius).ok_or(lim)?;
    let rhs = radius.checked_mul(two_den).ok_or(lim)?;
    if (strict_margin && lhs >= rhs) || (!strict_margin && lhs > rhs) {
        return Err(SlabKernelError::InclusionMargin);
    }
    let one_minus_gamma = (contraction_den - gamma_num) as u128;
    let Some(res_scaled) = endpoint_residual.checked_mul(den) else {
        return Ok(radius);
    };
    let est = ceil_div_u128(res_scaled, one_minus_gamma);
    Ok(if est < radius { est } else { radius })
}

/// Why a transverse simple-fold chart certificate check failed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum FoldKernelError {
    /// A positive scale, radius, width, slope, or concavity bound was zero or inverted.
    InvalidParameters,
    /// The transverse augmented chart failed contraction (`gamma >= 1`).
    ChartNotContractive,
    /// The transverse augmented chart failed its radii-polynomial inclusion margin.
    ChartInclusionMargin,
    /// The transverse augmented chart's incoming root error exceeded its tube radius.
    ChartEndpointOutsideTube,
    /// The supplied fold bracket violates endpoint ordering, MVT slope consistency, or
    /// the concave parabola upper bound `h(s_end) + M^2 / (2 a) <= fold_upper`.
    InvalidBracket,
    /// Fixed-width integer arithmetic overflowed.
    ArithmeticLimit,
}

/// Derived certified critical-step bracket `[lower_tick, upper_tick]` and exact rational
/// incoming-endpoint root error `left_root_err_num / left_root_err_den`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct FoldBracket {
    pub(super) lower_tick: u64,
    pub(super) upper_tick: u64,
    pub(super) left_root_err_num: u128,
    pub(super) left_root_err_den: u128,
}

/// Exact rational seam containment test without intermediate rounding:
/// `gap + (err_num / err_den) * (scale_num / scale_den) < target_radius` (or `<=` when `!strict`).
#[allow(clippy::too_many_arguments, clippy::question_mark)]
pub(super) fn scaled_rational_ball_contained(
    gap: u128,
    err_num: u128,
    err_den: u128,
    scale_num: u64,
    scale_den: u64,
    target_radius: u128,
    strict: bool,
) -> Option<bool> {
    if err_den == 0 || scale_num == 0 || scale_den == 0 || target_radius == 0 {
        return None;
    }
    if gap > target_radius || (strict && gap == target_radius) {
        return Some(false);
    }
    if err_num == 0 {
        return Some(true);
    }
    let slack = target_radius - gap;
    let g1 = gcd_u128(err_num, err_den);
    let (en1, ed1) = (err_num / g1, err_den / g1);
    let g2 = gcd_u128(scale_num as u128, scale_den as u128);
    let (sn1, sd1) = ((scale_num as u128) / g2, (scale_den as u128) / g2);
    let g3 = gcd_u128(en1, sd1);
    let (en2, sd2) = (en1 / g3, sd1 / g3);
    let g4 = gcd_u128(sn1, ed1);
    let (sn2, ed2) = (sn1 / g4, ed1 / g4);
    let lhs = en2.checked_mul(sn2)?;
    let den = ed2.checked_mul(sd2)?;
    let rhs = slack.checked_mul(den)?;
    Some(if strict { lhs < rhs } else { lhs <= rhs })
}

fn check_concave_tangent(
    hi_end: u64,
    lo_end: u64,
    two_s_cb: u128,
    concav_drop: u128,
    lin_term: u128,
    tight_allowed: bool,
) -> Result<(), FoldKernelError> {
    let lim = FoldKernelError::ArithmeticLimit;
    if hi_end >= lo_end {
        let diff = ((hi_end - lo_end) as u128)
            .checked_mul(two_s_cb)
            .ok_or(lim)?;
        let lhs = diff.checked_add(concav_drop).ok_or(lim)?;
        if (tight_allowed && lhs > lin_term) || (!tight_allowed && lhs >= lin_term) {
            return Err(FoldKernelError::InvalidBracket);
        }
    } else {
        let diff = ((lo_end - hi_end) as u128)
            .checked_mul(two_s_cb)
            .ok_or(lim)?;
        let rhs = lin_term.checked_add(diff).ok_or(lim)?;
        if (tight_allowed && concav_drop > rhs) || (!tight_allowed && concav_drop >= rhs) {
            return Err(FoldKernelError::InvalidBracket);
        }
    }
    Ok(())
}

fn exact_parabola_peak(
    end_hi_tick: u64,
    slope_hi: u128,
    sden: u128,
    two_a_s: u128,
) -> Result<u128, FoldKernelError> {
    let lim = FoldKernelError::ArithmeticLimit;
    let rise = slope_hi
        .checked_mul(slope_hi)
        .ok_or(lim)?
        .checked_mul(sden)
        .ok_or(lim)?;
    let base = (end_hi_tick as u128).checked_mul(two_a_s).ok_or(lim)?;
    base.checked_add(rise).ok_or(lim)
}

/// Verify a transverse strictly concave simple-fold chart on `[s_lo, s_hi]` with outward
/// endpoint timestep intervals `[left_lo_tick, left_hi_tick]` and `[right_lo_tick, right_hi_tick]`
/// and derive its certified critical-step bracket `[lower_tick, upper_tick]` and sharpened
/// incoming root error `left_root_error = ceil(left_endpoint_residual / (1 - chart_gamma))`.
///
/// Checks:
/// 1. Augmented chart contraction: `chart_gamma_num < contraction_den`,
///    `chart_beta + chart_gamma * target_radius <= target_radius` (strict when `strict_margin`),
///    and `left_root_error <= target_radius`.
/// 2. Endpoint interval validity (`left_lo <= left_hi`, `right_lo <= right_hi`), slope sign
///    change (`0 < left_slope_lo <= left_slope_hi`, `0 < right_slope_neg_lo <= right_slope_neg_hi`),
///    MVT consistency (`concavity_lo * w <= (left_slope_hi + right_slope_neg_hi) * slope_scale`),
///    and integrated concavity tangent consistency across the endpoint intervals.
/// 3. Exact rational peak consistency BEFORE outward rounding: both exact concave parabola
///    upper bounds `end_hi + slope_hi^2 / (2 * concavity_lo * slope_scale)` must strictly exceed
///    `lower_tick = max(left_lo_tick, right_lo_tick)`.
/// 4. Derives `upper_tick = min(ceil(left_peak), ceil(right_peak))`.
#[allow(clippy::too_many_arguments, clippy::question_mark)]
pub(super) fn verify_fold_chart(
    chart_beta: u128,
    chart_gamma_num: u64,
    contraction_den: u64,
    target_radius: u128,
    left_endpoint_residual: u128,
    strict_margin: bool,
    left_lo_tick: u64,
    left_hi_tick: u64,
    right_lo_tick: u64,
    right_hi_tick: u64,
    step_den: u64,
    left_slope_lo: u128,
    left_slope_hi: u128,
    right_slope_neg_lo: u128,
    right_slope_neg_hi: u128,
    concavity_lo: u128,
    chart_width: u128,
    slope_scale: u128,
) -> Result<FoldBracket, FoldKernelError> {
    if contraction_den == 0
        || target_radius == 0
        || step_den == 0
        || slope_scale == 0
        || left_lo_tick > left_hi_tick
        || right_lo_tick > right_hi_tick
        || left_slope_lo == 0
        || right_slope_neg_lo == 0
        || concavity_lo == 0
        || chart_width == 0
        || left_slope_lo > left_slope_hi
        || right_slope_neg_lo > right_slope_neg_hi
    {
        return Err(FoldKernelError::InvalidParameters);
    }

    // 1. Transverse chart contraction and exact rational s_lo root error.
    let (left_root_err_num, left_root_err_den) = match verify_slab_rational(
        chart_beta,
        chart_gamma_num,
        contraction_den,
        target_radius,
        left_endpoint_residual,
        strict_margin,
    ) {
        Ok(err) => err,
        Err(SlabKernelError::InvalidScale) => return Err(FoldKernelError::InvalidParameters),
        Err(SlabKernelError::NotContractive) => return Err(FoldKernelError::ChartNotContractive),
        Err(SlabKernelError::InclusionMargin) => return Err(FoldKernelError::ChartInclusionMargin),
        Err(SlabKernelError::EndpointOutsideTube) => {
            return Err(FoldKernelError::ChartEndpointOutsideTube);
        }
        Err(SlabKernelError::ArithmeticLimit) => return Err(FoldKernelError::ArithmeticLimit),
    };

    // 2. MVT consistency: concavity_lo * chart_width <= (left_slope_hi + right_slope_neg_hi) * slope_scale.
    let lim = FoldKernelError::ArithmeticLimit;
    let mvt_lhs = concavity_lo.checked_mul(chart_width).ok_or(lim)?;
    let slope_sum = left_slope_hi.checked_add(right_slope_neg_hi).ok_or(lim)?;
    let mvt_rhs = slope_sum.checked_mul(slope_scale).ok_or(lim)?;
    if mvt_lhs > mvt_rhs {
        return Err(FoldKernelError::InvalidBracket);
    }

    // 2b. Integrated concavity tangent bounds cleared by 2 * step_den * slope_scale^3.
    let s2 = slope_scale.checked_mul(slope_scale).ok_or(lim)?;
    let two_s_cb = s2
        .checked_mul(slope_scale)
        .ok_or(lim)?
        .checked_mul(2)
        .ok_or(lim)?;
    let sden = step_den as u128;
    let w2 = chart_width.checked_mul(chart_width).ok_or(lim)?;
    let concav_drop = w2
        .checked_mul(concavity_lo)
        .ok_or(lim)?
        .checked_mul(sden)
        .ok_or(lim)?;
    let two_s_sden = slope_scale
        .checked_mul(2)
        .ok_or(lim)?
        .checked_mul(sden)
        .ok_or(lim)?;
    let left_lin = left_slope_hi
        .checked_mul(chart_width)
        .ok_or(lim)?
        .checked_mul(two_s_sden)
        .ok_or(lim)?;
    let right_lin = right_slope_neg_hi
        .checked_mul(chart_width)
        .ok_or(lim)?
        .checked_mul(two_s_sden)
        .ok_or(lim)?;
    // Tight tangent equality forces h'' == -concavity_lo identically, fixing the opposite slope.
    let tight_left = (left_slope_hi + right_slope_neg_lo) * slope_scale <= mvt_lhs;
    let tight_right = (left_slope_lo + right_slope_neg_hi) * slope_scale <= mvt_lhs;
    check_concave_tangent(
        right_lo_tick,
        left_hi_tick,
        two_s_cb,
        concav_drop,
        left_lin,
        tight_left,
    )?;
    check_concave_tangent(
        left_lo_tick,
        right_hi_tick,
        two_s_cb,
        concav_drop,
        right_lin,
        tight_right,
    )?;

    // 3. Exact rational peak consistency BEFORE outward rounding.
    let lower_tick = if left_lo_tick >= right_lo_tick {
        left_lo_tick
    } else {
        right_lo_tick
    };
    let two_a_s = concavity_lo
        .checked_mul(2)
        .ok_or(lim)?
        .checked_mul(slope_scale)
        .ok_or(lim)?;
    let lower_scaled = (lower_tick as u128).checked_mul(two_a_s).ok_or(lim)?;
    let left_exact_peak = exact_parabola_peak(left_hi_tick, left_slope_hi, sden, two_a_s)?;
    let right_exact_peak = exact_parabola_peak(right_hi_tick, right_slope_neg_hi, sden, two_a_s)?;
    if left_exact_peak <= lower_scaled || right_exact_peak <= lower_scaled {
        return Err(FoldKernelError::InvalidBracket);
    }

    // 4. Outward integer upper bracket from the tighter exact rational peak.
    let tighter = if left_exact_peak <= right_exact_peak {
        left_exact_peak
    } else {
        right_exact_peak
    };
    let Ok(upper_tick) = u64::try_from(ceil_div_u128(tighter, two_a_s)) else {
        return Err(lim);
    };
    if lower_tick > upper_tick {
        return Err(FoldKernelError::InvalidBracket);
    }
    Ok(FoldBracket {
        lower_tick,
        upper_tick,
        left_root_err_num,
        left_root_err_den,
    })
}
