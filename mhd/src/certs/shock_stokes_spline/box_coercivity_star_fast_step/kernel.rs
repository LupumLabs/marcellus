//! Core-only, division-free, overflow-free arithmetic verifiers for:
//! 1. Conducting-box coercivity floors (`585/64` FTC floor and `9617/1000` quarter-circle CS
//!    floor), 4-sign majority cubic peak cap, and tightened `(M, L)` sublevel pruning.
//! 2. Balanced-octree Fortin budget `r + sqrt(536 a^2 + 67 (1 + r)^2) <= B` and exact squared
//!    margins.
//! 3. Exact-base radii-polynomial contraction (`B C_Y lam + (B C_N lam - 1) r + B M_2 r^2 / 2 < 0`,
//!    `B C_N lam + B M_2 r < 1`, and constructive recipe bounds).
//!
//! Designed for Charon/Aeneas extraction: `core`-only, safe Rust, zero heap allocations,
//! explicit `while` loops, zero closures, zero `?`, zero floats, and zero integer division or
//! modulo.

#![allow(clippy::question_mark)]

use crate::exact_limbs::{
    U256, U512, u256_add, u256_from_u128, u256_le, u256_lt, u256_mul_u64, u256_mul_u128_exact,
    u256_sub, u512_add, u512_from_u64, u512_le, u512_lt, u512_mul_u128,
};

/// Maximum positive rational numerator or denominator for conducting-box pruning checks.
pub const MAX_BOX_PRUNING_PARAM: u64 = 1_000_000;
/// Maximum rational numerator or denominator for octree Fortin budget checks.
pub const MAX_OCTREE_FORTIN_PARAM: u64 = 1_000_000;
/// Inclusive numerator and denominator cap for the exact-base coefficients `B`, `M_2`, `C_Y`, and `C_N`.
pub const MAX_RADII_PARAM: u64 = (1_u64 << 52) - 1;
/// Inclusive numerator and denominator cap for the exact-base radii and `lambda`.
pub const MAX_RADII_SCALE_PARAM: u128 = (1_u128 << 100) - 1;

/// Unconditional bilinear FTC conducting-box floor numerator (`585 / 64`).
pub const BOX_FTC_FLOOR_NUM: u64 = 585;
/// Unconditional bilinear FTC conducting-box floor denominator (`585 / 64`).
pub const BOX_FTC_FLOOR_DEN: u64 = 64;

/// Quarter-circle Cauchy-Schwarz conducting-box strict floor numerator (`9617 / 1000`).
pub const BOX_QUARTER_CIRCLE_FLOOR_NUM: u64 = 9_617;
/// Quarter-circle Cauchy-Schwarz conducting-box strict floor denominator (`9617 / 1000`).
pub const BOX_QUARTER_CIRCLE_FLOOR_DEN: u64 = 1_000;

/// Canonical octree Fortin budget cap (`150`).
pub const OCTREE_FORTIN_CANONICAL_CAP: u64 = 150;
/// Tightened octree Fortin budget cap (`140`).
pub const OCTREE_FORTIN_TIGHTENED_CAP: u64 = 140;

/// Low-level rejection reason returned by `core`-only kernel verifiers.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BoxCoercivityStarFastStepReject {
    /// Positivity, ordering, or documented parameter cap failed.
    Domain,
    /// Checked fixed-width limb arithmetic overflowed.
    Overflow,
}

/// Exact rational parameters for conducting-box coercivity and `(M, L)` sublevel pruning.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BoxCoercivityPruningParams {
    /// Positive numerator of candidate row-sum cap `r = r_num / r_den > 0`.
    pub r_num: u64,
    /// Positive denominator of `r`.
    pub r_den: u64,
    /// Numerator of candidate lower peak bound `m_lo = m_lo_num / m_lo_den > 1`.
    pub m_lo_num: u64,
    /// Positive denominator of `m_lo` (`m_lo_den < m_lo_num`).
    pub m_lo_den: u64,
    /// Numerator of candidate upper peak bound `m_hi = m_hi_num / m_hi_den > 1`.
    pub m_hi_num: u64,
    /// Positive denominator of `m_hi` (`m_hi_den < m_hi_num`).
    pub m_hi_den: u64,
    /// Positive numerator of candidate upper slope bound `l_hi = l_hi_num / l_hi_den > 0`.
    pub l_hi_num: u64,
    /// Positive denominator of `l_hi`.
    pub l_hi_den: u64,
}

/// Exact audit outcome for [`verify_box_coercivity_pruning`](super::verify_box_coercivity_pruning).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BoxCoercivityPruningAudit {
    /// Whether `r < 585/64`, certifying `{w : R(w) <= r}` is empty unconditionally under FTC.
    pub sublevel_empty_below_585_64: bool,
    /// Whether `r <= 9617/1000`, certifying `{w : R(w) <= r}` is empty under the quarter-circle
    /// slope-profile premise (`9617/1000 < R`).
    pub sublevel_empty_below_9617_1000: bool,
    /// Whether `65 m_lo^2 <= 16 r` (`m_lo` lies on the strictly decreasing branch of
    /// `f(M) = 65 M^3 - 48 r (M - 1)`).
    pub m_lo_on_decreasing_branch: bool,
    /// Whether `M > m_lo` is certified for every mask satisfying `65 M^3 <= 48 r (M - 1)`
    /// (true iff `sublevel_empty_below_585_64` or (`m_lo_on_decreasing_branch` and
    /// `65 m_lo^3 > 48 r (m_lo - 1)`)).
    pub m_lo_certified_ftc65: bool,
    /// Whether `M < m_hi` is certified under the 4-sign majority cubic
    /// `(7/4) M^3 + (1/2) M^2 + (1/4) M - 1/2 <= r`.
    pub m_hi_certified_majority: bool,
    /// Whether `M < m_hi` is certified under the separate `2 M^3 <= r` bound (weaker than the
    /// 4-sign majority cubic on `1 < M < 2` and stronger for `M > 2`).
    pub m_hi_certified_2m3: bool,
    /// Whether `L < l_hi` is certified from `(5/4) L M <= r` and `m_lo_certified_ftc65`.
    pub l_hi_certified: bool,
    /// Cleared FTC lower-peak LHS `65 * r_den * m_lo_num^3`.
    pub ftc65_lhs: U256,
    /// Cleared FTC lower-peak RHS `48 * r_num * (m_lo_num - m_lo_den) * m_lo_den^2`.
    pub ftc65_rhs: U256,
    /// Cleared 4-sign majority upper-peak LHS
    /// `r_den * (7 m_hi_num^3 + 2 m_hi_num^2 m_hi_den + m_hi_num m_hi_den^2)`.
    pub majority_lhs: U256,
    /// Cleared 4-sign majority upper-peak RHS `(4 r_num + 2 r_den) * m_hi_den^3`.
    pub majority_rhs: U256,
}

/// Verify conducting-box coercivity floors and tightened `(M, L)` sublevel pruning bounds in
/// division-free `U256` arithmetic.
pub fn verify_box_coercivity_pruning(
    p: BoxCoercivityPruningParams,
) -> Result<BoxCoercivityPruningAudit, BoxCoercivityStarFastStepReject> {
    if p.r_num == 0
        || p.r_den == 0
        || p.r_num > MAX_BOX_PRUNING_PARAM
        || p.r_den > MAX_BOX_PRUNING_PARAM
        || p.m_lo_den == 0
        || p.m_lo_num <= p.m_lo_den
        || p.m_lo_num > MAX_BOX_PRUNING_PARAM
        || p.m_lo_den > MAX_BOX_PRUNING_PARAM
        || p.m_hi_den == 0
        || p.m_hi_num <= p.m_hi_den
        || p.m_hi_num > MAX_BOX_PRUNING_PARAM
        || p.m_hi_den > MAX_BOX_PRUNING_PARAM
        || p.l_hi_num == 0
        || p.l_hi_den == 0
        || p.l_hi_num > MAX_BOX_PRUNING_PARAM
        || p.l_hi_den > MAX_BOX_PRUNING_PARAM
    {
        return Err(BoxCoercivityStarFastStepReject::Domain);
    }

    let rn = u128::from(p.r_num);
    let rd = u128::from(p.r_den);
    let mln = u128::from(p.m_lo_num);
    let mld = u128::from(p.m_lo_den);
    let mhn = u128::from(p.m_hi_num);
    let mhd = u128::from(p.m_hi_den);
    let lhn = u128::from(p.l_hi_num);
    let lhd = u128::from(p.l_hi_den);

    // Unconditional FTC floor `r < 585/64` and quarter-circle CS floor `r <= 9617/1000`.
    let sublevel_empty_below_585_64 =
        u128::from(BOX_FTC_FLOOR_DEN) * rn < u128::from(BOX_FTC_FLOOR_NUM) * rd;
    let sublevel_empty_below_9617_1000 = u128::from(BOX_QUARTER_CIRCLE_FLOOR_DEN) * rn
        <= u128::from(BOX_QUARTER_CIRCLE_FLOOR_NUM) * rd;

    // Decreasing branch of `f(M) = 65 M^3 - 48 r (M - 1)`: `65 m_lo^2 <= 16 r`.
    let branch_lhs = u256_mul_u128_exact(65u128 * mln * mln, rd);
    let branch_rhs = u256_mul_u128_exact(16u128 * rn, mld * mld);
    let m_lo_on_decreasing_branch = u256_le(branch_lhs, branch_rhs);

    // FTC cubic inequality `65 m_lo^3 > 48 r (m_lo - 1)`.
    let mln_sq = mln * mln;
    let mld_sq = mld * mld;
    let ftc65_lhs = u256_mul_u128_exact(65u128 * rd * mln, mln_sq);
    let ftc65_rhs = u256_mul_u128_exact(48u128 * rn * (mln - mld), mld_sq);
    let m_lo_certified_ftc65 =
        sublevel_empty_below_585_64 || (m_lo_on_decreasing_branch && u256_lt(ftc65_rhs, ftc65_lhs));

    // 4-sign majority cubic: `r_den * (7 m_hi^3 + 2 m_hi^2 d + m_hi d^2) > (4 r_num + 2 r_den) d^3`.
    // Kept independent of `sublevel_empty_below_585_64` so this flag relies solely on the 4-sign
    // majority cubic premise.
    let mhn_sq = mhn * mhn;
    let mhd_sq = mhd * mhd;
    let poly_inner = 7u128 * mhn_sq + 2u128 * mhn * mhd + mhd_sq;
    let majority_lhs = u256_mul_u128_exact(rd * mhn, poly_inner);
    let majority_rhs = u256_mul_u128_exact((4u128 * rn + 2u128 * rd) * mhd, mhd_sq);
    let m_hi_certified_majority = u256_lt(majority_rhs, majority_lhs);

    // Coarser `2 M^3 > r` comparison: `2 * r_den * m_hi_num^3 > r_num * m_hi_den^3`.
    let cap_2m3_lhs = u256_mul_u128_exact(2u128 * rd * mhn, mhn_sq);
    let cap_2m3_rhs = u256_mul_u128_exact(rn * mhd, mhd_sq);
    let m_hi_certified_2m3 = u256_lt(cap_2m3_rhs, cap_2m3_lhs);

    // Slope cap `(5/4) l_hi m_lo >= r` with strict `M > m_lo` implies strict `L < l_hi`.
    let l_lhs = u256_mul_u128_exact(5u128 * lhn * mln, rd);
    let l_rhs = u256_mul_u128_exact(4u128 * rn, lhd * mld);
    let l_hi_certified =
        sublevel_empty_below_585_64 || (m_lo_certified_ftc65 && u256_le(l_rhs, l_lhs));

    Ok(BoxCoercivityPruningAudit {
        sublevel_empty_below_585_64,
        sublevel_empty_below_9617_1000,
        m_lo_on_decreasing_branch,
        m_lo_certified_ftc65,
        m_hi_certified_majority,
        m_hi_certified_2m3,
        l_hi_certified,
        ftc65_lhs,
        ftc65_rhs,
        majority_lhs,
        majority_rhs,
    })
}

/// Exact rational parameters for balanced-octree Fortin budget certification.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OctreeFortinBudgetParams {
    /// Nonnegative numerator of cell-mean stability constant `r = r_num / r_den >= 0`.
    pub r_num: u64,
    /// Positive denominator of `r`.
    pub r_den: u64,
    /// Nonnegative numerator of bubble constant `a = a_num / a_den >= 0`.
    pub a_num: u64,
    /// Positive denominator of `a`.
    pub a_den: u64,
    /// Positive numerator of target budget `B = budget_num / budget_den > 0`.
    pub budget_num: u64,
    /// Positive denominator of `B`.
    pub budget_den: u64,
}

/// Exact audit outcome for [`verify_octree_fortin_budget`](super::verify_octree_fortin_budget).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OctreeFortinBudgetAudit {
    /// Whether `r + sqrt(536 a^2 + 67 (1 + r)^2) <= B`.
    pub within_budget_le: bool,
    /// Whether `r + sqrt(536 a^2 + 67 (1 + r)^2) < B`.
    pub within_budget_lt: bool,
    /// Whether `r + sqrt(536 a^2 + 67 (1 + r)^2) <= 150`.
    pub within_canonical_150: bool,
    /// Whether `r + sqrt(536 a^2 + 67 (1 + r)^2) <= 140`.
    pub within_tightened_140: bool,
    /// Cleared radicand `(536 a^2 + 67 (1 + r)^2) * (budget_den * r_den * a_den)^2`.
    pub cleared_lhs: U256,
    /// Cleared squared slack `(B - r)^2 * (budget_den * r_den * a_den)^2` when `r <= B`,
    /// or `0` when `r > B`.
    pub cleared_rhs: U256,
    /// Cleared squared margin `cleared_rhs - cleared_lhs` when `within_budget_le`, else `0`.
    pub cleared_margin_if_within: U256,
}

/// Evaluate exact cleared LHS, RHS, and inclusion booleans for `r + sqrt(536 a^2 + 67 (1 + r)^2) <= cap`.
fn eval_fortin_cap(
    rn: u128,
    rd: u128,
    an: u128,
    ad: u128,
    cap_n: u128,
    cap_d: u128,
) -> Result<(bool, bool, U256, U256, U256), BoxCoercivityStarFastStepReject> {
    // Common scale `D = cap_d * rd * ad`.
    // Term 1: `536 * (an * cap_d * rd)^2`.
    let a_scaled = an * cap_d * rd; // <= 1e18
    let a_sq = u256_mul_u128_exact(a_scaled, a_scaled);
    let Some(term1) = u256_mul_u64(a_sq, 536) else {
        return Err(BoxCoercivityStarFastStepReject::Overflow);
    };

    // Term 2: `67 * ((rd + rn) * cap_d * ad)^2`.
    let one_plus_r_scaled = (rd + rn) * cap_d * ad; // <= 2e18
    let opr_sq = u256_mul_u128_exact(one_plus_r_scaled, one_plus_r_scaled);
    let Some(term2) = u256_mul_u64(opr_sq, 67) else {
        return Err(BoxCoercivityStarFastStepReject::Overflow);
    };

    let Some(cleared_lhs) = u256_add(term1, term2) else {
        return Err(BoxCoercivityStarFastStepReject::Overflow);
    };

    // Check `r <= cap`: `rn * cap_d <= cap_n * rd`.
    let r_cross = rn * cap_d;
    let cap_cross = cap_n * rd;
    if r_cross > cap_cross {
        return Ok((false, false, cleared_lhs, [0; 4], [0; 4]));
    }

    let diff_scaled = (cap_cross - r_cross) * ad; // <= 1e18
    let cleared_rhs = u256_mul_u128_exact(diff_scaled, diff_scaled);
    let within_le = u256_le(cleared_lhs, cleared_rhs);
    let within_lt = r_cross < cap_cross && u256_lt(cleared_lhs, cleared_rhs);
    let margin = if within_le {
        match u256_sub(cleared_rhs, cleared_lhs) {
            Some(m) => m,
            None => return Err(BoxCoercivityStarFastStepReject::Overflow),
        }
    } else {
        [0; 4]
    };

    Ok((within_le, within_lt, cleared_lhs, cleared_rhs, margin))
}

/// Verify the balanced-octree Fortin budget inequality in division-free `U256` arithmetic.
pub fn verify_octree_fortin_budget(
    p: OctreeFortinBudgetParams,
) -> Result<OctreeFortinBudgetAudit, BoxCoercivityStarFastStepReject> {
    if p.r_den == 0
        || p.r_num > MAX_OCTREE_FORTIN_PARAM
        || p.r_den > MAX_OCTREE_FORTIN_PARAM
        || p.a_den == 0
        || p.a_num > MAX_OCTREE_FORTIN_PARAM
        || p.a_den > MAX_OCTREE_FORTIN_PARAM
        || p.budget_num == 0
        || p.budget_den == 0
        || p.budget_num > MAX_OCTREE_FORTIN_PARAM
        || p.budget_den > MAX_OCTREE_FORTIN_PARAM
    {
        return Err(BoxCoercivityStarFastStepReject::Domain);
    }

    let rn = u128::from(p.r_num);
    let rd = u128::from(p.r_den);
    let an = u128::from(p.a_num);
    let ad = u128::from(p.a_den);
    let bn = u128::from(p.budget_num);
    let bd = u128::from(p.budget_den);

    let (within_budget_le, within_budget_lt, cleared_lhs, cleared_rhs, cleared_margin_if_within) =
        match eval_fortin_cap(rn, rd, an, ad, bn, bd) {
            Ok(v) => v,
            Err(e) => return Err(e),
        };
    let (within_canonical_150, _, _, _, _) =
        match eval_fortin_cap(rn, rd, an, ad, u128::from(OCTREE_FORTIN_CANONICAL_CAP), 1) {
            Ok(v) => v,
            Err(e) => return Err(e),
        };
    let (within_tightened_140, _, _, _, _) =
        match eval_fortin_cap(rn, rd, an, ad, u128::from(OCTREE_FORTIN_TIGHTENED_CAP), 1) {
            Ok(v) => v,
            Err(e) => return Err(e),
        };

    Ok(OctreeFortinBudgetAudit {
        within_budget_le,
        within_budget_lt,
        within_canonical_150,
        within_tightened_140,
        cleared_lhs,
        cleared_rhs,
        cleared_margin_if_within,
    })
}

/// Exact rational parameters for the exact-base radii-polynomial contraction verifier.
///
/// Both words of each coefficient must lie in `1..=MAX_RADII_PARAM`. Both words
/// of each radius and of `lambda` must lie in `1..=MAX_RADII_SCALE_PARAM`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ExactBaseRadiiParams {
    /// Positive numerator of inverse-derivative norm bound `B = b_num / b_den > 0`.
    pub b_num: u64,
    /// Positive denominator of `B`.
    pub b_den: u64,
    /// Positive numerator of second-derivative bound `M_2 = m2_num / m2_den > 0`.
    pub m2_num: u64,
    /// Positive denominator of `M_2`.
    pub m2_den: u64,
    /// Positive numerator of residual rate `C_Y = cy_num / cy_den > 0`.
    pub cy_num: u64,
    /// Positive denominator of `C_Y`.
    pub cy_den: u64,
    /// Positive numerator of derivative-perturbation rate `C_N = cn_num / cn_den > 0`.
    pub cn_num: u64,
    /// Positive denominator of `C_N`.
    pub cn_den: u64,
    /// Positive numerator of domain radius `r_max = r_max_num / r_max_den > 0`.
    pub r_max_num: u128,
    /// Positive denominator of `r_max`.
    pub r_max_den: u128,
    /// Positive numerator of candidate contraction radius `r = r_num / r_den > 0`.
    pub r_num: u128,
    /// Positive denominator of `r`.
    pub r_den: u128,
    /// Positive numerator of homotopy/relaxation parameter `lam = lambda_num / lambda_den > 0`.
    pub lambda_num: u128,
    /// Positive denominator of `lam`.
    pub lambda_den: u128,
}

/// Exact audit outcome for [`verify_exact_base_radii_contraction`](super::verify_exact_base_radii_contraction).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ExactBaseRadiiAudit {
    /// Whether `r <= r_max`.
    pub r_within_rmax: bool,
    /// Whether `2 r <= r_max` (constructive recipe step 1).
    pub r_within_half_rmax: bool,
    /// Whether `2 B M_2 r <= 1` (constructive recipe step 2).
    pub r_within_quadratic_cap: bool,
    /// Whether `2 lam <= 1` (constructive recipe step 3).
    pub lambda_within_half: bool,
    /// Whether `4 B C_N lam <= 1` (constructive recipe step 4).
    pub lambda_within_linear_cap: bool,
    /// Whether `8 B (C_Y + C_N r) lam <= 3 r` (constructive recipe step 5).
    pub lambda_within_residual_cap: bool,
    /// Whether all five constructive recipe inequalities hold simultaneously (which guarantees both
    /// `direct_radii_polynomial_negative` and `direct_derivative_contraction`).
    pub sufficient_recipe_satisfied: bool,
    /// Whether `B C_Y lam + (B C_N lam - 1) r + B M_2 r^2 / 2 < 0`.
    pub direct_radii_polynomial_negative: bool,
    /// Whether `B C_N lam + B M_2 r < 1`.
    pub direct_derivative_contraction: bool,
    /// Whether `r <= r_max`, `direct_radii_polynomial_negative`, and
    /// `direct_derivative_contraction` all hold simultaneously.
    pub contraction_certified: bool,
    /// Cleared radii-polynomial positive terms
    /// `(2 B C_Y lam + 2 B C_N lam r + B M_2 r^2) * D_poly`, where
    /// `D_poly = b_den * m2_den * cy_den * cn_den * lambda_den * r_den^2`.
    pub poly_pos_lhs: U512,
    /// Cleared radii-polynomial negative term `(2 r) * D_poly`, where
    /// `D_poly = b_den * m2_den * cy_den * cn_den * lambda_den * r_den^2`.
    pub poly_neg_rhs: U512,
}

fn positive_rational_in_range(num: u128, den: u128, cap: u128) -> bool {
    num != 0 && den != 0 && num <= cap && den <= cap
}

fn radii_product(factors: &[u128]) -> Option<U512> {
    let mut product = u512_from_u64(1);
    let mut i = 0;
    while i < factors.len() {
        let Some(next) = u512_mul_u128(product, factors[i]) else {
            return None;
        };
        product = next;
        i += 1;
    }
    Some(product)
}

/// Verify the exact-base radii-polynomial contraction and constructive recipe bounds in
/// division-free arithmetic. Four coefficient factors below 2^52 and three radius or lambda
/// factors below 2^100 give a product below 2^508. The largest sum is below 5 * 2^508.
pub fn verify_exact_base_radii_contraction(
    p: ExactBaseRadiiParams,
) -> Result<ExactBaseRadiiAudit, BoxCoercivityStarFastStepReject> {
    let bn = u128::from(p.b_num);
    let bd = u128::from(p.b_den);
    let m2n = u128::from(p.m2_num);
    let m2d = u128::from(p.m2_den);
    let cyn = u128::from(p.cy_num);
    let cyd = u128::from(p.cy_den);
    let cnn = u128::from(p.cn_num);
    let cnd = u128::from(p.cn_den);
    let rmn = p.r_max_num;
    let rmd = p.r_max_den;
    let rn = p.r_num;
    let rd = p.r_den;
    let ln = p.lambda_num;
    let ld = p.lambda_den;

    let coefficient_cap = u128::from(MAX_RADII_PARAM);
    if !positive_rational_in_range(bn, bd, coefficient_cap)
        || !positive_rational_in_range(m2n, m2d, coefficient_cap)
        || !positive_rational_in_range(cyn, cyd, coefficient_cap)
        || !positive_rational_in_range(cnn, cnd, coefficient_cap)
        || !positive_rational_in_range(rmn, rmd, MAX_RADII_SCALE_PARAM)
        || !positive_rational_in_range(rn, rd, MAX_RADII_SCALE_PARAM)
        || !positive_rational_in_range(ln, ld, MAX_RADII_SCALE_PARAM)
    {
        return Err(BoxCoercivityStarFastStepReject::Domain);
    }

    // The first four recipe comparisons have products below 2^206.
    let r_max_cross = u256_mul_u128_exact(rmn, rd);
    let r_within_rmax = u256_le(u256_mul_u128_exact(rn, rmd), r_max_cross);
    let r_within_half_rmax = u256_le(u256_mul_u128_exact(2 * rn, rmd), r_max_cross);
    let r_within_quadratic_cap = u256_le(
        u256_mul_u128_exact(2 * bn * m2n, rn),
        u256_mul_u128_exact(bd * m2d, rd),
    );
    // The limb comparison preserves a Bool in the extracted Lean audit.
    let lambda_within_half = u256_le(u256_from_u128(2 * ln), u256_from_u128(ld));
    let lambda_within_linear_cap = u256_le(
        u256_mul_u128_exact(4 * bn * cnn, ln),
        u256_mul_u128_exact(bd * cnd, ld),
    );

    // Clear 8 B (C_Y + C_N r) lam <= 3 r by bd * cyd * cnd * rd * ld.
    let (Some(res_y), Some(res_n), Some(res_rhs)) = (
        radii_product(&[8 * bn, ln, cyn, cnd, rd]),
        radii_product(&[8 * bn, ln, cnn, cyd, rn]),
        radii_product(&[3 * rn, bd, cyd, cnd, ld]),
    ) else {
        return Err(BoxCoercivityStarFastStepReject::Overflow);
    };
    let Some(res_lhs) = u512_add(res_y, res_n) else {
        return Err(BoxCoercivityStarFastStepReject::Overflow);
    };
    let lambda_within_residual_cap = u512_le(res_lhs, res_rhs);

    let sufficient_recipe_satisfied = r_within_half_rmax
        && r_within_quadratic_cap
        && lambda_within_half
        && lambda_within_linear_cap
        && lambda_within_residual_cap;

    // Clear B C_N lam + B M_2 r < 1 by bd * cnd * ld * m2d * rd.
    let (Some(deriv_n), Some(deriv_m2), Some(deriv_rhs)) = (
        radii_product(&[bn, cnn, ln, m2d, rd]),
        radii_product(&[bn, m2n, rn, cnd, ld]),
        radii_product(&[bd, cnd, ld, m2d, rd]),
    ) else {
        return Err(BoxCoercivityStarFastStepReject::Overflow);
    };
    let Some(deriv_lhs) = u512_add(deriv_n, deriv_m2) else {
        return Err(BoxCoercivityStarFastStepReject::Overflow);
    };
    let direct_derivative_contraction = u512_lt(deriv_lhs, deriv_rhs);

    // Clear 2 B C_Y lam + 2 B C_N lam r + B M_2 r^2 < 2 r by bd * m2d * cyd * cnd * ld * rd^2.
    let (Some(poly_y), Some(poly_n), Some(poly_m2), Some(poly_neg_rhs)) = (
        radii_product(&[2 * bn, cyn, ln, m2d, cnd, rd, rd]),
        radii_product(&[2 * bn, cnn, ln, rn, m2d, cyd, rd]),
        radii_product(&[bn, m2n, rn, rn, cyd, cnd, ld]),
        radii_product(&[2 * rn, bd, m2d, cyd, cnd, ld, rd]),
    ) else {
        return Err(BoxCoercivityStarFastStepReject::Overflow);
    };
    let Some(poly_linear) = u512_add(poly_y, poly_n) else {
        return Err(BoxCoercivityStarFastStepReject::Overflow);
    };
    let Some(poly_pos_lhs) = u512_add(poly_linear, poly_m2) else {
        return Err(BoxCoercivityStarFastStepReject::Overflow);
    };
    let direct_radii_polynomial_negative = u512_lt(poly_pos_lhs, poly_neg_rhs);

    let contraction_certified =
        r_within_rmax && direct_radii_polynomial_negative && direct_derivative_contraction;

    Ok(ExactBaseRadiiAudit {
        r_within_rmax,
        r_within_half_rmax,
        r_within_quadratic_cap,
        lambda_within_half,
        lambda_within_linear_cap,
        lambda_within_residual_cap,
        sufficient_recipe_satisfied,
        direct_radii_polynomial_negative,
        direct_derivative_contraction,
        contraction_certified,
        poly_pos_lhs,
        poly_neg_rhs,
    })
}
