//! Fixed-width checked arithmetic for discrete-to-continuous Hall ODE exchange
//! certification and tiered spectral-tail allowances.
//!
//! Kept allocation-free with explicit control flow for Charon/Aeneas extraction.

use super::super::branch::{ReadoutInterval, ReadoutSign};

/// Output of one constant-slab Grönwall state-tube step (Eqs. (3.3)-(3.4)).
///
/// All state-norm magnitudes share `scale`; integral outputs `i1_upper` and `i2_upper`
/// are scaled in `scale` units of `(norm * time)` and `(norm^2 * time)` respectively.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct SlabTubeOut {
    /// Outward upper bound on `eta(t_{n+1})` at the right endpoint of the slab.
    pub(super) eta_out: u128,
    /// Outward upper bound on `int_{t_n}^{t_{n+1}} eta(t) dt` in 320-bit little-endian limbs,
    /// or `None` if skipped/unrepresentable (still permitting endpoint propagation when `L_q == 0`).
    pub(super) i1_upper: Option<[u64; 5]>,
    /// Outward upper bound on `int_{t_n}^{t_{n+1}} eta(t)^2 dt`, or `None` if `eta_out * i1_upper`
    /// overflowed `u128` (leaving the energy-based rate branch available).
    pub(super) i2_upper: Option<u128>,
}

// Positive divisor required. Avoids overflow near u128::MAX.
fn ceil_div_u128(n: u128, d: u128) -> u128 {
    if n == 0 { 0 } else { (n - 1) / d + 1 }
}

fn limbs2_to_u128(a: [u64; 2]) -> u128 {
    ((a[1] as u128) << 64) | (a[0] as u128)
}

pub(super) fn limbs5_to_u128(a: [u64; 5]) -> Option<u128> {
    if a[2] == 0 && a[3] == 0 && a[4] == 0 {
        Some(((a[1] as u128) << 64) | (a[0] as u128))
    } else {
        None
    }
}

fn add_limbs_5(a: [u64; 5], b: [u64; 5]) -> Option<[u64; 5]> {
    let mut out = [0_u64; 5];
    let mut carry: u128 = 0;
    let mut i = 0;
    while i < 5 {
        let sum = (a[i] as u128) + (b[i] as u128) + carry;
        out[i] = sum as u64;
        carry = sum >> 64;
        i += 1;
    }
    if carry != 0 { None } else { Some(out) }
}

/// Exact upward-rounded `ceil(lhs / den)` into `Q` little-endian `u64` limbs (`R = D + 1`).
pub(super) fn ceil_div_limbs<const N: usize, const D: usize, const R: usize, const Q: usize>(
    lhs: [u64; N],
    den: [u64; D],
) -> Option<[u64; Q]> {
    let mut den_ext = [0_u64; R];
    den_ext[..D].copy_from_slice(&den);
    if den.iter().all(|&x| x == 0) {
        return None;
    }
    let (mut rem, mut q) = ([0_u64; R], [0_u64; Q]);
    // Bits above the top one of `lhs` only shift zeros into a zero remainder.
    let Some(top) = lhs.iter().rposition(|&x| x != 0) else {
        return Some(q);
    };
    let bits = 64 * (top + 1) - lhs[top].leading_zeros() as usize;
    for bit in (0..bits).rev() {
        let mut carry = (lhs[bit / 64] >> (bit % 64)) & 1;
        for r in &mut rem {
            let next = *r >> 63;
            *r = (*r << 1) | carry;
            carry = next;
        }
        if ge_limbs(rem, den_ext) {
            let mut borrow = false;
            for j in 0..R {
                let (d1, b1) = rem[j].overflowing_sub(den_ext[j]);
                let (d2, b2) = d1.overflowing_sub(u64::from(borrow));
                rem[j] = d2;
                borrow = b1 || b2;
            }
            if bit / 64 >= Q {
                return None;
            }
            q[bit / 64] |= 1_u64 << (bit % 64);
        }
    }
    if rem.iter().any(|&x| x != 0) {
        let mut carry = 1_u64;
        for limb in &mut q {
            let (sum, ovf) = limb.overflowing_add(carry);
            *limb = sum;
            carry = u64::from(ovf);
            if carry == 0 {
                break;
            }
        }
        if carry != 0 {
            return None;
        }
    }
    Some(q)
}

/// Exact upward-rounded `ceil((n[0]*n[1]*n[2]*n[3]) / (d[0]*d[1]*d[2]))` into `Q` limbs.
fn ceil_mul_div_limbs<const Q: usize>(n: [u128; 4], d: [u128; 3]) -> Option<[u64; Q]> {
    if d[0] == 0 || d[1] == 0 || d[2] == 0 {
        return None;
    }
    if n[0] == 0 || n[1] == 0 || n[2] == 0 || n[3] == 0 {
        return Some([0; Q]);
    }
    let lhs: [u64; 8] = mul_limbs(mul_u128_wide(n[0], n[1]), mul_u128_wide(n[2], n[3]));
    let den: [u64; 6] = mul_u256_u128(mul_u128_wide(d[0], d[1]), d[2]);
    ceil_div_limbs::<8, 6, 7, Q>(lhs, den)
}

fn ceil_mul_div(n: [u128; 4], d: [u128; 3]) -> Option<u128> {
    ceil_mul_div_limbs::<2>(n, d).map(limbs2_to_u128)
}

fn u128_limbs(x: u128) -> [u64; 2] {
    [x as u64, (x >> 64) as u64]
}

fn mul_limbs<const A: usize, const B: usize, const C: usize>(a: [u64; A], b: [u64; B]) -> [u64; C] {
    let mut out = [0_u64; C];
    let mut i = 0;
    while i < A {
        let ai = a[i] as u128;
        let mut carry: u128 = 0;
        let mut j = 0;
        while j < B {
            let cur = (out[i + j] as u128) + ai * (b[j] as u128) + carry;
            out[i + j] = cur as u64;
            carry = cur >> 64;
            j += 1;
        }
        let mut k = i + B;
        while carry != 0 {
            let cur = (out[k] as u128) + carry;
            out[k] = cur as u64;
            carry = cur >> 64;
            k += 1;
        }
        i += 1;
    }
    out
}

/// Exact 256-bit little-endian product `a * b` in four `u64` limbs.
pub(super) fn mul_u128_wide(a: u128, b: u128) -> [u64; 4] {
    mul_limbs(u128_limbs(a), u128_limbs(b))
}

fn mul_u256_u128(a: [u64; 4], b: u128) -> [u64; 6] {
    mul_limbs(a, u128_limbs(b))
}

fn ge_limbs<const N: usize>(a: [u64; N], b: [u64; N]) -> bool {
    let mut i = N;
    while i > 0 {
        i -= 1;
        if a[i] != b[i] {
            return a[i] > b[i];
        }
    }
    true
}

fn gt_limbs<const N: usize>(a: [u64; N], b: [u64; N]) -> bool {
    !ge_limbs(b, a)
}

/// Outwardly scale `alpha * h / scale^2` into `exp_scale` units using exact widened arithmetic.
///
/// Returns `Some(v)` with `v > exp_scale` when `alpha * h > scale^2`, or `None` on invalid scales.
pub(super) fn scale_unit_growth(
    alpha: u128,
    h: u128,
    scale: u128,
    exp_scale: u128,
) -> Option<u128> {
    if scale == 0 || exp_scale == 0 {
        return None;
    }
    if alpha == 0 || h == 0 {
        return Some(0);
    }
    let ah = mul_u128_wide(alpha, h);
    let s2 = mul_u128_wide(scale, scale);
    if gt_limbs(ah, s2) {
        return exp_scale.checked_add(1);
    }
    if ah == s2 {
        return Some(exp_scale);
    }
    // 0 < alpha * h < scale^2 implies exact ceiling lies in [1, exp_scale].
    ceil_div_limbs::<6, 4, 5, 2>(mul_u256_u128(ah, exp_scale), s2).map(limbs2_to_u128)
}

fn classify_readout(lower: i128, upper: i128) -> Option<ReadoutSign> {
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

/// Outward 5-term positive series `t0 * (1 + sum_{k=1}^5 x^k / prod_{j<=k} divs[j])`
/// in `exp_scale` units for `0 <= x_scaled <= exp_scale`.
fn positive_series_upper(
    t0: u128,
    x_scaled: u128,
    exp_scale: u128,
    divs: [u128; 5],
) -> Option<u128> {
    if x_scaled == 0 {
        return Some(t0);
    }
    let mut sum = t0;
    let mut term = t0;
    for d in divs {
        term = ceil_mul_div([term, x_scaled, 1, 1], [d, exp_scale, 1])?;
        sum = sum.checked_add(term)?;
    }
    Some(sum)
}

/// Verify that `exp_upper / exp_scale` is a rigorous upper bound on `exp(x_scaled / exp_scale)`
/// for `0 <= x_scaled <= exp_scale` (i.e., `0 <= x <= 1`).
pub(super) fn verify_exp_upper_unit(
    x_scaled: u128,
    exp_upper: u128,
    exp_scale: u128,
) -> Option<bool> {
    if exp_scale == 0 {
        return None;
    }
    if x_scaled > exp_scale {
        return Some(false);
    }
    let sum = positive_series_upper(exp_scale, x_scaled, exp_scale, [1, 2, 3, 4, 4])?;
    Some(sum <= exp_upper)
}

/// Direct positive-series outward upper bound on `phi_1(x) = (exp(x) - 1) / x` in `exp_scale` units
/// for `0 <= x = x_scaled / exp_scale <= 1`.
fn phi1_upper_unit(x_scaled: u128, exp_scale: u128) -> Option<u128> {
    if exp_scale == 0 || x_scaled > exp_scale {
        return None;
    }
    positive_series_upper(exp_scale, x_scaled, exp_scale, [2, 3, 4, 5, 5])
}

/// Direct positive-series outward upper bound on `phi_2(x) = (exp(x) - 1 - x) / x^2` in `exp_scale` units
/// for `0 <= x = x_scaled / exp_scale <= 1`.
fn phi2_upper_unit(x_scaled: u128, exp_scale: u128) -> Option<u128> {
    if exp_scale == 0 || x_scaled > exp_scale {
        return None;
    }
    let v0 = ceil_div_u128(exp_scale, 2);
    positive_series_upper(v0, x_scaled, exp_scale, [3, 4, 5, 6, 6])
}

/// Advance the unsquared Hall ODE error tube across one slab of duration `h / scale`,
/// with incoming state radius `r_in / scale`, explicit seam jump `jump_in / scale`,
/// growth cap `alpha / scale`, whole-slab ODE defect `delta / scale`, outward unit growth
/// `x_scaled / exp_scale >= alpha * h / scale^2` (`<= 1`), and verified outward exponential
/// upper bound `exp_ah / exp_scale >= exp(alpha * h / scale^2)`.
///
/// Uses direct positive-series bounds for `phi_1` and `phi_2` so small positive `alpha * h`
/// never divides by `alpha * h` or overflows, and bounds `I_2 <= eta_out * I_1`
/// (exact non-subtractive upper bound since `eta(t)` is nondecreasing for `alpha >= 0`).
#[allow(clippy::too_many_arguments, clippy::question_mark, clippy::manual_map)]
pub(super) fn advance_slab_tube(
    r_in: u128,
    jump_in: u128,
    alpha: u128,
    delta: u128,
    h: u128,
    scale: u128,
    x_scaled: u128,
    exp_ah: u128,
    exp_scale: u128,
) -> Option<SlabTubeOut> {
    if scale == 0 || exp_scale == 0 || h == 0 {
        return None;
    }
    let Some(r0) = r_in.checked_add(jump_in) else {
        return None;
    };
    let (eta_out, i1_upper) = if alpha == 0 {
        let dh_scaled = ceil_mul_div([delta, h, 1, 1], [scale, 1, 1])?;
        let eta_out = r0.checked_add(dh_scaled)?;
        let p1 = ceil_mul_div_limbs::<5>([r0, h, 1, 1], [scale, 1, 1]);
        let p2 = ceil_mul_div_limbs::<5>([delta, h, h, 1], [2, scale, scale]);
        let i1 = match (p1, p2) {
            (Some(a), Some(b)) => add_limbs_5(a, b),
            _ => None,
        };
        (eta_out, i1)
    } else {
        // Require exp_ah >= exp_scale and x_scaled <= exp_scale on the positive-growth branch.
        if exp_ah < exp_scale || x_scaled > exp_scale {
            return None;
        }
        let phi1 = phi1_upper_unit(x_scaled, exp_scale)?;
        let term_r = ceil_mul_div([exp_ah, r0, 1, 1], [exp_scale, 1, 1])?;
        let term_d = ceil_mul_div([delta, h, phi1, 1], [scale, exp_scale, 1])?;
        let eta_out = term_r.checked_add(term_d)?;
        let t1 = ceil_mul_div_limbs::<5>([r0, h, phi1, 1], [scale, exp_scale, 1]);
        let t2 = match phi2_upper_unit(x_scaled, exp_scale) {
            Some(phi2) => ceil_mul_div_limbs::<5>([delta, h, h, phi2], [scale, scale, exp_scale]),
            None => None,
        };
        let i1 = match (t1, t2) {
            (Some(a), Some(b)) => add_limbs_5(a, b),
            _ => None,
        };
        (eta_out, i1)
    };
    let i2_upper = match i1_upper.and_then(limbs5_to_u128) {
        Some(i1) => ceil_mul_div([eta_out, i1, 1, 1], [scale, 1, 1]),
        None => None,
    };
    Some(SlabTubeOut {
        eta_out,
        i1_upper,
        i2_upper,
    })
}

fn add_u128_into_3(a: u128, b: u128, c: u128) -> [u64; 3] {
    let mut out = [a as u64, (a >> 64) as u64, 0];
    for x in [b, c] {
        let s0 = (out[0] as u128) + ((x as u64) as u128);
        out[0] = s0 as u64;
        let s1 = (out[1] as u128) + (x >> 64) + (s0 >> 64);
        out[1] = s1 as u64;
        out[2] += (s1 >> 64) as u64;
    }
    out
}

/// Exact upward-rounded `ceil((term * c * work_den) / scale^3)` for arbitrary fixed limb width `T`
/// (`L = T + 4`) so widened cap sums and integrals never overflow `u128` before scaling.
fn ceil_term_div_s3<const T: usize, const L: usize>(
    term: [u64; T],
    c: u128,
    work_den: u128,
    scale: u128,
) -> Option<u128> {
    if scale == 0 || work_den == 0 {
        return None;
    }
    if c == 0 {
        return Some(0);
    }
    let lhs: [u64; L] = mul_limbs(term, mul_u128_wide(c, work_den));
    let s3 = mul_u256_u128(mul_u128_wide(scale, scale), scale);
    ceil_div_limbs::<L, 6, 7, 2>(lhs, s3).map(limbs2_to_u128)
}

fn rate_radius_quadratic(
    l_q: u128,
    v_cap: u128,
    i1: u128,
    i2: u128,
    scale: u128,
    work_den: u128,
) -> Option<u128> {
    // 2 * v_cap * i1 + scale * i2 fits in [u64; 5] (< 3 * 2^256).
    let vi1 = mul_u128_wide(v_cap, i1);
    let si2 = mul_u128_wide(scale, i2);
    let mut term5 = [0_u64; 5];
    let mut carry: u128 = 0;
    let mut idx = 0;
    while idx < 4 {
        let sum = 2 * (vi1[idx] as u128) + (si2[idx] as u128) + carry;
        term5[idx] = sum as u64;
        carry = sum >> 64;
        idx += 1;
    }
    term5[4] = carry as u64;
    ceil_term_div_s3::<5, 9>(term5, l_q, work_den, scale)
}

fn rate_radius_energy(
    l_q: u128,
    e_cap: u128,
    v_cap: u128,
    i1: [u64; 5],
    scale: u128,
    work_den: u128,
) -> Option<u128> {
    let ev = add_u128_into_3(e_cap, v_cap, 0);
    ceil_term_div_s3::<8, 12>(mul_limbs(ev, i1), l_q, work_den, scale)
}

/// Energy-aware slab rate-integral radius (Eqs. (3.5)-(3.6)):
/// `min(L_q * (2 V I_1 + I_2), L_q * (E + V) * I_1)` rounded outward to `work_den` units.
#[allow(clippy::too_many_arguments)]
pub(super) fn energy_aware_rate_radius(
    l_q: u128,
    e_cap: u128,
    v_cap: u128,
    i1: [u64; 5],
    i2: Option<u128>,
    scale: u128,
    work_den: u128,
) -> Option<u128> {
    if scale == 0 || work_den == 0 {
        return None;
    }
    if l_q == 0 || i1 == [0; 5] {
        return Some(0);
    }
    let rad_a = match (limbs5_to_u128(i1), i2) {
        (Some(i1_val), Some(i2_val)) => {
            rate_radius_quadratic(l_q, v_cap, i1_val, i2_val, scale, work_den)
        }
        _ => None,
    };
    let rad_b = rate_radius_energy(l_q, e_cap, v_cap, i1, scale, work_den);
    match (rad_a, rad_b) {
        (Some(a), Some(b)) => Some(if a <= b { a } else { b }),
        (Some(a), None) => Some(a),
        (None, Some(b)) => Some(b),
        (None, None) => None,
    }
}

fn helicity_perturbation_radius(
    c_h: u128,
    norm_sum: [u64; 3],
    eta: u128,
    scale: u128,
    work_den: u128,
) -> Option<u128> {
    if scale == 0 || work_den == 0 {
        return None;
    }
    if eta == 0 || c_h == 0 {
        return Some(0);
    }
    ceil_term_div_s3::<5, 9>(mul_limbs(norm_sum, u128_limbs(eta)), c_h, work_den, scale)
}

/// Energy-aware endpoint-helicity radius (Eq. (3.8)): `C_H * (E + ||z_end||) * eta_terminal`.
pub(super) fn endpoint_helicity_radius(
    c_h: u128,
    e_cap: u128,
    z_end_norm: u128,
    eta_terminal: u128,
    scale: u128,
    work_den: u128,
) -> Option<u128> {
    helicity_perturbation_radius(
        c_h,
        add_u128_into_3(e_cap, z_end_norm, 0),
        eta_terminal,
        scale,
        work_den,
    )
}

/// Initial-endpoint helicity perturbation `C_H * (2 E + initial_eta) * initial_eta`.
pub(super) fn initial_endpoint_helicity_radius(
    c_h: u128,
    e_cap: u128,
    initial_eta: u128,
    scale: u128,
    work_den: u128,
) -> Option<u128> {
    helicity_perturbation_radius(
        c_h,
        add_u128_into_3(e_cap, e_cap, initial_eta),
        initial_eta,
        scale,
        work_den,
    )
}

/// Intersect two closed signed readout intervals fail-closed (Section 11).
///
/// Returns `None` if either interval is malformed (`lo > hi`) or if their intersection is empty
/// (exposing an arithmetic, convention, or Faraday-correction inconsistency).
pub(super) fn intersect_intervals(
    a_lo: i128,
    a_hi: i128,
    b_lo: i128,
    b_hi: i128,
) -> Option<ReadoutInterval> {
    if a_lo > a_hi || b_lo > b_hi {
        return None;
    }
    let lower = if a_lo >= b_lo { a_lo } else { b_lo };
    let upper = if a_hi <= b_hi { a_hi } else { b_hi };
    let sign = classify_readout(lower, upper)?;
    Some(ReadoutInterval { lower, upper, sign })
}

/// Guide-resolvent exact-branch perturbation step (Eq. (10.1)):
/// `rho_next = ceil(((1 + c) * rho_in + defect) / (1 - c))`, where `c = c_num / c_den < 1`.
///
/// Independent of `||L_g||` because `||(I - (h/2) L_g)^{-1}|| <= 1` and the Cayley map is unitary.
/// Uses exact 256-bit intermediates so equivalent encodings of `c` never fail prematurely.
pub(super) fn guide_resolvent_step(
    rho_in: u128,
    defect: u128,
    c_num: u64,
    c_den: u64,
) -> Option<u128> {
    if c_den == 0 || c_num >= c_den {
        return None;
    }
    let a: [u64; 5] = mul_limbs(
        u128_limbs(rho_in),
        u128_limbs((c_den as u128) + (c_num as u128)),
    );
    let b: [u64; 5] = mul_limbs(u128_limbs(defect), [c_den]);
    let acc = add_limbs_5(a, b)?;
    ceil_div_limbs::<5, 1, 2, 2>(acc, [c_den - c_num]).map(limbs2_to_u128)
}

fn mul_by_u64<const N: usize>(limbs: &mut [u64; N], factor: u64) {
    let f = factor as u128;
    let mut carry: u128 = 0;
    let mut i = 0;
    while i < N {
        let prod = (limbs[i] as u128) * f + carry;
        limbs[i] = prod as u64;
        carry = prod >> 64;
        i += 1;
    }
}

fn prod_five_limbs(factors: [u64; 5]) -> [u64; 5] {
    let mut limbs = [factors[0], 0, 0, 0, 0];
    let mut k = 1;
    while k < 5 {
        mul_by_u64(&mut limbs, factors[k]);
        k += 1;
    }
    limbs
}

// Exact overflow-free check of 4 * (prod(lhs))^2 <= 3 * (prod(rhs))^2 for all u64 factor quintuples.
fn four_prod_sq_le_three_prod_sq(lhs: [u64; 5], rhs: [u64; 5]) -> bool {
    let pl = prod_five_limbs(lhs);
    let pr = prod_five_limbs(rhs);
    let mut a: [u64; 11] = mul_limbs(pl, pl);
    let mut b: [u64; 11] = mul_limbs(pr, pr);
    mul_by_u64(&mut a, 4);
    mul_by_u64(&mut b, 3);
    ge_limbs(b, a)
}

/// Tier 1 (first-difference `K^{-1}` fallback):
/// checks `4 * (D * c0 * budget * k_den * sigma_den)^2 <= 3 * (radius * coeff_scale * budget_scale * k_num * sigma_num)^2`.
///
/// Exact 704-bit fixed-limb comparison: never overflows for any positive `u64` inputs, so
/// increasing `radius` is strictly monotone across the entire `u64` range.
#[allow(clippy::too_many_arguments, clippy::question_mark)]
pub(super) fn first_power_tail_admits(
    c0: u64,
    budget: u64,
    k_num: u64,
    k_den: u64,
    sigma_num: u64,
    sigma_den: u64,
    coeff_scale: u64,
    budget_scale: u64,
    helicity_den: u64,
    radius: u64,
) -> Option<bool> {
    if k_num == 0
        || k_den == 0
        || sigma_num == 0
        || sigma_den == 0
        || coeff_scale == 0
        || budget_scale == 0
        || helicity_den == 0
    {
        return None;
    }
    Some(four_prod_sq_le_three_prod_sq(
        [helicity_den, c0, budget, k_den, sigma_den],
        [radius, coeff_scale, budget_scale, k_num, sigma_num],
    ))
}

/// Tier 2 (second-difference / current-map `K^{-2}` certificate matching `HallSpectralReceipt`):
/// checks `4 * (D * c1 * budget * k_den^2)^2 <= 3 * (radius * coeff_scale * budget_scale * k_num^2)^2`.
///
/// Exact 704-bit fixed-limb comparison: never overflows for any positive `u64` inputs.
#[allow(clippy::too_many_arguments, clippy::question_mark)]
pub(super) fn second_power_tail_admits(
    c1: u64,
    budget: u64,
    k_num: u64,
    k_den: u64,
    coeff_scale: u64,
    budget_scale: u64,
    helicity_den: u64,
    radius: u64,
) -> Option<bool> {
    if k_num == 0 || k_den == 0 || coeff_scale == 0 || budget_scale == 0 || helicity_den == 0 {
        return None;
    }
    Some(four_prod_sq_le_three_prod_sq(
        [helicity_den, c1, budget, k_den, k_den],
        [radius, coeff_scale, budget_scale, k_num, k_num],
    ))
}

/// Tier 3 (3-band far-block `K^{-2}` certificate):
/// checks `(3 * c0 + b_far) * D * budget * k_den^2 <= radius * coeff_scale * budget_scale * k_num^2`.
///
/// Exact multi-limb comparison: never overflows for any positive `u64` inputs.
#[allow(clippy::too_many_arguments, clippy::question_mark)]
pub(super) fn far_block_tail_admits(
    c0: u64,
    b_far: u64,
    budget: u64,
    k_num: u64,
    k_den: u64,
    coeff_scale: u64,
    budget_scale: u64,
    helicity_den: u64,
    radius: u64,
) -> Option<bool> {
    if k_num == 0 || k_den == 0 || coeff_scale == 0 || budget_scale == 0 || helicity_den == 0 {
        return None;
    }
    let coeff = (c0 as u128) * 3 + (b_far as u128);
    let mut lhs = [coeff as u64, (coeff >> 64) as u64, 0, 0, 0, 0];
    for f in [helicity_den, budget, k_den, k_den] {
        mul_by_u64(&mut lhs, f);
    }
    let mut rhs = [radius, 0, 0, 0, 0, 0];
    for f in [coeff_scale, budget_scale, k_num, k_num] {
        mul_by_u64(&mut rhs, f);
    }
    Some(ge_limbs(rhs, lhs))
}
