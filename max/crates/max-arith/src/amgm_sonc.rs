//! Exact fixed-stack, integer-only weighted AM-GM / SONC circuit atom checker.
//!
//! Certifies global nonnegativity of rational-weight circuit polynomials
//! `sum_{j < count} (c_j / D) * x^(alpha_j) +/- (B / D) * x^beta` over every
//! ordered field of characteristic zero using only cleared integer-exponent
//! AM-GM:
//!
//! ```text
//! B^W * prod_{j < count} w_j^(w_j) <= W^W * prod_{j < count} c_j^(w_j)
//! ```
//!
//! where `W = sum_{j < count} w_j`, every outer exponent `alpha_j` is even,
//! and `W * beta = sum_{j < count} w_j * alpha_j`. Requires zero roots,
//! floating-point arithmetic, `exp`, or `log`.

use crate::CertVerdict;

/// Maximum number of variables supported by a fixed-stack AM-GM atom.
pub const MAX_AMGM_VARS: usize = 6;

/// Maximum number of outer positive monomial terms in an AM-GM atom.
pub const MAX_AMGM_OUTER: usize = 8;

/// Fixed-stack representation of an integer-weight AM-GM / SONC circuit atom.
///
/// Unused trailing entries (`j >= count` or `i >= variables`) must be zero.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct AmgmAtom {
    /// Active number of variables (`1..=MAX_AMGM_VARS`).
    pub variables: usize,
    /// Active number of outer positive monomials (`1..=MAX_AMGM_OUTER`).
    pub count: usize,
    /// Outer monomial exponent vectors (all active entries must be even).
    pub outer: [[u32; MAX_AMGM_VARS]; MAX_AMGM_OUTER],
    /// Inner (tail) monomial exponent vector.
    pub inner: [u32; MAX_AMGM_VARS],
    /// Numerators `c_j > 0` of outer monomial coefficients (shared denominator `common_denominator`).
    pub coefficient: [u128; MAX_AMGM_OUTER],
    /// Positive integer barycentric weights `w_j` (`W = sum w_j`).
    pub weight: [u32; MAX_AMGM_OUTER],
    /// Numerator magnitude `B >= 0` of the inner (tail) monomial coefficient.
    pub tail_magnitude: u128,
    /// Whether the inner monomial carries a negative sign (`-B * x^beta`).
    pub tail_negative: bool,
    /// Positive shared denominator `D > 0` (cancels out of the homogeneous AM-GM inequality).
    pub common_denominator: u128,
}

const fn checked_pow_u128(mut base: u128, mut exp: u32) -> Option<u128> {
    let mut acc = 1u128;
    let mut overflow = false;
    while exp != 0 && !overflow {
        if exp & 1 != 0 {
            if let Some(next) = acc.checked_mul(base) {
                acc = next;
            } else {
                overflow = true;
            }
        }
        exp >>= 1;
        if exp != 0 && !overflow {
            if let Some(sq) = base.checked_mul(base) {
                base = sq;
            } else {
                overflow = true;
            }
        }
    }
    if overflow { None } else { Some(acc) }
}

const fn outer_row_valid(atom: &AmgmAtom, j: usize) -> bool {
    let mut i = 0;
    while i < MAX_AMGM_VARS {
        let exp = atom.outer[j][i];
        if j < atom.count && i < atom.variables {
            if exp & 1 != 0 {
                return false;
            }
        } else if exp != 0 {
            return false;
        }
        i += 1;
    }
    if j < atom.count {
        atom.coefficient[j] != 0
    } else {
        atom.coefficient[j] == 0 && atom.weight[j] == 0
    }
}

const fn inner_padding_valid(atom: &AmgmAtom) -> bool {
    let mut i = atom.variables;
    while i < MAX_AMGM_VARS {
        if atom.inner[i] != 0 {
            return false;
        }
        i += 1;
    }
    true
}

const fn inner_is_all_even(atom: &AmgmAtom) -> bool {
    let mut i = 0;
    while i < atom.variables {
        if atom.inner[i] & 1 != 0 {
            return false;
        }
        i += 1;
    }
    true
}

const fn validate_structure(atom: &AmgmAtom) -> bool {
    if atom.variables == 0
        || atom.variables > MAX_AMGM_VARS
        || atom.count == 0
        || atom.count > MAX_AMGM_OUTER
        || atom.common_denominator == 0
    {
        return false;
    }
    if !inner_padding_valid(atom) {
        return false;
    }
    let mut j = 0;
    while j < MAX_AMGM_OUTER {
        if !outer_row_valid(atom, j) {
            return false;
        }
        j += 1;
    }
    true
}

const fn weights_all_positive(atom: &AmgmAtom) -> bool {
    let mut j = 0;
    while j < atom.count {
        if atom.weight[j] == 0 {
            return false;
        }
        j += 1;
    }
    true
}

const fn sum_weights(atom: &AmgmAtom) -> Option<u32> {
    let mut total = 0u32;
    let mut j = 0;
    while j < atom.count {
        let Some(next) = total.checked_add(atom.weight[j]) else {
            return None;
        };
        total = next;
        j += 1;
    }
    Some(total)
}

const fn barycenter_coord_verdict(atom: &AmgmAtom, total: u32, var_idx: usize) -> CertVerdict<()> {
    let Some(expected) = (total as u128).checked_mul(atom.inner[var_idx] as u128) else {
        return CertVerdict::Overflow;
    };
    let mut actual = 0u128;
    let mut j = 0;
    while j < atom.count {
        let Some(term) = (atom.weight[j] as u128).checked_mul(atom.outer[j][var_idx] as u128)
        else {
            return CertVerdict::Overflow;
        };
        let Some(next) = actual.checked_add(term) else {
            return CertVerdict::Overflow;
        };
        actual = next;
        j += 1;
    }
    if actual == expected {
        CertVerdict::Accept(())
    } else {
        CertVerdict::Reject
    }
}

const fn verify_barycenter(atom: &AmgmAtom, total: u32) -> CertVerdict<()> {
    let mut i = 0;
    let mut verdict = CertVerdict::Accept(());
    while i < atom.variables {
        match barycenter_coord_verdict(atom, total, i) {
            CertVerdict::Accept(()) => {}
            CertVerdict::Reject => return CertVerdict::Reject,
            CertVerdict::Overflow => verdict = CertVerdict::Overflow,
        }
        i += 1;
    }
    verdict
}

const fn verify_threshold_products(atom: &AmgmAtom, total: u32) -> CertVerdict<()> {
    let Some(mut left) = checked_pow_u128(atom.tail_magnitude, total) else {
        return CertVerdict::Overflow;
    };
    let Some(mut right) = checked_pow_u128(total as u128, total) else {
        return CertVerdict::Overflow;
    };
    let mut j = 0;
    let mut overflow = false;
    while j < atom.count && !overflow {
        let w = atom.weight[j];
        if let (Some(wp), Some(cp)) = (
            checked_pow_u128(w as u128, w),
            checked_pow_u128(atom.coefficient[j], w),
        ) {
            if let (Some(nl), Some(nr)) = (left.checked_mul(wp), right.checked_mul(cp)) {
                left = nl;
                right = nr;
            } else {
                overflow = true;
            }
        } else {
            overflow = true;
        }
        j += 1;
    }
    if overflow {
        return CertVerdict::Overflow;
    }
    if left <= right {
        CertVerdict::Accept(())
    } else {
        CertVerdict::Reject
    }
}

/// Verifies an integer-weight AM-GM / SONC circuit atom in exact `u128` arithmetic.
///
/// Structural errors (out-of-range dimensions, zero denominator, zero outer
/// coefficient, odd outer exponent, nonzero padding, zero weights when a
/// cancellation bound is needed) always return `CertVerdict::Reject` before any
/// checked arithmetic that could return `CertVerdict::Overflow`.
///
/// When `tail_magnitude == 0` or (`!tail_negative` and every active inner
/// exponent is even), the polynomial is already a positive sum of even
/// monomials and returns `CertVerdict::Accept(())` without requiring weights.
#[must_use]
pub const fn verify_amgm_atom(atom: &AmgmAtom) -> CertVerdict<()> {
    if !validate_structure(atom) {
        return CertVerdict::Reject;
    }
    if atom.tail_magnitude == 0 || (!atom.tail_negative && inner_is_all_even(atom)) {
        return CertVerdict::Accept(());
    }
    if !weights_all_positive(atom) {
        return CertVerdict::Reject;
    }
    let Some(total) = sum_weights(atom) else {
        return CertVerdict::Overflow;
    };
    match verify_barycenter(atom, total) {
        CertVerdict::Accept(()) => {}
        CertVerdict::Reject => return CertVerdict::Reject,
        CertVerdict::Overflow => return CertVerdict::Overflow,
    }
    verify_threshold_products(atom, total)
}

/// Maximum degree supported for fixed-stack univariate Handelman/Bernstein
/// certificates on `[0, 1]`.
pub const MAX_HANDELMAN_DEG: usize = 24;

const fn binom_small(n: usize, k: usize) -> i128 {
    if k > n {
        return 0;
    }
    let kk = if k > n - k { n - k } else { k };
    let mut acc = 1i128;
    let mut i = 1usize;
    while i <= kk {
        acc = acc * ((n - kk + i) as i128) / (i as i128);
        i += 1;
    }
    acc
}

#[inline(never)]
const fn handelman_forward_diff(
    m: usize,
    bernstein_weights: &[i128; MAX_HANDELMAN_DEG + 1],
) -> Option<i128> {
    let mut diff_sum = 0i128;
    let mut j = 0;
    let mut overflow = false;
    while j <= m && !overflow {
        let bmj = binom_small(m, j);
        if let Some(term) = bmj.checked_mul(bernstein_weights[j]) {
            let next = if (m - j) & 1 == 0 {
                diff_sum.checked_add(term)
            } else {
                diff_sum.checked_sub(term)
            };
            if let Some(val) = next {
                diff_sum = val;
            } else {
                overflow = true;
            }
        } else {
            overflow = true;
        }
        j += 1;
    }
    if overflow { None } else { Some(diff_sum) }
}

#[inline(never)]
const fn validate_handelman_structure(
    deg: usize,
    scale: i128,
    poly_coeffs: &[i128; MAX_HANDELMAN_DEG + 1],
    bernstein_weights: &[i128; MAX_HANDELMAN_DEG + 1],
) -> bool {
    if deg > MAX_HANDELMAN_DEG || scale <= 0 {
        return false;
    }
    let mut i = 0;
    let mut ok = true;
    while i <= MAX_HANDELMAN_DEG && ok {
        if i <= deg {
            if bernstein_weights[i] < 0 {
                ok = false;
            }
        } else if poly_coeffs[i] != 0 || bernstein_weights[i] != 0 {
            ok = false;
        }
        i += 1;
    }
    ok
}

const fn check_handelman_coeff(
    deg: usize,
    scale: i128,
    poly_coeffs: &[i128; MAX_HANDELMAN_DEG + 1],
    bernstein_weights: &[i128; MAX_HANDELMAN_DEG + 1],
    m: usize,
) -> CertVerdict<()> {
    let Some(diff_sum) = handelman_forward_diff(m, bernstein_weights) else {
        return CertVerdict::Overflow;
    };
    let bdm = binom_small(deg, m);
    let Some(lhs) = bdm.checked_mul(diff_sum) else {
        return CertVerdict::Overflow;
    };
    let Some(rhs) = scale.checked_mul(poly_coeffs[m]) else {
        return CertVerdict::Overflow;
    };
    if lhs == rhs {
        CertVerdict::Accept(())
    } else {
        CertVerdict::Reject
    }
}

/// Verifies a denominator-cleared univariate Handelman/Bernstein positivity
/// certificate on `[0, 1]`:
///
/// ```text
/// scale * sum_{m <= deg} poly_coeffs[m] * x^m
///   == sum_{j <= deg} bernstein_weights[j] * binom(deg, j) * x^j * (1 - x)^(deg - j)
/// ```
///
/// with `deg <= MAX_HANDELMAN_DEG`, `scale > 0`, `bernstein_weights[j] >= 0` for
/// `j <= deg`, and zero padding at indices `> deg`.
///
/// Uses the exact monomial-coefficient identity
/// `[x^m] sum_j N_j binom(d, j) x^j (1 - x)^(d - j) = binom(d, m) * sum_{j <= m} (-1)^(m - j) binom(m, j) N_j`.
/// Acceptance certifies `poly(x) >= 0` for every `x in [0, 1]` over any linearly
/// ordered field (and strict positivity when `bernstein_weights[j] > 0` for all `j <= deg`).
#[must_use]
pub const fn verify_handelman_unit_interval(
    deg: usize,
    scale: i128,
    poly_coeffs: &[i128; MAX_HANDELMAN_DEG + 1],
    bernstein_weights: &[i128; MAX_HANDELMAN_DEG + 1],
) -> CertVerdict<()> {
    if !validate_handelman_structure(deg, scale, poly_coeffs, bernstein_weights) {
        return CertVerdict::Reject;
    }

    let mut m = 0;
    let mut status = 0u8;
    while m <= deg && status == 0 {
        match check_handelman_coeff(deg, scale, poly_coeffs, bernstein_weights, m) {
            CertVerdict::Accept(()) => {}
            CertVerdict::Reject => status = 1,
            CertVerdict::Overflow => status = 2,
        }
        m += 1;
    }
    if status == 1 {
        CertVerdict::Reject
    } else if status == 2 {
        CertVerdict::Overflow
    } else {
        CertVerdict::Accept(())
    }
}

/// Maximum degree supported for fixed-stack univariate repeated-factor SONC/SAGE
/// weighted-quadratic certificates and log-convex moment separators on `[0, 1]`.
pub const MAX_REPEATED_SONC_DEG: usize = 16;

/// Maximum number of weighted-quadratic summands in a fixed-stack repeated-factor
/// univariate SONC/SAGE certificate.
pub const MAX_REPEATED_SONC_TERMS: usize = 8;

/// Single weighted-quadratic summand `x^(x_pow) * (1 - x)^(one_minus_x_pow) * (q0 + q1 x + q2 x^2)`
/// in a univariate repeated-factor SONC/SAGE certificate on `[0, 1]`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct RepeatedSoncTerm {
    /// Exponent of `x`.
    pub x_pow: usize,
    /// Exponent of `(1 - x)`.
    pub one_minus_x_pow: usize,
    /// Constant coefficient `q0 >= 0` of the quadratic factor.
    pub q0: i128,
    /// Linear coefficient `q1` of the quadratic factor.
    pub q1: i128,
    /// Quadratic coefficient `q2 >= 0` of the quadratic factor.
    pub q2: i128,
}

impl RepeatedSoncTerm {
    /// Canonical zero summand for unused trailing slots.
    pub const ZERO: Self = Self {
        x_pow: 0,
        one_minus_x_pow: 0,
        q0: 0,
        q1: 0,
        q2: 0,
    };

    const fn is_zero_slot(&self) -> bool {
        self.x_pow == 0 && self.one_minus_x_pow == 0 && self.q0 == 0 && self.q1 == 0 && self.q2 == 0
    }
}

const fn quadratic_nonneg_verdict(q0: i128, q1: i128, q2: i128) -> CertVerdict<()> {
    if q0 < 0 || q2 < 0 {
        return CertVerdict::Reject;
    }
    if q0 == 0 || q2 == 0 {
        if q1 == 0 {
            return CertVerdict::Accept(());
        }
        return CertVerdict::Reject;
    }
    let Some(q02) = q0.checked_mul(q2) else {
        return CertVerdict::Overflow;
    };
    let Some(four_q02) = q02.checked_mul(4) else {
        return CertVerdict::Overflow;
    };
    let Some(q1_sq) = q1.checked_mul(q1) else {
        return CertVerdict::Overflow;
    };
    if four_q02 >= q1_sq {
        CertVerdict::Accept(())
    } else {
        CertVerdict::Reject
    }
}

#[inline(never)]
const fn validate_repeated_sonc_structure(
    deg: usize,
    scale: i128,
    poly_coeffs: &[i128; MAX_REPEATED_SONC_DEG + 1],
    terms: &[RepeatedSoncTerm; MAX_REPEATED_SONC_TERMS],
    term_count: usize,
) -> bool {
    if deg > MAX_REPEATED_SONC_DEG || scale <= 0 || term_count > MAX_REPEATED_SONC_TERMS {
        return false;
    }
    let mut m = deg + 1;
    let mut ok = true;
    while m <= MAX_REPEATED_SONC_DEG && ok {
        if poly_coeffs[m] != 0 {
            ok = false;
        }
        m += 1;
    }
    let mut idx = 0;
    while idx < MAX_REPEATED_SONC_TERMS && ok {
        if idx < term_count {
            let t = terms[idx];
            if t.x_pow > deg
                || t.one_minus_x_pow > deg - t.x_pow
                || t.x_pow + t.one_minus_x_pow + 2 > deg
                || t.q0 < 0
                || t.q2 < 0
                || ((t.q0 == 0 || t.q2 == 0) && t.q1 != 0)
            {
                ok = false;
            }
        } else if !terms[idx].is_zero_slot() {
            ok = false;
        }
        idx += 1;
    }
    ok
}

#[inline(never)]
const fn add_scaled_slot(
    acc: &mut [i128; MAX_REPEATED_SONC_DEG + 1],
    slot: usize,
    signed_binom: i128,
    coeff: i128,
) -> bool {
    let Some(prod) = signed_binom.checked_mul(coeff) else {
        return false;
    };
    let Some(next) = acc[slot].checked_add(prod) else {
        return false;
    };
    acc[slot] = next;
    true
}

#[inline(never)]
const fn accumulate_repeated_sonc_term(
    term: RepeatedSoncTerm,
    acc: &mut [i128; MAX_REPEATED_SONC_DEG + 1],
) -> CertVerdict<()> {
    match quadratic_nonneg_verdict(term.q0, term.q1, term.q2) {
        CertVerdict::Accept(()) => {}
        CertVerdict::Reject => return CertVerdict::Reject,
        CertVerdict::Overflow => return CertVerdict::Overflow,
    }
    let b = term.one_minus_x_pow;
    let a = term.x_pow;
    let mut j = 0;
    let mut overflow = false;
    while j <= b && !overflow {
        let bmj = binom_small(b, j);
        let signed = if (j & 1) == 0 { bmj } else { -bmj };
        if !add_scaled_slot(acc, a + j, signed, term.q0)
            || !add_scaled_slot(acc, a + j + 1, signed, term.q1)
            || !add_scaled_slot(acc, a + j + 2, signed, term.q2)
        {
            overflow = true;
        }
        j += 1;
    }
    if overflow {
        CertVerdict::Overflow
    } else {
        CertVerdict::Accept(())
    }
}

/// Verifies a denominator-cleared univariate repeated-factor SONC/SAGE weighted-quadratic
/// certificate on `[0, 1]`:
///
/// ```text
/// scale * sum_{m <= deg} poly_coeffs[m] * x^m
///   == sum_{k < term_count} x^(a_k) * (1 - x)^(b_k) * (q0_k + q1_k x + q2_k x^2)
/// ```
///
/// with `deg <= MAX_REPEATED_SONC_DEG`, `scale > 0`, `a_k + b_k + 2 <= deg`, and
/// `q0_k >= 0, q2_k >= 0, 4 * q0_k * q2_k >= q1_k^2` for every active summand.
/// Acceptance certifies `poly(x) >= 0` for all `x in [0, 1]` over any linearly
/// ordered field.
#[must_use]
pub const fn verify_repeated_sonc_univar(
    deg: usize,
    scale: i128,
    poly_coeffs: &[i128; MAX_REPEATED_SONC_DEG + 1],
    terms: &[RepeatedSoncTerm; MAX_REPEATED_SONC_TERMS],
    term_count: usize,
) -> CertVerdict<()> {
    if !validate_repeated_sonc_structure(deg, scale, poly_coeffs, terms, term_count) {
        return CertVerdict::Reject;
    }
    let mut acc = [0i128; MAX_REPEATED_SONC_DEG + 1];
    let mut idx = 0;
    let mut status = 0u8;
    while idx < term_count && status == 0 {
        match accumulate_repeated_sonc_term(terms[idx], &mut acc) {
            CertVerdict::Accept(()) => {}
            CertVerdict::Reject => status = 1,
            CertVerdict::Overflow => status = 2,
        }
        idx += 1;
    }
    if status == 1 {
        return CertVerdict::Reject;
    }
    if status == 2 {
        return CertVerdict::Overflow;
    }
    let mut m = 0;
    while m <= deg && status == 0 {
        if let Some(rhs) = scale.checked_mul(poly_coeffs[m]) {
            if acc[m] != rhs {
                status = 1;
            }
        } else {
            status = 2;
        }
        m += 1;
    }
    if status == 1 {
        CertVerdict::Reject
    } else if status == 2 {
        CertVerdict::Overflow
    } else {
        CertVerdict::Accept(())
    }
}

#[inline(never)]
const fn validate_log_convex_padding(
    deg: usize,
    poly_homog_coeffs: &[i128; MAX_REPEATED_SONC_DEG + 1],
    moments: &[i128; MAX_REPEATED_SONC_DEG + 1],
) -> bool {
    if deg < 2 || deg > MAX_REPEATED_SONC_DEG {
        return false;
    }
    let mut k = 0;
    let mut ok = true;
    while k <= MAX_REPEATED_SONC_DEG && ok {
        if k <= deg {
            if moments[k] < 0 {
                ok = false;
            }
        } else if poly_homog_coeffs[k] != 0 || moments[k] != 0 {
            ok = false;
        }
        k += 1;
    }
    ok
}

/// Verifies a dual log-convex moment separator proving that a degree-`deg`
/// homogenized polynomial `F(X, Y) = sum_{k <= deg} poly_homog_coeffs[k] * X^k * Y^(deg - k)`
/// (with `X = x, Y = 1 - x`) has NO degree-`deg` repeated-factor SONC/SAGE
/// weighted-quadratic representation on `[0, 1]`.
///
/// Checks `moments[k] >= 0` for `k <= deg`, zero padding above `deg`, all 2x2
/// Hankel/log-convexity minors `moments[k - 1] * moments[k + 1] >= moments[k]^2`
/// for `1 <= k < deg`, and strict negative pairing
/// `pairing = sum_{k <= deg} poly_homog_coeffs[k] * moments[k] < 0`.
/// Returns `Accept(pairing)` when verified.
#[must_use]
pub const fn verify_log_convex_separator(
    deg: usize,
    poly_homog_coeffs: &[i128; MAX_REPEATED_SONC_DEG + 1],
    moments: &[i128; MAX_REPEATED_SONC_DEG + 1],
) -> CertVerdict<i128> {
    if !validate_log_convex_padding(deg, poly_homog_coeffs, moments) {
        return CertVerdict::Reject;
    }
    let mut k = 1;
    let mut status = 0u8;
    while k < deg && status == 0 {
        if let (Some(prod), Some(sq)) = (
            moments[k - 1].checked_mul(moments[k + 1]),
            moments[k].checked_mul(moments[k]),
        ) {
            if prod < sq {
                status = 1;
            }
        } else {
            status = 2;
        }
        k += 1;
    }
    if status == 1 {
        return CertVerdict::Reject;
    }
    if status == 2 {
        return CertVerdict::Overflow;
    }
    let mut pairing = 0i128;
    let mut j = 0;
    while j <= deg && status == 0 {
        if let Some(term) = poly_homog_coeffs[j].checked_mul(moments[j]) {
            if let Some(next) = pairing.checked_add(term) {
                pairing = next;
            } else {
                status = 2;
            }
        } else {
            status = 2;
        }
        j += 1;
    }
    if status == 2 {
        return CertVerdict::Overflow;
    }
    if pairing < 0 {
        CertVerdict::Accept(pairing)
    } else {
        CertVerdict::Reject
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn zero_atom(variables: usize, count: usize) -> AmgmAtom {
        AmgmAtom {
            variables,
            count,
            outer: [[0; MAX_AMGM_VARS]; MAX_AMGM_OUTER],
            inner: [0; MAX_AMGM_VARS],
            coefficient: [0; MAX_AMGM_OUTER],
            weight: [0; MAX_AMGM_OUTER],
            tail_magnitude: 0,
            tail_negative: false,
            common_denominator: 1,
        }
    }

    #[test]
    fn certifies_motzkin_and_choi_circuits_and_rejects_excess_tail() {
        // Motzkin M(x, y, z) = x^4 y^2 + x^2 y^4 + z^6 - 3 x^2 y^2 z^2 (W = 3, threshold = 27).
        let mut m = zero_atom(3, 3);
        m.outer[0][0] = 4;
        m.outer[0][1] = 2;
        m.outer[1][0] = 2;
        m.outer[1][1] = 4;
        m.outer[2][2] = 6;
        m.inner[0] = 2;
        m.inner[1] = 2;
        m.inner[2] = 2;
        m.coefficient[0] = 1;
        m.coefficient[1] = 1;
        m.coefficient[2] = 1;
        m.weight[0] = 1;
        m.weight[1] = 1;
        m.weight[2] = 1;
        m.tail_magnitude = 3;
        m.tail_negative = true;
        assert_eq!(verify_amgm_atom(&m), CertVerdict::Accept(()));

        // Tail magnitude 4 exceeds Motzkin threshold 3.
        let mut m_bad = m;
        m_bad.tail_magnitude = 4;
        assert_eq!(verify_amgm_atom(&m_bad), CertVerdict::Reject);

        // Choi-Lam C(u, y, z, w) = u^2 y^2 + u^2 z^2 + y^2 z^2 + w^4 - 4 u y z w (W = 4, threshold = 256).
        let mut c = zero_atom(4, 4);
        c.outer[0][0] = 2;
        c.outer[0][1] = 2;
        c.outer[1][0] = 2;
        c.outer[1][2] = 2;
        c.outer[2][1] = 2;
        c.outer[2][2] = 2;
        c.outer[3][3] = 4;
        c.inner[0] = 1;
        c.inner[1] = 1;
        c.inner[2] = 1;
        c.inner[3] = 1;
        for j in 0..4 {
            c.coefficient[j] = 1;
            c.weight[j] = 1;
        }
        c.tail_magnitude = 4;
        c.tail_negative = true;
        assert_eq!(verify_amgm_atom(&c), CertVerdict::Accept(()));

        // Positive odd-exponent tail +4 u y z w still needs the AM-GM check (at u = -1 it is negative!).
        let mut c_pos_odd = c;
        c_pos_odd.tail_negative = false;
        assert_eq!(verify_amgm_atom(&c_pos_odd), CertVerdict::Accept(()));
        c_pos_odd.tail_magnitude = 5;
        assert_eq!(verify_amgm_atom(&c_pos_odd), CertVerdict::Reject);

        // Non-unit-weight boundary test: (1 + 16 x^6 - 12 x^4) / 5 with weights [1, 2]
        // (W = 3, barycenter 3*4 = 1*0 + 2*6, LHS = 12^3 * 1^1 * 2^2 = 6912 == 3^3 * 1^1 * 16^2 = RHS).
        let mut nuw = zero_atom(1, 2);
        nuw.outer[0][0] = 0;
        nuw.outer[1][0] = 6;
        nuw.inner[0] = 4;
        nuw.coefficient[0] = 1;
        nuw.coefficient[1] = 16;
        nuw.weight[0] = 1;
        nuw.weight[1] = 2;
        nuw.tail_magnitude = 12;
        nuw.tail_negative = true;
        nuw.common_denominator = 5;
        assert_eq!(verify_amgm_atom(&nuw), CertVerdict::Accept(()));
        nuw.tail_magnitude = 13;
        assert_eq!(verify_amgm_atom(&nuw), CertVerdict::Reject);

        // Mismatched barycenter must Reject even when coefficient threshold passes:
        // 1 + x^2 - 2 x^4 has outer [0, 2], weights [1, 1] (threshold 2^2 <= 2^2),
        // but inner exponent 4 != (0 + 2)/2 and evaluates to -27 at x = 2.
        let mut bad_bary = zero_atom(1, 2);
        bad_bary.outer[0][0] = 0;
        bad_bary.outer[1][0] = 2;
        bad_bary.inner[0] = 4;
        bad_bary.coefficient[0] = 1;
        bad_bary.coefficient[1] = 1;
        bad_bary.weight[0] = 1;
        bad_bary.weight[1] = 1;
        bad_bary.tail_magnitude = 2;
        bad_bary.tail_negative = true;
        assert_eq!(verify_amgm_atom(&bad_bary), CertVerdict::Reject);
    }

    #[test]
    fn enforces_reject_before_overflow_and_canonical_padding() {
        // Malformed odd outer exponent on j = 1 must Reject even if weight[0] + weight[1] overflows u32.
        let mut a = zero_atom(2, 2);
        a.outer[0][0] = 2;
        a.outer[1][0] = 3; // odd!
        a.coefficient[0] = 1;
        a.coefficient[1] = 1;
        a.weight[0] = u32::MAX;
        a.weight[1] = 1;
        a.tail_magnitude = 1;
        a.tail_negative = true;
        assert_eq!(verify_amgm_atom(&a), CertVerdict::Reject);

        // Nonzero padding beyond count must Reject.
        let mut pad = zero_atom(2, 1);
        pad.outer[0][0] = 2;
        pad.coefficient[0] = 1;
        pad.weight[1] = 1; // illegal padding
        assert_eq!(verify_amgm_atom(&pad), CertVerdict::Reject);

        // Pure sum of even monomials (tail_magnitude == 0) accepts without weights.
        let mut pure_even = zero_atom(2, 1);
        pure_even.outer[0][0] = 4;
        pure_even.coefficient[0] = 3;
        assert_eq!(verify_amgm_atom(&pure_even), CertVerdict::Accept(()));

        // Large valid weight that overflows u128 power returns Overflow (inconclusive, not Reject).
        let mut big = zero_atom(1, 2);
        big.outer[0][0] = 2;
        big.outer[1][0] = 4;
        big.inner[0] = 3;
        big.coefficient[0] = 1;
        big.coefficient[1] = 1;
        big.weight[0] = 100;
        big.weight[1] = 100;
        big.tail_magnitude = 1;
        big.tail_negative = true;
        assert_eq!(verify_amgm_atom(&big), CertVerdict::Overflow);
    }

    #[test]
    fn knt_handelman_deg21_verified_and_deg20_rejected() {
        // KNT21 benchmark: 2000 * ((x - 1/2)^4 + 1/1000) = 127 - 1000 x + 3000 x^2 - 4000 x^3 + 2000 x^4.
        // Minimal scalar Handelman/Bernstein certificate has degree 21 and scale 1197 (total D = 2_394_000).
        let mut poly = [0i128; MAX_HANDELMAN_DEG + 1];
        poly[0] = 127;
        poly[1] = -1000;
        poly[2] = 3000;
        poly[3] = -4000;
        poly[4] = 2000;

        let half: [i128; 11] = [
            152_019, 95_019, 55_119, 28_719, 12_619, 4_019, 519, 119, 1_219, 2_619, 3_519,
        ];
        let mut weights = [0i128; MAX_HANDELMAN_DEG + 1];
        for j in 0..11 {
            weights[j] = half[j];
            weights[21 - j] = half[j];
        }
        assert_eq!(
            verify_handelman_unit_interval(21, 1197, &poly, &weights),
            CertVerdict::Accept(())
        );

        // Tampered weight must Reject.
        let mut bad = weights;
        bad[7] -= 1;
        assert_eq!(
            verify_handelman_unit_interval(21, 1197, &poly, &bad),
            CertVerdict::Reject
        );
        // Padding beyond deg must Reject.
        let mut pad = weights;
        pad[22] = 1;
        assert_eq!(
            verify_handelman_unit_interval(21, 1197, &poly, &pad),
            CertVerdict::Reject
        );

        // Genuine degree-20 regression: exact unique cleared Bernstein weights for
        // scale = 969 (total denominator D = 1_938_000) have w20[6] = w20[14] = -137 < 0.
        let mut w20 = [0i128; MAX_HANDELMAN_DEG + 1];
        for (j, slot) in w20.iter_mut().enumerate().take(21) {
            let ji = j as i128;
            let c2 = ji * (ji - 1) / 2;
            let c3 = ji * (ji - 1) * (ji - 2) / 6;
            let c4 = ji * (ji - 1) * (ji - 2) * (ji - 3) / 24;
            *slot = 123_063 - 48_450 * ji + 15_300 * c2 - 3_400 * c3 + 400 * c4;
        }
        assert_eq!(w20[6], -137);
        assert_eq!(w20[14], -137);
        // Exact degree-20 weights satisfy every forward-difference coefficient equality,
        // yet are rejected for having negative entries w20[6], w20[14].
        for m in 0..=20 {
            assert_eq!(
                check_handelman_coeff(20, 969, &poly, &w20, m),
                CertVerdict::Accept(())
            );
        }
        assert_eq!(
            verify_handelman_unit_interval(20, 969, &poly, &w20),
            CertVerdict::Reject
        );
        // Clamping the negative degree-20 weights to 0 restores nonnegativity but
        // breaks the forward-difference polynomial identity, so degree 20 still rejects.
        let mut w20_clamped = w20;
        w20_clamped[6] = 0;
        w20_clamped[14] = 0;
        assert_eq!(
            verify_handelman_unit_interval(20, 969, &poly, &w20_clamped),
            CertVerdict::Reject
        );
    }

    #[test]
    fn repeated_sonc_deg5_and_deg4_log_convex_separator() {
        // KNT21 benchmark: 2000 * ((x - 1/2)^4 + 1/1000) = 127 - 1000 x + 3000 x^2 - 4000 x^3 + 2000 x^4.
        // (B11a): 6_096_000 * ((x - 1/2)^4 + 1/1000)
        //   = (1 - x)^3 * ((1524 x - 619)^2 + 3935) + x^3 * ((1524 x - 905)^2 + 3935).
        // Scale relative to 2000 * f(x) is 6_096_000 / 2000 = 3048.
        let mut poly = [0i128; MAX_REPEATED_SONC_DEG + 1];
        poly[0] = 127;
        poly[1] = -1000;
        poly[2] = 3000;
        poly[3] = -4000;
        poly[4] = 2000;

        let mut terms = [RepeatedSoncTerm::ZERO; MAX_REPEATED_SONC_TERMS];
        // (1524 x - 619)^2 + 3935 = 387096 - 1886712 x + 2322576 x^2
        terms[0] = RepeatedSoncTerm {
            x_pow: 0,
            one_minus_x_pow: 3,
            q0: 619 * 619 + 3935,
            q1: -2 * 1524 * 619,
            q2: 1524 * 1524,
        };
        // (1524 x - 905)^2 + 3935 = 822960 - 2758440 x + 2322576 x^2
        terms[1] = RepeatedSoncTerm {
            x_pow: 3,
            one_minus_x_pow: 0,
            q0: 905 * 905 + 3935,
            q1: -2 * 1524 * 905,
            q2: 1524 * 1524,
        };
        assert_eq!(
            verify_repeated_sonc_univar(5, 3048, &poly, &terms, 2),
            CertVerdict::Accept(())
        );

        // Dropping the positive constant slack 3935 violates the polynomial identity -> Reject.
        let mut bad_poly = terms;
        bad_poly[0].q0 -= 1;
        assert_eq!(
            verify_repeated_sonc_univar(5, 3048, &poly, &bad_poly, 2),
            CertVerdict::Reject
        );

        // Isolated discriminant check: exact coefficient identity holds for
        // 1 - 3 x + x^2 at scale 1, with q0 = 1 >= 0 and q2 = 1 >= 0, but
        // q1^2 = 9 > 4 = 4 * q0 * q2 (negative at x = 1/2), so it MUST Reject.
        let mut indef_poly = [0i128; MAX_REPEATED_SONC_DEG + 1];
        indef_poly[0] = 1;
        indef_poly[1] = -3;
        indef_poly[2] = 1;
        let mut indef_terms = [RepeatedSoncTerm {
            x_pow: 0,
            one_minus_x_pow: 0,
            q0: 0,
            q1: 0,
            q2: 0,
        }; MAX_REPEATED_SONC_TERMS];
        indef_terms[0] = RepeatedSoncTerm {
            x_pow: 0,
            one_minus_x_pow: 0,
            q0: 1,
            q1: -3,
            q2: 1,
        };
        assert_eq!(
            verify_repeated_sonc_univar(2, 1, &indef_poly, &indef_terms, 1),
            CertVerdict::Reject
        );
        // Tight boundary 1 - 2 x + x^2 = (1 - x)^2 has q1^2 == 4 * q0 * q2 -> Accept.
        indef_poly[1] = -2;
        indef_terms[0].q1 = -2;
        assert_eq!(
            verify_repeated_sonc_univar(2, 1, &indef_poly, &indef_terms, 1),
            CertVerdict::Accept(())
        );

        // Degree-4 impossibility via log-convex moment vector y = [9, 5, 3, 5, 9]
        // against homogenized 2000 * ((X - Y)^4 / 16 + (X + Y)^4 / 1000)
        // = 127 X^4 - 492 X^3 Y + 762 X^2 Y^2 - 492 X Y^3 + 127 Y^4.
        let mut homog = [0i128; MAX_REPEATED_SONC_DEG + 1];
        homog[0] = 127;
        homog[1] = -492;
        homog[2] = 762;
        homog[3] = -492;
        homog[4] = 127;
        let mut moments = [0i128; MAX_REPEATED_SONC_DEG + 1];
        moments[0] = 9;
        moments[1] = 5;
        moments[2] = 3;
        moments[3] = 5;
        moments[4] = 9;
        assert_eq!(
            verify_log_convex_separator(4, &homog, &moments),
            CertVerdict::Accept(-348)
        );

        // Breaking log-convexity (y_1 = 6 => 9 * 3 = 27 < 36) must Reject.
        let mut bad_moments = moments;
        bad_moments[1] = 6;
        assert_eq!(
            verify_log_convex_separator(4, &homog, &bad_moments),
            CertVerdict::Reject
        );
    }
}
