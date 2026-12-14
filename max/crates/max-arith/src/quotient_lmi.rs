//! Exact fixed-degree ordered-root quotient ring `Z[T]/(m(T))`, principal-minor
//! LMI checks (`psd2`, unrolled `det3`), and 4x4 integer congruence compression.
//!
//! Designed for direct Charon/Aeneas extraction (`no_std`, fixed stack arrays,
//! explicit `Accept | Reject | Overflow` verdicts, zero division in quotient
//! ring reduction).

pub use crate::CertVerdict;

/// Canonical element of `Z[T]/(m(T))` for `deg(m) in 1..=4`.
///
/// Entries at indices `>= degree` must be `0`.
pub type QuotElem = [i128; 4];

/// Monic integer polynomial `m(T) = T^degree + sum_{i < degree} coeffs[i] T^i`
/// with `degree in 1..=4`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct QuotientModulus {
    degree: usize,
    coeffs: [i128; 5],
}

impl QuotientModulus {
    /// Validates and constructs a monic modulus of degree `1..=4`.
    ///
    /// Rejects degrees outside `1..=4`, non-monic leading coefficients
    /// (`coeffs[degree] != 1`), and nonzero padding above `degree`.
    #[must_use]
    pub const fn new(degree: usize, coeffs: [i128; 5]) -> CertVerdict<Self> {
        if degree == 0 || degree > 4 {
            return CertVerdict::Reject;
        }
        if coeffs[degree] != 1 {
            return CertVerdict::Reject;
        }
        let mut i = degree + 1;
        while i < 5 {
            if coeffs[i] != 0 {
                return CertVerdict::Reject;
            }
            i += 1;
        }
        CertVerdict::Accept(Self { degree, coeffs })
    }

    /// Returns the validated degree `1..=4`.
    #[must_use]
    pub const fn degree(&self) -> usize {
        self.degree
    }

    /// Returns the raw coefficient array `[c_0, c_1, c_2, c_3, c_4]`.
    #[must_use]
    pub const fn coeffs(&self) -> [i128; 5] {
        self.coeffs
    }
}

/// Returns `true` iff every slot at index `>= degree` is zero.
#[must_use]
pub const fn is_canonical_elem(degree: usize, elem: QuotElem) -> bool {
    let mut i = degree;
    while i < 4 {
        if elem[i] != 0 {
            return false;
        }
        i += 1;
    }
    true
}

/// Checked addition in `Z[T]/(m(T))`.
#[must_use]
pub const fn quotient_add(
    modulus: &QuotientModulus,
    lhs: QuotElem,
    rhs: QuotElem,
) -> CertVerdict<QuotElem> {
    let k = modulus.degree;
    if !is_canonical_elem(k, lhs) || !is_canonical_elem(k, rhs) {
        return CertVerdict::Reject;
    }
    let mut out = [0i128; 4];
    let mut i = 0;
    while i < k {
        let Some(sum) = lhs[i].checked_add(rhs[i]) else {
            return CertVerdict::Overflow;
        };
        out[i] = sum;
        i += 1;
    }
    CertVerdict::Accept(out)
}

/// Checked subtraction in `Z[T]/(m(T))`.
#[must_use]
pub const fn quotient_sub(
    modulus: &QuotientModulus,
    lhs: QuotElem,
    rhs: QuotElem,
) -> CertVerdict<QuotElem> {
    let k = modulus.degree;
    if !is_canonical_elem(k, lhs) || !is_canonical_elem(k, rhs) {
        return CertVerdict::Reject;
    }
    let mut out = [0i128; 4];
    let mut i = 0;
    while i < k {
        let Some(diff) = lhs[i].checked_sub(rhs[i]) else {
            return CertVerdict::Overflow;
        };
        out[i] = diff;
        i += 1;
    }
    CertVerdict::Accept(out)
}

const fn reduce_coeff_slot(
    lead: i128,
    modulus: &QuotientModulus,
    tmp: &mut [i128; 7],
    shift: usize,
    j: usize,
) -> bool {
    if j >= modulus.degree {
        return true;
    }
    let Some(sub) = lead.checked_mul(modulus.coeffs[j]) else {
        return false;
    };
    let Some(next) = tmp[shift + j].checked_sub(sub) else {
        return false;
    };
    tmp[shift + j] = next;
    true
}

/// Subtracts `lead * T^(deg - k) * m(T)` from `tmp` when `deg >= k` and
/// `tmp[deg] != 0`.
const fn reduce_leading_term(modulus: &QuotientModulus, tmp: &mut [i128; 7], deg: usize) -> bool {
    let k = modulus.degree;
    if deg < k {
        return true;
    }
    let lead = tmp[deg];
    if lead == 0 {
        return true;
    }
    let shift = deg - k;
    if !reduce_coeff_slot(lead, modulus, tmp, shift, 0)
        || !reduce_coeff_slot(lead, modulus, tmp, shift, 1)
        || !reduce_coeff_slot(lead, modulus, tmp, shift, 2)
        || !reduce_coeff_slot(lead, modulus, tmp, shift, 3)
    {
        return false;
    }
    tmp[deg] = 0;
    true
}

const fn accumulate_mul_slot(
    k: usize,
    lhs_i: i128,
    i: usize,
    rhs: QuotElem,
    j: usize,
    tmp: &mut [i128; 7],
) -> bool {
    if j >= k {
        return true;
    }
    let Some(prod) = lhs_i.checked_mul(rhs[j]) else {
        return false;
    };
    let Some(acc) = tmp[i + j].checked_add(prod) else {
        return false;
    };
    tmp[i + j] = acc;
    true
}

const fn accumulate_mul_row(
    k: usize,
    lhs: QuotElem,
    i: usize,
    rhs: QuotElem,
    tmp: &mut [i128; 7],
) -> bool {
    if i >= k {
        return true;
    }
    let lhs_i = lhs[i];
    accumulate_mul_slot(k, lhs_i, i, rhs, 0, tmp)
        && accumulate_mul_slot(k, lhs_i, i, rhs, 1, tmp)
        && accumulate_mul_slot(k, lhs_i, i, rhs, 2, tmp)
        && accumulate_mul_slot(k, lhs_i, i, rhs, 3, tmp)
}

/// Exact multiplication in `Z[T]/(m(T))` with monic top-down reduction and zero
/// division.
///
/// Rejects non-canonical operands (nonzero padding at indices `>= degree`) and
/// returns `Overflow` if any intermediate product or reduction exceeds `i128`.
#[must_use]
pub const fn quotient_mul(
    modulus: &QuotientModulus,
    lhs: QuotElem,
    rhs: QuotElem,
) -> CertVerdict<QuotElem> {
    let k = modulus.degree;
    if !is_canonical_elem(k, lhs) || !is_canonical_elem(k, rhs) {
        return CertVerdict::Reject;
    }
    let mut tmp = [0i128; 7];
    if !accumulate_mul_row(k, lhs, 0, rhs, &mut tmp)
        || !accumulate_mul_row(k, lhs, 1, rhs, &mut tmp)
        || !accumulate_mul_row(k, lhs, 2, rhs, &mut tmp)
        || !accumulate_mul_row(k, lhs, 3, rhs, &mut tmp)
    {
        return CertVerdict::Overflow;
    }
    if !reduce_leading_term(modulus, &mut tmp, 6)
        || !reduce_leading_term(modulus, &mut tmp, 5)
        || !reduce_leading_term(modulus, &mut tmp, 4)
        || !reduce_leading_term(modulus, &mut tmp, 3)
        || !reduce_leading_term(modulus, &mut tmp, 2)
        || !reduce_leading_term(modulus, &mut tmp, 1)
    {
        return CertVerdict::Overflow;
    }
    CertVerdict::Accept([tmp[0], tmp[1], tmp[2], tmp[3]])
}

/// Evaluates the denominator-cleared value `den^k * m(num / den)` in `i128`.
///
/// Rejects `den <= 0`.
#[must_use]
pub const fn eval_cleared_modulus(
    modulus: &QuotientModulus,
    num: i128,
    den: i128,
) -> CertVerdict<i128> {
    if den <= 0 {
        return CertVerdict::Reject;
    }
    let k = modulus.degree;
    // Compute sum_{i=0..=k} c_i * num^i * den^(k - i) via homogeneous Horner:
    // acc_0 = c_k = 1; acc_{step} = acc * num + c_{k - step} * den^step.
    let mut acc: i128 = modulus.coeffs[k];
    let mut den_pow: i128 = 1;
    let mut step = 1;
    while step <= k {
        let Some(scaled_acc) = acc.checked_mul(num) else {
            return CertVerdict::Overflow;
        };
        let Some(next_den_pow) = den_pow.checked_mul(den) else {
            return CertVerdict::Overflow;
        };
        den_pow = next_den_pow;
        let coeff = modulus.coeffs[k - step];
        let Some(term) = coeff.checked_mul(den_pow) else {
            return CertVerdict::Overflow;
        };
        let Some(next_acc) = scaled_acc.checked_add(term) else {
            return CertVerdict::Overflow;
        };
        acc = next_acc;
        step += 1;
    }
    CertVerdict::Accept(acc)
}

/// Verifies an ordered-root sign-change bracket `[u_num/u_den, v_num/v_den]`
/// for a monic modulus `m`: `u_den > 0`, `v_den > 0`, `u < v`, and
/// `m(u) <= 0 <= m(v)` (witnessing a real root in `[u, v]` by IVT without
/// requiring irreducibility or root uniqueness).
#[must_use]
pub const fn verify_ordered_root_bracket(
    modulus: &QuotientModulus,
    u_num: i128,
    u_den: i128,
    v_num: i128,
    v_den: i128,
) -> CertVerdict<()> {
    if u_den <= 0 || v_den <= 0 {
        return CertVerdict::Reject;
    }
    let Some(lhs) = u_num.checked_mul(v_den) else {
        return CertVerdict::Overflow;
    };
    let Some(rhs) = v_num.checked_mul(u_den) else {
        return CertVerdict::Overflow;
    };
    if lhs >= rhs {
        return CertVerdict::Reject;
    }
    let mu = match eval_cleared_modulus(modulus, u_num, u_den) {
        CertVerdict::Accept(val) => val,
        CertVerdict::Reject => return CertVerdict::Reject,
        CertVerdict::Overflow => return CertVerdict::Overflow,
    };
    let mv = match eval_cleared_modulus(modulus, v_num, v_den) {
        CertVerdict::Accept(val) => val,
        CertVerdict::Reject => return CertVerdict::Reject,
        CertVerdict::Overflow => return CertVerdict::Overflow,
    };
    if mu <= 0 && mv >= 0 {
        CertVerdict::Accept(())
    } else {
        CertVerdict::Reject
    }
}

/// Verifies a strict sign-change bracket `[u_num/u_den, v_num/v_den]` for a
/// monic modulus `m`, supporting BOTH upward sign changes (`m(u) < 0 < m(v)`,
/// returning `Accept(1)`) and downward sign changes (`m(u) > 0 > m(v)`,
/// returning `Accept(-1)`), fixing the single-orientation bracket trap.
///
/// Acceptance certifies a strict endpoint sign change (hence at least one
/// odd-multiplicity real root in `(u, v)` by IVT); it does not by itself certify
/// simplicity (multiplicity 1) or root uniqueness (for example, `m(T) = T^3` on
/// `[-1, 1]` returns `Accept(1)`).
#[must_use]
pub const fn verify_sign_change_root_bracket(
    modulus: &QuotientModulus,
    u_num: i128,
    u_den: i128,
    v_num: i128,
    v_den: i128,
) -> CertVerdict<i8> {
    if u_den <= 0 || v_den <= 0 {
        return CertVerdict::Reject;
    }
    let Some(lhs) = u_num.checked_mul(v_den) else {
        return CertVerdict::Overflow;
    };
    let Some(rhs) = v_num.checked_mul(u_den) else {
        return CertVerdict::Overflow;
    };
    if lhs >= rhs {
        return CertVerdict::Reject;
    }
    let mu = match eval_cleared_modulus(modulus, u_num, u_den) {
        CertVerdict::Accept(val) => val,
        CertVerdict::Reject => return CertVerdict::Reject,
        CertVerdict::Overflow => return CertVerdict::Overflow,
    };
    let mv = match eval_cleared_modulus(modulus, v_num, v_den) {
        CertVerdict::Accept(val) => val,
        CertVerdict::Reject => return CertVerdict::Reject,
        CertVerdict::Overflow => return CertVerdict::Overflow,
    };
    if mu < 0 && mv > 0 {
        CertVerdict::Accept(1)
    } else if mu > 0 && mv < 0 {
        CertVerdict::Accept(-1)
    } else {
        CertVerdict::Reject
    }
}

#[inline(never)]
const fn poly_mul_slot_deg4(
    a: &[i128; 5],
    b: &[i128; 5],
    i: usize,
    j: usize,
    out: &mut [i128; 9],
) -> bool {
    let Some(prod) = a[i].checked_mul(b[j]) else {
        return false;
    };
    let Some(next) = out[i + j].checked_add(prod) else {
        return false;
    };
    out[i + j] = next;
    true
}

#[inline(never)]
const fn poly_mul_row_deg4(a: &[i128; 5], b: &[i128; 5], i: usize, out: &mut [i128; 9]) -> bool {
    poly_mul_slot_deg4(a, b, i, 0, out)
        && poly_mul_slot_deg4(a, b, i, 1, out)
        && poly_mul_slot_deg4(a, b, i, 2, out)
        && poly_mul_slot_deg4(a, b, i, 3, out)
        && poly_mul_slot_deg4(a, b, i, 4, out)
}

#[inline(never)]
const fn poly_mul_deg4(a: &[i128; 5], b: &[i128; 5]) -> Option<[i128; 9]> {
    let mut out = [0i128; 9];
    if !poly_mul_row_deg4(a, b, 0, &mut out)
        || !poly_mul_row_deg4(a, b, 1, &mut out)
        || !poly_mul_row_deg4(a, b, 2, &mut out)
        || !poly_mul_row_deg4(a, b, 3, &mut out)
        || !poly_mul_row_deg4(a, b, 4, &mut out)
    {
        return None;
    }
    Some(out)
}

#[inline(never)]
const fn poly_eq_9_with_5(prod: &[i128; 9], target: &[i128; 5]) -> bool {
    prod[0] == target[0]
        && prod[1] == target[1]
        && prod[2] == target[2]
        && prod[3] == target[3]
        && prod[4] == target[4]
        && prod[5] == 0
        && prod[6] == 0
        && prod[7] == 0
        && prod[8] == 0
}

/// Constructs the canonical formal derivative `m'(T)` (degree `k - 1 < k`) of a
/// monic modulus `m(T)` of degree `k in 1..=4`, along with its negation `-m'(T)`.
#[inline(never)]
const fn modulus_derivative_elems(modulus: &QuotientModulus) -> Option<(QuotElem, QuotElem)> {
    let k = modulus.degree;
    let mut d = [0i128; 4];
    let mut nd = [0i128; 4];
    let mut i = 1usize;
    let mut overflow = false;
    while i <= k && !overflow {
        if let Some(prod) = modulus.coeffs[i].checked_mul(i as i128) {
            if let Some(neg_prod) = 0i128.checked_sub(prod) {
                d[i - 1] = prod;
                nd[i - 1] = neg_prod;
            } else {
                overflow = true;
            }
        } else {
            overflow = true;
        }
        i += 1;
    }
    if overflow { None } else { Some((d, nd)) }
}

/// Verifies an unconditionally sound Format-A common-factor zero witness
/// `p(alpha) == 0` for the unique real root `alpha` of `modulus` in
/// `bracket = [lo/den, hi/den]`:
///
/// 1. `factor` is a monic polynomial of degree `1 <= deg(factor) <= deg(modulus)`.
/// 2. Exact polynomial divisibility `modulus == factor * m_quot` and
///    `poly == factor * p_quot` hold in `Z[T]` (division-free, zero GCD).
/// 3. `modulus` is strictly monotone on `bracket` (certified via cleared Horner
///    interval positivity of either `m'(T)` or `-m'(T)` on `bracket`), which
///    guarantees `modulus` has at most one real root in `bracket`.
/// 4. `factor` has a strict sign-change root in `bracket` (upward or downward),
///    which therefore coincides with the unique root `alpha` of `modulus` in
///    `bracket`, yielding `poly(alpha) = factor(alpha) * p_quot(alpha) = 0`.
///
/// Replaces the unsound bare Bezout witness `u * p + v * m == g`, which fails on
/// `m = T, p = 1, u = T, v = 0, g = T` at `alpha = 0`.
#[must_use]
pub const fn verify_common_factor_zero(
    modulus: &QuotientModulus,
    factor: &QuotientModulus,
    poly: QuotElem,
    m_quot: [i128; 5],
    p_quot: [i128; 5],
    bracket: RootBracket,
) -> CertVerdict<()> {
    if factor.degree > modulus.degree
        || bracket.den <= 0
        || bracket.lo >= bracket.hi
        || !is_canonical_elem(modulus.degree, poly)
    {
        return CertVerdict::Reject;
    }
    let Some(m_prod) = poly_mul_deg4(&factor.coeffs, &m_quot) else {
        return CertVerdict::Overflow;
    };
    if !poly_eq_9_with_5(&m_prod, &modulus.coeffs) {
        return CertVerdict::Reject;
    }
    let poly5 = [poly[0], poly[1], poly[2], poly[3], 0];
    let Some(p_prod) = poly_mul_deg4(&factor.coeffs, &p_quot) else {
        return CertVerdict::Overflow;
    };
    if !poly_eq_9_with_5(&p_prod, &poly5) {
        return CertVerdict::Reject;
    }
    let Some((deriv, neg_deriv)) = modulus_derivative_elems(modulus) else {
        return CertVerdict::Overflow;
    };
    let pos_monotone = match eval_horner_interval_pos(modulus, bracket, deriv) {
        CertVerdict::Accept(ok) => ok,
        CertVerdict::Reject => return CertVerdict::Reject,
        CertVerdict::Overflow => return CertVerdict::Overflow,
    };
    let neg_monotone = if pos_monotone {
        false
    } else {
        match eval_horner_interval_pos(modulus, bracket, neg_deriv) {
            CertVerdict::Accept(ok) => ok,
            CertVerdict::Reject => return CertVerdict::Reject,
            CertVerdict::Overflow => return CertVerdict::Overflow,
        }
    };
    if !pos_monotone && !neg_monotone {
        return CertVerdict::Reject;
    }
    match verify_sign_change_root_bracket(factor, bracket.lo, bracket.den, bracket.hi, bracket.den)
    {
        CertVerdict::Accept(_) => CertVerdict::Accept(()),
        CertVerdict::Reject => CertVerdict::Reject,
        CertVerdict::Overflow => CertVerdict::Overflow,
    }
}

/// Exact integer 2x2 PSD check for symmetric `[[a, b], [b, c]]`.
///
/// Enforces both diagonals `a >= 0` and `c >= 0`, short-circuits zero diagonals
/// (`a == 0 || c == 0 => b == 0`) to avoid spurious overflow on singular blocks,
/// and checks `a * c >= b * b`.
#[must_use]
pub const fn psd2_i128(a: i128, b: i128, c: i128) -> CertVerdict<()> {
    if a < 0 || c < 0 {
        return CertVerdict::Reject;
    }
    if a == 0 || c == 0 {
        if b == 0 {
            return CertVerdict::Accept(());
        }
        return CertVerdict::Reject;
    }
    let Some(diag) = a.checked_mul(c) else {
        return CertVerdict::Overflow;
    };
    let Some(off_sq) = b.checked_mul(b) else {
        return CertVerdict::Overflow;
    };
    if diag >= off_sq {
        CertVerdict::Accept(())
    } else {
        CertVerdict::Reject
    }
}

/// Unrolled exact 3x3 determinant over row-major `[i128; 9]`.
///
/// Evaluates the 6 signed triple products directly (matching Lean's
/// `Matrix.det_fin_three` term-for-term). Fits `i128` for all entries with
/// `|a_ij| < 2^41` (sharp intermediate partial-sum bound `5 C^3`).
#[must_use]
pub const fn det3_i128(a: &[i128; 9]) -> CertVerdict<i128> {
    let Some(t0) = checked_mul3(a[0], a[4], a[8]) else {
        return CertVerdict::Overflow;
    };
    let Some(t1) = checked_mul3(a[1], a[5], a[6]) else {
        return CertVerdict::Overflow;
    };
    let Some(t2) = checked_mul3(a[2], a[3], a[7]) else {
        return CertVerdict::Overflow;
    };
    let Some(t3) = checked_mul3(a[2], a[4], a[6]) else {
        return CertVerdict::Overflow;
    };
    let Some(t4) = checked_mul3(a[0], a[5], a[7]) else {
        return CertVerdict::Overflow;
    };
    let Some(t5) = checked_mul3(a[1], a[3], a[8]) else {
        return CertVerdict::Overflow;
    };
    let Some(s1) = t0.checked_add(t1) else {
        return CertVerdict::Overflow;
    };
    let Some(s2) = s1.checked_add(t2) else {
        return CertVerdict::Overflow;
    };
    let Some(s3) = s2.checked_sub(t3) else {
        return CertVerdict::Overflow;
    };
    let Some(s4) = s3.checked_sub(t4) else {
        return CertVerdict::Overflow;
    };
    let Some(det) = s4.checked_sub(t5) else {
        return CertVerdict::Overflow;
    };
    CertVerdict::Accept(det)
}

const fn checked_mul3(x: i128, y: i128, z: i128) -> Option<i128> {
    let Some(xy) = x.checked_mul(y) else {
        return None;
    };
    xy.checked_mul(z)
}

const fn dot4_row_col(b: &[i128; 16], q: &[i128; 16], row: usize, col: usize) -> Option<i128> {
    let base = row * 4;
    let Some(p0) = b[base].checked_mul(q[col]) else {
        return None;
    };
    let Some(p1) = b[base + 1].checked_mul(q[4 + col]) else {
        return None;
    };
    let Some(p2) = b[base + 2].checked_mul(q[8 + col]) else {
        return None;
    };
    let Some(p3) = b[base + 3].checked_mul(q[12 + col]) else {
        return None;
    };
    let Some(s01) = p0.checked_add(p1) else {
        return None;
    };
    let Some(s012) = s01.checked_add(p2) else {
        return None;
    };
    s012.checked_add(p3)
}

const fn dot4_col_col(q: &[i128; 16], bq: &[i128; 16], col_a: usize, col_b: usize) -> Option<i128> {
    let Some(p0) = q[col_a].checked_mul(bq[col_b]) else {
        return None;
    };
    let Some(p1) = q[4 + col_a].checked_mul(bq[4 + col_b]) else {
        return None;
    };
    let Some(p2) = q[8 + col_a].checked_mul(bq[8 + col_b]) else {
        return None;
    };
    let Some(p3) = q[12 + col_a].checked_mul(bq[12 + col_b]) else {
        return None;
    };
    let Some(s01) = p0.checked_add(p1) else {
        return None;
    };
    let Some(s012) = s01.checked_add(p2) else {
        return None;
    };
    s012.checked_add(p3)
}

const fn mul_4x4(b: &[i128; 16], q: &[i128; 16]) -> Option<[i128; 16]> {
    let mut bq = [0i128; 16];
    let mut idx = 0;
    while idx < 16 {
        let Some(val) = dot4_row_col(b, q, idx / 4, idx % 4) else {
            return None;
        };
        bq[idx] = val;
        idx += 1;
    }
    Some(bq)
}

const fn check_qtbq_scaled(
    q: &[i128; 16],
    bq: &[i128; 16],
    a: &[i128; 16],
    scale: i128,
) -> CertVerdict<()> {
    let mut pos = 0;
    while pos < 16 {
        let Some(lhs) = dot4_col_col(q, bq, pos / 4, pos % 4) else {
            return CertVerdict::Overflow;
        };
        let Some(rhs) = scale.checked_mul(a[pos]) else {
            return CertVerdict::Overflow;
        };
        if lhs != rhs {
            return CertVerdict::Reject;
        }
        pos += 1;
    }
    CertVerdict::Accept(())
}

/// Verifies the 4x4 integer congruence compression identity `Q^T B Q == scale * A`
/// with strict `scale > 0` (row-major 4x4 matrices).
///
/// Used to escape proper-principal-minor congruence obstructions without
/// computing matrix inverses: `B >= 0` implies `Q^T B Q = scale * A >= 0`, hence
/// `A >= 0`.
#[must_use]
pub const fn verify_compression_4x4(
    q: &[i128; 16],
    b: &[i128; 16],
    a: &[i128; 16],
    scale: i128,
) -> CertVerdict<()> {
    if scale <= 0 {
        return CertVerdict::Reject;
    }
    let Some(bq) = mul_4x4(b, q) else {
        return CertVerdict::Overflow;
    };
    check_qtbq_scaled(q, &bq, a, scale)
}

const fn ldl_entry_4x4(l: &[i128; 16], d: &[i128; 4], row: usize, col: usize) -> Option<i128> {
    let rb = row * 4;
    let cb = col * 4;
    let Some(t0) = checked_mul3(l[rb], d[0], l[cb]) else {
        return None;
    };
    let Some(t1) = checked_mul3(l[rb + 1], d[1], l[cb + 1]) else {
        return None;
    };
    let Some(t2) = checked_mul3(l[rb + 2], d[2], l[cb + 2]) else {
        return None;
    };
    let Some(t3) = checked_mul3(l[rb + 3], d[3], l[cb + 3]) else {
        return None;
    };
    let Some(s01) = t0.checked_add(t1) else {
        return None;
    };
    let Some(s012) = s01.checked_add(t2) else {
        return None;
    };
    s012.checked_add(t3)
}

/// Verifies a cleared-denominator 4x4 `L D L^T` PSD witness:
/// `scale > 0`, `d[k] >= 0`, and `L * diag(d) * L^T == scale * A` (row-major).
///
/// Directly certifies symmetric positive semidefiniteness of `A` over every
/// ordered field with zero divisions or square roots.
#[must_use]
pub const fn verify_ldl_psd_4x4(
    a: &[i128; 16],
    l: &[i128; 16],
    d: &[i128; 4],
    scale: i128,
) -> CertVerdict<()> {
    if scale <= 0 || d[0] < 0 || d[1] < 0 || d[2] < 0 || d[3] < 0 {
        return CertVerdict::Reject;
    }
    let mut pos = 0;
    while pos < 16 {
        let Some(lhs) = ldl_entry_4x4(l, d, pos / 4, pos % 4) else {
            return CertVerdict::Overflow;
        };
        let Some(rhs) = scale.checked_mul(a[pos]) else {
            return CertVerdict::Overflow;
        };
        if lhs != rhs {
            return CertVerdict::Reject;
        }
        pos += 1;
    }
    CertVerdict::Accept(())
}

/// Computes the exact matrix trace pairing `tr(S * A) = sum_{i,j} S_{ij} A_{ji}`
/// for two row-major 4x4 integer matrices (distinct from `tr(S^T * A)` when `S` is nonsymmetric).
#[must_use]
pub const fn verify_trace_pairing_4x4(s: &[i128; 16], a: &[i128; 16]) -> CertVerdict<i128> {
    let mut sum = 0i128;
    let mut pos = 0;
    while pos < 16 {
        let row = pos / 4;
        let col = pos % 4;
        let Some(prod) = s[row * 4 + col].checked_mul(a[col * 4 + row]) else {
            return CertVerdict::Overflow;
        };
        let Some(next) = sum.checked_add(prod) else {
            return CertVerdict::Overflow;
        };
        sum = next;
        pos += 1;
    }
    CertVerdict::Accept(sum)
}

/// Validated tight division-free Bareiss clearing data for a rank-`r` PSD matrix
/// (`1 <= r <= 4`) with positive leading principal pivots `p_1, ..., p_r > 0`.
///
/// Uses `scale = prod_{j=1}^r p_j` and
/// `weights[t - 1] = prod_{1 <= j <= r, j != t - 1, t} p_j` for `1 <= t <= r`
/// (with `p_0 = 1`), cutting clearing degree from `r^2` to `r(r+1)/2` with zero
/// division or GCD computation while satisfying `weights[t - 1] * p_{t-1} * p_t == scale`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BareissTightClearing {
    /// Active PSD rank (`1..=4`).
    pub rank: usize,
    /// Positive cleared common scale `prod_{j=1}^rank p_j` (`pivots[0..rank]`).
    pub scale: i128,
    /// Positive tight weights (`0` for slots `>= rank`).
    pub weights: [i128; 4],
}

const fn min_i128(a: i128, b: i128) -> i128 {
    if a <= b { a } else { b }
}

const fn max_i128(a: i128, b: i128) -> i128 {
    if a >= b { a } else { b }
}

const fn quot_elem_eq(a: QuotElem, b: QuotElem) -> bool {
    a[0] == b[0] && a[1] == b[1] && a[2] == b[2] && a[3] == b[3]
}

const fn quot_elem_is_zero(a: QuotElem) -> bool {
    a[0] == 0 && a[1] == 0 && a[2] == 0 && a[3] == 0
}

/// Closed rational root bracket `[lo / den, hi / den]` (`den > 0`, `lo <= hi`,
/// permitting exact rational point roots `lo == hi`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct RootBracket {
    /// Numerator of lower endpoint.
    pub lo: i128,
    /// Numerator of upper endpoint (`lo <= hi`).
    pub hi: i128,
    /// Strict positive shared denominator (`den > 0`).
    pub den: i128,
}

const fn bareiss_factor(rank: usize, pivots: [i128; 4], t: usize, idx: usize) -> i128 {
    if idx >= rank || idx == t || (t > 0 && idx + 1 == t) {
        1
    } else {
        pivots[idx]
    }
}

const fn bareiss_tight_weight(rank: usize, pivots: [i128; 4], t: usize) -> Option<i128> {
    let f0 = bareiss_factor(rank, pivots, t, 0);
    let f1 = bareiss_factor(rank, pivots, t, 1);
    let f2 = bareiss_factor(rank, pivots, t, 2);
    let f3 = bareiss_factor(rank, pivots, t, 3);
    let Some(p01) = f0.checked_mul(f1) else {
        return None;
    };
    let Some(p012) = p01.checked_mul(f2) else {
        return None;
    };
    p012.checked_mul(f3)
}

const fn bareiss_slot_valid(rank: usize, pivots: [i128; 4], idx: usize) -> bool {
    if idx < rank {
        pivots[idx] > 0
    } else {
        pivots[idx] == 0
    }
}

const fn bareiss_check_slot(
    rank: usize,
    pivots: [i128; 4],
    scale: i128,
    t: usize,
) -> CertVerdict<i128> {
    if t >= rank {
        return CertVerdict::Accept(0);
    }
    let Some(w) = bareiss_tight_weight(rank, pivots, t) else {
        return CertVerdict::Overflow;
    };
    let prev = if t == 0 { 1 } else { pivots[t - 1] };
    let Some(delta) = prev.checked_mul(pivots[t]) else {
        return CertVerdict::Overflow;
    };
    let Some(check) = w.checked_mul(delta) else {
        return CertVerdict::Overflow;
    };
    if check != scale {
        return CertVerdict::Reject;
    }
    CertVerdict::Accept(w)
}

/// Computes and verifies tight division-free Bareiss clearing weights for
/// positive leading principal pivots `pivots[0..rank] > 0` (`1 <= rank <= 4`,
/// trailing slots `>= rank` must be `0`).
///
/// Structural checks (`rank` range, pivot positivity, zero padding) run strictly
/// before checked multiplications so invalid inputs return `Reject` rather than
/// `Overflow`.
#[must_use]
pub const fn verify_bareiss_tight_clearing(
    rank: usize,
    pivots: [i128; 4],
) -> CertVerdict<BareissTightClearing> {
    if rank == 0
        || rank > 4
        || !bareiss_slot_valid(rank, pivots, 0)
        || !bareiss_slot_valid(rank, pivots, 1)
        || !bareiss_slot_valid(rank, pivots, 2)
        || !bareiss_slot_valid(rank, pivots, 3)
    {
        return CertVerdict::Reject;
    }

    let p0 = pivots[0];
    let p1 = if rank > 1 { pivots[1] } else { 1 };
    let p2 = if rank > 2 { pivots[2] } else { 1 };
    let p3 = if rank > 3 { pivots[3] } else { 1 };
    let Some(s01) = p0.checked_mul(p1) else {
        return CertVerdict::Overflow;
    };
    let Some(s012) = s01.checked_mul(p2) else {
        return CertVerdict::Overflow;
    };
    let Some(scale) = s012.checked_mul(p3) else {
        return CertVerdict::Overflow;
    };

    let w0 = match bareiss_check_slot(rank, pivots, scale, 0) {
        CertVerdict::Accept(w) => w,
        CertVerdict::Reject => return CertVerdict::Reject,
        CertVerdict::Overflow => return CertVerdict::Overflow,
    };
    let w1 = match bareiss_check_slot(rank, pivots, scale, 1) {
        CertVerdict::Accept(w) => w,
        CertVerdict::Reject => return CertVerdict::Reject,
        CertVerdict::Overflow => return CertVerdict::Overflow,
    };
    let w2 = match bareiss_check_slot(rank, pivots, scale, 2) {
        CertVerdict::Accept(w) => w,
        CertVerdict::Reject => return CertVerdict::Reject,
        CertVerdict::Overflow => return CertVerdict::Overflow,
    };
    let w3 = match bareiss_check_slot(rank, pivots, scale, 3) {
        CertVerdict::Accept(w) => w,
        CertVerdict::Reject => return CertVerdict::Reject,
        CertVerdict::Overflow => return CertVerdict::Overflow,
    };

    CertVerdict::Accept(BareissTightClearing {
        rank,
        scale,
        weights: [w0, w1, w2, w3],
    })
}

const fn horner_step(
    iv_lo: i128,
    iv_hi: i128,
    den_pow: i128,
    bracket: RootBracket,
    coeff: i128,
) -> Option<(i128, i128, i128)> {
    let Some(p00) = iv_lo.checked_mul(bracket.lo) else {
        return None;
    };
    let Some(p01) = iv_lo.checked_mul(bracket.hi) else {
        return None;
    };
    let Some(p10) = iv_hi.checked_mul(bracket.lo) else {
        return None;
    };
    let Some(p11) = iv_hi.checked_mul(bracket.hi) else {
        return None;
    };
    let next_lo = min_i128(min_i128(p00, p01), min_i128(p10, p11));
    let next_hi = max_i128(max_i128(p00, p01), max_i128(p10, p11));
    let Some(next_den) = den_pow.checked_mul(bracket.den) else {
        return None;
    };
    let Some(term) = coeff.checked_mul(next_den) else {
        return None;
    };
    let Some(sum_lo) = next_lo.checked_add(term) else {
        return None;
    };
    let Some(sum_hi) = next_hi.checked_add(term) else {
        return None;
    };
    Some((sum_lo, sum_hi, next_den))
}

#[inline(never)]
const fn eval_horner_interval_bounds(
    modulus: &QuotientModulus,
    bracket: RootBracket,
    elem: QuotElem,
) -> CertVerdict<(i128, i128)> {
    let k = modulus.degree;
    if bracket.den <= 0 || bracket.lo > bracket.hi || !is_canonical_elem(k, elem) {
        return CertVerdict::Reject;
    }
    let mut iv_lo = elem[k - 1];
    let mut iv_hi = elem[k - 1];
    let mut den_pow = 1i128;
    let mut idx = k - 1;
    let mut overflow = false;
    while idx > 0 && !overflow {
        idx -= 1;
        if let Some((nlo, nhi, nden)) = horner_step(iv_lo, iv_hi, den_pow, bracket, elem[idx]) {
            iv_lo = nlo;
            iv_hi = nhi;
            den_pow = nden;
        } else {
            overflow = true;
        }
    }
    if overflow {
        CertVerdict::Overflow
    } else {
        CertVerdict::Accept((iv_lo, iv_hi))
    }
}

/// Evaluates an exact cleared Horner interval lower bound for `elem(alpha)` over
/// `alpha in [bracket.lo / bracket.den, bracket.hi / bracket.den]`.
///
/// Returns `Accept(true)` only when the cleared lower bound `den^(deg - 1) * elem(alpha)`
/// is strictly positive across the entire closed bracket; `Accept(false)` means the
/// interval enclosure cannot certify strict positivity.
#[must_use]
#[inline(never)]
pub const fn eval_horner_interval_pos(
    modulus: &QuotientModulus,
    bracket: RootBracket,
    elem: QuotElem,
) -> CertVerdict<bool> {
    match eval_horner_interval_bounds(modulus, bracket, elem) {
        CertVerdict::Accept((iv_lo, _)) => CertVerdict::Accept(iv_lo > 0),
        CertVerdict::Reject => CertVerdict::Reject,
        CertVerdict::Overflow => CertVerdict::Overflow,
    }
}

#[inline(never)]
const fn eval_horner_interval_neg(
    modulus: &QuotientModulus,
    bracket: RootBracket,
    elem: QuotElem,
) -> CertVerdict<bool> {
    match eval_horner_interval_bounds(modulus, bracket, elem) {
        CertVerdict::Accept((_, iv_hi)) => CertVerdict::Accept(iv_hi < 0),
        CertVerdict::Reject => CertVerdict::Reject,
        CertVerdict::Overflow => CertVerdict::Overflow,
    }
}

const fn domain_ldl_term_4x4(
    modulus: &QuotientModulus,
    lik: QuotElem,
    dk: QuotElem,
    ljk: QuotElem,
) -> CertVerdict<QuotElem> {
    let ld = match quotient_mul(modulus, lik, dk) {
        CertVerdict::Accept(v) => v,
        CertVerdict::Reject => return CertVerdict::Reject,
        CertVerdict::Overflow => return CertVerdict::Overflow,
    };
    quotient_mul(modulus, ld, ljk)
}

#[inline(never)]
const fn domain_ldl_entry_4x4(
    modulus: &QuotientModulus,
    l: &[QuotElem; 16],
    d: &[QuotElem; 4],
    row: usize,
    col: usize,
) -> CertVerdict<QuotElem> {
    let mut acc = [0i128; 4];
    let mut k = 0;
    let mut status = 0u8;
    while k < 4 && status == 0 {
        match domain_ldl_term_4x4(modulus, l[row * 4 + k], d[k], l[col * 4 + k]) {
            CertVerdict::Accept(term) => match quotient_add(modulus, acc, term) {
                CertVerdict::Accept(next) => acc = next,
                CertVerdict::Reject => status = 1,
                CertVerdict::Overflow => status = 2,
            },
            CertVerdict::Reject => status = 1,
            CertVerdict::Overflow => status = 2,
        }
        k += 1;
    }
    if status == 1 {
        CertVerdict::Reject
    } else if status == 2 {
        CertVerdict::Overflow
    } else {
        CertVerdict::Accept(acc)
    }
}

#[inline(never)]
const fn check_domain_matrices_canonical(
    deg: usize,
    b: &[QuotElem; 16],
    l: &[QuotElem; 16],
) -> bool {
    let mut pos = 0;
    let mut ok = true;
    while pos < 16 && ok {
        let row = pos / 4;
        let col = pos % 4;
        if !is_canonical_elem(deg, b[pos])
            || !is_canonical_elem(deg, l[pos])
            || (row < col && !quot_elem_eq(b[pos], b[col * 4 + row]))
        {
            ok = false;
        }
        pos += 1;
    }
    ok
}

const fn check_domain_diag_slot(
    modulus: &QuotientModulus,
    bracket: RootBracket,
    elem: QuotElem,
) -> CertVerdict<()> {
    if quot_elem_is_zero(elem) {
        return CertVerdict::Accept(());
    }
    match eval_horner_interval_pos(modulus, bracket, elem) {
        CertVerdict::Accept(true) => CertVerdict::Accept(()),
        CertVerdict::Accept(false) | CertVerdict::Reject => CertVerdict::Reject,
        CertVerdict::Overflow => CertVerdict::Overflow,
    }
}

#[inline(never)]
const fn check_domain_diag_nonneg(
    modulus: &QuotientModulus,
    bracket: RootBracket,
    d: &[QuotElem; 4],
) -> CertVerdict<()> {
    match check_domain_diag_slot(modulus, bracket, d[0]) {
        CertVerdict::Accept(()) => {}
        CertVerdict::Reject => return CertVerdict::Reject,
        CertVerdict::Overflow => return CertVerdict::Overflow,
    }
    match check_domain_diag_slot(modulus, bracket, d[1]) {
        CertVerdict::Accept(()) => {}
        CertVerdict::Reject => return CertVerdict::Reject,
        CertVerdict::Overflow => return CertVerdict::Overflow,
    }
    match check_domain_diag_slot(modulus, bracket, d[2]) {
        CertVerdict::Accept(()) => {}
        CertVerdict::Reject => return CertVerdict::Reject,
        CertVerdict::Overflow => return CertVerdict::Overflow,
    }
    check_domain_diag_slot(modulus, bracket, d[3])
}

const fn check_domain_ldl_slot(
    modulus: &QuotientModulus,
    b: &[QuotElem; 16],
    l: &[QuotElem; 16],
    d: &[QuotElem; 4],
    scale: QuotElem,
    idx: usize,
) -> CertVerdict<()> {
    let row = idx / 4;
    let col = idx % 4;
    let lhs = match domain_ldl_entry_4x4(modulus, l, d, row, col) {
        CertVerdict::Accept(v) => v,
        CertVerdict::Reject => return CertVerdict::Reject,
        CertVerdict::Overflow => return CertVerdict::Overflow,
    };
    let rhs = match quotient_mul(modulus, scale, b[idx]) {
        CertVerdict::Accept(v) => v,
        CertVerdict::Reject => return CertVerdict::Reject,
        CertVerdict::Overflow => return CertVerdict::Overflow,
    };
    if quot_elem_eq(lhs, rhs) {
        CertVerdict::Accept(())
    } else {
        CertVerdict::Reject
    }
}

#[inline(never)]
const fn check_domain_ldl_entries(
    modulus: &QuotientModulus,
    b: &[QuotElem; 16],
    l: &[QuotElem; 16],
    d: &[QuotElem; 4],
    scale: QuotElem,
) -> CertVerdict<()> {
    let mut idx = 0;
    let mut status = 0u8;
    while idx < 16 && status == 0 {
        match check_domain_ldl_slot(modulus, b, l, d, scale, idx) {
            CertVerdict::Accept(()) => {}
            CertVerdict::Reject => status = 1,
            CertVerdict::Overflow => status = 2,
        }
        idx += 1;
    }
    if status == 1 {
        CertVerdict::Reject
    } else if status == 2 {
        CertVerdict::Overflow
    } else {
        CertVerdict::Accept(())
    }
}

/// Verifies a scaled 4x4 `L D L^T` PSD witness over the ordered-root quotient
/// ring `Z[T]/(m(T))`: `scale(alpha) > 0`, each `d_k(alpha) >= 0` (either zero
/// element or strictly positive on `bracket`), `b` symmetric, and
/// `L * diag(d) * L^T == scale * b` identically in `Z[T]/(m(T))`.
///
/// Soundness (`b(alpha) >= 0` as a real symmetric matrix) is conditional on
/// caller preconditions that `alpha` is a real root of `m(T)` inside
/// `bracket`; irreducibility of `m` is not required for evaluation soundness
/// because evaluation at `alpha` is a ring homomorphism into `R`.
#[must_use]
pub const fn verify_domain_ldl_psd_4x4(
    modulus: &QuotientModulus,
    bracket: RootBracket,
    b: &[QuotElem; 16],
    l: &[QuotElem; 16],
    d: &[QuotElem; 4],
    scale: QuotElem,
) -> CertVerdict<()> {
    let deg = modulus.degree;
    if bracket.den <= 0
        || bracket.lo > bracket.hi
        || !is_canonical_elem(deg, scale)
        || !is_canonical_elem(deg, d[0])
        || !is_canonical_elem(deg, d[1])
        || !is_canonical_elem(deg, d[2])
        || !is_canonical_elem(deg, d[3])
        || !check_domain_matrices_canonical(deg, b, l)
    {
        return CertVerdict::Reject;
    }

    match eval_horner_interval_pos(modulus, bracket, scale) {
        CertVerdict::Accept(true) => {}
        CertVerdict::Accept(false) | CertVerdict::Reject => return CertVerdict::Reject,
        CertVerdict::Overflow => return CertVerdict::Overflow,
    }
    match check_domain_diag_nonneg(modulus, bracket, d) {
        CertVerdict::Accept(()) => {}
        CertVerdict::Reject => return CertVerdict::Reject,
        CertVerdict::Overflow => return CertVerdict::Overflow,
    }
    check_domain_ldl_entries(modulus, b, l, d, scale)
}

/// Computes the formal derivative `m'(T)` as a canonical `QuotElem` (degree `< k`)
/// without negating coefficients (avoiding spurious overflow on `i128::MIN`).
#[inline(never)]
const fn modulus_derivative_elem(modulus: &QuotientModulus) -> Option<QuotElem> {
    let mut d = [0i128; 4];
    let mut i = 1usize;
    let mut overflow = false;
    while i <= modulus.degree && !overflow {
        if let Some(c) = modulus.coeffs[i].checked_mul(i as i128) {
            d[i - 1] = c;
        } else {
            overflow = true;
        }
        i += 1;
    }
    if overflow { None } else { Some(d) }
}

/// Verifies a monotone isolated simple real root of `modulus` in `bracket`:
/// 1. `bracket.den > 0` and `bracket.lo < bracket.hi` (direct shared-denominator comparison,
///    avoiding redundant cross-multiplication overflow).
/// 2. `modulus` has opposite strict signs at `lo/den` and `hi/den` (`+1` upward, `-1` downward).
/// 3. The formal derivative `m'(T)` is strictly positive (for upward `+1`) or strictly negative
///    (for downward `-1`) across the entire closed bracket via cleared Horner interval bounds
///    without negating `m'`, guaranteeing a unique simple real root `alpha in (lo/den, hi/den)`.
#[inline(never)]
const fn verify_monotone_root_bracket(
    modulus: &QuotientModulus,
    bracket: RootBracket,
) -> CertVerdict<i8> {
    if bracket.den <= 0 || bracket.lo >= bracket.hi {
        return CertVerdict::Reject;
    }
    let mu = match eval_cleared_modulus(modulus, bracket.lo, bracket.den) {
        CertVerdict::Accept(val) => val,
        CertVerdict::Reject => return CertVerdict::Reject,
        CertVerdict::Overflow => return CertVerdict::Overflow,
    };
    let mv = match eval_cleared_modulus(modulus, bracket.hi, bracket.den) {
        CertVerdict::Accept(val) => val,
        CertVerdict::Reject => return CertVerdict::Reject,
        CertVerdict::Overflow => return CertVerdict::Overflow,
    };
    let dir: i8 = if mu < 0 && mv > 0 {
        1
    } else if mu > 0 && mv < 0 {
        -1
    } else {
        return CertVerdict::Reject;
    };
    let Some(deriv) = modulus_derivative_elem(modulus) else {
        return CertVerdict::Overflow;
    };
    let mono = if dir > 0 {
        eval_horner_interval_pos(modulus, bracket, deriv)
    } else {
        eval_horner_interval_neg(modulus, bracket, deriv)
    };
    match mono {
        CertVerdict::Accept(true) => CertVerdict::Accept(dir),
        CertVerdict::Accept(false) | CertVerdict::Reject => CertVerdict::Reject,
        CertVerdict::Overflow => CertVerdict::Overflow,
    }
}

/// Certificate for a 4x4 modular Bareiss `L D L^T` PSD factorization over
/// `Z[T]/(m(T))` at a monotone-isolated real root `alpha in bracket`:
/// `clearing * B == sum_{t < rank} weights[t] * columns[t] * columns[t]^T (mod m(T))`.
///
/// Supports `rank in 0..=4` (including `rank == 0` for the zero matrix), arbitrary
/// symmetric pivot permutation `perm`, and both upward (`m' > 0`) and downward
/// (`m' < 0`) simple-root brackets.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ModularBareissCert4 {
    /// Monic integer modulus `m(T)` of degree `1..=4`.
    pub modulus: QuotientModulus,
    /// Isolating rational bracket `[lo/den, hi/den]` containing a monotone simple root `alpha`.
    pub bracket: RootBracket,
    /// Certified matrix rank `0..=4`.
    pub rank: usize,
    /// Symmetric pivot-row permutation of `[0, 1, 2, 3]` (inactive slots after `rank` still complete the permutation).
    pub perm: [usize; 4],
    /// Symmetric 4x4 target matrix `B` in row-major order over `Z[T]/(m)`.
    pub matrix: [QuotElem; 16],
    /// Leading diagonal pivot representatives `p_0, ..., p_{rank-1}` (slots `>= rank` must be zero).
    /// After evaluation at the isolated root `alpha`, these act as the Bareiss pivots of `B(alpha)`.
    /// Positivity is certified via a conservative Horner interval lower bound strictly above `0`
    /// over the entire rational interval `[bracket.lo / bracket.den, bracket.hi / bracket.den]`;
    /// an inconclusive enclosure returns [`CertVerdict::Reject`] so callers can tighten `bracket`
    /// and retry. When `modulus` is reducible, a pivot or the clearing product may be a zero
    /// divisor in `Z[T]/(m)` while remaining strictly positive across `bracket`.
    pub pivots: [QuotElem; 4],
    /// Factor columns `columns[t][row]` representing the Bareiss columns after evaluation at `alpha`
    /// (`columns[t][perm[i]] == 0` for `i < t`, `columns[t][perm[t]] == pivots[t]`; columns `>= rank` must be zero).
    pub columns: [[QuotElem; 4]; 4],
}

/// Sealed witness returned by [`verify_modular_bareiss_ldl_4x4`] certifying that
/// `matrix(alpha)` is positive semidefinite of exact rank `rank` over any ordered
/// field containing the unique root `alpha` of `modulus` in `bracket`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct VerifiedModularBareiss4 {
    modulus: QuotientModulus,
    bracket: RootBracket,
    rank: usize,
    perm: [usize; 4],
    matrix: [QuotElem; 16],
    clearing: QuotElem,
    weights: [QuotElem; 4],
}

impl VerifiedModularBareiss4 {
    /// Verified monic modulus `m(T)`.
    #[must_use]
    pub const fn modulus(&self) -> QuotientModulus {
        self.modulus
    }

    /// Verified monotone-isolating bracket `[lo/den, hi/den]`.
    #[must_use]
    pub const fn bracket(&self) -> RootBracket {
        self.bracket
    }

    /// Certified exact rank `0..=4`.
    #[must_use]
    pub const fn rank(&self) -> usize {
        self.rank
    }

    /// Verified pivot permutation of `[0, 1, 2, 3]`.
    #[must_use]
    pub const fn perm(&self) -> [usize; 4] {
        self.perm
    }

    /// Verified symmetric 4x4 target matrix `B` in row-major order over `Z[T]/(m)`.
    #[must_use]
    pub const fn matrix(&self) -> &[QuotElem; 16] {
        &self.matrix
    }

    /// Clearing multiplier `c = prod_{t < rank} p_t` (`1` when `rank == 0`), certified strictly
    /// positive at the isolated root `alpha` (may be a zero divisor in `Z[T]/(m)` if `modulus` is reducible).
    #[must_use]
    pub const fn clearing(&self) -> QuotElem {
        self.clearing
    }

    /// Positive Bareiss weights `w_t = prod_{j < rank, j != t, j != t - 1} p_j` (zero for `t >= rank`).
    #[must_use]
    pub const fn weights(&self) -> [QuotElem; 4] {
        self.weights
    }
}

#[inline(never)]
const fn check_matrix_canonical_and_symm(degree: usize, m: &[QuotElem; 16]) -> bool {
    let mut pos = 0usize;
    let mut ok = true;
    while pos < 16 && ok {
        let row = pos / 4;
        let col = pos % 4;
        if !is_canonical_elem(degree, m[pos]) || !quot_elem_eq(m[pos], m[col * 4 + row]) {
            ok = false;
        }
        pos += 1;
    }
    ok
}

const fn is_perm4(perm: [usize; 4]) -> bool {
    let mut mask = 0u8;
    let mut i = 0usize;
    let mut ok = true;
    while i < 4 && ok {
        if perm[i] >= 4 {
            ok = false;
        } else {
            let bit = 1u8 << (perm[i] as u8);
            if (mask & bit) != 0 {
                ok = false;
            } else {
                mask |= bit;
            }
        }
        i += 1;
    }
    ok && mask == 0b1111
}

const fn quot_elem_is_nonpos_const(a: QuotElem) -> bool {
    a[1] == 0 && a[2] == 0 && a[3] == 0 && a[0] <= 0
}

#[inline(never)]
const fn validate_bareiss_col_structure(
    degree: usize,
    rank: usize,
    perm: [usize; 4],
    pivots: &[QuotElem; 4],
    columns: &[[QuotElem; 4]; 4],
    t: usize,
) -> bool {
    if t >= rank {
        return quot_elem_is_zero(pivots[t])
            && quot_elem_is_zero(columns[t][0])
            && quot_elem_is_zero(columns[t][1])
            && quot_elem_is_zero(columns[t][2])
            && quot_elem_is_zero(columns[t][3]);
    }
    if !is_canonical_elem(degree, pivots[t])
        || quot_elem_is_nonpos_const(pivots[t])
        || !is_canonical_elem(degree, columns[t][0])
        || !is_canonical_elem(degree, columns[t][1])
        || !is_canonical_elem(degree, columns[t][2])
        || !is_canonical_elem(degree, columns[t][3])
    {
        return false;
    }
    let mut i = 0usize;
    let mut ok = true;
    while i < t && ok {
        if !quot_elem_is_zero(columns[t][perm[i]]) {
            ok = false;
        }
        i += 1;
    }
    ok && quot_elem_eq(columns[t][perm[t]], pivots[t])
}

#[inline(never)]
const fn bareiss_weight_mod(
    modulus: &QuotientModulus,
    rank: usize,
    pivots: &[QuotElem; 4],
    t: usize,
) -> CertVerdict<QuotElem> {
    if t >= rank {
        return CertVerdict::Accept([0i128; 4]);
    }
    let mut acc = [1i128, 0, 0, 0];
    let mut j = 0usize;
    let mut status = 0u8;
    while j < rank && status == 0 {
        let skip = j == t || (t > 0 && j + 1 == t);
        if !skip {
            match quotient_mul(modulus, acc, pivots[j]) {
                CertVerdict::Accept(v) => acc = v,
                CertVerdict::Reject => status = 1,
                CertVerdict::Overflow => status = 2,
            }
        }
        j += 1;
    }
    if status == 1 {
        CertVerdict::Reject
    } else if status == 2 {
        CertVerdict::Overflow
    } else {
        CertVerdict::Accept(acc)
    }
}

#[inline(never)]
const fn bareiss_rhs_entry_mod(
    modulus: &QuotientModulus,
    rank: usize,
    weights: &[QuotElem; 4],
    columns: &[[QuotElem; 4]; 4],
    row: usize,
    col: usize,
) -> CertVerdict<QuotElem> {
    let mut acc = [0i128; 4];
    let mut t = 0usize;
    let mut status = 0u8;
    while t < rank && status == 0 {
        let wc = match quotient_mul(modulus, weights[t], columns[t][row]) {
            CertVerdict::Accept(v) => v,
            CertVerdict::Reject => {
                status = 1;
                [0i128; 4]
            }
            CertVerdict::Overflow => {
                status = 2;
                [0i128; 4]
            }
        };
        if status == 0 {
            let term = match quotient_mul(modulus, wc, columns[t][col]) {
                CertVerdict::Accept(v) => v,
                CertVerdict::Reject => {
                    status = 1;
                    [0i128; 4]
                }
                CertVerdict::Overflow => {
                    status = 2;
                    [0i128; 4]
                }
            };
            if status == 0 {
                match quotient_add(modulus, acc, term) {
                    CertVerdict::Accept(v) => acc = v,
                    CertVerdict::Reject => status = 1,
                    CertVerdict::Overflow => status = 2,
                }
            }
        }
        t += 1;
    }
    if status == 1 {
        CertVerdict::Reject
    } else if status == 2 {
        CertVerdict::Overflow
    } else {
        CertVerdict::Accept(acc)
    }
}

#[inline(never)]
const fn check_bareiss_mod_slot(
    modulus: &QuotientModulus,
    rank: usize,
    matrix: &[QuotElem; 16],
    clearing: QuotElem,
    weights: &[QuotElem; 4],
    columns: &[[QuotElem; 4]; 4],
    idx: usize,
) -> CertVerdict<()> {
    let row = idx / 4;
    let col = idx % 4;
    let lhs = match quotient_mul(modulus, clearing, matrix[idx]) {
        CertVerdict::Accept(v) => v,
        CertVerdict::Reject => return CertVerdict::Reject,
        CertVerdict::Overflow => return CertVerdict::Overflow,
    };
    let rhs = match bareiss_rhs_entry_mod(modulus, rank, weights, columns, row, col) {
        CertVerdict::Accept(v) => v,
        CertVerdict::Reject => return CertVerdict::Reject,
        CertVerdict::Overflow => return CertVerdict::Overflow,
    };
    if quot_elem_eq(lhs, rhs) {
        CertVerdict::Accept(())
    } else {
        CertVerdict::Reject
    }
}

/// Verifies a division-free 4x4 modular Bareiss `L D L^T` PSD certificate over
/// `Z[T]/(m(T))` at an isolated monotone root `alpha in bracket`.
///
/// Sign conditions (strict monotonicity of `m'` on `bracket` and strict positivity of every
/// active pivot `pivots[t]`) are certified via conservative Horner interval arithmetic over the
/// entire rational interval `[bracket.lo / bracket.den, bracket.hi / bracket.den]`. A certificate
/// that is positive at `alpha` (or even across the interval) whose Horner enclosure straddles `0`
/// returns [`CertVerdict::Reject`]; callers should refine `bracket` and retry.
///
/// Fixes all four gaps found in the reference `checked_modular.cpp`:
/// 1. Supports `rank == 0` (certifying the zero matrix).
/// 2. Supports arbitrary symmetric pivot permutation `perm` (certifying e.g.
///    `diag(0, 1, 1, 1)` with `perm = [1, 2, 3, 0]`).
/// 3. Accepts both upward (`m' > 0`) and downward (`m' < 0`) simple-root brackets.
/// 4. Enforces structural rejection (`Reject`) strictly before arithmetic `Overflow`,
///    with flat single-level loops suitable for dual-profile Aeneas/Charon extraction.
#[must_use]
pub const fn verify_modular_bareiss_ldl_4x4(
    cert: &ModularBareissCert4,
) -> CertVerdict<VerifiedModularBareiss4> {
    let d = cert.modulus.degree;
    if cert.rank > 4
        || cert.bracket.den <= 0
        || cert.bracket.lo >= cert.bracket.hi
        || !is_perm4(cert.perm)
        || !check_matrix_canonical_and_symm(d, &cert.matrix)
        || (cert.rank == 0 && !matrix4_is_zero(&cert.matrix))
        || !validate_bareiss_col_structure(d, cert.rank, cert.perm, &cert.pivots, &cert.columns, 0)
        || !validate_bareiss_col_structure(d, cert.rank, cert.perm, &cert.pivots, &cert.columns, 1)
        || !validate_bareiss_col_structure(d, cert.rank, cert.perm, &cert.pivots, &cert.columns, 2)
        || !validate_bareiss_col_structure(d, cert.rank, cert.perm, &cert.pivots, &cert.columns, 3)
    {
        return CertVerdict::Reject;
    }

    match verify_monotone_root_bracket(&cert.modulus, cert.bracket) {
        CertVerdict::Accept(_) => {}
        CertVerdict::Reject => return CertVerdict::Reject,
        CertVerdict::Overflow => return CertVerdict::Overflow,
    }

    // Phase 1: check strict positivity of every active pivot before any clearing
    // multiplication can overflow (`Reject` takes precedence over `Overflow`).
    let mut t = 0usize;
    let mut pos_status = 0u8;
    while t < cert.rank && pos_status != 1 {
        match eval_horner_interval_pos(&cert.modulus, cert.bracket, cert.pivots[t]) {
            CertVerdict::Accept(true) => {}
            CertVerdict::Accept(false) | CertVerdict::Reject => pos_status = 1,
            CertVerdict::Overflow => pos_status = 2,
        }
        t += 1;
    }
    if pos_status == 1 {
        return CertVerdict::Reject;
    }
    if pos_status == 2 {
        return CertVerdict::Overflow;
    }

    // Phase 2: build `clearing = prod_{t < rank} p_t`.
    let mut clearing = [1i128, 0, 0, 0];
    let mut c_idx = 0usize;
    let mut status = 0u8;
    while c_idx < cert.rank && status == 0 {
        match quotient_mul(&cert.modulus, clearing, cert.pivots[c_idx]) {
            CertVerdict::Accept(v) => clearing = v,
            CertVerdict::Reject => status = 1,
            CertVerdict::Overflow => status = 2,
        }
        c_idx += 1;
    }
    if status == 1 {
        return CertVerdict::Reject;
    }
    if status == 2 {
        return CertVerdict::Overflow;
    }

    let w0 = match bareiss_weight_mod(&cert.modulus, cert.rank, &cert.pivots, 0) {
        CertVerdict::Accept(v) => v,
        CertVerdict::Reject => return CertVerdict::Reject,
        CertVerdict::Overflow => return CertVerdict::Overflow,
    };
    let w1 = match bareiss_weight_mod(&cert.modulus, cert.rank, &cert.pivots, 1) {
        CertVerdict::Accept(v) => v,
        CertVerdict::Reject => return CertVerdict::Reject,
        CertVerdict::Overflow => return CertVerdict::Overflow,
    };
    let w2 = match bareiss_weight_mod(&cert.modulus, cert.rank, &cert.pivots, 2) {
        CertVerdict::Accept(v) => v,
        CertVerdict::Reject => return CertVerdict::Reject,
        CertVerdict::Overflow => return CertVerdict::Overflow,
    };
    let w3 = match bareiss_weight_mod(&cert.modulus, cert.rank, &cert.pivots, 3) {
        CertVerdict::Accept(v) => v,
        CertVerdict::Reject => return CertVerdict::Reject,
        CertVerdict::Overflow => return CertVerdict::Overflow,
    };
    let weights = [w0, w1, w2, w3];

    let mut idx = 0usize;
    let mut eq_status = 0u8;
    while idx < 16 && eq_status == 0 {
        match check_bareiss_mod_slot(
            &cert.modulus,
            cert.rank,
            &cert.matrix,
            clearing,
            &weights,
            &cert.columns,
            idx,
        ) {
            CertVerdict::Accept(()) => {}
            CertVerdict::Reject => eq_status = 1,
            CertVerdict::Overflow => eq_status = 2,
        }
        idx += 1;
    }
    if eq_status == 1 {
        return CertVerdict::Reject;
    }
    if eq_status == 2 {
        return CertVerdict::Overflow;
    }

    CertVerdict::Accept(VerifiedModularBareiss4 {
        modulus: cert.modulus,
        bracket: cert.bracket,
        rank: cert.rank,
        perm: cert.perm,
        matrix: cert.matrix,
        clearing,
        weights,
    })
}

/// Maximum number of linear pencil direction matrices supported by
/// [`verify_facial_reduction_step_4x4`] (covers the 8-parameter 4x4 irrational-normal LMI).
pub const MAX_FR_DIRS: usize = 8;

/// Outcome classification of a verified facial-reduction step over `Z[T]/(m(T))`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FacialReductionKind {
    /// Nonterminal face exposure (`<Y, A_0> == 0`, `<Y, A_k> == 0` for all `k`, and
    /// `Y(alpha) != 0`), certifying every PSD point `A(x) >= 0` annihilates each active
    /// witness vector `u_t(alpha)` (at least one of which is nonzero at `alpha`).
    Exposure,
    /// Terminal infeasibility separator (`<Y, A_0>(alpha) < 0` and `<Y, A_k> == 0` for all `k`),
    /// certifying `A_0 + sum_k x_k A_k >= 0` has no solution over any ordered field containing `alpha`.
    TerminalSeparator,
}

/// Input witness for a single rational or algebraic facial-reduction step on a 4x4
/// affine LMI `A(x) = a0 + sum_{k < num_dirs} x_k dirs[k] >= 0` over `Z[T]/(m(T))`
///.
///
/// The PSD dual matrix is represented as a weighted sum over `active_factor_count`
/// active factor slots:
/// `Y = sum_{t < active_factor_count} weights[t] * vectors[t] * vectors[t]^T` with
/// `weights[t](alpha) > 0`. Individual active slots may hold zero or linearly
/// dependent vectors, so `active_factor_count` is an upper bound on `rank(Y(alpha))`
/// rather than the exact rank of `Y(alpha)`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct FacialReductionStep4 {
    /// Monic integer modulus `m(T)` of degree `1..=4` (`m(T) = T` for pure rational `Z`).
    pub modulus: QuotientModulus,
    /// Monotone-isolating bracket `[lo/den, hi/den]` for the real root `alpha`.
    pub bracket: RootBracket,
    /// Affine constant matrix `A_0` (symmetric 4x4 over `Z[T]/(m)`).
    pub a0: [QuotElem; 16],
    /// Number of active linear direction matrices `0..=MAX_FR_DIRS`.
    pub num_dirs: usize,
    /// Linear direction matrices `A_k` (symmetric 4x4 for `k < num_dirs`; zero for `k >= num_dirs`).
    pub dirs: [[QuotElem; 16]; MAX_FR_DIRS],
    /// Number of active factor slots in `Y` (`1..=4`; individual active slots may hold
    /// zero or linearly dependent vectors).
    pub active_factor_count: usize,
    /// Positive scalar weights `w_t` (zero for `t >= active_factor_count`).
    /// Positivity for `t < active_factor_count` is certified via a conservative Horner interval
    /// lower bound strictly above `0` over `[bracket.lo / bracket.den, bracket.hi / bracket.den]`;
    /// an inconclusive enclosure returns [`CertVerdict::Reject`] so callers can tighten `bracket`.
    pub weights: [QuotElem; 4],
    /// Witness vectors `u_t` (`t < active_factor_count`; zero for `t >= active_factor_count`).
    pub vectors: [[QuotElem; 4]; 4],
}

/// Sealed witness returned by [`verify_facial_reduction_step_4x4`], bound to the exact
/// verified pencil `(a0, num_dirs, dirs)` and dual factorization `(weights, vectors)`
/// over `Z[T]/(modulus)` at the root in `bracket`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct VerifiedFacialReduction4 {
    modulus: QuotientModulus,
    bracket: RootBracket,
    a0: [QuotElem; 16],
    num_dirs: usize,
    dirs: [[QuotElem; 16]; MAX_FR_DIRS],
    active_factor_count: usize,
    weights: [QuotElem; 4],
    vectors: [[QuotElem; 4]; 4],
    kind: FacialReductionKind,
    a0_pairing: QuotElem,
}

impl VerifiedFacialReduction4 {
    /// Verified monic modulus `m(T)`.
    #[must_use]
    pub const fn modulus(&self) -> QuotientModulus {
        self.modulus
    }

    /// Verified monotone-isolating bracket `[lo/den, hi/den]`.
    #[must_use]
    pub const fn bracket(&self) -> RootBracket {
        self.bracket
    }

    /// Verified affine constant matrix `A_0` (symmetric 4x4 over `Z[T]/(m)`).
    #[must_use]
    pub const fn a0(&self) -> &[QuotElem; 16] {
        &self.a0
    }

    /// Number of verified orthogonal linear direction matrices.
    #[must_use]
    pub const fn num_dirs(&self) -> usize {
        self.num_dirs
    }

    /// Verified linear direction matrices `A_k` (`k < num_dirs`, zero-padded thereafter).
    #[must_use]
    pub const fn dirs(&self) -> &[[QuotElem; 16]; MAX_FR_DIRS] {
        &self.dirs
    }

    /// Active factor slot count `1..=4` in the dual witness (upper bound on `rank(Y(alpha))`;
    /// active slots may contain zero or linearly dependent vectors).
    #[must_use]
    pub const fn active_factor_count(&self) -> usize {
        self.active_factor_count
    }

    /// Verified positive weights `w_t` (`t < active_factor_count`, zero-padded thereafter).
    #[must_use]
    pub const fn weights(&self) -> &[QuotElem; 4] {
        &self.weights
    }

    /// Verified dual witness vectors `u_t` (`t < active_factor_count`, zero-padded thereafter).
    /// For `FacialReductionKind::Exposure`, every PSD feasible point `A(x) >= 0` satisfies
    /// `A(x) u_t(alpha) = 0` for all `t < active_factor_count`, and at least one coordinate
    /// is certified strictly nonzero on `bracket`.
    #[must_use]
    pub const fn vectors(&self) -> &[[QuotElem; 4]; 4] {
        &self.vectors
    }

    /// Certified outcome (`Exposure` or `TerminalSeparator`).
    #[must_use]
    pub const fn kind(&self) -> FacialReductionKind {
        self.kind
    }

    /// Verified pairing `<Y, A_0>` in `Z[T]/(m)` (zero for `Exposure`, strictly negative at `alpha` for `TerminalSeparator`).
    #[must_use]
    pub const fn a0_pairing(&self) -> QuotElem {
        self.a0_pairing
    }
}

#[inline(never)]
const fn matrix4_is_zero(m: &[QuotElem; 16]) -> bool {
    let mut i = 0usize;
    let mut ok = true;
    while i < 16 && ok {
        if !quot_elem_is_zero(m[i]) {
            ok = false;
        }
        i += 1;
    }
    ok
}

#[inline(never)]
const fn validate_fr_dirs(
    degree: usize,
    num_dirs: usize,
    dirs: &[[QuotElem; 16]; MAX_FR_DIRS],
) -> bool {
    let mut k = 0usize;
    let mut ok = true;
    while k < MAX_FR_DIRS && ok {
        if k < num_dirs {
            if !check_matrix_canonical_and_symm(degree, &dirs[k]) {
                ok = false;
            }
        } else if !matrix4_is_zero(&dirs[k]) {
            ok = false;
        }
        k += 1;
    }
    ok
}

#[inline(never)]
const fn validate_fr_witness(
    degree: usize,
    active_factor_count: usize,
    weights: &[QuotElem; 4],
    vectors: &[[QuotElem; 4]; 4],
) -> bool {
    let mut t = 0usize;
    let mut ok = true;
    let mut has_nonzero_vec = false;
    while t < 4 && ok {
        if t < active_factor_count {
            if !is_canonical_elem(degree, weights[t])
                || quot_elem_is_nonpos_const(weights[t])
                || !is_canonical_elem(degree, vectors[t][0])
                || !is_canonical_elem(degree, vectors[t][1])
                || !is_canonical_elem(degree, vectors[t][2])
                || !is_canonical_elem(degree, vectors[t][3])
            {
                ok = false;
            } else if !quot_elem_is_zero(vectors[t][0])
                || !quot_elem_is_zero(vectors[t][1])
                || !quot_elem_is_zero(vectors[t][2])
                || !quot_elem_is_zero(vectors[t][3])
            {
                has_nonzero_vec = true;
            }
        } else if !quot_elem_is_zero(weights[t])
            || !quot_elem_is_zero(vectors[t][0])
            || !quot_elem_is_zero(vectors[t][1])
            || !quot_elem_is_zero(vectors[t][2])
            || !quot_elem_is_zero(vectors[t][3])
        {
            ok = false;
        }
        t += 1;
    }
    ok && has_nonzero_vec
}

/// Evaluates `u^T * M * u` in `Z[T]/(m)` for a 4-vector `u` and 4x4 matrix `M`.
#[inline(never)]
const fn fr_quad_form_4x4(
    modulus: &QuotientModulus,
    u: &[QuotElem; 4],
    m: &[QuotElem; 16],
) -> CertVerdict<QuotElem> {
    let mut acc = [0i128; 4];
    let mut idx = 0usize;
    let mut status = 0u8;
    while idx < 16 && status == 0 {
        let r = idx / 4;
        let c = idx % 4;
        if !quot_elem_is_zero(u[r]) && !quot_elem_is_zero(u[c]) && !quot_elem_is_zero(m[idx]) {
            let um = match quotient_mul(modulus, u[r], m[idx]) {
                CertVerdict::Accept(v) => v,
                CertVerdict::Reject => {
                    status = 1;
                    [0i128; 4]
                }
                CertVerdict::Overflow => {
                    status = 2;
                    [0i128; 4]
                }
            };
            if status == 0 {
                let term = match quotient_mul(modulus, um, u[c]) {
                    CertVerdict::Accept(v) => v,
                    CertVerdict::Reject => {
                        status = 1;
                        [0i128; 4]
                    }
                    CertVerdict::Overflow => {
                        status = 2;
                        [0i128; 4]
                    }
                };
                if status == 0 {
                    match quotient_add(modulus, acc, term) {
                        CertVerdict::Accept(v) => acc = v,
                        CertVerdict::Reject => status = 1,
                        CertVerdict::Overflow => status = 2,
                    }
                }
            }
        }
        idx += 1;
    }
    if status == 1 {
        CertVerdict::Reject
    } else if status == 2 {
        CertVerdict::Overflow
    } else {
        CertVerdict::Accept(acc)
    }
}

/// Evaluates `<Y, M> = sum_{t < active_factor_count} weights[t] * (u_t^T * M * u_t)` in `Z[T]/(m)`.
#[inline(never)]
const fn fr_pairing_4x4(
    modulus: &QuotientModulus,
    active_factor_count: usize,
    weights: &[QuotElem; 4],
    vectors: &[[QuotElem; 4]; 4],
    m: &[QuotElem; 16],
) -> CertVerdict<QuotElem> {
    let mut acc = [0i128; 4];
    let mut t = 0usize;
    let mut status = 0u8;
    while t < active_factor_count && status == 0 {
        let qf = match fr_quad_form_4x4(modulus, &vectors[t], m) {
            CertVerdict::Accept(v) => v,
            CertVerdict::Reject => {
                status = 1;
                [0i128; 4]
            }
            CertVerdict::Overflow => {
                status = 2;
                [0i128; 4]
            }
        };
        if status == 0 {
            let wqf = match quotient_mul(modulus, weights[t], qf) {
                CertVerdict::Accept(v) => v,
                CertVerdict::Reject => {
                    status = 1;
                    [0i128; 4]
                }
                CertVerdict::Overflow => {
                    status = 2;
                    [0i128; 4]
                }
            };
            if status == 0 {
                match quotient_add(modulus, acc, wqf) {
                    CertVerdict::Accept(v) => acc = v,
                    CertVerdict::Reject => status = 1,
                    CertVerdict::Overflow => status = 2,
                }
            }
        }
        t += 1;
    }
    if status == 1 {
        CertVerdict::Reject
    } else if status == 2 {
        CertVerdict::Overflow
    } else {
        CertVerdict::Accept(acc)
    }
}

#[inline(never)]
const fn eval_horner_interval_nonzero(
    modulus: &QuotientModulus,
    bracket: RootBracket,
    elem: QuotElem,
) -> CertVerdict<bool> {
    if quot_elem_is_zero(elem) {
        return CertVerdict::Accept(false);
    }
    match eval_horner_interval_bounds(modulus, bracket, elem) {
        CertVerdict::Accept((iv_lo, iv_hi)) => CertVerdict::Accept(iv_lo > 0 || iv_hi < 0),
        CertVerdict::Reject => CertVerdict::Reject,
        CertVerdict::Overflow => CertVerdict::Overflow,
    }
}

#[inline(never)]
const fn check_fr_vec_nonzero_on_bracket(
    modulus: &QuotientModulus,
    bracket: RootBracket,
    vec: &[QuotElem; 4],
) -> CertVerdict<bool> {
    let mut j = 0usize;
    let mut found = false;
    let mut saw_overflow = false;
    while j < 4 && !found {
        match eval_horner_interval_nonzero(modulus, bracket, vec[j]) {
            CertVerdict::Accept(true) => found = true,
            CertVerdict::Accept(false) | CertVerdict::Reject => {}
            CertVerdict::Overflow => saw_overflow = true,
        }
        j += 1;
    }
    if found {
        CertVerdict::Accept(true)
    } else if saw_overflow {
        CertVerdict::Overflow
    } else {
        CertVerdict::Accept(false)
    }
}

#[inline(never)]
const fn check_fr_witness_nonzero_on_bracket(
    modulus: &QuotientModulus,
    bracket: RootBracket,
    active_factor_count: usize,
    vectors: &[[QuotElem; 4]; 4],
) -> CertVerdict<bool> {
    let mut t = 0usize;
    let mut found = false;
    let mut saw_overflow = false;
    while t < active_factor_count && !found {
        match check_fr_vec_nonzero_on_bracket(modulus, bracket, &vectors[t]) {
            CertVerdict::Accept(true) => found = true,
            CertVerdict::Accept(false) | CertVerdict::Reject => {}
            CertVerdict::Overflow => saw_overflow = true,
        }
        t += 1;
    }
    if found {
        CertVerdict::Accept(true)
    } else if saw_overflow {
        CertVerdict::Overflow
    } else {
        CertVerdict::Accept(false)
    }
}

/// Verifies a rational or algebraic facial-reduction step on a 4x4 affine LMI
/// `A_0 + sum_{k < num_dirs} x_k A_k >= 0` over `Z[T]/(m(T))`.
///
/// Sign conditions (`m'` monotonicity on `bracket`, active `weights[t]` positivity, exposure
/// witness non-degeneracy, and terminal `<Y, a0>` negativity) are certified via conservative
/// Horner interval bounds over the entire rational interval
/// `[bracket.lo / bracket.den, bracket.hi / bracket.den]`. An inconclusive enclosure returns
/// [`CertVerdict::Reject`] so callers can refine `bracket` and retry.
///
/// Certifies:
/// 1. Structural validity and zero padding of `a0`, `dirs`, `weights`, `vectors` (including at
///    least one structurally nonzero active witness vector).
/// 2. Monotone isolation of a unique simple real root `alpha` of `modulus` in `bracket`.
/// 3. Strict positivity of `weights[t]` over `bracket` (hence `weights[t](alpha) > 0`) for all
///    `t < active_factor_count`, making
///    `Y(alpha) = sum_{t < active_factor_count} weights[t](alpha) * u_t(alpha) u_t(alpha)^T` PSD
///    (active slots may contain zero or linearly dependent vectors).
/// 4. Exact Frobenius orthogonality `<Y, dirs[k]> == 0` in `Z[T]/(m)` for every `k < num_dirs`.
/// 5. Either `<Y, a0> == 0` together with a certified nonzero witness coordinate on `bracket`
///    (guaranteeing `Y(alpha) != 0`, hence exposing a proper face: `FacialReductionKind::Exposure`),
///    or a strictly negative Horner upper bound on `<Y, a0>` over `bracket` (hence
///    `<Y, a0>(alpha) < 0`: `FacialReductionKind::TerminalSeparator`).
#[must_use]
pub const fn verify_facial_reduction_step_4x4(
    step: &FacialReductionStep4,
) -> CertVerdict<VerifiedFacialReduction4> {
    let d = step.modulus.degree;
    if step.active_factor_count == 0
        || step.active_factor_count > 4
        || step.num_dirs > MAX_FR_DIRS
        || step.bracket.den <= 0
        || step.bracket.lo >= step.bracket.hi
        || !check_matrix_canonical_and_symm(d, &step.a0)
        || !validate_fr_dirs(d, step.num_dirs, &step.dirs)
        || !validate_fr_witness(d, step.active_factor_count, &step.weights, &step.vectors)
    {
        return CertVerdict::Reject;
    }

    match verify_monotone_root_bracket(&step.modulus, step.bracket) {
        CertVerdict::Accept(_) => {}
        CertVerdict::Reject => return CertVerdict::Reject,
        CertVerdict::Overflow => return CertVerdict::Overflow,
    }

    let mut t = 0usize;
    let mut w_status = 0u8;
    while t < step.active_factor_count && w_status != 1 {
        match eval_horner_interval_pos(&step.modulus, step.bracket, step.weights[t]) {
            CertVerdict::Accept(true) => {}
            CertVerdict::Accept(false) | CertVerdict::Reject => w_status = 1,
            CertVerdict::Overflow => w_status = 2,
        }
        t += 1;
    }
    if w_status == 1 {
        return CertVerdict::Reject;
    }
    if w_status == 2 {
        return CertVerdict::Overflow;
    }

    let mut k = 0usize;
    let mut d_status = 0u8;
    while k < step.num_dirs && d_status == 0 {
        match fr_pairing_4x4(
            &step.modulus,
            step.active_factor_count,
            &step.weights,
            &step.vectors,
            &step.dirs[k],
        ) {
            CertVerdict::Accept(p) => {
                if !quot_elem_is_zero(p) {
                    d_status = 1;
                }
            }
            CertVerdict::Reject => d_status = 1,
            CertVerdict::Overflow => d_status = 2,
        }
        k += 1;
    }
    if d_status == 1 {
        return CertVerdict::Reject;
    }
    if d_status == 2 {
        return CertVerdict::Overflow;
    }

    let a0_pairing = match fr_pairing_4x4(
        &step.modulus,
        step.active_factor_count,
        &step.weights,
        &step.vectors,
        &step.a0,
    ) {
        CertVerdict::Accept(v) => v,
        CertVerdict::Reject => return CertVerdict::Reject,
        CertVerdict::Overflow => return CertVerdict::Overflow,
    };

    if quot_elem_is_zero(a0_pairing) {
        return match check_fr_witness_nonzero_on_bracket(
            &step.modulus,
            step.bracket,
            step.active_factor_count,
            &step.vectors,
        ) {
            CertVerdict::Accept(true) => CertVerdict::Accept(VerifiedFacialReduction4 {
                modulus: step.modulus,
                bracket: step.bracket,
                a0: step.a0,
                num_dirs: step.num_dirs,
                dirs: step.dirs,
                active_factor_count: step.active_factor_count,
                weights: step.weights,
                vectors: step.vectors,
                kind: FacialReductionKind::Exposure,
                a0_pairing,
            }),
            CertVerdict::Accept(false) | CertVerdict::Reject => CertVerdict::Reject,
            CertVerdict::Overflow => CertVerdict::Overflow,
        };
    }

    match eval_horner_interval_neg(&step.modulus, step.bracket, a0_pairing) {
        CertVerdict::Accept(true) => CertVerdict::Accept(VerifiedFacialReduction4 {
            modulus: step.modulus,
            bracket: step.bracket,
            a0: step.a0,
            num_dirs: step.num_dirs,
            dirs: step.dirs,
            active_factor_count: step.active_factor_count,
            weights: step.weights,
            vectors: step.vectors,
            kind: FacialReductionKind::TerminalSeparator,
            a0_pairing,
        }),
        CertVerdict::Accept(false) | CertVerdict::Reject => CertVerdict::Reject,
        CertVerdict::Overflow => CertVerdict::Overflow,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn modulus_validation_and_ordered_root_bracket() {
        // Non-monic and bad degree rejected.
        assert_eq!(
            QuotientModulus::new(1, [1, -2, 0, 0, 0]),
            CertVerdict::Reject
        );
        assert_eq!(
            QuotientModulus::new(0, [1, 0, 0, 0, 0]),
            CertVerdict::Reject
        );
        assert_eq!(
            QuotientModulus::new(2, [-2, 0, 1, 5, 0]),
            CertVerdict::Reject
        );

        let CertVerdict::Accept(m) = QuotientModulus::new(2, [-2, 0, 1, 0, 0]) else {
            panic!("valid T^2 - 2 modulus");
        };
        // [1, 3/2]: m(1) = -1 <= 0, 4*m(3/2) = 1 >= 0.
        assert_eq!(eval_cleared_modulus(&m, 1, 1), CertVerdict::Accept(-1));
        assert_eq!(eval_cleared_modulus(&m, 3, 2), CertVerdict::Accept(1));
        assert_eq!(
            verify_ordered_root_bracket(&m, 1, 1, 3, 2),
            CertVerdict::Accept(())
        );
        // [11/8, 3/2] for benchmark J: 64*m(11/8) = -7, 4*m(3/2) = 1.
        assert_eq!(eval_cleared_modulus(&m, 11, 8), CertVerdict::Accept(-7));
        assert_eq!(
            verify_ordered_root_bracket(&m, 11, 8, 3, 2),
            CertVerdict::Accept(())
        );
        // Reversed or same-sign interval rejected.
        assert_eq!(
            verify_ordered_root_bracket(&m, 3, 2, 1, 1),
            CertVerdict::Reject
        );
        assert_eq!(
            verify_ordered_root_bracket(&m, 2, 1, 3, 1),
            CertVerdict::Reject
        );
    }

    #[test]
    fn quotient_mul_exact_and_overflow_trap() {
        let CertVerdict::Accept(m2) = QuotientModulus::new(2, [-2, 0, 1, 0, 0]) else {
            panic!("valid T^2 - 2");
        };
        // (1 + T)^2 = 3 + 2T mod (T^2 - 2).
        assert_eq!(
            quotient_mul(&m2, [1, 1, 0, 0], [1, 1, 0, 0]),
            CertVerdict::Accept([3, 2, 0, 0])
        );
        // Non-canonical operand rejected.
        assert_eq!(
            quotient_mul(&m2, [1, 0, 1, 0], [1, 0, 0, 0]),
            CertVerdict::Reject
        );

        // Trap #30: T^6 mod (T^4 - 2^43 T^3) = 2^129 T^3 overflows i128.
        let big = -(1i128 << 43);
        let CertVerdict::Accept(m4) = QuotientModulus::new(4, [0, 0, 0, big, 1]) else {
            panic!("valid deg-4 modulus");
        };
        assert_eq!(
            quotient_mul(&m4, [0, 0, 0, 1], [0, 0, 0, 1]),
            CertVerdict::Overflow
        );
    }

    #[test]
    fn psd2_and_det3_traps() {
        // Trap #14: diag(0, -1) rejected.
        assert_eq!(psd2_i128(0, 0, -1), CertVerdict::Reject);
        // Singular zero-diagonal short-circuit avoids spurious overflow.
        assert_eq!(psd2_i128(0, i128::MAX, 0), CertVerdict::Reject);
        assert_eq!(psd2_i128(0, 0, i128::MAX), CertVerdict::Accept(()));

        // Trap #13: strict 2x2 minors == 7, yet det3 == -98 < 0.
        let trap = [4, 3, -3, 3, 4, 3, -3, 3, 4];
        assert_eq!(det3_i128(&trap), CertVerdict::Accept(-98));
        // Sharp 5*C^3 worst-case intermediate vertex: det == -4.
        let sharp = [-1, -1, -1, -1, 1, -1, -1, -1, 1];
        assert_eq!(det3_i128(&sharp), CertVerdict::Accept(-4));
    }

    #[test]
    fn compression_4x4_escapes_proper_minor_trap() {
        // H2b: P and Q = 24 P^{-1} satisfy Q^T (P^T A P) Q = 576 A.
        let p: [i128; 16] = [1, 1, 1, 1, 8, 8, -4, -4, 6, -6, 6, -6, 6, -6, -6, 6];
        let q: [i128; 16] = [4, 1, 1, 1, 4, 1, -1, -1, 8, -1, 1, -1, 8, -1, -1, 1];
        // Sample point A at (u, v, r) = (2, 2, -2): diag(-5, 1, 1, 3), (0,1)=-2.
        let a: [i128; 16] = [-5, -2, 0, 0, -2, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 3];
        // Compute B = P^T A P.
        let mut ap = [0i128; 16];
        for i in 0..4 {
            for j in 0..4 {
                for k in 0..4 {
                    ap[i * 4 + j] += a[i * 4 + k] * p[k * 4 + j];
                }
            }
        }
        let mut b = [0i128; 16];
        for i in 0..4 {
            for j in 0..4 {
                for k in 0..4 {
                    b[i * 4 + j] += p[k * 4 + i] * ap[k * 4 + j];
                }
            }
        }
        // Every 1x1 minor of B is 171 > 0, and every 3x3 principal minor is 933120 > 0.
        assert_eq!(b[0], 171);
        assert_eq!(b[5], 171);
        let sub012 = [b[0], b[1], b[2], b[4], b[5], b[6], b[8], b[9], b[10]];
        assert_eq!(det3_i128(&sub012), CertVerdict::Accept(933_120));
        // Compression recovers 576 * A exactly with zero matrix inversion.
        assert_eq!(
            verify_compression_4x4(&q, &b, &a, 576),
            CertVerdict::Accept(())
        );
        assert_eq!(verify_compression_4x4(&q, &b, &a, 0), CertVerdict::Reject);

        // Verify cleared L D L^T PSD witness on a singular rank-2 4x4 PSD matrix
        // S = 2 * v1 v1^T + 3 * v2 v2^T (scale = 1) and trace pairing with I_4.
        let l: [i128; 16] = [1, 0, 0, 0, 2, 1, 0, 0, 0, -1, 0, 0, 1, 2, 0, 0];
        let d: [i128; 4] = [2, 3, 0, 0];
        let mut s_mat = [0i128; 16];
        for i in 0..4 {
            for j in 0..4 {
                s_mat[i * 4 + j] = 2 * l[i * 4] * l[j * 4] + 3 * l[i * 4 + 1] * l[j * 4 + 1];
            }
        }
        assert_eq!(
            verify_ldl_psd_4x4(&s_mat, &l, &d, 1),
            CertVerdict::Accept(())
        );
        assert_eq!(
            verify_ldl_psd_4x4(&s_mat, &l, &[-1, 3, 0, 0], 1),
            CertVerdict::Reject
        );
        // Mismatched matrix with nonnegative diagonal weights must be rejected.
        let mut s_bad = s_mat;
        s_bad[0] += 1;
        assert_eq!(verify_ldl_psd_4x4(&s_bad, &l, &d, 1), CertVerdict::Reject);
        let id4: [i128; 16] = [1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1];
        // Non-unit scale LDL test: I_4 * diag(2, 2, 2, 2) * I_4^T == 2 * I_4 (accepts scale = 2, rejects scale = 1).
        assert_eq!(
            verify_ldl_psd_4x4(&id4, &id4, &[2, 2, 2, 2], 2),
            CertVerdict::Accept(())
        );
        assert_eq!(
            verify_ldl_psd_4x4(&id4, &id4, &[2, 2, 2, 2], 1),
            CertVerdict::Reject
        );
        // tr(S * I) = 2*(1+4+0+1) + 3*(0+1+1+4) = 12 + 18 = 30.
        assert_eq!(
            verify_trace_pairing_4x4(&s_mat, &id4),
            CertVerdict::Accept(30)
        );
        // Nonsymmetric pair distinguishing tr(M * N) = sum M[i,j] N[j,i] from Frobenius inner product:
        // M has (0,1)=2, (1,0)=3; N has (0,1)=5, (1,0)=7.
        // tr(M * N) = 2*7 + 3*5 = 29, whereas Frobenius <M, N> = 2*5 + 3*7 = 31.
        let mut m_ns = [0i128; 16];
        m_ns[1] = 2;
        m_ns[4] = 3;
        let mut n_ns = [0i128; 16];
        n_ns[1] = 5;
        n_ns[4] = 7;
        assert_eq!(
            verify_trace_pairing_4x4(&m_ns, &n_ns),
            CertVerdict::Accept(29)
        );
    }

    #[test]
    fn bareiss_tight_clearing_and_domain_ldl_fixtures() {
        // 4x4 singular rank-3 fixture: pivots p = (2, 6, 30).
        // Tight clearing drops scale from 4320 to 360 with w = (180, 30, 2).
        let CertVerdict::Accept(tight) = verify_bareiss_tight_clearing(3, [2, 6, 30, 0]) else {
            panic!("valid rank-3 pivots");
        };
        assert_eq!(tight.rank, 3);
        assert_eq!(tight.scale, 360);
        assert_eq!(tight.weights, [180, 30, 2, 0]);

        // Reject invalid rank, nonpositive pivot, and nonzero padding.
        assert_eq!(
            verify_bareiss_tight_clearing(0, [0, 0, 0, 0]),
            CertVerdict::Reject
        );
        assert_eq!(
            verify_bareiss_tight_clearing(2, [2, 0, 0, 0]),
            CertVerdict::Reject
        );
        assert_eq!(
            verify_bareiss_tight_clearing(2, [2, 6, 1, 0]),
            CertVerdict::Reject
        );
        assert_eq!(
            verify_bareiss_tight_clearing(2, [i128::MAX, 2, 0, 0]),
            CertVerdict::Overflow
        );

        // Degree-1 exact rational root (lo == hi == 0, den == 1) on singular 4x4 PSD B.
        let CertVerdict::Accept(m_z) = QuotientModulus::new(1, [0, 1, 0, 0, 0]) else {
            panic!("valid Z modulus");
        };
        let c = |v: i128| [v, 0, 0, 0];
        let b_sing = [
            c(2),
            c(2),
            c(2),
            c(2),
            c(2),
            c(5),
            c(5),
            c(5),
            c(2),
            c(5),
            c(10),
            c(10),
            c(2),
            c(5),
            c(10),
            c(10),
        ];
        // Bareiss columns: l1 = (2,2,2,2), l2 = (0,6,6,6), l3 = (0,0,30,30).
        let l_sing = [
            c(2),
            c(0),
            c(0),
            c(0),
            c(2),
            c(6),
            c(0),
            c(0),
            c(2),
            c(6),
            c(30),
            c(0),
            c(2),
            c(6),
            c(30),
            c(0),
        ];
        let d_sing = [c(180), c(30), c(2), c(0)];
        let z_root = RootBracket {
            lo: 0,
            hi: 0,
            den: 1,
        };
        assert_eq!(
            verify_domain_ldl_psd_4x4(&m_z, z_root, &b_sing, &l_sing, &d_sing, c(360)),
            CertVerdict::Accept(())
        );

        // degree-4 localized algebraic fixture: m(T) = T^4 - 10 T^2 + 1,
        // alpha = sqrt(2) + sqrt(3) in [31/10, 32/10], s(alpha) = alpha^3 - 9 alpha = 2 sqrt(2).
        // Note: on the coarser bracket [3, 16/5], s(3) = 0, so closed-interval Horner
        // rightly returns Accept(false); tightening to [31/10, 32/10] certifies s(alpha) > 0.
        let CertVerdict::Accept(m4) = QuotientModulus::new(4, [1, 0, -10, 0, 1]) else {
            panic!("valid degree-4 modulus");
        };
        let s: QuotElem = [0, -9, 0, 1];
        let coarse = RootBracket {
            lo: 15,
            hi: 16,
            den: 5,
        };
        let tight_root = RootBracket {
            lo: 31,
            hi: 32,
            den: 10,
        };
        assert_eq!(
            eval_horner_interval_pos(&m4, coarse, s),
            CertVerdict::Accept(false)
        );
        assert_eq!(
            eval_horner_interval_pos(&m4, tight_root, s),
            CertVerdict::Accept(true)
        );
        let z = [0i128; 4];
        let b_alg = [c(2), s, z, z, s, c(4), z, z, z, z, z, z, z, z, z, z];
        let l_alg = [c(2), z, z, z, s, z, z, z, z, z, z, z, z, z, z, z];
        let d_alg = [c(1), z, z, z];
        assert_eq!(
            verify_domain_ldl_psd_4x4(&m4, tight_root, &b_alg, &l_alg, &d_alg, c(2)),
            CertVerdict::Accept(())
        );
        // Asymmetric B, inverted bracket [32/10, 31/10], and negative scale rejected.
        let mut b_asym = b_alg;
        b_asym[1] = z;
        assert_eq!(
            verify_domain_ldl_psd_4x4(&m4, tight_root, &b_asym, &l_alg, &d_alg, c(2)),
            CertVerdict::Reject
        );
        let bad_root = RootBracket {
            lo: 32,
            hi: 31,
            den: 10,
        };
        assert_eq!(
            verify_domain_ldl_psd_4x4(&m4, bad_root, &b_alg, &l_alg, &d_alg, c(2)),
            CertVerdict::Reject
        );
        assert_eq!(
            verify_domain_ldl_psd_4x4(&m4, tight_root, &b_alg, &l_alg, &d_alg, c(-2)),
            CertVerdict::Reject
        );
        // Exact factorization with negative diagonal weight (`-1`) must Reject (guards diagonal sign check).
        let neg_s: QuotElem = [0, 9, 0, -1];
        let b_neg = [
            c(-2),
            neg_s,
            z,
            z,
            neg_s,
            c(-4),
            z,
            z,
            z,
            z,
            z,
            z,
            z,
            z,
            z,
            z,
        ];
        let d_neg = [c(-1), z, z, z];
        assert_eq!(
            verify_domain_ldl_psd_4x4(&m4, tight_root, &b_neg, &l_alg, &d_neg, c(2)),
            CertVerdict::Reject
        );
        // Symmetric matrix with tampered diagonal entry (scale > 0, diag >= 0, valid bracket)
        // must Reject (guards factorization equality check).
        let mut b_tampered = b_alg;
        b_tampered[0] = c(3);
        assert_eq!(
            verify_domain_ldl_psd_4x4(&m4, tight_root, &b_tampered, &l_alg, &d_alg, c(2)),
            CertVerdict::Reject
        );

        // Nonconstant scale (`2*s`) and nonconstant diagonal weights (`[s, 2*s, 0, 0]`)
        // over `Z[T]/(T^4 - 10 T^2 + 1)` with exact rank-2 factorization:
        //   (2 s) * B = s * l_0 l_0^T + (2 s) * l_1 l_1^T (mod m4),
        // where l_0 = [2, s, 0, 0]^T, l_1 = [0, 0, 1, 1]^T, and s^2 == 8 (mod m4).
        let two_s: QuotElem = [0, -18, 0, 2];
        let b_nc = [
            c(2),
            s,
            z,
            z,
            s,
            c(4),
            z,
            z,
            z,
            z,
            c(1),
            c(1),
            z,
            z,
            c(1),
            c(1),
        ];
        let l_nc = [c(2), z, z, z, s, z, z, z, z, c(1), z, z, z, c(1), z, z];
        let d_nc = [s, two_s, z, z];
        // Tight bracket `[31/10, 32/10]` certifies `s > 0` and `2 s > 0` -> Accept.
        assert_eq!(
            verify_domain_ldl_psd_4x4(&m4, tight_root, &b_nc, &l_nc, &d_nc, two_s),
            CertVerdict::Accept(())
        );
        // Coarse bracket `[15/5, 16/5]` still brackets the root (`m4(3) = -8 < 0 < m4(3.2)`),
        // yet `s(3) = 0`, so interval Horner cannot certify `scale > 0` / `diag > 0` -> Reject.
        assert_eq!(
            verify_ordered_root_bracket(&m4, coarse.lo, coarse.den, coarse.hi, coarse.den),
            CertVerdict::Accept(())
        );
        assert_eq!(
            verify_domain_ldl_psd_4x4(&m4, coarse, &b_nc, &l_nc, &d_nc, two_s),
            CertVerdict::Reject
        );
        // Exact factorization with nonconstant positive scale `2 s > 0` and nonconstant
        // negative diagonal weight `d_0 = -s < 0` must Reject.
        let b_nc_neg = [
            c(-2),
            neg_s,
            z,
            z,
            neg_s,
            c(-4),
            z,
            z,
            z,
            z,
            c(1),
            c(1),
            z,
            z,
            c(1),
            c(1),
        ];
        let d_nc_neg = [neg_s, two_s, z, z];
        assert_eq!(
            verify_domain_ldl_psd_4x4(&m4, tight_root, &b_nc_neg, &l_nc, &d_nc_neg, two_s),
            CertVerdict::Reject
        );
    }

    #[test]
    fn sign_change_root_bracket_handles_decreasing_triple_and_common_factor_zero() {
        // Quartic modulus m(T) = T^4 - 10 T^2 + 1 has downward sign change at sqrt(3) - sqrt(2) ~ 0.3178
        // (m(3/10) > 0 > m(4/10)) and upward sign change at sqrt(3) + sqrt(2) ~ 3.1463
        // (m(31/10) < 0 < m(32/10)).
        let CertVerdict::Accept(m4) = QuotientModulus::new(4, [1, 0, -10, 0, 1]) else {
            panic!("valid quartic modulus");
        };
        assert_eq!(
            verify_sign_change_root_bracket(&m4, 3, 10, 4, 10),
            CertVerdict::Accept(-1)
        );
        assert_eq!(
            verify_sign_change_root_bracket(&m4, 31, 10, 32, 10),
            CertVerdict::Accept(1)
        );
        // Same-sign endpoints must Reject.
        assert_eq!(
            verify_sign_change_root_bracket(&m4, 0, 1, 3, 10),
            CertVerdict::Reject
        );
        // Regression test: m(T) = T^3 on [-1, 1] has a strict upward sign change (multiplicity-3 root),
        // so verify_sign_change_root_bracket honestly returns Accept(1) (sign change, not simplicity).
        let CertVerdict::Accept(m_cube) = QuotientModulus::new(3, [0, 0, 0, 1, 0]) else {
            panic!("valid cubic modulus");
        };
        assert_eq!(
            verify_sign_change_root_bracket(&m_cube, -1, 1, 1, 1),
            CertVerdict::Accept(1)
        );

        // Common-factor zero witness on reducible m(T) = (T^2 - 2)(T^2 - 3) = T^4 - 5 T^2 + 6,
        // factor g(T) = T^2 - 2 isolated on [14/10, 15/10], poly p(T) = (T^2 - 2)(T + 1) = T^3 + T^2 - 2 T - 2.
        let CertVerdict::Accept(m_red) = QuotientModulus::new(4, [6, 0, -5, 0, 1]) else {
            panic!("valid reducible modulus");
        };
        let CertVerdict::Accept(g) = QuotientModulus::new(2, [-2, 0, 1, 0, 0]) else {
            panic!("valid quadratic factor");
        };
        let m_quot = [-3, 0, 1, 0, 0];
        let p_quot = [1, 1, 0, 0, 0];
        let poly = [-2, -2, 1, 1];
        let b14_15 = RootBracket {
            lo: 14,
            hi: 15,
            den: 10,
        };
        assert_eq!(
            verify_common_factor_zero(&m_red, &g, poly, m_quot, p_quot, b14_15),
            CertVerdict::Accept(())
        );
        // Bezout counterexample trap: m = T, p = 1 cannot pass common-factor divisibility
        // with g = T because T does not divide p = 1 in Z[T].
        let CertVerdict::Accept(m_lin) = QuotientModulus::new(1, [0, 1, 0, 0, 0]) else {
            panic!("valid linear modulus");
        };
        assert_eq!(
            verify_common_factor_zero(
                &m_lin,
                &m_lin,
                [1, 0, 0, 0],
                [1, 0, 0, 0, 0],
                [1, 0, 0, 0, 0],
                RootBracket {
                    lo: -1,
                    hi: 1,
                    den: 1,
                }
            ),
            CertVerdict::Reject
        );
        // Factor whose root lies outside [u, v] (e.g. g(T) = T^2 - 3 on [14/10, 15/10]) must Reject.
        let CertVerdict::Accept(g_wrong) = QuotientModulus::new(2, [-3, 0, 1, 0, 0]) else {
            panic!("valid wrong factor");
        };
        let poly_wrong = [-3, -3, 1, 1]; // (T^2 - 3)(T + 1)
        assert_eq!(
            verify_common_factor_zero(
                &m_red,
                &g_wrong,
                poly_wrong,
                [-2, 0, 1, 0, 0],
                [1, 1, 0, 0, 0],
                b14_15
            ),
            CertVerdict::Reject
        );
        // Multi-root bracket regression: m(T) = T(T - 1)(T + 1) = T^3 - T on [-2, 2]
        // with factor = poly = T has roots {-1, 0, 1} in [-2, 2] and poly(1) = 1 != 0.
        // Derivative monotonicity check rejects [-2, 2], while isolating [-1/2, 1/2] accepts.
        let CertVerdict::Accept(m_tri) = QuotientModulus::new(3, [0, -1, 0, 1, 0]) else {
            panic!("valid cubic modulus");
        };
        assert_eq!(
            verify_common_factor_zero(
                &m_tri,
                &m_lin,
                [0, 1, 0, 0],
                [-1, 0, 1, 0, 0],
                [1, 0, 0, 0, 0],
                RootBracket {
                    lo: -2,
                    hi: 2,
                    den: 1,
                }
            ),
            CertVerdict::Reject
        );
        assert_eq!(
            verify_common_factor_zero(
                &m_tri,
                &m_lin,
                [0, 1, 0, 0],
                [-1, 0, 1, 0, 0],
                [1, 0, 0, 0, 0],
                RootBracket {
                    lo: -1,
                    hi: 1,
                    den: 2,
                }
            ),
            CertVerdict::Accept(())
        );
    }

    #[test]
    fn modular_bareiss_ldl_and_facial_reduction_benchmarks() {
        // 1. `checked_modular.cpp` exact quartic fixture:
        // m(T) = T^4 - 10 T^2 + 1, root sqrt(3) + sqrt(2) in [31/10, 32/10], rank 3.
        let CertVerdict::Accept(m_q4) = QuotientModulus::new(4, [1, 0, -10, 0, 1]) else {
            panic!("valid quartic modulus");
        };
        let br_hi = RootBracket {
            lo: 31,
            hi: 32,
            den: 10,
        };
        let z = [0i128; 4];
        let p0 = [2, 0, 0, 0];
        let p1 = [6, 0, 0, 0];
        let p2 = [0, -54, 0, 6]; // 6*(T^3 - 9 T) = 6*(2 sqrt(2)) > 0 at sqrt(3)+sqrt(2)
        let d0 = [2, 0, 0, 0];
        let d1 = [3, 0, 0, 0];
        let d2 = [0, -9, 0, 1];
        let vs: [[usize; 4]; 3] = [[1, 1, 0, 1], [0, 1, 1, 0], [0, 0, 1, 1]];
        let ds = [d0, d1, d2];
        let ps = [p0, p1, p2];
        let mut mat = [z; 16];
        let mut cols = [[z; 4]; 4];
        for t in 0..3 {
            for i in 0..4 {
                if vs[t][i] != 0 {
                    cols[t][i] = ps[t];
                }
                for j in 0..4 {
                    if vs[t][i] != 0 && vs[t][j] != 0 {
                        let CertVerdict::Accept(sum) = quotient_add(&m_q4, mat[i * 4 + j], ds[t])
                        else {
                            panic!("fixture sum");
                        };
                        mat[i * 4 + j] = sum;
                    }
                }
            }
        }
        let cert_q4 = ModularBareissCert4 {
            modulus: m_q4,
            bracket: br_hi,
            rank: 3,
            perm: [0, 1, 2, 3],
            matrix: mat,
            pivots: [p0, p1, p2, z],
            columns: cols,
        };
        let CertVerdict::Accept(ver_q4) = verify_modular_bareiss_ldl_4x4(&cert_q4) else {
            panic!(" quartic Bareiss fixture must Accept");
        };
        assert_eq!(ver_q4.rank(), 3);
        assert_eq!(ver_q4.perm(), [0, 1, 2, 3]);
        assert_eq!(ver_q4.weights()[0], [0, -324, 0, 36]);
        assert_eq!(ver_q4.weights()[1], p2);
        assert_eq!(ver_q4.weights()[2], p0);

        // Coarse bracket [30/10, 32/10] fails positivity of p2 -> Reject.
        let mut cert_coarse = cert_q4;
        cert_coarse.bracket.lo = 30;
        assert_eq!(
            verify_modular_bareiss_ldl_4x4(&cert_coarse),
            CertVerdict::Reject
        );
        // Mutated entry B[0][0] fails congruence -> Reject.
        let mut cert_mut = cert_q4;
        cert_mut.matrix[0][0] += 1;
        assert_eq!(
            verify_modular_bareiss_ldl_4x4(&cert_mut),
            CertVerdict::Reject
        );

        // 2. Fixes `checked_modular.cpp:99`: rank == 0 certifies the zero matrix!
        let cert_rank0 = ModularBareissCert4 {
            modulus: m_q4,
            bracket: br_hi,
            rank: 0,
            perm: [0, 1, 2, 3],
            matrix: [z; 16],
            pivots: [z; 4],
            columns: [[z; 4]; 4],
        };
        let CertVerdict::Accept(ver_r0) = verify_modular_bareiss_ldl_4x4(&cert_rank0) else {
            panic!("rank-0 zero matrix must Accept");
        };
        assert_eq!(ver_r0.rank(), 0);
        assert_eq!(ver_r0.clearing(), [1, 0, 0, 0]);

        // 3. Fixes `checked_modular.cpp:112-116`: `diag(0, 1, 1, 1)` succeeds with
        // symmetric pivot permutation `[1, 2, 3, 0]` and rejects unpermuted `[0, 1, 2, 3]`.
        let one = [1, 0, 0, 0];
        let mut diag0111 = [z; 16];
        diag0111[5] = one;
        diag0111[10] = one;
        diag0111[15] = one;
        let mut cols_perm = [[z; 4]; 4];
        cols_perm[0][1] = one;
        cols_perm[1][2] = one;
        cols_perm[2][3] = one;
        let cert_perm = ModularBareissCert4 {
            modulus: m_q4,
            bracket: br_hi,
            rank: 3,
            perm: [1, 2, 3, 0],
            matrix: diag0111,
            pivots: [one, one, one, z],
            columns: cols_perm,
        };
        assert!(matches!(
            verify_modular_bareiss_ldl_4x4(&cert_perm),
            CertVerdict::Accept(_)
        ));
        let mut cert_unperm = cert_perm;
        cert_unperm.perm = [0, 1, 2, 3];
        assert_eq!(
            verify_modular_bareiss_ldl_4x4(&cert_unperm),
            CertVerdict::Reject
        );

        // 4. Fixes `checked_modular.cpp:85-96`: decreasing simple root `sqrt(3) - sqrt(2)`
        // of `T^4 - 10 T^2 + 1` in `[3/10, 4/10]` (`m(0.3) > 0 > m(0.4)`, `m' < 0`) Accepts!
        let br_dec = RootBracket {
            lo: 3,
            hi: 4,
            den: 10,
        };
        let mut cert_dec = cert_perm;
        cert_dec.bracket = br_dec;
        assert!(matches!(
            verify_modular_bareiss_ldl_4x4(&cert_dec),
            CertVerdict::Accept(_)
        ));

        // 5. Reject-before-overflow through `verify_modular_bareiss_ldl_4x4`:
        // huge entry overflows clearing * B on valid structure -> Overflow,
        // while invalid permutation with the same huge entry -> Reject!
        let huge = [1i128 << 120, 0, 0, 0];
        let mut cert_ovf = cert_perm;
        cert_ovf.pivots[0] = [1i128 << 100, 0, 0, 0];
        cert_ovf.columns[0][1] = cert_ovf.pivots[0];
        cert_ovf.matrix[5] = huge;
        assert_eq!(
            verify_modular_bareiss_ldl_4x4(&cert_ovf),
            CertVerdict::Overflow
        );
        let mut cert_bad_perm = cert_ovf;
        cert_bad_perm.perm = [1, 1, 2, 3];
        assert_eq!(
            verify_modular_bareiss_ldl_4x4(&cert_bad_perm),
            CertVerdict::Reject
        );

        // 6. H1b irrational-normal 4x4 LMI terminal separator over `Z[T]/(T^2 - 2)`:
        // `A = P(a, e, d, j, b, c, f, g) - I_4`, `2 S(1, T) = u0 u0^T + T u1 u1^T`
        // with `u0 = (2, T, 0, 0)` and `u1 = (0, 0, T, 2)` -> `<2 S(1, T), -I_4> = -6 - 6 T < 0`!
        let CertVerdict::Accept(m_sqrt2) = QuotientModulus::new(2, [-2, 0, 1, 0, 0]) else {
            panic!("valid T^2 - 2 modulus");
        };
        let br_sqrt2 = RootBracket {
            lo: 1,
            hi: 2,
            den: 1,
        };
        let q1 = [1, 0, 0, 0];
        let qm1 = [-1, 0, 0, 0];
        let q2 = [2, 0, 0, 0];
        let qm2 = [-2, 0, 0, 0];
        let qm4 = [-4, 0, 0, 0];
        let qt = [0, 1, 0, 0];
        let mut a0_irr = [z; 16];
        a0_irr[0] = qm1;
        a0_irr[5] = qm1;
        a0_irr[10] = qm1;
        a0_irr[15] = qm1;
        let mut dirs_irr = [[z; 16]; MAX_FR_DIRS];
        // dir 0 (a): (0,0)=1, (1,1)=-2
        dirs_irr[0][0] = q1;
        dirs_irr[0][5] = qm2;
        // dir 1 (e): (0,1)=1, (1,0)=1, (2,2)=-2
        dirs_irr[1][1] = q1;
        dirs_irr[1][4] = q1;
        dirs_irr[1][10] = qm2;
        // dir 2 (d): (2,2)=-2, (3,3)=1
        dirs_irr[2][10] = qm2;
        dirs_irr[2][15] = q1;
        // dir 3 (j): (1,1)=-4, (2,3)=1, (3,2)=1
        dirs_irr[3][5] = qm4;
        dirs_irr[3][11] = q1;
        dirs_irr[3][14] = q1;
        // dir 4..7 (b, c, f, g): off-diagonal blocks
        dirs_irr[4][2] = q1;
        dirs_irr[4][8] = q1;
        dirs_irr[5][3] = q1;
        dirs_irr[5][12] = q1;
        dirs_irr[6][6] = q1;
        dirs_irr[6][9] = q1;
        dirs_irr[7][7] = q1;
        dirs_irr[7][13] = q1;

        let fr_irr = FacialReductionStep4 {
            modulus: m_sqrt2,
            bracket: br_sqrt2,
            a0: a0_irr,
            num_dirs: 8,
            dirs: dirs_irr,
            active_factor_count: 2,
            weights: [q1, qt, z, z],
            vectors: [[q2, qt, z, z], [z, z, qt, q2], [z; 4], [z; 4]],
        };
        let CertVerdict::Accept(ver_irr) = verify_facial_reduction_step_4x4(&fr_irr) else {
            panic!(" irrational-normal terminal separator must Accept");
        };
        assert_eq!(ver_irr.kind(), FacialReductionKind::TerminalSeparator);
        assert_eq!(ver_irr.a0_pairing(), [-6, -6, 0, 0]);
        assert_eq!(ver_irr.num_dirs(), 8);
        assert_eq!(ver_irr.active_factor_count(), 2);
        assert_eq!(ver_irr.a0(), &a0_irr);
        assert_eq!(ver_irr.dirs(), &dirs_irr);

        // Breaking direction orthogonality must Reject.
        let mut fr_irr_bad = fr_irr;
        fr_irr_bad.dirs[0][5] = qm1;
        assert_eq!(
            verify_facial_reduction_step_4x4(&fr_irr_bad),
            CertVerdict::Reject
        );

        // 7. H1b Khachiyan-dual first rational facial-reduction exposure over `Z[T]/(T)`:
        // `E_1 = e_0 e_0^T` exposes row/col 0 (`<E_1, A_0> == 0`, `<E_1, dirs> == 0`).
        let CertVerdict::Accept(m_rat) = QuotientModulus::new(1, [0, 1, 0, 0, 0]) else {
            panic!("valid linear modulus T");
        };
        let br_zero = RootBracket {
            lo: -1,
            hi: 1,
            den: 1,
        };
        let mut a0_kh = [z; 16];
        a0_kh[5] = qm1; // -Y selecting (1, 1)
        let mut dirs_kh = [[z; 16]; MAX_FR_DIRS];
        // A direction orthogonal to e_0 e_0^T (entry (0,0) = 0).
        dirs_kh[0][1] = q1;
        dirs_kh[0][4] = q1;
        dirs_kh[0][5] = q1;
        let fr_kh = FacialReductionStep4 {
            modulus: m_rat,
            bracket: br_zero,
            a0: a0_kh,
            num_dirs: 1,
            dirs: dirs_kh,
            active_factor_count: 1,
            weights: [q1, z, z, z],
            vectors: [[q1, z, z, z], [z; 4], [z; 4], [z; 4]],
        };
        let CertVerdict::Accept(ver_kh) = verify_facial_reduction_step_4x4(&fr_kh) else {
            panic!("Khachiyan rational exposure must Accept");
        };
        assert_eq!(ver_kh.kind(), FacialReductionKind::Exposure);
        assert_eq!(ver_kh.a0_pairing(), z);
        assert_eq!(ver_kh.a0(), &a0_kh);
        assert_eq!(ver_kh.dirs(), &dirs_kh);

        // Distinct rank-1 matrices produce distinct `VerifiedModularBareiss4` subjects.
        let mut mat_e0 = [z; 16];
        mat_e0[0] = q1;
        let mut mat_e01 = [z; 16];
        mat_e01[0] = q1;
        mat_e01[1] = q1;
        mat_e01[4] = q1;
        mat_e01[5] = q1;
        let cert_e0 = ModularBareissCert4 {
            modulus: m_rat,
            bracket: br_zero,
            rank: 1,
            perm: [0, 1, 2, 3],
            matrix: mat_e0,
            pivots: [q1, z, z, z],
            columns: [[q1, z, z, z], [z; 4], [z; 4], [z; 4]],
        };
        let cert_e01 = ModularBareissCert4 {
            modulus: m_rat,
            bracket: br_zero,
            rank: 1,
            perm: [0, 1, 2, 3],
            matrix: mat_e01,
            pivots: [q1, z, z, z],
            columns: [[q1, q1, z, z], [z; 4], [z; 4], [z; 4]],
        };
        let CertVerdict::Accept(ver_e0) = verify_modular_bareiss_ldl_4x4(&cert_e0) else {
            panic!("rank-1 e0 matrix must Accept");
        };
        let CertVerdict::Accept(ver_e01) = verify_modular_bareiss_ldl_4x4(&cert_e01) else {
            panic!("rank-1 e0+e1 matrix must Accept");
        };
        assert_eq!(ver_e0.matrix(), &mat_e0);
        assert_eq!(ver_e01.matrix(), &mat_e01);
        assert_ne!(ver_e0, ver_e01);

        // Negative strictly nonzero witness coordinate (`-1`) also certifies `Y(alpha) != 0`.
        let mut fr_kh_neg = fr_kh;
        fr_kh_neg.vectors[0][0] = qm1;
        let CertVerdict::Accept(ver_kh_neg) = verify_facial_reduction_step_4x4(&fr_kh_neg) else {
            panic!("Khachiyan exposure with strictly negative coordinate must Accept");
        };
        assert_eq!(ver_kh_neg.kind(), FacialReductionKind::Exposure);

        // 8. Regression: reducible modulus `m(T) = T (T - 1) = T^2 - T` on `[-1/4, 1/4]`
        // isolating simple root `alpha = 0`, with `A0 = (1 - T) I_4` (strictly PD at `alpha = 0`)
        // and canonical nonzero witness vector `(T, 0, 0, 0)` that VANISHES at `alpha = 0`.
        // `<Y, A0> = T^2 (1 - T) == 0 (mod m)`, yet `Y(0) = 0` exposes no proper face -> Reject.
        let CertVerdict::Accept(m_red) = QuotientModulus::new(2, [0, -1, 1, 0, 0]) else {
            panic!("valid reducible modulus T^2 - T");
        };
        let br_red = RootBracket {
            lo: -1,
            hi: 1,
            den: 4,
        };
        let q1mt = [1, -1, 0, 0];
        let mut a0_pd = [z; 16];
        a0_pd[0] = q1mt;
        a0_pd[5] = q1mt;
        a0_pd[10] = q1mt;
        a0_pd[15] = q1mt;
        let fr_vanishing_witness = FacialReductionStep4 {
            modulus: m_red,
            bracket: br_red,
            a0: a0_pd,
            num_dirs: 0,
            dirs: [[z; 16]; MAX_FR_DIRS],
            active_factor_count: 1,
            weights: [q1, z, z, z],
            vectors: [[qt, z, z, z], [z; 4], [z; 4], [z; 4]],
        };
        assert_eq!(
            verify_facial_reduction_step_4x4(&fr_vanishing_witness),
            CertVerdict::Reject
        );

        // 9. Regression: distinct exposure vectors `e0` and `e1` on the same constant pencil
        // `diag(0, 0, 1, 1)` expose different faces and return distinct sealed witnesses carrying
        // their exact checked `weights()` and `vectors()`.
        let mut a0_two_face = [z; 16];
        a0_two_face[10] = q1;
        a0_two_face[15] = q1;
        let vec_e0 = [[q1, z, z, z], [z; 4], [z; 4], [z; 4]];
        let vec_e1 = [[z, q1, z, z], [z; 4], [z; 4], [z; 4]];
        let fr_face0 = FacialReductionStep4 {
            modulus: m_rat,
            bracket: br_zero,
            a0: a0_two_face,
            num_dirs: 0,
            dirs: [[z; 16]; MAX_FR_DIRS],
            active_factor_count: 1,
            weights: [q1, z, z, z],
            vectors: vec_e0,
        };
        let fr_face1 = FacialReductionStep4 {
            vectors: vec_e1,
            ..fr_face0
        };
        let CertVerdict::Accept(ver_face0) = verify_facial_reduction_step_4x4(&fr_face0) else {
            panic!("exposure e0 on diag(0,0,1,1) must Accept");
        };
        let CertVerdict::Accept(ver_face1) = verify_facial_reduction_step_4x4(&fr_face1) else {
            panic!("exposure e1 on diag(0,0,1,1) must Accept");
        };
        assert_eq!(ver_face0.kind(), FacialReductionKind::Exposure);
        assert_eq!(ver_face1.kind(), FacialReductionKind::Exposure);
        assert_eq!(ver_face0.weights(), &[q1, z, z, z]);
        assert_eq!(ver_face0.vectors(), &vec_e0);
        assert_eq!(ver_face1.vectors(), &vec_e1);
        assert_ne!(ver_face0, ver_face1);

        // 10. Regression: terminal separator with exact pairing `i128::MIN` (`A_0 = diag(i128::MIN, 0, 0, 0)`)
        // must Accept via direct upper-bound check `< 0` without overflowing negation.
        let mut a0_min = [z; 16];
        a0_min[0] = [i128::MIN, 0, 0, 0];
        let fr_min = FacialReductionStep4 {
            modulus: m_rat,
            bracket: br_zero,
            a0: a0_min,
            num_dirs: 0,
            dirs: [[z; 16]; MAX_FR_DIRS],
            active_factor_count: 1,
            weights: [q1, z, z, z],
            vectors: vec_e0,
        };
        let CertVerdict::Accept(ver_min) = verify_facial_reduction_step_4x4(&fr_min) else {
            panic!(
                "terminal separator with i128::MIN pairing must Accept without negation overflow"
            );
        };
        assert_eq!(ver_min.kind(), FacialReductionKind::TerminalSeparator);
        assert_eq!(ver_min.a0_pairing(), [i128::MIN, 0, 0, 0]);

        // 11. Regression: sparse witness `u = (2, 0, 0, 0)` with large off-diagonal
        // `A_0[0, 1] = A_0[1, 0] = i128::MAX` and `A_0[0, 0] = -1` skips identically-zero
        // summands (`u[c] == 0`) instead of overflowing `2 * i128::MAX`, certifying `-4 < 0`.
        let mut a0_sparse = [z; 16];
        a0_sparse[0] = qm1;
        a0_sparse[1] = [i128::MAX, 0, 0, 0];
        a0_sparse[4] = [i128::MAX, 0, 0, 0];
        let fr_sparse = FacialReductionStep4 {
            modulus: m_rat,
            bracket: br_zero,
            a0: a0_sparse,
            num_dirs: 0,
            dirs: [[z; 16]; MAX_FR_DIRS],
            active_factor_count: 1,
            weights: [q1, z, z, z],
            vectors: [[q2, z, z, z], [z; 4], [z; 4], [z; 4]],
        };
        let CertVerdict::Accept(ver_sparse) = verify_facial_reduction_step_4x4(&fr_sparse) else {
            panic!("sparse terminal separator must skip zero witness coordinates without overflow");
        };
        assert_eq!(ver_sparse.kind(), FacialReductionKind::TerminalSeparator);
        assert_eq!(ver_sparse.a0_pairing(), [-4, 0, 0, 0]);

        // 12. Regression: shared-denominator bracket `(-2^64, 2^64, 2^64)` around root `0` of `T`
        // must Accept without overflowing redundant endpoint cross-multiplication.
        let br_scaled = RootBracket {
            lo: -(1i128 << 64),
            hi: 1i128 << 64,
            den: 1i128 << 64,
        };
        let cert_scaled = ModularBareissCert4 {
            modulus: m_rat,
            bracket: br_scaled,
            rank: 0,
            perm: [0, 1, 2, 3],
            matrix: [z; 16],
            pivots: [z; 4],
            columns: [[z; 4]; 4],
        };
        assert!(matches!(
            verify_modular_bareiss_ldl_4x4(&cert_scaled),
            CertVerdict::Accept(_)
        ));

        // 13. Regression: downward simple root of `m(T) = T^2 + i128::MIN * T + 1` on `[0, 1]`
        // (`m(0) = 1 > 0`, `m(1) = i128::MIN + 2 < 0`, `m'(T) in [i128::MIN, i128::MIN + 2] < 0`)
        // must Accept via direct upper-bound sign check without negating `m'`.
        let CertVerdict::Accept(m_down_min) = QuotientModulus::new(2, [1, i128::MIN, 1, 0, 0])
        else {
            panic!("valid quadratic modulus with i128::MIN linear term");
        };
        let br_unit = RootBracket {
            lo: 0,
            hi: 1,
            den: 1,
        };
        let cert_down_min = ModularBareissCert4 {
            modulus: m_down_min,
            bracket: br_unit,
            rank: 0,
            perm: [0, 1, 2, 3],
            matrix: [z; 16],
            pivots: [z; 4],
            columns: [[z; 4]; 4],
        };
        assert!(matches!(
            verify_modular_bareiss_ldl_4x4(&cert_down_min),
            CertVerdict::Accept(_)
        ));

        // 14. Regression: nonpositive active pivots (zero or negative constant, as well as a
        // non-positive polynomial pivot) after two overflowing pivots must be rejected
        // (`Reject`, not `Overflow`).
        let big = [1i128 << 64, 0, 0, 0];
        let neg_one = [-1, 0, 0, 0];
        let cert_zero_pivot = ModularBareissCert4 {
            modulus: m_rat,
            bracket: br_zero,
            rank: 3,
            perm: [0, 1, 2, 3],
            matrix: [z; 16],
            pivots: [big, big, z, z],
            columns: [[big, z, z, z], [z, big, z, z], [z, z, z, z], [z; 4]],
        };
        assert_eq!(
            verify_modular_bareiss_ldl_4x4(&cert_zero_pivot),
            CertVerdict::Reject
        );
        let cert_neg_pivot = ModularBareissCert4 {
            modulus: m_rat,
            bracket: br_zero,
            rank: 3,
            perm: [0, 1, 2, 3],
            matrix: [z; 16],
            pivots: [big, big, neg_one, z],
            columns: [[big, z, z, z], [z, big, z, z], [z, z, neg_one, z], [z; 4]],
        };
        assert_eq!(
            verify_modular_bareiss_ldl_4x4(&cert_neg_pivot),
            CertVerdict::Reject
        );
        let nonpos_poly = [-2, 1, 0, 0]; // T - 2 <= -1 < 0 on [-1, 1]
        let CertVerdict::Accept(m_quad_zero) = QuotientModulus::new(2, [0, 1, 1, 0, 0]) else {
            panic!("valid quadratic modulus T^2 + T");
        };
        let cert_neg_poly_pivot = ModularBareissCert4 {
            modulus: m_quad_zero,
            bracket: RootBracket {
                lo: -1,
                hi: 1,
                den: 4,
            },
            rank: 3,
            perm: [0, 1, 2, 3],
            matrix: [z; 16],
            pivots: [big, big, nonpos_poly, z],
            columns: [
                [big, z, z, z],
                [z, big, z, z],
                [z, z, nonpos_poly, z],
                [z; 4],
            ],
        };
        assert_eq!(
            verify_modular_bareiss_ldl_4x4(&cert_neg_poly_pivot),
            CertVerdict::Reject
        );

        // 15. Regression: opposite endpoint signs across a multi-root bracket must Reject in
        // both `verify_modular_bareiss_ldl_4x4` and `verify_facial_reduction_step_4x4`.
        // For `m(T) = T^3 - T`, `m(-2) = -6 < 0 < 6 = m(2)` but `[-2, 2]` contains three roots
        // (`-1, 0, 1`) and `m'(T) = 3 T^2 - 1` changes sign on `[-2, 2]`. Tightening the exact
        // same certificates to `[2/3, 2]` (where `m(2/3) = -10/27 < 0 < 6 = m(2)` and
        // `m'(T) >= 1/3 > 0`) must Accept, isolating the derivative uniqueness check.
        let CertVerdict::Accept(m_cubic) = QuotientModulus::new(3, [0, -1, 0, 1, 0]) else {
            panic!("valid cubic modulus T^3 - T");
        };
        let br_multi_root = RootBracket {
            lo: -2,
            hi: 2,
            den: 1,
        };
        let br_single_root = RootBracket {
            lo: 2,
            hi: 6,
            den: 3,
        };
        let mut diag1000 = [z; 16];
        diag1000[0] = one;
        let cert_multi_bareiss = ModularBareissCert4 {
            modulus: m_cubic,
            bracket: br_multi_root,
            rank: 1,
            perm: [0, 1, 2, 3],
            matrix: diag1000,
            pivots: [one, z, z, z],
            columns: [[one, z, z, z], [z; 4], [z; 4], [z; 4]],
        };
        assert_eq!(
            verify_modular_bareiss_ldl_4x4(&cert_multi_bareiss),
            CertVerdict::Reject
        );
        let mut cert_single_bareiss = cert_multi_bareiss;
        cert_single_bareiss.bracket = br_single_root;
        assert!(matches!(
            verify_modular_bareiss_ldl_4x4(&cert_single_bareiss),
            CertVerdict::Accept(_)
        ));

        let mut diag_neg1 = [z; 16];
        diag_neg1[0] = [-1, 0, 0, 0];
        let cert_multi_fr = FacialReductionStep4 {
            modulus: m_cubic,
            bracket: br_multi_root,
            num_dirs: 0,
            active_factor_count: 1,
            a0: diag_neg1,
            dirs: [[z; 16]; 8],
            weights: [one, z, z, z],
            vectors: [[one, z, z, z], [z; 4], [z; 4], [z; 4]],
        };
        assert_eq!(
            verify_facial_reduction_step_4x4(&cert_multi_fr),
            CertVerdict::Reject
        );
        let mut cert_single_fr = cert_multi_fr;
        cert_single_fr.bracket = br_single_root;
        assert!(matches!(
            verify_facial_reduction_step_4x4(&cert_single_fr),
            CertVerdict::Accept(_)
        ));

        // 16. Regression: structural zero-matrix requirement for `rank == 0` and structural
        // nonzero-vector requirement for facial reduction must Reject before an overflowing
        // bracket `[1, 2^64]` on `T^2 - 2` triggers `Overflow`.
        let CertVerdict::Accept(m_sqrt2_ovf) = QuotientModulus::new(2, [-2, 0, 1, 0, 0]) else {
            panic!("valid quadratic modulus T^2 - 2");
        };
        let br_ovf = RootBracket {
            lo: 1,
            hi: 1i128 << 64,
            den: 1,
        };
        let cert_r0_nonzero_ovf = ModularBareissCert4 {
            modulus: m_sqrt2_ovf,
            bracket: br_ovf,
            rank: 0,
            perm: [0, 1, 2, 3],
            matrix: diag1000,
            pivots: [z; 4],
            columns: [[z; 4]; 4],
        };
        assert_eq!(
            verify_modular_bareiss_ldl_4x4(&cert_r0_nonzero_ovf),
            CertVerdict::Reject
        );
        let cert_fr_zero_vec_ovf = FacialReductionStep4 {
            modulus: m_sqrt2_ovf,
            bracket: br_ovf,
            a0: [z; 16],
            num_dirs: 0,
            dirs: [[z; 16]; 8],
            active_factor_count: 1,
            weights: [one, z, z, z],
            vectors: [[z; 4]; 4],
        };
        assert_eq!(
            verify_facial_reduction_step_4x4(&cert_fr_zero_vec_ovf),
            CertVerdict::Reject
        );

        // 17. H1b size-4 integral strongly infeasible pencil `A(x) = -I_4 + D(x)` with
        // no rational constant PSD separator (`u^2 = 2 t^2`), certified directly as an exact
        // 2-factor algebraic `TerminalSeparator` over `Z[T]/(T^2 - 2)` on `[1, 2]`:
        // `U(1, alpha) = alpha * [alpha, 1, 0, 0]^T [...] + 2 * [0, 0, 1, alpha]^T [...]`,
        // `tr((-I_4) * U) = -(6 + 3 alpha) < 0` and `tr(D_k * U) = 0` for all 8 directions.
        let m_sqrt2 = m_sqrt2_ovf;
        let br_sqrt2 = RootBracket {
            lo: 1,
            hi: 2,
            den: 1,
        };
        let neg_one: QuotElem = [-1, 0, 0, 0];
        let two: QuotElem = [2, 0, 0, 0];
        let neg_two: QuotElem = [-2, 0, 0, 0];
        let alpha: QuotElem = [0, 1, 0, 0];
        let mut a0_irrational = [z; 16];
        a0_irrational[0] = neg_one;
        a0_irrational[5] = neg_one;
        a0_irrational[10] = neg_one;
        a0_irrational[15] = neg_one;
        let mut dirs_irrational = [[z; 16]; 8];
        // dir 0 (a): (-1) at (0,0), (+2) at (1,1)
        dirs_irrational[0][0] = neg_one;
        dirs_irrational[0][5] = two;
        // dir 1 (b): (-2) at (0,0), (+1) at (2,3) and (3,2)
        dirs_irrational[1][0] = neg_two;
        dirs_irrational[1][11] = one;
        dirs_irrational[1][14] = one;
        // dir 2 (c): (-1) at (0,1) and (1,0), (+2) at (2,2)
        dirs_irrational[2][1] = neg_one;
        dirs_irrational[2][4] = neg_one;
        dirs_irrational[2][10] = two;
        // dir 3 (d): (-1) at (0,1) and (1,0), (+1) at (3,3)
        dirs_irrational[3][1] = neg_one;
        dirs_irrational[3][4] = neg_one;
        dirs_irrational[3][15] = one;
        // dirs 4..7 (e, f, g, h): symmetric off-diagonal block entries (0,2), (0,3), (1,2), (1,3)
        dirs_irrational[4][2] = one;
        dirs_irrational[4][8] = one;
        dirs_irrational[5][3] = one;
        dirs_irrational[5][12] = one;
        dirs_irrational[6][6] = one;
        dirs_irrational[6][9] = one;
        dirs_irrational[7][7] = one;
        dirs_irrational[7][13] = one;

        let cert_irrational_normal = FacialReductionStep4 {
            modulus: m_sqrt2,
            bracket: br_sqrt2,
            a0: a0_irrational,
            num_dirs: 8,
            dirs: dirs_irrational,
            active_factor_count: 2,
            weights: [alpha, two, z, z],
            vectors: [[alpha, one, z, z], [z, z, one, alpha], [z; 4], [z; 4]],
        };
        let CertVerdict::Accept(ver_irrational) =
            verify_facial_reduction_step_4x4(&cert_irrational_normal)
        else {
            panic!("expected TerminalSeparator size-4 irrational-separator pencil");
        };
        assert_eq!(
            ver_irrational.kind(),
            FacialReductionKind::TerminalSeparator
        );
        // tr((-I_4) * U) = -(6 + 3 alpha) = [-6, -3, 0, 0] in Z[T]/(T^2 - 2).
        assert_eq!(ver_irrational.a0_pairing(), [-6, -3, 0, 0]);
    }
}
