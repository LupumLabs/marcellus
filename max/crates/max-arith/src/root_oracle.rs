//! Division-free, allocation-free checked `i128` real-root sign oracles over
//! `Z[T]/(m(T))` for moduli of degree `1..=8`.
//!
//! Enforces the two-layer trusted verification boundary by construction:
//!
//! 1. [`verify_bernstein_open_pos`], [`verify_bernstein_closed_pos`],
//!    [`verify_bernstein_open_neg`], and [`verify_bernstein_closed_neg`]
//!    compute cleared unnormalized integer Bernstein coefficients `C_j` via
//!    the division-free homogeneous Horner recurrence `(B3)`, avoiding
//!    interval-Horner dependency overestimation on many brackets while
//!    remaining incomplete at fixed native degree (e.g., `8 T^2 - 8 T + 3` on
//!    `[0, 1]` has true minimum `1` but normalized native lower bound `-1`).
//! 2. [`verify_prs_tarski_query`] validates positive-scaled signed polynomial
//!    remainder sequences (`c m' p = Q_0 m + P_1`,
//!    `a_i P_{i-1} = Q_i P_i - b_i P_{i+1}`, terminal `a_k P_{k-1} = Q_k P_k`)
//!    and returns the exact distinct-root sign sum `LocalSignSum(m, p, a/q, b/q)`
//!    with zero division and zero squarefreeness assumption.
//! 3. [`verify_isolated_root_prs`] mints a [`VerifiedIsolatedRoot`] witness
//!    only after certifying `LocalSignSum(m, 1, a/q, b/q) == 1`. Downstream
//!    [`verify_prs_root_sign`] and [`verify_bernstein_root_sign`] require a
//!    [`VerifiedIsolatedRoot`] tied to the exact modulus and bracket, making
//!    unisolated root-sign or zero claims unrepresentable.
//! 4. [`hermite_matrix_4x4`], [`verify_hermite_congruence_4x4`],
//!    [`verify_hermite_localized_sign_4x4`], [`verify_hermite_open_tarski_4x4`],
//!    [`combine_tarski_root_counts`], and [`verify_hermite_open_root_counts_4x4`]
//!    provide the optional Format C congruence-inertia signature channel
//!    (`c U^T H U = diag(d)`, `U V = k I_4`, `c > 0`, `k != 0`), endpoint-corrected
//!    open-interval Tarski queries, and certificate-backed three-query
//!    distinct-root sign-partition counts with zero division.
//!
//! All public entry points use `#![no_std]`, fixed stack arrays, checked `i128`
//! arithmetic, and flat single-level loops suitable for direct Charon/Aeneas
//! extraction.

use crate::CertVerdict;

/// Maximum supported modulus and Bernstein polynomial degree (`d <= 8`).
pub const MAX_ORACLE_DEG: usize = 8;

/// Maximum supported polynomial degree in intermediate PRS convolutions (`2 * d = 16`).
pub const MAX_CONV_DEG: usize = 16;

/// Coefficient array width for bounded polynomials (`MAX_CONV_DEG + 1 = 17`).
pub const POLY_SLOTS: usize = MAX_CONV_DEG + 1;

/// Maximum number of polynomials in a reduced-seed PRS (`d + 1 = 9`).
pub const MAX_PRS_LEN: usize = MAX_ORACLE_DEG + 1;

/// Maximum number of recurrence/terminal steps in a PRS (`d = 8`).
pub const MAX_PRS_STEPS: usize = MAX_ORACLE_DEG;

/// Pascal's triangle rows `0..=8` (max entry `70`), avoiding online division
/// or nested binomial loops.
const PASCAL_8: [[i128; 9]; 9] = [
    [1, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, 1, 0, 0, 0, 0, 0, 0, 0],
    [1, 2, 1, 0, 0, 0, 0, 0, 0],
    [1, 3, 3, 1, 0, 0, 0, 0, 0],
    [1, 4, 6, 4, 1, 0, 0, 0, 0],
    [1, 5, 10, 10, 5, 1, 0, 0, 0],
    [1, 6, 15, 20, 15, 6, 1, 0, 0],
    [1, 7, 21, 35, 35, 21, 7, 1, 0],
    [1, 8, 28, 56, 70, 56, 28, 8, 1],
];

/// Open rational root bracket `(lo / den, hi / den)` with validated invariants
/// `den > 0` and `lo < hi`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct OracleBracket {
    lo: i128,
    hi: i128,
    den: i128,
}

impl OracleBracket {
    /// Validates and constructs an open rational bracket `(lo / den, hi / den)`.
    ///
    /// Rejects non-positive denominators (`den <= 0`) and empty or inverted
    /// intervals (`lo >= hi`).
    #[must_use]
    pub const fn new(lo: i128, hi: i128, den: i128) -> CertVerdict<Self> {
        if den <= 0 || lo >= hi {
            return CertVerdict::Reject;
        }
        CertVerdict::Accept(Self { lo, hi, den })
    }

    /// Lower endpoint numerator.
    #[must_use]
    pub const fn lo(&self) -> i128 {
        self.lo
    }

    /// Upper endpoint numerator (`lo < hi`).
    #[must_use]
    pub const fn hi(&self) -> i128 {
        self.hi
    }

    /// Strict positive shared denominator (`den > 0`).
    #[must_use]
    pub const fn den(&self) -> i128 {
        self.den
    }
}

/// Canonical integer polynomial `sum_{i=0}^{deg} coeffs[i] T^i` with
/// `deg <= MAX_CONV_DEG`, nonzero leading coefficient when `deg > 0`, and zero
/// trailing padding for `i > deg`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundedPoly {
    deg: usize,
    coeffs: [i128; POLY_SLOTS],
}

#[inline(never)]
const fn trailing_slots_zero(coeffs: &[i128; POLY_SLOTS], deg: usize) -> bool {
    let mut i = deg + 1;
    let mut ok = true;
    while i < POLY_SLOTS && ok {
        if coeffs[i] != 0 {
            ok = false;
        }
        i += 1;
    }
    ok
}

impl BoundedPoly {
    /// Validates and constructs a canonical bounded integer polynomial.
    ///
    /// Rejects `deg > MAX_CONV_DEG`, zero leading coefficients when `deg > 0`,
    /// and any nonzero coefficient above `deg`.
    #[must_use]
    pub const fn new(deg: usize, coeffs: [i128; POLY_SLOTS]) -> CertVerdict<Self> {
        if deg > MAX_CONV_DEG {
            return CertVerdict::Reject;
        }
        if deg > 0 && coeffs[deg] == 0 {
            return CertVerdict::Reject;
        }
        if !trailing_slots_zero(&coeffs, deg) {
            return CertVerdict::Reject;
        }
        CertVerdict::Accept(Self { deg, coeffs })
    }

    /// Returns the zero polynomial (`deg = 0`, all coefficients `0`).
    #[must_use]
    pub const fn zero() -> Self {
        Self {
            deg: 0,
            coeffs: [0i128; POLY_SLOTS],
        }
    }

    /// Returns the constant `1` polynomial (`deg = 0`, `coeffs[0] = 1`).
    #[must_use]
    pub const fn one() -> Self {
        let mut coeffs = [0i128; POLY_SLOTS];
        coeffs[0] = 1;
        Self { deg: 0, coeffs }
    }

    /// Declared canonical degree (`0..=16`).
    #[must_use]
    pub const fn deg(&self) -> usize {
        self.deg
    }

    /// Raw coefficient array `[c_0, ..., c_16]`.
    #[must_use]
    pub const fn coeffs(&self) -> [i128; POLY_SLOTS] {
        self.coeffs
    }

    /// Returns `true` iff this polynomial is identically zero.
    #[must_use]
    pub const fn is_zero(&self) -> bool {
        self.deg == 0 && self.coeffs[0] == 0
    }

    /// Returns `true` iff this polynomial is identically `1`.
    #[must_use]
    pub const fn is_one(&self) -> bool {
        self.deg == 0 && self.coeffs[0] == 1
    }
}

#[inline(never)]
const fn poly_is_valid_bounded(p: &BoundedPoly, max_deg: usize) -> bool {
    if p.deg > max_deg || p.deg > MAX_CONV_DEG {
        return false;
    }
    if p.deg > 0 && p.coeffs[p.deg] == 0 {
        return false;
    }
    trailing_slots_zero(&p.coeffs, p.deg)
}

#[inline(never)]
const fn coeffs_eq(a: &[i128; POLY_SLOTS], b: &[i128; POLY_SLOTS]) -> bool {
    let mut i = 0usize;
    let mut ok = true;
    while i < POLY_SLOTS && ok {
        if a[i] != b[i] {
            ok = false;
        }
        i += 1;
    }
    ok
}

#[inline(never)]
const fn poly_eq(a: &BoundedPoly, b: &BoundedPoly) -> bool {
    a.deg == b.deg && coeffs_eq(&a.coeffs, &b.coeffs)
}

/// Evaluates the denominator-cleared integer value `den^deg * p(num / den)`
/// without division.
///
/// Rejects `den <= 0` or a non-canonical polynomial; returns `Overflow` if
/// checked `i128` arithmetic overflows.
#[must_use]
#[inline(never)]
pub const fn eval_cleared_poly(poly: &BoundedPoly, num: i128, den: i128) -> CertVerdict<i128> {
    if den <= 0 || !poly_is_valid_bounded(poly, MAX_CONV_DEG) {
        return CertVerdict::Reject;
    }
    let mut acc = poly.coeffs[poly.deg];
    let mut den_pow = 1i128;
    let mut idx = poly.deg;
    let mut overflow = false;
    while idx > 0 && !overflow {
        idx -= 1;
        if let Some(next_den) = den_pow.checked_mul(den) {
            if let Some(scaled_acc) = acc.checked_mul(num) {
                if let Some(term) = poly.coeffs[idx].checked_mul(next_den) {
                    if let Some(sum) = scaled_acc.checked_add(term) {
                        den_pow = next_den;
                        acc = sum;
                    } else {
                        overflow = true;
                    }
                } else {
                    overflow = true;
                }
            } else {
                overflow = true;
            }
        } else {
            overflow = true;
        }
    }
    if overflow {
        CertVerdict::Overflow
    } else {
        CertVerdict::Accept(acc)
    }
}

/// Verified unnormalized integer Bernstein coefficients `C_0, ..., C_n`
/// satisfying `den^n * p((lo + (hi - lo) u) / den) = sum_{j=0}^n C_j u^j (1 - u)^{n - j}`
/// for `u in [0, 1]` and `n = degree <= 8`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BernsteinCoeffs {
    degree: usize,
    coeffs: [i128; MAX_PRS_LEN],
}

impl BernsteinCoeffs {
    /// Polynomial degree `n <= 8`.
    #[must_use]
    pub const fn degree(&self) -> usize {
        self.degree
    }

    /// Unnormalized integer Bernstein coefficients (`0` for slots `> degree`).
    #[must_use]
    pub const fn coeffs(&self) -> [i128; MAX_PRS_LEN] {
        self.coeffs
    }
}

#[inline(never)]
const fn bernstein_row_step(
    prev: &[i128; MAX_PRS_LEN],
    lo: i128,
    hi: i128,
    scaled_c: i128,
    k: usize,
) -> Option<[i128; MAX_PRS_LEN]> {
    let mut next = [0i128; MAX_PRS_LEN];
    let mut j = 0usize;
    let mut overflow = false;
    while j <= k && !overflow {
        let f_j = if j < k { prev[j] } else { 0 };
        let f_prev = if j > 0 { prev[j - 1] } else { 0 };
        let binom = PASCAL_8[k][j];
        if let Some(tx) = lo.checked_mul(f_j) {
            if let Some(ty) = hi.checked_mul(f_prev) {
                if let Some(tz) = scaled_c.checked_mul(binom) {
                    if let Some(xy) = tx.checked_add(ty) {
                        if let Some(total) = xy.checked_add(tz) {
                            next[j] = total;
                        } else {
                            overflow = true;
                        }
                    } else {
                        overflow = true;
                    }
                } else {
                    overflow = true;
                }
            } else {
                overflow = true;
            }
        } else {
            overflow = true;
        }
        j += 1;
    }
    if overflow { None } else { Some(next) }
}

/// Computes unnormalized integer Bernstein coefficients `C_0, ..., C_n` of `poly`
/// on `bracket` via the division-free homogeneous Horner recurrence `(B3)`.
#[must_use]
#[inline(never)]
pub const fn compute_bernstein_coeffs(
    poly: &BoundedPoly,
    bracket: OracleBracket,
) -> CertVerdict<BernsteinCoeffs> {
    if bracket.den <= 0 || bracket.lo >= bracket.hi || !poly_is_valid_bounded(poly, MAX_ORACLE_DEG)
    {
        return CertVerdict::Reject;
    }
    let n = poly.deg;
    let mut cur = [0i128; MAX_PRS_LEN];
    cur[0] = poly.coeffs[n];
    let mut q_pow = 1i128;
    let mut k = 1usize;
    let mut overflow = false;
    while k <= n && !overflow {
        if let Some(next_q) = q_pow.checked_mul(bracket.den) {
            if let Some(scaled_c) = poly.coeffs[n - k].checked_mul(next_q) {
                if let Some(next_row) =
                    bernstein_row_step(&cur, bracket.lo, bracket.hi, scaled_c, k)
                {
                    q_pow = next_q;
                    cur = next_row;
                } else {
                    overflow = true;
                }
            } else {
                overflow = true;
            }
        } else {
            overflow = true;
        }
        k += 1;
    }
    if overflow {
        CertVerdict::Overflow
    } else {
        CertVerdict::Accept(BernsteinCoeffs {
            degree: n,
            coeffs: cur,
        })
    }
}

#[inline(never)]
const fn check_bernstein_all_nonneg_some_pos(b: &BernsteinCoeffs) -> bool {
    let mut j = 0usize;
    let mut all_nn = true;
    let mut any_pos = false;
    while j <= b.degree && all_nn {
        let v = b.coeffs[j];
        if v < 0 {
            all_nn = false;
        } else if v > 0 {
            any_pos = true;
        }
        j += 1;
    }
    all_nn && any_pos
}

#[inline(never)]
const fn check_bernstein_all_nonpos_some_neg(b: &BernsteinCoeffs) -> bool {
    let mut j = 0usize;
    let mut all_np = true;
    let mut any_neg = false;
    while j <= b.degree && all_np {
        let v = b.coeffs[j];
        if v > 0 {
            all_np = false;
        } else if v < 0 {
            any_neg = true;
        }
        j += 1;
    }
    all_np && any_neg
}

/// Certifies strict positivity `p(x) > 0` for every `x` in the **open** bracket
/// `(lo / den, hi / den)` via cleared unnormalized integer Bernstein
/// coefficients (`forall j, C_j >= 0` and `exists j, C_j > 0`).
///
/// Rejects if the native-degree Bernstein enclosure cannot certify positivity
/// (this does not prove `p` fails to be positive).
#[must_use]
pub const fn verify_bernstein_open_pos(
    poly: &BoundedPoly,
    bracket: OracleBracket,
) -> CertVerdict<BernsteinCoeffs> {
    let b = match compute_bernstein_coeffs(poly, bracket) {
        CertVerdict::Accept(v) => v,
        CertVerdict::Reject => return CertVerdict::Reject,
        CertVerdict::Overflow => return CertVerdict::Overflow,
    };
    if check_bernstein_all_nonneg_some_pos(&b) {
        CertVerdict::Accept(b)
    } else {
        CertVerdict::Reject
    }
}

/// Certifies strict positivity `p(x) > 0` across the **closed** bracket
/// `[lo / den, hi / den]` (`forall j, C_j >= 0`, `C_0 > 0`, and `C_n > 0`).
#[must_use]
pub const fn verify_bernstein_closed_pos(
    poly: &BoundedPoly,
    bracket: OracleBracket,
) -> CertVerdict<BernsteinCoeffs> {
    let b = match compute_bernstein_coeffs(poly, bracket) {
        CertVerdict::Accept(v) => v,
        CertVerdict::Reject => return CertVerdict::Reject,
        CertVerdict::Overflow => return CertVerdict::Overflow,
    };
    if check_bernstein_all_nonneg_some_pos(&b) && b.coeffs[0] > 0 && b.coeffs[b.degree] > 0 {
        CertVerdict::Accept(b)
    } else {
        CertVerdict::Reject
    }
}

/// Certifies strict negativity `p(x) < 0` for every `x` in the **open** bracket
/// `(lo / den, hi / den)` (`forall j, C_j <= 0` and `exists j, C_j < 0`).
#[must_use]
pub const fn verify_bernstein_open_neg(
    poly: &BoundedPoly,
    bracket: OracleBracket,
) -> CertVerdict<BernsteinCoeffs> {
    let b = match compute_bernstein_coeffs(poly, bracket) {
        CertVerdict::Accept(v) => v,
        CertVerdict::Reject => return CertVerdict::Reject,
        CertVerdict::Overflow => return CertVerdict::Overflow,
    };
    if check_bernstein_all_nonpos_some_neg(&b) {
        CertVerdict::Accept(b)
    } else {
        CertVerdict::Reject
    }
}

/// Certifies strict negativity `p(x) < 0` across the **closed** bracket
/// `[lo / den, hi / den]` (`forall j, C_j <= 0`, `C_0 < 0`, and `C_n < 0`).
#[must_use]
pub const fn verify_bernstein_closed_neg(
    poly: &BoundedPoly,
    bracket: OracleBracket,
) -> CertVerdict<BernsteinCoeffs> {
    let b = match compute_bernstein_coeffs(poly, bracket) {
        CertVerdict::Accept(v) => v,
        CertVerdict::Reject => return CertVerdict::Reject,
        CertVerdict::Overflow => return CertVerdict::Overflow,
    };
    if check_bernstein_all_nonpos_some_neg(&b) && b.coeffs[0] < 0 && b.coeffs[b.degree] < 0 {
        CertVerdict::Accept(b)
    } else {
        CertVerdict::Reject
    }
}

#[inline(never)]
const fn poly_mul_row(a_i: i128, i: usize, b: &BoundedPoly, acc: &mut [i128; POLY_SLOTS]) -> bool {
    let mut j = 0usize;
    let mut ok = true;
    while j <= b.deg && ok {
        if let Some(prod) = a_i.checked_mul(b.coeffs[j]) {
            if let Some(sum) = acc[i + j].checked_add(prod) {
                acc[i + j] = sum;
            } else {
                ok = false;
            }
        } else {
            ok = false;
        }
        j += 1;
    }
    ok
}

#[inline(never)]
const fn poly_mul_raw(a: &BoundedPoly, b: &BoundedPoly) -> Option<[i128; POLY_SLOTS]> {
    if a.deg + b.deg > MAX_CONV_DEG {
        return None;
    }
    let mut acc = [0i128; POLY_SLOTS];
    let mut i = 0usize;
    let mut ok = true;
    while i <= a.deg && ok {
        if !poly_mul_row(a.coeffs[i], i, b, &mut acc) {
            ok = false;
        }
        i += 1;
    }
    if ok { Some(acc) } else { None }
}

#[inline(never)]
const fn poly_scale_raw(
    scale: i128,
    coeffs: &[i128; POLY_SLOTS],
    deg: usize,
) -> Option<[i128; POLY_SLOTS]> {
    let mut out = [0i128; POLY_SLOTS];
    let mut i = 0usize;
    let mut ok = true;
    while i <= deg && ok {
        if let Some(v) = scale.checked_mul(coeffs[i]) {
            out[i] = v;
        } else {
            ok = false;
        }
        i += 1;
    }
    if ok { Some(out) } else { None }
}

#[inline(never)]
const fn poly_add_raw(
    a: &[i128; POLY_SLOTS],
    b: &[i128; POLY_SLOTS],
) -> Option<[i128; POLY_SLOTS]> {
    let mut out = [0i128; POLY_SLOTS];
    let mut i = 0usize;
    let mut ok = true;
    while i < POLY_SLOTS && ok {
        if let Some(v) = a[i].checked_add(b[i]) {
            out[i] = v;
        } else {
            ok = false;
        }
        i += 1;
    }
    if ok { Some(out) } else { None }
}

#[inline(never)]
const fn poly_sub_raw(
    a: &[i128; POLY_SLOTS],
    b: &[i128; POLY_SLOTS],
) -> Option<[i128; POLY_SLOTS]> {
    let mut out = [0i128; POLY_SLOTS];
    let mut i = 0usize;
    let mut ok = true;
    while i < POLY_SLOTS && ok {
        if let Some(v) = a[i].checked_sub(b[i]) {
            out[i] = v;
        } else {
            ok = false;
        }
        i += 1;
    }
    if ok { Some(out) } else { None }
}

#[inline(never)]
const fn poly_derivative(m: &BoundedPoly) -> Option<BoundedPoly> {
    if m.deg == 0 {
        return Some(BoundedPoly::zero());
    }
    let mut coeffs = [0i128; POLY_SLOTS];
    let mut i = 1usize;
    let mut ok = true;
    while i <= m.deg && ok {
        if let Some(v) = (i as i128).checked_mul(m.coeffs[i]) {
            coeffs[i - 1] = v;
        } else {
            ok = false;
        }
        i += 1;
    }
    if ok {
        Some(BoundedPoly {
            deg: m.deg - 1,
            coeffs,
        })
    } else {
        None
    }
}

/// One step of a positive-scaled signed polynomial remainder sequence:
/// - non-terminal (`i < len - 1`): `scale_prev * P_{i-1} = quotient * P_i - scale_next * P_{i+1}`
///   with `scale_prev > 0`, `scale_next > 0`;
/// - terminal (`i == len - 1`): `scale_prev * P_{i-1} = quotient * P_i`
///   with `scale_prev > 0`, `scale_next == 0`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SignedPrsStep {
    /// Strict positive scaling factor `a_i > 0` on `P_{i-1}`.
    pub scale_prev: i128,
    /// Integer quotient witness `Q_i` (`deg <= 8`).
    pub quotient: BoundedPoly,
    /// Strict positive scaling factor `b_i > 0` on `P_{i+1}` (`0` on terminal step).
    pub scale_next: i128,
    /// `true` iff this step is the mandatory terminal divisibility witness `(S4)`.
    pub terminal: bool,
}

impl SignedPrsStep {
    /// Inactive zero padding step for slots `>= len - 1`.
    #[must_use]
    pub const fn unused() -> Self {
        Self {
            scale_prev: 0,
            quotient: BoundedPoly::zero(),
            scale_next: 0,
            terminal: false,
        }
    }
}

/// Proof-carrying positive-scaled signed PRS certificate for
/// `LocalSignSum(modulus, query_poly, lo/den, hi/den)`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SignedPrsCert {
    /// Monic integer modulus `m` of degree `1..=8`.
    pub modulus: BoundedPoly,
    /// Query polynomial `p` of degree `< deg(m)`.
    pub query_poly: BoundedPoly,
    /// Strict positive seed clearing scale `c > 0` (`1` suffices for monic `m`;
    /// any positive integer satisfying the seed identity is accepted).
    pub seed_scale: i128,
    /// Seed quotient `Q_0` satisfying `seed_scale * m' * p = Q_0 * m + P_1`.
    pub seed_quotient: BoundedPoly,
    /// Active sequence length `1..=9` (`len == 1` encodes identically zero seed `P_1 = 0`).
    pub len: usize,
    /// PRS polynomials `P_0, ..., P_{len-1}` (`P_0 == modulus`, strictly decreasing degrees).
    pub seq: [BoundedPoly; MAX_PRS_LEN],
    /// Recurrence and terminal steps `steps[0..len-1]` (inactive slots unused).
    pub steps: [SignedPrsStep; MAX_PRS_STEPS],
}

#[inline(never)]
const fn validate_prs_seq_structure(cert: &SignedPrsCert) -> bool {
    let mut i = 0usize;
    let mut prev_deg = MAX_ORACLE_DEG + 1;
    let mut ok = true;
    while i < cert.len && ok {
        let cur_deg = cert.seq[i].deg;
        let cur_zero = cert.seq[i].is_zero();
        let valid = poly_is_valid_bounded(&cert.seq[i], MAX_ORACLE_DEG);
        if !valid || (i > 0 && (cur_deg >= prev_deg || cur_zero)) {
            ok = false;
        }
        prev_deg = cur_deg;
        i += 1;
    }
    ok
}

#[inline(never)]
const fn step_structure_valid(s: &SignedPrsStep, expected_q_deg: usize, is_last: bool) -> bool {
    let scale_next = s.scale_next;
    let scale_prev = s.scale_prev;
    let terminal = s.terminal;
    let q_deg = s.quotient.deg;
    let q_zero = s.quotient.is_zero();
    let scale_ok = if is_last {
        scale_next == 0
    } else {
        scale_next > 0
    };
    if scale_prev <= 0 || terminal != is_last || !scale_ok || q_zero || q_deg != expected_q_deg {
        return false;
    }
    poly_is_valid_bounded(&s.quotient, MAX_ORACLE_DEG)
}

#[inline(never)]
const fn validate_prs_steps_structure(cert: &SignedPrsCert) -> bool {
    let mut i = 1usize;
    let mut ok = true;
    while i < cert.len && ok {
        let is_last = i + 1 == cert.len;
        let prev_deg = cert.seq[i - 1].deg;
        let cur_deg = cert.seq[i].deg;
        if prev_deg <= cur_deg
            || !step_structure_valid(&cert.steps[i - 1], prev_deg - cur_deg, is_last)
        {
            ok = false;
        }
        i += 1;
    }
    ok
}

#[inline(never)]
const fn seed_quotient_structure_valid(query: &BoundedPoly, seed_q: &BoundedPoly) -> bool {
    if !poly_is_valid_bounded(seed_q, MAX_ORACLE_DEG) {
        return false;
    }
    if query.deg == 0 {
        seed_q.is_zero()
    } else {
        !seed_q.is_zero() && seed_q.deg == query.deg - 1
    }
}

#[inline(never)]
const fn check_prs_step_identity(cert: &SignedPrsCert, i: usize) -> CertVerdict<()> {
    let s = &cert.steps[i - 1];
    let Some(lhs) = poly_scale_raw(s.scale_prev, &cert.seq[i - 1].coeffs, cert.seq[i - 1].deg)
    else {
        return CertVerdict::Overflow;
    };
    let Some(qp) = poly_mul_raw(&s.quotient, &cert.seq[i]) else {
        return CertVerdict::Overflow;
    };
    let rhs = if s.terminal {
        qp
    } else {
        let Some(bp) = poly_scale_raw(s.scale_next, &cert.seq[i + 1].coeffs, cert.seq[i + 1].deg)
        else {
            return CertVerdict::Overflow;
        };
        let Some(diff) = poly_sub_raw(&qp, &bp) else {
            return CertVerdict::Overflow;
        };
        diff
    };
    if coeffs_eq(&lhs, &rhs) {
        CertVerdict::Accept(())
    } else {
        CertVerdict::Reject
    }
}

const fn sign_i128(v: i128) -> i8 {
    if v > 0 {
        1
    } else if v < 0 {
        -1
    } else {
        0
    }
}

#[inline(never)]
const fn count_prs_variations(cert: &SignedPrsCert, bracket: OracleBracket) -> CertVerdict<i32> {
    let mut va = 0i32;
    let mut vb = 0i32;
    let mut last_a = 0i8;
    let mut last_b = 0i8;
    let mut i = 0usize;
    let mut status = 0u8;
    while i < cert.len && status == 0 {
        let xa = match eval_cleared_poly(&cert.seq[i], bracket.lo, bracket.den) {
            CertVerdict::Accept(v) => v,
            CertVerdict::Reject => {
                status = 1;
                0
            }
            CertVerdict::Overflow => {
                status = 2;
                0
            }
        };
        if status == 0 {
            let xb = match eval_cleared_poly(&cert.seq[i], bracket.hi, bracket.den) {
                CertVerdict::Accept(v) => v,
                CertVerdict::Reject => {
                    status = 1;
                    0
                }
                CertVerdict::Overflow => {
                    status = 2;
                    0
                }
            };
            if status == 0 {
                let sa = sign_i128(xa);
                if sa != 0 {
                    if last_a != 0 && last_a != sa {
                        va += 1;
                    }
                    last_a = sa;
                }
                let sb = sign_i128(xb);
                if sb != 0 {
                    if last_b != 0 && last_b != sb {
                        vb += 1;
                    }
                    last_b = sb;
                }
            }
        }
        i += 1;
    }
    if status == 1 {
        CertVerdict::Reject
    } else if status == 2 {
        CertVerdict::Overflow
    } else {
        CertVerdict::Accept(va - vb)
    }
}

#[inline(never)]
const fn check_endpoints_nonzero(modulus: &BoundedPoly, bracket: OracleBracket) -> CertVerdict<()> {
    let ev_lo = eval_cleared_poly(modulus, bracket.lo, bracket.den);
    let ev_hi = eval_cleared_poly(modulus, bracket.hi, bracket.den);
    let lo_reject = match ev_lo {
        CertVerdict::Accept(0) | CertVerdict::Reject => true,
        CertVerdict::Accept(_) | CertVerdict::Overflow => false,
    };
    let hi_reject = match ev_hi {
        CertVerdict::Accept(0) | CertVerdict::Reject => true,
        CertVerdict::Accept(_) | CertVerdict::Overflow => false,
    };
    if lo_reject || hi_reject {
        return CertVerdict::Reject;
    }
    let lo_over = matches!(ev_lo, CertVerdict::Overflow);
    let hi_over = matches!(ev_hi, CertVerdict::Overflow);
    if lo_over || hi_over {
        return CertVerdict::Overflow;
    }
    CertVerdict::Accept(())
}

/// Low-level checked positive-scaled signed-PRS verifier returning the exact
/// distinct-root Tarski query `LocalSignSum(m, p, lo/den, hi/den)`.
///
/// Structural checks (including exact quotient degrees for the seed and every
/// active PRS step) run strictly before endpoint evaluation and checked
/// polynomial multiplications so malformed certificates return `Reject` rather
/// than `Overflow`. A successfully evaluated zero endpoint (`m(lo/den) == 0`
/// or `m(hi/den) == 0`) always returns `Reject`, even when the open interior
/// isolates a root or evaluation at the opposite endpoint overflows; if
/// cleared endpoint evaluation itself overflows `i128` (for example at large
/// denominators where `den^deg` overflows) without a zero endpoint, the
/// verifier returns `Overflow`.
///
/// `Accept(q)` certifies the value of the sum `sum_{alpha in (lo/den, hi/den), m(alpha) = 0} sign(p(alpha))`;
/// it does NOT by itself certify unique root isolation. Use
/// [`verify_isolated_root_prs`] followed by [`verify_prs_root_sign`] for
/// isolated-root sign certification.
#[must_use]
pub const fn verify_prs_tarski_query(
    cert: &SignedPrsCert,
    bracket: OracleBracket,
) -> CertVerdict<i32> {
    if bracket.den <= 0
        || bracket.lo >= bracket.hi
        || cert.seed_scale <= 0
        || !poly_is_valid_bounded(&cert.modulus, MAX_ORACLE_DEG)
        || cert.modulus.deg < 1
        || cert.modulus.coeffs[cert.modulus.deg] != 1
        || !poly_is_valid_bounded(&cert.query_poly, cert.modulus.deg - 1)
        || !seed_quotient_structure_valid(&cert.query_poly, &cert.seed_quotient)
        || cert.len < 1
        || cert.len > MAX_PRS_LEN
        || !poly_eq(&cert.modulus, &cert.seq[0])
        || !validate_prs_seq_structure(cert)
        || !validate_prs_steps_structure(cert)
    {
        return CertVerdict::Reject;
    }

    // Rule out roots of `m` at bracket endpoints before running full PRS checks
    // (a verified zero endpoint takes precedence over overflow at the opposite endpoint).
    match check_endpoints_nonzero(&cert.modulus, bracket) {
        CertVerdict::Accept(()) => {}
        CertVerdict::Reject => return CertVerdict::Reject,
        CertVerdict::Overflow => return CertVerdict::Overflow,
    }

    // Check seed identity `(S2)`: `seed_scale * m' * p == seed_quotient * m + P_1`.
    let Some(der) = poly_derivative(&cert.modulus) else {
        return CertVerdict::Overflow;
    };
    let Some(der_p) = poly_mul_raw(&der, &cert.query_poly) else {
        return CertVerdict::Overflow;
    };
    let der_p_deg = der.deg + cert.query_poly.deg;
    let Some(lhs) = poly_scale_raw(cert.seed_scale, &der_p, der_p_deg) else {
        return CertVerdict::Overflow;
    };
    let Some(qm) = poly_mul_raw(&cert.seed_quotient, &cert.modulus) else {
        return CertVerdict::Overflow;
    };
    let rhs = if cert.len > 1 {
        let Some(sum) = poly_add_raw(&qm, &cert.seq[1].coeffs) else {
            return CertVerdict::Overflow;
        };
        sum
    } else {
        qm
    };
    if !coeffs_eq(&lhs, &rhs) {
        return CertVerdict::Reject;
    }

    // Check recurrence `(S3)` and mandatory terminal identity `(S4)`.
    let mut i = 1usize;
    let mut step_status = 0u8;
    while i < cert.len && step_status == 0 {
        match check_prs_step_identity(cert, i) {
            CertVerdict::Accept(()) => {}
            CertVerdict::Reject => step_status = 1,
            CertVerdict::Overflow => step_status = 2,
        }
        i += 1;
    }
    if step_status == 1 {
        return CertVerdict::Reject;
    }
    if step_status == 2 {
        return CertVerdict::Overflow;
    }

    count_prs_variations(cert, bracket)
}

/// Verified descriptor certifying that `modulus` has **exactly one distinct
/// real root** `alpha` in the open rational bracket `(lo/den, hi/den)`, even
/// when `modulus` is non-squarefree or reducible.
///
/// Constructible only via [`verify_isolated_root_prs`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct VerifiedIsolatedRoot {
    modulus: BoundedPoly,
    bracket: OracleBracket,
}

impl VerifiedIsolatedRoot {
    /// Verified monic integer modulus `m` of degree `1..=8`.
    #[must_use]
    pub const fn modulus(&self) -> BoundedPoly {
        self.modulus
    }

    /// Verified isolating open bracket `(lo/den, hi/den)`.
    #[must_use]
    pub const fn bracket(&self) -> OracleBracket {
        self.bracket
    }
}

/// Certified sign of `p(alpha)` at an isolated real root `alpha` of `m`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RootSign {
    /// `p(alpha) < 0`.
    Negative,
    /// `p(alpha) == 0`.
    Zero,
    /// `p(alpha) > 0`.
    Positive,
}

/// Certifies that `count_cert.modulus` has exactly one distinct real root in
/// `bracket` by verifying `count_cert.query_poly == 1` and
/// `LocalSignSum(m, 1, lo/den, hi/den) == 1`.
///
/// Rejects brackets where a successfully evaluated endpoint is a root of `m`
/// (`m(lo/den) == 0` or `m(hi/den) == 0`), even when the open interior
/// isolates a root or the opposite endpoint overflows; returns `Overflow` if
/// cleared endpoint evaluation overflows without finding a zero endpoint.
#[must_use]
pub const fn verify_isolated_root_prs(
    count_cert: &SignedPrsCert,
    bracket: OracleBracket,
) -> CertVerdict<VerifiedIsolatedRoot> {
    if !count_cert.query_poly.is_one() {
        return CertVerdict::Reject;
    }
    match verify_prs_tarski_query(count_cert, bracket) {
        CertVerdict::Accept(1) => CertVerdict::Accept(VerifiedIsolatedRoot {
            modulus: count_cert.modulus,
            bracket,
        }),
        CertVerdict::Accept(_) | CertVerdict::Reject => CertVerdict::Reject,
        CertVerdict::Overflow => CertVerdict::Overflow,
    }
}

/// Certifies the exact sign (`Negative | Zero | Positive`) of
/// `expected_query(alpha)` at the unique isolated root `alpha` bound to `root`.
///
/// Rejects if `sign_cert.modulus` does not match `root.modulus()`, if
/// `sign_cert.query_poly` does not match `expected_query`, or if the returned
/// Tarski query is outside `{-1, 0, 1}`.
#[must_use]
pub const fn verify_prs_root_sign(
    root: &VerifiedIsolatedRoot,
    expected_query: &BoundedPoly,
    sign_cert: &SignedPrsCert,
) -> CertVerdict<RootSign> {
    if !poly_eq(&root.modulus, &sign_cert.modulus)
        || !poly_eq(expected_query, &sign_cert.query_poly)
    {
        return CertVerdict::Reject;
    }
    match verify_prs_tarski_query(sign_cert, root.bracket) {
        CertVerdict::Accept(1) => CertVerdict::Accept(RootSign::Positive),
        CertVerdict::Accept(0) => CertVerdict::Accept(RootSign::Zero),
        CertVerdict::Accept(-1) => CertVerdict::Accept(RootSign::Negative),
        CertVerdict::Accept(_) | CertVerdict::Reject => CertVerdict::Reject,
        CertVerdict::Overflow => CertVerdict::Overflow,
    }
}

/// Fast-path open-bracket Bernstein root-sign verifier tied to a
/// [`VerifiedIsolatedRoot`].
///
/// Certifies `Positive` when `verify_bernstein_open_pos` succeeds on
/// `root.bracket()`, `Negative` when `verify_bernstein_open_neg` succeeds, and
/// `Zero` when `poly` is identically zero. Returns `Reject` when the native
/// Bernstein enclosure straddles zero. Callers falling back to
/// [`verify_prs_root_sign`] must pass `poly` (or its verified remainder modulo
/// `root.modulus()`) as `expected_query` so untrusted PRS certificates cannot
/// substitute a different query polynomial.
#[must_use]
pub const fn verify_bernstein_root_sign(
    root: &VerifiedIsolatedRoot,
    poly: &BoundedPoly,
) -> CertVerdict<RootSign> {
    if !poly_is_valid_bounded(poly, MAX_ORACLE_DEG) {
        return CertVerdict::Reject;
    }
    if poly.is_zero() {
        return CertVerdict::Accept(RootSign::Zero);
    }
    let b = match compute_bernstein_coeffs(poly, root.bracket) {
        CertVerdict::Accept(v) => v,
        CertVerdict::Reject => return CertVerdict::Reject,
        CertVerdict::Overflow => return CertVerdict::Overflow,
    };
    if check_bernstein_all_nonneg_some_pos(&b) {
        CertVerdict::Accept(RootSign::Positive)
    } else if check_bernstein_all_nonpos_some_neg(&b) {
        CertVerdict::Accept(RootSign::Negative)
    } else {
        CertVerdict::Reject
    }
}

#[inline(never)]
const fn is_symm_4x4(m: &[i128; 16]) -> bool {
    m[1] == m[4] && m[2] == m[8] && m[3] == m[12] && m[6] == m[9] && m[7] == m[13] && m[11] == m[14]
}

const fn dot4_row_col(a: &[i128; 16], b: &[i128; 16], row: usize, col: usize) -> Option<i128> {
    let r = row * 4;
    let Some(p0) = a[r].checked_mul(b[col]) else {
        return None;
    };
    let Some(p1) = a[r + 1].checked_mul(b[4 + col]) else {
        return None;
    };
    let Some(p2) = a[r + 2].checked_mul(b[8 + col]) else {
        return None;
    };
    let Some(p3) = a[r + 3].checked_mul(b[12 + col]) else {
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

const fn dot4_col_col(a: &[i128; 16], b: &[i128; 16], col_a: usize, col_b: usize) -> Option<i128> {
    let Some(p0) = a[col_a].checked_mul(b[col_b]) else {
        return None;
    };
    let Some(p1) = a[4 + col_a].checked_mul(b[4 + col_b]) else {
        return None;
    };
    let Some(p2) = a[8 + col_a].checked_mul(b[8 + col_b]) else {
        return None;
    };
    let Some(p3) = a[12 + col_a].checked_mul(b[12 + col_b]) else {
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

#[inline(never)]
const fn check_uv_scaled_id_4x4(u: &[i128; 16], v: &[i128; 16], inv_k: i128) -> CertVerdict<()> {
    let mut pos = 0usize;
    let mut status = 0u8;
    while pos < 16 && status == 0 {
        let row = pos >> 2;
        let col = pos & 3;
        if let Some(val) = dot4_row_col(u, v, row, col) {
            let expected = if row == col { inv_k } else { 0 };
            if val != expected {
                status = 1;
            }
        } else {
            status = 2;
        }
        pos += 1;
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
const fn mul_hu_4x4(h: &[i128; 16], u: &[i128; 16]) -> Option<[i128; 16]> {
    let mut hu = [0i128; 16];
    let mut pos = 0usize;
    let mut ok = true;
    while pos < 16 && ok {
        let row = pos >> 2;
        let col = pos & 3;
        if let Some(val) = dot4_row_col(h, u, row, col) {
            hu[pos] = val;
        } else {
            ok = false;
        }
        pos += 1;
    }
    if ok { Some(hu) } else { None }
}

#[inline(never)]
const fn check_scaled_uthu_diag_4x4(
    u: &[i128; 16],
    hu: &[i128; 16],
    diag: &[i128; 4],
    scale: i128,
) -> CertVerdict<()> {
    let mut pos = 0usize;
    let mut status = 0u8;
    while pos < 16 && status == 0 {
        let row = pos >> 2;
        let col = pos & 3;
        if let Some(entry) = dot4_col_col(u, hu, row, col) {
            if let Some(lhs) = scale.checked_mul(entry) {
                let expected = if row == col { diag[row] } else { 0 };
                if lhs != expected {
                    status = 1;
                }
            } else {
                status = 2;
            }
        } else {
            status = 2;
        }
        pos += 1;
    }
    if status == 1 {
        CertVerdict::Reject
    } else if status == 2 {
        CertVerdict::Overflow
    } else {
        CertVerdict::Accept(())
    }
}

/// Optional Format C division-free 4x4 Hermite/Bezoutian congruence inertia
/// verifier ( H3b `(H2)`).
///
/// Verifies `h` is symmetric, `scale > 0`, `inv_k != 0`, `u * v == inv_k * I_4`
/// (proving `u` is invertible over any characteristic-zero field), and
/// `scale * u^T * h * u == diag(diag)`. Returns the verified signature
/// `(# positive diag) - (# negative diag)` in `-4..=4`.
#[must_use]
pub const fn verify_hermite_congruence_4x4(
    h: &[i128; 16],
    u: &[i128; 16],
    v: &[i128; 16],
    diag: &[i128; 4],
    scale: i128,
    inv_k: i128,
) -> CertVerdict<i8> {
    if scale <= 0 || inv_k == 0 || !is_symm_4x4(h) {
        return CertVerdict::Reject;
    }
    match check_uv_scaled_id_4x4(u, v, inv_k) {
        CertVerdict::Accept(()) => {}
        CertVerdict::Reject => return CertVerdict::Reject,
        CertVerdict::Overflow => return CertVerdict::Overflow,
    }
    let Some(hu) = mul_hu_4x4(h, u) else {
        return CertVerdict::Overflow;
    };
    match check_scaled_uthu_diag_4x4(u, &hu, diag, scale) {
        CertVerdict::Accept(()) => {}
        CertVerdict::Reject => return CertVerdict::Reject,
        CertVerdict::Overflow => return CertVerdict::Overflow,
    }
    let sig = sign_i128(diag[0]) + sign_i128(diag[1]) + sign_i128(diag[2]) + sign_i128(diag[3]);
    CertVerdict::Accept(sig)
}

/// Division-free 4x4 congruence inertia witness (`scale * u^T * H * u == diag`,
/// `u * v == inv_k * I_4`, `scale > 0`, `inv_k != 0`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct HermiteCongruence4 {
    /// Row-major 4x4 integer congruence matrix `U`.
    pub u: [i128; 16],
    /// Row-major 4x4 integer scaled inverse `V` satisfying `U * V = inv_k * I_4`.
    pub v: [i128; 16],
    /// Exact diagonal entries of `scale * U^T * H * U`.
    pub diag: [i128; 4],
    /// Strictly positive integer scaling factor `scale > 0`.
    pub scale: i128,
    /// Nonzero integer scaling factor `inv_k != 0` for `U * V = inv_k * I_4`.
    pub inv_k: i128,
}

/// Self-contained division-free localized Hermite root-sign certificate for a
/// monic degree-4 modulus `m` and query `p` on an open bracket `(lo/den, hi/den)`
/// ( H3b `(H2)` + `(H7)`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct HermiteLocalizedCert4 {
    /// Monic degree-4 integer modulus `m(T) = T^4 + c_3 T^3 + c_2 T^2 + c_1 T + c_0`.
    pub modulus: BoundedPoly,
    /// Integer query polynomial `p(T)` of degree `<= MAX_ORACLE_DEG`.
    pub query: BoundedPoly,
    /// Open rational bracket `(lo/den, hi/den)` (must exclude endpoint roots of `m`).
    pub bracket: OracleBracket,
    /// Congruence witness for `H_m(1)`.
    pub cert_one: HermiteCongruence4,
    /// Congruence witness for `H_m(kappa)` with `kappa(T) = (den*T - lo)(hi - den*T)`.
    pub cert_kappa: HermiteCongruence4,
    /// Congruence witness for `H_m(p)`.
    pub cert_p: HermiteCongruence4,
    /// Congruence witness for `H_m(p * kappa)`.
    pub cert_p_kappa: HermiteCongruence4,
}

#[inline(never)]
const fn dot4_raw(a: &[i128; 4], b: &[i128; 4]) -> Option<i128> {
    let Some(p0) = a[0].checked_mul(b[0]) else {
        return None;
    };
    let Some(p1) = a[1].checked_mul(b[1]) else {
        return None;
    };
    let Some(p2) = a[2].checked_mul(b[2]) else {
        return None;
    };
    let Some(p3) = a[3].checked_mul(b[3]) else {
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

#[inline(never)]
const fn newton_sums_deg4(c1: i128, c2: i128, c3: i128) -> Option<[i128; 4]> {
    let s0 = 4i128;
    let Some(s1) = 0i128.checked_sub(c3) else {
        return None;
    };
    let Some(c3_s1) = c3.checked_mul(s1) else {
        return None;
    };
    let Some(two_c2) = 2i128.checked_mul(c2) else {
        return None;
    };
    let Some(s2_neg) = c3_s1.checked_add(two_c2) else {
        return None;
    };
    let Some(s2) = 0i128.checked_sub(s2_neg) else {
        return None;
    };
    let Some(c3_s2) = c3.checked_mul(s2) else {
        return None;
    };
    let Some(c2_s1) = c2.checked_mul(s1) else {
        return None;
    };
    let Some(three_c1) = 3i128.checked_mul(c1) else {
        return None;
    };
    let Some(sum_a) = c3_s2.checked_add(c2_s1) else {
        return None;
    };
    let Some(s3_neg) = sum_a.checked_add(three_c1) else {
        return None;
    };
    let Some(s3) = 0i128.checked_sub(s3_neg) else {
        return None;
    };
    Some([s0, s1, s2, s3])
}

#[inline(never)]
const fn reduce_step_deg4(
    mut rem: [i128; POLY_SLOTS],
    m_low: &[i128; 4],
    d: usize,
) -> Option<[i128; POLY_SLOTS]> {
    let lead = rem[d];
    rem[d] = 0;
    if lead == 0 {
        return Some(rem);
    }
    let off = d - 4;
    let Some(p0) = lead.checked_mul(m_low[0]) else {
        return None;
    };
    let Some(r0) = rem[off].checked_sub(p0) else {
        return None;
    };
    rem[off] = r0;
    let Some(p1) = lead.checked_mul(m_low[1]) else {
        return None;
    };
    let Some(r1) = rem[off + 1].checked_sub(p1) else {
        return None;
    };
    rem[off + 1] = r1;
    let Some(p2) = lead.checked_mul(m_low[2]) else {
        return None;
    };
    let Some(r2) = rem[off + 2].checked_sub(p2) else {
        return None;
    };
    rem[off + 2] = r2;
    let Some(p3) = lead.checked_mul(m_low[3]) else {
        return None;
    };
    let Some(r3) = rem[off + 3].checked_sub(p3) else {
        return None;
    };
    rem[off + 3] = r3;
    Some(rem)
}

#[inline(never)]
const fn reduce_mod_monic_deg4(m_low: &[i128; 4], g: &BoundedPoly) -> Option<[i128; 4]> {
    let mut rem = g.coeffs;
    let mut d = g.deg;
    let mut ok = true;
    while d >= 4 && ok {
        if let Some(next) = reduce_step_deg4(rem, m_low, d) {
            rem = next;
        } else {
            ok = false;
        }
        d -= 1;
    }
    if ok {
        Some([rem[0], rem[1], rem[2], rem[3]])
    } else {
        None
    }
}

#[inline(never)]
const fn shift_mul_x_mod_deg4(m_low: &[i128; 4], cur: &[i128; 4]) -> Option<[i128; 4]> {
    let lead = cur[3];
    let Some(p0) = lead.checked_mul(m_low[0]) else {
        return None;
    };
    let Some(r0) = 0i128.checked_sub(p0) else {
        return None;
    };
    let Some(p1) = lead.checked_mul(m_low[1]) else {
        return None;
    };
    let Some(r1) = cur[0].checked_sub(p1) else {
        return None;
    };
    let Some(p2) = lead.checked_mul(m_low[2]) else {
        return None;
    };
    let Some(r2) = cur[1].checked_sub(p2) else {
        return None;
    };
    let Some(p3) = lead.checked_mul(m_low[3]) else {
        return None;
    };
    let Some(r3) = cur[2].checked_sub(p3) else {
        return None;
    };
    Some([r0, r1, r2, r3])
}

/// Computes the exact division-free 4x4 integer Hermite matrix `H_m(g)` for a
/// monic degree-4 modulus `m` and bounded polynomial `g` (`deg(g) <= MAX_CONV_DEG`).
///
/// Entry `(i, j)` equals `Tr(M_{g * T^(i + j)})` in `Z[T]/(m)`, computed via
/// Newton power sums and monic reduction without division.
#[must_use]
#[inline(never)]
pub const fn hermite_matrix_4x4(modulus: &BoundedPoly, g: &BoundedPoly) -> CertVerdict<[i128; 16]> {
    if !poly_is_valid_bounded(modulus, MAX_ORACLE_DEG)
        || modulus.deg != 4
        || modulus.coeffs[4] != 1
        || !poly_is_valid_bounded(g, MAX_CONV_DEG)
    {
        return CertVerdict::Reject;
    }
    let m_low = [
        modulus.coeffs[0],
        modulus.coeffs[1],
        modulus.coeffs[2],
        modulus.coeffs[3],
    ];
    let Some(s) = newton_sums_deg4(m_low[1], m_low[2], m_low[3]) else {
        return CertVerdict::Overflow;
    };
    let Some(mut cur) = reduce_mod_monic_deg4(&m_low, g) else {
        return CertVerdict::Overflow;
    };
    let mut t = [0i128; 7];
    let mut k = 0usize;
    let mut ok = true;
    while k < 7 && ok {
        if let Some(tr) = dot4_raw(&cur, &s) {
            t[k] = tr;
            if k < 6 {
                if let Some(next) = shift_mul_x_mod_deg4(&m_low, &cur) {
                    cur = next;
                } else {
                    ok = false;
                }
            }
        } else {
            ok = false;
        }
        k += 1;
    }
    if !ok {
        return CertVerdict::Overflow;
    }
    let mut h = [0i128; 16];
    let mut pos = 0usize;
    while pos < 16 {
        let row = pos >> 2;
        let col = pos & 3;
        h[pos] = t[row + col];
        pos += 1;
    }
    CertVerdict::Accept(h)
}

#[inline(never)]
const fn bracket_selector_poly(bracket: OracleBracket) -> Option<BoundedPoly> {
    let Some(lo_hi) = bracket.lo.checked_mul(bracket.hi) else {
        return None;
    };
    let Some(c0) = 0i128.checked_sub(lo_hi) else {
        return None;
    };
    let Some(lo_plus_hi) = bracket.lo.checked_add(bracket.hi) else {
        return None;
    };
    let Some(c1) = bracket.den.checked_mul(lo_plus_hi) else {
        return None;
    };
    let Some(den_sq) = bracket.den.checked_mul(bracket.den) else {
        return None;
    };
    let Some(c2) = 0i128.checked_sub(den_sq) else {
        return None;
    };
    let mut coeffs = [0i128; POLY_SLOTS];
    coeffs[0] = c0;
    coeffs[1] = c1;
    coeffs[2] = c2;
    Some(BoundedPoly { deg: 2, coeffs })
}

#[inline(never)]
const fn build_query_kappa_poly(query: &BoundedPoly, kappa: &BoundedPoly) -> Option<BoundedPoly> {
    if query.is_zero() {
        return Some(BoundedPoly::zero());
    }
    let Some(coeffs) = poly_mul_raw(query, kappa) else {
        return None;
    };
    Some(BoundedPoly {
        deg: query.deg + 2,
        coeffs,
    })
}

#[inline(never)]
const fn verify_hermite_form_sig_4x4(
    modulus: &BoundedPoly,
    g: &BoundedPoly,
    cong: &HermiteCongruence4,
) -> CertVerdict<i8> {
    let h = match hermite_matrix_4x4(modulus, g) {
        CertVerdict::Accept(h) => h,
        CertVerdict::Reject => return CertVerdict::Reject,
        CertVerdict::Overflow => return CertVerdict::Overflow,
    };
    verify_hermite_congruence_4x4(&h, &cong.u, &cong.v, &cong.diag, cong.scale, cong.inv_k)
}

/// Private localized Hermite signature combinator ( H3b `(H7)`):
/// called only after verifying endpoint non-vanishing and all four Hermite
/// matrices for the same monic modulus, query polynomial, and bracket.
const fn combine_hermite_localized_signatures(
    sig_one: i8,
    sig_kappa: i8,
    sig_p: i8,
    sig_p_kappa: i8,
) -> CertVerdict<RootSign> {
    let count2 = (sig_one as i16) + (sig_kappa as i16);
    if count2 != 2 {
        return CertVerdict::Reject;
    }
    let query2 = (sig_p as i16) + (sig_p_kappa as i16);
    if query2 == 2 {
        CertVerdict::Accept(RootSign::Positive)
    } else if query2 == 0 {
        CertVerdict::Accept(RootSign::Zero)
    } else if query2 == -2 {
        CertVerdict::Accept(RootSign::Negative)
    } else {
        CertVerdict::Reject
    }
}

/// End-to-end division-free localized Hermite root-sign verifier for an
/// independently specified monic degree-4 modulus `expected_modulus`, query
/// `expected_query`, and open bracket `expected_bracket`
/// ( H3b `(H2)` + `(H7)`).
///
/// Independently checks:
/// 1. `cert` matches `expected_modulus`, `expected_query`, and
///    `expected_bracket` verbatim so untrusted certificates cannot substitute a
///    different claim.
/// 2. `m` is monic of degree 4, `p` is bounded (`deg <= MAX_ORACLE_DEG`), and
///    the bracket is valid (`den > 0`, `lo < hi`).
/// 3. `m(lo/den) != 0` and `m(hi/den) != 0` (excluding endpoint roots, which
///    otherwise contribute `+1` each to `sig H_m(1) + sig H_m(kappa)`): a
///    successfully evaluated zero endpoint returns `Reject` even if the
///    opposite endpoint overflows, whereas cleared endpoint overflow without a
///    zero endpoint returns `Overflow`.
/// 4. Computes all four exact Hermite matrices `H_m(1)`, `H_m(kappa)`, `H_m(p)`,
///    and `H_m(p * kappa)` directly from `(m, p, bracket)` and verifies each
///    congruence witness against its own freshly constructed matrix.
/// 5. Requires `sig H_m(1) + sig H_m(kappa) == 2` (unique interior root) and
///    maps `sig H_m(p) + sig H_m(p * kappa) in {-2, 0, 2}` to `RootSign`.
#[must_use]
#[inline(never)]
pub const fn verify_hermite_localized_sign_4x4(
    expected_modulus: &BoundedPoly,
    expected_query: &BoundedPoly,
    expected_bracket: OracleBracket,
    cert: &HermiteLocalizedCert4,
) -> CertVerdict<RootSign> {
    if !poly_eq(expected_modulus, &cert.modulus)
        || !poly_eq(expected_query, &cert.query)
        || expected_bracket.lo != cert.bracket.lo
        || expected_bracket.hi != cert.bracket.hi
        || expected_bracket.den != cert.bracket.den
        || !poly_is_valid_bounded(&cert.modulus, MAX_ORACLE_DEG)
        || cert.modulus.deg != 4
        || cert.modulus.coeffs[4] != 1
        || !poly_is_valid_bounded(&cert.query, MAX_ORACLE_DEG)
        || cert.bracket.den <= 0
        || cert.bracket.lo >= cert.bracket.hi
    {
        return CertVerdict::Reject;
    }
    // Exclude endpoint roots so `(H7)` counts strictly interior roots in `(lo/den, hi/den)`.
    match check_endpoints_nonzero(&cert.modulus, cert.bracket) {
        CertVerdict::Accept(()) => {}
        CertVerdict::Reject => return CertVerdict::Reject,
        CertVerdict::Overflow => return CertVerdict::Overflow,
    }
    let Some(kappa) = bracket_selector_poly(cert.bracket) else {
        return CertVerdict::Overflow;
    };
    let Some(p_kappa) = build_query_kappa_poly(&cert.query, &kappa) else {
        return CertVerdict::Overflow;
    };
    let one = BoundedPoly::one();
    let sig_one = match verify_hermite_form_sig_4x4(&cert.modulus, &one, &cert.cert_one) {
        CertVerdict::Accept(s) => s,
        CertVerdict::Reject => return CertVerdict::Reject,
        CertVerdict::Overflow => return CertVerdict::Overflow,
    };
    let sig_kappa = match verify_hermite_form_sig_4x4(&cert.modulus, &kappa, &cert.cert_kappa) {
        CertVerdict::Accept(s) => s,
        CertVerdict::Reject => return CertVerdict::Reject,
        CertVerdict::Overflow => return CertVerdict::Overflow,
    };
    let sig_p = match verify_hermite_form_sig_4x4(&cert.modulus, &cert.query, &cert.cert_p) {
        CertVerdict::Accept(s) => s,
        CertVerdict::Reject => return CertVerdict::Reject,
        CertVerdict::Overflow => return CertVerdict::Overflow,
    };
    let sig_p_kappa = match verify_hermite_form_sig_4x4(&cert.modulus, &p_kappa, &cert.cert_p_kappa)
    {
        CertVerdict::Accept(s) => s,
        CertVerdict::Reject => return CertVerdict::Reject,
        CertVerdict::Overflow => return CertVerdict::Overflow,
    };
    combine_hermite_localized_signatures(sig_one, sig_kappa, sig_p, sig_p_kappa)
}

/// Arithmetically consistent distinct-root sign partition `(N_+, N_-, N_0)`
/// recovered from three Tarski-query integers `(Q(1), Q(p), Q(p^2))`.
///
/// Guarantees ONLY the algebraic partition invariant `pos + neg + zero == total`
/// for the supplied integers; it does NOT carry certificate provenance. Use
/// [`VerifiedRootSignCounts`] (minted exclusively by
/// [`verify_hermite_open_root_counts_4x4`]) when downstream code requires
/// certificate-backed root counts bound to a specific `(modulus, query, bracket)`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct RootSignCounts {
    total: u32,
    pos: u32,
    neg: u32,
    zero: u32,
}

impl RootSignCounts {
    /// Total count `N = N_+ + N_- + N_0`.
    #[must_use]
    pub const fn total(&self) -> u32 {
        self.total
    }

    /// Count `N_+` of roots with positive query sign.
    #[must_use]
    pub const fn pos(&self) -> u32 {
        self.pos
    }

    /// Count `N_-` of roots with negative query sign.
    #[must_use]
    pub const fn neg(&self) -> u32 {
        self.neg
    }

    /// Count `N_0` of roots with zero query value.
    #[must_use]
    pub const fn zero(&self) -> u32 {
        self.zero
    }
}

/// Certificate-backed distinct-root sign partition `(N_+, N_-, N_0)` for a
/// verified monic degree-4 modulus `modulus`, query `query`, and open bracket
/// `bracket`.
///
/// Enforces both `pos + neg + zero == total` and full certificate provenance
/// across `(1, query, query^2)` by construction; constructible only via
/// [`verify_hermite_open_root_counts_4x4`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct VerifiedRootSignCounts {
    modulus: BoundedPoly,
    query: BoundedPoly,
    bracket: OracleBracket,
    counts: RootSignCounts,
}

impl VerifiedRootSignCounts {
    /// Verified monic degree-4 integer modulus `m`.
    #[must_use]
    pub const fn modulus(&self) -> BoundedPoly {
        self.modulus
    }

    /// Verified query polynomial `p` (`deg <= 4`).
    #[must_use]
    pub const fn query(&self) -> BoundedPoly {
        self.query
    }

    /// Verified open rational bracket `(lo/den, hi/den)`.
    #[must_use]
    pub const fn bracket(&self) -> OracleBracket {
        self.bracket
    }

    /// Verified distinct-root sign-count triple `(total, pos, neg, zero)`.
    #[must_use]
    pub const fn counts(&self) -> RootSignCounts {
        self.counts
    }

    /// Total count `N = N_+ + N_- + N_0` of distinct real roots in `bracket`.
    #[must_use]
    pub const fn total(&self) -> u32 {
        self.counts.total
    }

    /// Count `N_+` of distinct real roots in `bracket` where `p(alpha) > 0`.
    #[must_use]
    pub const fn pos(&self) -> u32 {
        self.counts.pos
    }

    /// Count `N_-` of distinct real roots in `bracket` where `p(alpha) < 0`.
    #[must_use]
    pub const fn neg(&self) -> u32 {
        self.counts.neg
    }

    /// Count `N_0` of distinct real roots in `bracket` where `p(alpha) == 0`.
    #[must_use]
    pub const fn zero(&self) -> u32 {
        self.counts.zero
    }
}

/// Pure arithmetic three-query Tarski sign-partition combinator.
///
/// Given three Tarski-query integers `q_one = Q(1)`, `q_p = Q(p)`, and
/// `q_p2 = Q(p^2)` for the same modulus and interval, recovers the unique
/// nonnegative partition [`RootSignCounts`] solving:
///
/// - `N_0 = q_one - q_p2`,
/// - `2 * N_+ = q_p2 + q_p`,
/// - `2 * N_- = q_p2 - q_p`.
///
/// Checks only algebraic consistency of the three integers (rejecting negative
/// counts, `q_p2 > q_one`, `|q_p| > q_p2`, or odd `q_p2 + q_p`); it does NOT
/// verify any polynomial certificate. Widens to `i64` internally so extreme
/// `i32` inputs (including `i32::MIN`) never overflow.
#[must_use]
#[inline(never)]
pub const fn combine_tarski_root_counts(
    q_one: i32,
    q_p: i32,
    q_p2: i32,
) -> CertVerdict<RootSignCounts> {
    let n = q_one as i64;
    let s = q_p as i64;
    let u = q_p2 as i64;
    if n < 0 || u < 0 || u > n {
        return CertVerdict::Reject;
    }
    let twice_pos = u + s;
    let twice_neg = u - s;
    if twice_pos < 0 || twice_neg < 0 || (twice_pos & 1) != 0 {
        return CertVerdict::Reject;
    }
    CertVerdict::Accept(RootSignCounts {
        total: n as u32,
        pos: (twice_pos >> 1) as u32,
        neg: (twice_neg >> 1) as u32,
        zero: (n - u) as u32,
    })
}

/// Self-contained division-free open-interval Hermite Tarski-query certificate
/// for a monic degree-4 modulus `m`, query `p`, and rational bracket
/// `(lo/den, hi/den)`.
///
/// Unlike [`HermiteLocalizedCert4`], this certificate supports rational
/// endpoints that are themselves roots of `m` via exact cleared endpoint
/// correction `2 Q(p; m; (lo/den, hi/den)) = sig H_m(p) + sig H_m(p * kappa) - E_lo - E_hi`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct HermiteTarskiCert4 {
    /// Monic degree-4 integer modulus `m(T) = T^4 + c_3 T^3 + c_2 T^2 + c_1 T + c_0`.
    pub modulus: BoundedPoly,
    /// Integer query polynomial `p(T)` of degree `<= MAX_ORACLE_DEG`.
    pub query: BoundedPoly,
    /// Open rational bracket `(lo/den, hi/den)` (endpoint roots of `m` permitted).
    pub bracket: OracleBracket,
    /// Congruence witness for `H_m(p)`.
    pub cert_p: HermiteCongruence4,
    /// Congruence witness for `H_m(p * kappa)` with `kappa(T) = (den*T - lo)(hi - den*T)`.
    pub cert_p_kappa: HermiteCongruence4,
}

#[inline(never)]
const fn endpoint_tarski_correction(
    modulus: &BoundedPoly,
    query: &BoundedPoly,
    num: i128,
    den: i128,
) -> CertVerdict<i8> {
    let m_val = match eval_cleared_poly(modulus, num, den) {
        CertVerdict::Accept(v) => v,
        CertVerdict::Reject => return CertVerdict::Reject,
        CertVerdict::Overflow => return CertVerdict::Overflow,
    };
    if m_val != 0 {
        return CertVerdict::Accept(0);
    }
    match eval_cleared_poly(query, num, den) {
        CertVerdict::Accept(v) => CertVerdict::Accept(sign_i128(v)),
        CertVerdict::Reject => CertVerdict::Reject,
        CertVerdict::Overflow => CertVerdict::Overflow,
    }
}

/// End-to-end division-free, endpoint-corrected open-interval Hermite Tarski
/// query verifier for a monic degree-4 modulus `m`.
///
/// Certifies the exact distinct-root open-interval Tarski sum
/// `Q(p; m; (lo/den, hi/den)) = sum_{alpha in (lo/den, hi/den), m(alpha) = 0} sign(p(alpha))`
/// via the exact endpoint-corrected identity
/// `2 Q = sig H_m(p) + sig H_m(p * kappa) - E_lo - E_hi`, where `E_lo = sign(p(lo/den))`
/// if `m(lo/den) == 0` and `0` otherwise (and similarly for `E_hi`).
///
/// Handles arbitrary real-root multiplicities (each distinct real root
/// contributes `sign(p(alpha))`, never `e * sign(p(alpha))`), irreducible
/// quadratic factors (contributing `0` to signature), and rational roots at
/// `lo/den` or `hi/den`.
#[must_use]
#[inline(never)]
pub const fn verify_hermite_open_tarski_4x4(
    expected_modulus: &BoundedPoly,
    expected_query: &BoundedPoly,
    expected_bracket: OracleBracket,
    cert: &HermiteTarskiCert4,
) -> CertVerdict<i8> {
    if !poly_eq(expected_modulus, &cert.modulus)
        || !poly_eq(expected_query, &cert.query)
        || expected_bracket.lo != cert.bracket.lo
        || expected_bracket.hi != cert.bracket.hi
        || expected_bracket.den != cert.bracket.den
        || !poly_is_valid_bounded(&cert.modulus, MAX_ORACLE_DEG)
        || cert.modulus.deg != 4
        || cert.modulus.coeffs[4] != 1
        || !poly_is_valid_bounded(&cert.query, MAX_ORACLE_DEG)
        || cert.bracket.den <= 0
        || cert.bracket.lo >= cert.bracket.hi
    {
        return CertVerdict::Reject;
    }
    let e_lo = match endpoint_tarski_correction(
        &cert.modulus,
        &cert.query,
        cert.bracket.lo,
        cert.bracket.den,
    ) {
        CertVerdict::Accept(e) => e,
        CertVerdict::Reject => return CertVerdict::Reject,
        CertVerdict::Overflow => return CertVerdict::Overflow,
    };
    let e_hi = match endpoint_tarski_correction(
        &cert.modulus,
        &cert.query,
        cert.bracket.hi,
        cert.bracket.den,
    ) {
        CertVerdict::Accept(e) => e,
        CertVerdict::Reject => return CertVerdict::Reject,
        CertVerdict::Overflow => return CertVerdict::Overflow,
    };
    let Some(kappa) = bracket_selector_poly(cert.bracket) else {
        return CertVerdict::Overflow;
    };
    let Some(p_kappa) = build_query_kappa_poly(&cert.query, &kappa) else {
        return CertVerdict::Overflow;
    };
    let sig_p = match verify_hermite_form_sig_4x4(&cert.modulus, &cert.query, &cert.cert_p) {
        CertVerdict::Accept(s) => s,
        CertVerdict::Reject => return CertVerdict::Reject,
        CertVerdict::Overflow => return CertVerdict::Overflow,
    };
    let sig_p_kappa = match verify_hermite_form_sig_4x4(&cert.modulus, &p_kappa, &cert.cert_p_kappa)
    {
        CertVerdict::Accept(s) => s,
        CertVerdict::Reject => return CertVerdict::Reject,
        CertVerdict::Overflow => return CertVerdict::Overflow,
    };
    let twice_q = (sig_p as i16) + (sig_p_kappa as i16) - (e_lo as i16) - (e_hi as i16);
    if (twice_q & 1) != 0 || twice_q < -8 || twice_q > 8 {
        return CertVerdict::Reject;
    }
    CertVerdict::Accept((twice_q >> 1) as i8)
}

#[inline(never)]
const fn build_query_square_poly(query: &BoundedPoly) -> Option<BoundedPoly> {
    if query.is_zero() {
        return Some(BoundedPoly::zero());
    }
    let Some(coeffs) = poly_mul_raw(query, query) else {
        return None;
    };
    Some(BoundedPoly {
        deg: query.deg + query.deg,
        coeffs,
    })
}

/// End-to-end division-free degree-4 open-interval distinct-root sign-partition
/// verifier combining three endpoint-corrected Hermite Tarski queries
/// (`1`, `p`, and `p^2`).
///
/// Requires `expected_query` to have degree `<= 4` (so `expected_query^2` fits
/// within `MAX_ORACLE_DEG = 8` before multiplying by `kappa`), independently
/// computes `expected_query^2`, verifies all three [`HermiteTarskiCert4`]
/// certificates against `(expected_modulus, expected_bracket)`, and returns a
/// [`VerifiedRootSignCounts`] certifying `(N_+, N_-, N_0)` strictly inside
/// `(lo/den, hi/den)`.
#[must_use]
#[inline(never)]
pub const fn verify_hermite_open_root_counts_4x4(
    expected_modulus: &BoundedPoly,
    expected_query: &BoundedPoly,
    expected_bracket: OracleBracket,
    cert_one: &HermiteTarskiCert4,
    cert_p: &HermiteTarskiCert4,
    cert_p2: &HermiteTarskiCert4,
) -> CertVerdict<VerifiedRootSignCounts> {
    if !poly_is_valid_bounded(expected_modulus, MAX_ORACLE_DEG)
        || expected_modulus.deg != 4
        || expected_modulus.coeffs[4] != 1
        || !poly_is_valid_bounded(expected_query, 4)
        || expected_bracket.den <= 0
        || expected_bracket.lo >= expected_bracket.hi
    {
        return CertVerdict::Reject;
    }
    let one = BoundedPoly::one();
    let Some(query_sq) = build_query_square_poly(expected_query) else {
        return CertVerdict::Overflow;
    };
    let q_one =
        match verify_hermite_open_tarski_4x4(expected_modulus, &one, expected_bracket, cert_one) {
            CertVerdict::Accept(q) => q as i32,
            CertVerdict::Reject => return CertVerdict::Reject,
            CertVerdict::Overflow => return CertVerdict::Overflow,
        };
    let q_p = match verify_hermite_open_tarski_4x4(
        expected_modulus,
        expected_query,
        expected_bracket,
        cert_p,
    ) {
        CertVerdict::Accept(q) => q as i32,
        CertVerdict::Reject => return CertVerdict::Reject,
        CertVerdict::Overflow => return CertVerdict::Overflow,
    };
    let q_p2 = match verify_hermite_open_tarski_4x4(
        expected_modulus,
        &query_sq,
        expected_bracket,
        cert_p2,
    ) {
        CertVerdict::Accept(q) => q as i32,
        CertVerdict::Reject => return CertVerdict::Reject,
        CertVerdict::Overflow => return CertVerdict::Overflow,
    };
    let counts = match combine_tarski_root_counts(q_one, q_p, q_p2) {
        CertVerdict::Accept(c) => c,
        CertVerdict::Reject => return CertVerdict::Reject,
        CertVerdict::Overflow => return CertVerdict::Overflow,
    };
    CertVerdict::Accept(VerifiedRootSignCounts {
        modulus: *expected_modulus,
        query: *expected_query,
        bracket: expected_bracket,
        counts,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn poly(cs: &[i128]) -> BoundedPoly {
        let mut arr = [0i128; POLY_SLOTS];
        for (i, &c) in cs.iter().enumerate() {
            arr[i] = c;
        }
        let deg = if cs.is_empty() { 0 } else { cs.len() - 1 };
        match BoundedPoly::new(deg, arr) {
            CertVerdict::Accept(p) => p,
            _ => panic!("test poly invalid: {cs:?}"),
        }
    }

    fn bracket(lo: i128, hi: i128, den: i128) -> OracleBracket {
        match OracleBracket::new(lo, hi, den) {
            CertVerdict::Accept(b) => b,
            _ => panic!("test bracket invalid"),
        }
    }

    fn build_cert(
        m: &[i128],
        p: &[i128],
        seed_q: &[i128],
        seq_slices: &[&[i128]],
        step_specs: &[(i128, &[i128], i128, bool)],
    ) -> SignedPrsCert {
        let mut seq = [BoundedPoly::zero(); MAX_PRS_LEN];
        for (i, s) in seq_slices.iter().enumerate() {
            seq[i] = poly(s);
        }
        let mut steps = [SignedPrsStep::unused(); MAX_PRS_STEPS];
        for (i, &(a, q, b, term)) in step_specs.iter().enumerate() {
            steps[i] = SignedPrsStep {
                scale_prev: a,
                quotient: poly(q),
                scale_next: b,
                terminal: term,
            };
        }
        SignedPrsCert {
            modulus: poly(m),
            query_poly: poly(p),
            seed_scale: 1,
            seed_quotient: poly(seed_q),
            len: seq_slices.len(),
            seq,
            steps,
        }
    }

    #[test]
    fn bernstein_resolves_horner_dependency_and_rejects_incomplete_native_case() {
        // p(T) = T^2 - 3T + 3 on [1, 2]: Horner returns [-1, 2], Bernstein gives (1, 1, 1).
        let p = poly(&[3, -3, 1]);
        let br = bracket(1, 2, 1);
        let CertVerdict::Accept(b) = verify_bernstein_closed_pos(&p, br) else {
            panic!("expected closed Bernstein positivity for T^2 - 3T + 3 on [1, 2]");
        };
        assert_eq!(b.degree(), 2);
        assert_eq!(&b.coeffs()[..3], &[1, 1, 1]);

        // p(T) = 8T^2 - 8T + 3 = 8(T - 1/2)^2 + 1 >= 1 on [0, 1], yet C = (3, -2, 3).
        let p_inc = poly(&[3, -8, 8]);
        let br01 = bracket(0, 1, 1);
        assert_eq!(verify_bernstein_open_pos(&p_inc, br01), CertVerdict::Reject);
        let CertVerdict::Accept(raw) = compute_bernstein_coeffs(&p_inc, br01) else {
            panic!("expected raw Bernstein coefficients");
        };
        assert_eq!(&raw.coeffs()[..3], &[3, -2, 3]);

        // Open vs closed boundary: p(T) = T - 1 on (1, 2) has C = (0, 1): open positive, closed rejected.
        let p_edge = poly(&[-1, 1]);
        assert!(matches!(
            verify_bernstein_open_pos(&p_edge, br),
            CertVerdict::Accept(_)
        ));
        assert_eq!(
            verify_bernstein_closed_pos(&p_edge, br),
            CertVerdict::Reject
        );

        // Strict negativity on open/closed bracket: -(T^2 - 3T + 3) on [1, 2].
        let p_neg = poly(&[-3, 3, -1]);
        assert!(matches!(
            verify_bernstein_closed_neg(&p_neg, br),
            CertVerdict::Accept(_)
        ));
        assert_eq!(verify_bernstein_open_pos(&p_neg, br), CertVerdict::Reject);

        // Integer normalization counterexample: p(T) = T^2 + T on [0, 1] gives unnormalized (0, 1, 2).
        let p_norm = poly(&[0, 1, 1]);
        let CertVerdict::Accept(bn) = verify_bernstein_open_pos(&p_norm, br01) else {
            panic!("expected open positivity");
        };
        assert_eq!(&bn.coeffs()[..3], &[0, 1, 2]);
        assert_eq!(
            verify_bernstein_closed_pos(&p_norm, br01),
            CertVerdict::Reject
        );

        // Overflow returns Overflow, never Reject.
        let p_over = poly(&[0, 1i128 << 126]);
        assert_eq!(
            verify_bernstein_open_pos(&p_over, bracket(2, 3, 1)),
            CertVerdict::Overflow
        );
    }

    #[test]
    fn prs_verifies_all_seven_vectors_including_repeated_roots_and_coarse_brackets() {
        // 1. Quartic m = T^4 - 10 T^2 + 1 on (3, 4): root count == 1.
        let quartic_count = build_cert(
            &[1, 0, -10, 0, 1],
            &[1],
            &[0],
            &[
                &[1, 0, -10, 0, 1],
                &[0, -20, 0, 4],
                &[-1, 0, 5],
                &[0, 1],
                &[1],
            ],
            &[
                (4, &[0, 1], 4, false),
                (5, &[0, 4], 96, false),
                (1, &[0, 5], 1, false),
                (1, &[0, 1], 0, true),
            ],
        );
        let br34 = bracket(3, 4, 1);
        let CertVerdict::Accept(root_q) = verify_isolated_root_prs(&quartic_count, br34) else {
            panic!("quartic root isolation failed");
        };
        // Multi-root bracket (-4, 4) contains all 4 real roots: Tarski count == 4, isolation rejects.
        let br_all = bracket(-4, 4, 1);
        assert_eq!(
            verify_prs_tarski_query(&quartic_count, br_all),
            CertVerdict::Accept(4)
        );
        assert_eq!(
            verify_isolated_root_prs(&quartic_count, br_all),
            CertVerdict::Reject
        );

        // 2. Coarse bracket positive: p = 10 - T^2 on (3, 4) where p(4) = -6 < 0,
        //    so Bernstein rejects, yet PRS certifies p(alpha) > 0.
        let p_coarse = poly(&[10, 0, -1]);
        assert_eq!(
            verify_bernstein_root_sign(&root_q, &p_coarse),
            CertVerdict::Reject
        );
        let quartic_coarse = build_cert(
            &[1, 0, -10, 0, 1],
            &[10, 0, -1],
            &[0, -4],
            &[
                &[1, 0, -10, 0, 1],
                &[0, -196, 0, 20],
                &[-5, 0, 1],
                &[0, 1],
                &[1],
            ],
            &[
                (20, &[0, 1], 4, false),
                (1, &[0, 20], 96, false),
                (1, &[0, 1], 5, false),
                (1, &[0, 1], 0, true),
            ],
        );
        assert_eq!(
            verify_prs_root_sign(&root_q, &p_coarse, &quartic_coarse),
            CertVerdict::Accept(RootSign::Positive)
        );

        // 3. Root-specific sign: p = T - 3 on (3, 4) has global Hermite -2, local sign +1.
        let p_t_minus_3 = poly(&[-3, 1]);
        let quartic_root_specific = build_cert(
            &[1, 0, -10, 0, 1],
            &[-3, 1],
            &[4],
            &[
                &[1, 0, -10, 0, 1],
                &[-4, 60, 20, -12],
                &[-1, -18, 5],
                &[1, 3],
                &[-1],
            ],
            &[
                (36, &[-5, -3], 16, false),
                (25, &[-116, -60], 216, false),
                (9, &[-59, 15], 50, false),
                (1, &[-1, -3], 0, true),
            ],
        );
        // Check Bernstein also passes open positivity for p = T - 3 on (3, 4).
        assert_eq!(
            verify_bernstein_root_sign(&root_q, &p_t_minus_3),
            CertVerdict::Accept(RootSign::Positive)
        );
        assert_eq!(
            verify_prs_root_sign(&root_q, &p_t_minus_3, &quartic_root_specific),
            CertVerdict::Accept(RootSign::Positive)
        );
        // Query-binding guard: supplying a valid cert for a different query polynomial is rejected.
        assert_eq!(
            verify_prs_root_sign(&root_q, &p_coarse, &quartic_root_specific),
            CertVerdict::Reject
        );

        // 4-7. Non-squarefree even-multiplicity modulus m = (T^2 - 2)^2 on (1, 2):
        let br12 = bracket(1, 2, 1);
        let rep_count = build_cert(
            &[4, 0, -4, 0, 1],
            &[1],
            &[0],
            &[&[4, 0, -4, 0, 1], &[0, -8, 0, 4], &[-2, 0, 1]],
            &[(4, &[0, 1], 8, false), (1, &[0, 4], 0, true)],
        );
        let CertVerdict::Accept(root_rep) = verify_isolated_root_prs(&rep_count, br12) else {
            panic!("repeated root isolation failed");
        };

        // 5. Repeated positive: p = T -> +1.
        let p_t = poly(&[0, 1]);
        let rep_pos = build_cert(
            &[4, 0, -4, 0, 1],
            &[0, 1],
            &[4],
            &[&[4, 0, -4, 0, 1], &[-16, 0, 8]],
            &[(8, &[-2, 0, 1], 0, true)],
        );
        assert_eq!(
            verify_prs_root_sign(&root_rep, &p_t, &rep_pos),
            CertVerdict::Accept(RootSign::Positive)
        );

        // 6. Repeated exact zero: p = T^2 - 2 -> 0 (zero seed: len == 1).
        let p_t2_minus_2 = poly(&[-2, 0, 1]);
        let rep_zero = build_cert(
            &[4, 0, -4, 0, 1],
            &[-2, 0, 1],
            &[0, 4],
            &[&[4, 0, -4, 0, 1]],
            &[],
        );
        assert_eq!(
            verify_prs_root_sign(&root_rep, &p_t2_minus_2, &rep_zero),
            CertVerdict::Accept(RootSign::Zero)
        );

        // 7. Repeated negative: p = -T -> -1.
        let p_neg_t = poly(&[0, -1]);
        let rep_neg = build_cert(
            &[4, 0, -4, 0, 1],
            &[0, -1],
            &[-4],
            &[&[4, 0, -4, 0, 1], &[16, 0, -8]],
            &[(8, &[2, 0, -1], 0, true)],
        );
        assert_eq!(
            verify_prs_root_sign(&root_rep, &p_neg_t, &rep_neg),
            CertVerdict::Accept(RootSign::Negative)
        );

        // Modulus mismatch between VerifiedIsolatedRoot and sign cert is rejected.
        assert_eq!(
            verify_prs_root_sign(&root_q, &p_t, &rep_pos),
            CertVerdict::Reject
        );

        // Degree-8 boundary (MAX_ORACLE_DEG = 8, MAX_PRS_LEN = 9, MAX_PRS_STEPS = 8):
        // Chebyshev 2*T_8(T/2) = T^8 - 8 T^6 + 20 T^4 - 16 T^2 + 2 has 8 real roots in (-2, 2),
        // with largest root 2*cos(pi/16) ~= 1.96157 isolated in (9/5, 2) = (9/5, 10/5).
        let cheb8_count = build_cert(
            &[2, 0, -16, 0, 20, 0, -8, 0, 1],
            &[1],
            &[0],
            &[
                &[2, 0, -16, 0, 20, 0, -8, 0, 1],
                &[0, -32, 0, 80, 0, -48, 0, 8],
                &[-1, 0, 6, 0, -5, 0, 1],
                &[0, 3, 0, -4, 0, 1],
                &[1, 0, -3, 0, 1],
                &[0, -2, 0, 1],
                &[-1, 0, 1],
                &[0, 1],
                &[1],
            ],
            &[
                (8, &[0, 1], 16, false),
                (1, &[0, 8], 8, false),
                (1, &[0, 1], 1, false),
                (1, &[0, 1], 1, false),
                (1, &[0, 1], 1, false),
                (1, &[0, 1], 1, false),
                (1, &[0, 1], 1, false),
                (1, &[0, 1], 0, true),
            ],
        );
        assert_eq!(
            verify_prs_tarski_query(&cheb8_count, bracket(-2, 2, 1)),
            CertVerdict::Accept(8)
        );
        assert_eq!(
            verify_isolated_root_prs(&cheb8_count, bracket(-2, 2, 1)),
            CertVerdict::Reject
        );
        assert!(matches!(
            verify_isolated_root_prs(&cheb8_count, bracket(9, 10, 5)),
            CertVerdict::Accept(_)
        ));

        // Non-1 query guard on verify_isolated_root_prs:
        // m = T(T^2 - 1) = T^3 - T, p = T on (-1/2, 3/2) contains TWO roots (0 and 1),
        // with sign sum sign(0) + sign(1) = 0 + 1 = +1. Tarski query accepts +1, while
        // verify_isolated_root_prs MUST reject because query_poly != 1.
        let non_one_query_cert = build_cert(
            &[0, -1, 0, 1],
            &[0, 1],
            &[3],
            &[&[0, -1, 0, 1], &[0, 2]],
            &[(2, &[-1, 0, 1], 0, true)],
        );
        let br_two_roots = bracket(-1, 3, 2);
        assert_eq!(
            verify_prs_tarski_query(&non_one_query_cert, br_two_roots),
            CertVerdict::Accept(1)
        );
        assert_eq!(
            verify_isolated_root_prs(&non_one_query_cert, br_two_roots),
            CertVerdict::Reject
        );
    }

    #[test]
    fn prs_rejects_malformed_scales_nonterminal_prefix_endpoint_root_and_overflow() {
        let br34 = bracket(3, 4, 1);
        let mut bad_scale = build_cert(
            &[1, 0, -10, 0, 1],
            &[1],
            &[0],
            &[
                &[1, 0, -10, 0, 1],
                &[0, -20, 0, 4],
                &[-1, 0, 5],
                &[0, 1],
                &[1],
            ],
            &[
                (4, &[0, 1], 4, false),
                (5, &[0, 4], 96, false),
                (1, &[0, 5], 1, false),
                (1, &[0, 1], 0, true),
            ],
        );
        bad_scale.steps[0].scale_prev = -4;
        assert_eq!(
            verify_prs_tarski_query(&bad_scale, br34),
            CertVerdict::Reject
        );

        // Non-terminal prefix (truncated before last step) must be rejected.
        let mut prefix_only = bad_scale;
        prefix_only.steps[0].scale_prev = 4;
        prefix_only.len = 3;
        prefix_only.steps[1].terminal = true;
        prefix_only.steps[1].scale_next = 0;
        assert_eq!(
            verify_prs_tarski_query(&prefix_only, br34),
            CertVerdict::Reject
        );

        // Endpoint root m(2) = 0 for m = T^2 - 4 on (1, 2) must be rejected.
        let endpoint_cert = build_cert(
            &[-4, 0, 1],
            &[1],
            &[0],
            &[&[-4, 0, 1], &[0, 2], &[4]],
            &[(2, &[0, 1], 2, false), (2, &[0, 1], 0, true)],
        );
        assert_eq!(
            verify_prs_tarski_query(&endpoint_cert, bracket(1, 2, 1)),
            CertVerdict::Reject
        );

        // Endpoint root with overflow at the opposite endpoint must still Reject (never Overflow):
        // m(T) = T^2 has a root at 0 while eval at i128::MAX overflows.
        let t2_cert = build_cert(
            &[0, 0, 1],
            &[1],
            &[0],
            &[&[0, 0, 1], &[0, 2]],
            &[(2, &[0, 1], 0, true)],
        );
        assert_eq!(
            verify_prs_tarski_query(&t2_cert, bracket(0, i128::MAX, 1)),
            CertVerdict::Reject
        );
        assert_eq!(
            verify_prs_tarski_query(&t2_cert, bracket(-i128::MAX, 0, 1)),
            CertVerdict::Reject
        );
        // Large-denominator overflow: den^2 overflows i128 at both endpoints, returning Overflow.
        assert_eq!(
            verify_prs_tarski_query(&t2_cert, bracket(0, 1, 1i128 << 64)),
            CertVerdict::Overflow
        );

        // Malformed quotient degree with overflowing coefficient must Reject before arithmetic:
        // m = T - 2, p = 1 requires seed_quotient == 0; supplying [i128::MAX] must Reject.
        let bad_seed_q = build_cert(
            &[-2, 1],
            &[1],
            &[i128::MAX],
            &[&[-2, 1], &[1]],
            &[(1, &[-2, 1], 0, true)],
        );
        assert_eq!(
            verify_prs_tarski_query(&bad_seed_q, bracket(1, 3, 1)),
            CertVerdict::Reject
        );
        // Step quotient with wrong degree and overflowing coefficient also Rejects before arithmetic.
        let bad_step_q = build_cert(
            &[-2, 1],
            &[1],
            &[0],
            &[&[-2, 1], &[1]],
            &[(1, &[0, 0, i128::MAX], 0, true)],
        );
        assert_eq!(
            verify_prs_tarski_query(&bad_step_q, bracket(1, 3, 1)),
            CertVerdict::Reject
        );

        // Arithmetic overflow on huge seed_scale returns Overflow (not Reject).
        let mut over = bad_scale;
        over.steps[0].scale_prev = 4;
        over.seed_scale = i128::MAX;
        assert_eq!(verify_prs_tarski_query(&over, br34), CertVerdict::Overflow);
    }

    #[test]
    fn hermite_congruence_and_localization_verify_and_reject_global_shortcut() {
        // quartic m = T^4 - 10 T^2 + 1, p = T - 3, bracket (3, 4).
        // Global H_m(p) has signature -2 (opposite sign!), while localized
        // (H7) recovers sig_1 + sig_kappa = 4 + (-2) = 2 (unique root) and
        // sig_p + sig_p_kappa = (-2) + 4 = +2 (Positive).
        let m = poly(&[1, 0, -10, 0, 1]);
        let p = poly(&[-3, 1]);
        let br34 = bracket(3, 4, 1);

        // Verify exact division-free Hermite matrix builder(1) and H_m(p).
        let expected_h1: [i128; 16] = [
            4, 0, 20, 0, //
            0, 20, 0, 196, //
            20, 0, 196, 0, //
            0, 196, 0, 1940,
        ];
        assert_eq!(
            hermite_matrix_4x4(&m, &BoundedPoly::one()),
            CertVerdict::Accept(expected_h1)
        );
        let expected_hp: [i128; 16] = [
            -12, 20, -60, 196, //
            20, -60, 196, -588, //
            -60, 196, -588, 1940, //
            196, -588, 1940, -5820,
        ];
        assert_eq!(hermite_matrix_4x4(&m, &p), CertVerdict::Accept(expected_hp));

        let cert_one = HermiteCongruence4 {
            u: [
                5, 0, -25, 0, //
                0, 5, 0, -49, //
                0, 0, 5, 0, //
                0, 0, 0, 5,
            ],
            v: [
                5, 0, 25, 0, //
                0, 5, 0, 49, //
                0, 0, 5, 0, //
                0, 0, 0, 5,
            ],
            diag: [100, 500, 2400, 480],
            scale: 1,
            inv_k: 25,
        };
        let cert_kappa = HermiteCongruence4 {
            u: [
                114_767, 236_285, 22_661, -93_415, //
                0, 114_767, 368_424, -2_159_221, //
                0, 0, 114_767, -317_611, //
                0, 0, 0, 114_767,
            ],
            v: [
                114_767, -236_285, 735_859, -2_315_593, //
                0, 114_767, -368_424, 1_139_629, //
                0, 0, 114_767, 317_611, //
                0, 0, 0, 114_767,
            ],
            diag: [
                -895_659_571_652,
                -1_946_277_546_704,
                346_317_226_656,
                -5_704_775_602_752,
            ],
            scale: 1,
            inv_k: 13_171_464_289,
        };
        let cert_p = HermiteCongruence4 {
            u: [
                15, 25, 15, -5, //
                0, 15, 54, -165, //
                0, 0, 15, -5, //
                0, 0, 0, 15,
            ],
            v: [
                15, -25, 75, -245, //
                0, 15, -54, 147, //
                0, 0, 15, 5, //
                0, 0, 0, 15,
            ],
            diag: [-2700, -6000, 12_960, -14_400],
            scale: 1,
            inv_k: 225,
        };
        let cert_p_kappa = HermiteCongruence4 {
            u: [
                18_843_761,
                46_890_289,
                1_478_942,
                -7_022_717, //
                0,
                18_843_761,
                59_591_163,
                -19_479_301, //
                0,
                0,
                18_843_761,
                53_798_461, //
                0,
                0,
                0,
                18_843_761,
            ],
            v: [
                18_843_761,
                -46_890_289,
                146_806_045,
                -460_576_577, //
                0,
                18_843_761,
                -59_591_163,
                189_610_564, //
                0,
                0,
                18_843_761,
                -53_798_461, //
                0,
                0,
                0,
                18_843_761,
            ],
            diag: [
                122_150_041_047_041_624,
                195_281_515_054_113_056,
                27_353_736_730_677_792,
                22_304_035_103_926_656,
            ],
            scale: 1,
            inv_k: 355_087_328_625_121,
        };

        // Low-level inertia verifier works and rejects singular U (inv_k == 0).
        assert_eq!(
            verify_hermite_congruence_4x4(
                &expected_h1,
                &cert_one.u,
                &cert_one.v,
                &cert_one.diag,
                cert_one.scale,
                cert_one.inv_k,
            ),
            CertVerdict::Accept(4)
        );
        assert_eq!(
            verify_hermite_congruence_4x4(
                &expected_h1,
                &cert_one.u,
                &cert_one.v,
                &cert_one.diag,
                cert_one.scale,
                0,
            ),
            CertVerdict::Reject
        );

        // End-to-end localized Hermite verifier certifies Positive on (3, 4).
        let full_cert = HermiteLocalizedCert4 {
            modulus: m,
            query: p,
            bracket: br34,
            cert_one,
            cert_kappa,
            cert_p,
            cert_p_kappa,
        };
        assert_eq!(
            verify_hermite_localized_sign_4x4(&m, &p, br34, &full_cert),
            CertVerdict::Accept(RootSign::Positive)
        );

        // Higher-degree reduction coverage: p_hi = p + T^4 * m has degree 8 and
        // p_hi * kappa has degree 10, exercising reduce_mod_monic_deg4 for both
        // H_m(p_hi) and H_m(p_hi * kappa) while matching the exact same witnesses.
        let p_hi = poly(&[-3, 1, 0, 0, 1, 0, -10, 0, 1]);
        assert_eq!(
            hermite_matrix_4x4(&m, &p_hi),
            CertVerdict::Accept(expected_hp)
        );
        let mut hi_cert = full_cert;
        hi_cert.query = p_hi;
        assert_eq!(
            verify_hermite_localized_sign_4x4(&m, &p_hi, br34, &hi_cert),
            CertVerdict::Accept(RootSign::Positive)
        );

        // Claim-binding guard: a complete, valid certificate for `-p` (with negated
        // diagonals) certifies Negative for `-p` but is REJECTED against expected query `p`.
        let neg_p = poly(&[3, -1]);
        let mut neg_cert_p = cert_p;
        for d in &mut neg_cert_p.diag {
            *d = -*d;
        }
        let mut neg_cert_p_kappa = cert_p_kappa;
        for d in &mut neg_cert_p_kappa.diag {
            *d = -*d;
        }
        let valid_neg_cert = HermiteLocalizedCert4 {
            modulus: m,
            query: neg_p,
            bracket: br34,
            cert_one,
            cert_kappa,
            cert_p: neg_cert_p,
            cert_p_kappa: neg_cert_p_kappa,
        };
        assert_eq!(
            verify_hermite_localized_sign_4x4(&m, &neg_p, br34, &valid_neg_cert),
            CertVerdict::Accept(RootSign::Negative)
        );
        assert_eq!(
            verify_hermite_localized_sign_4x4(&m, &p, br34, &valid_neg_cert),
            CertVerdict::Reject
        );
        // Modulus mismatch between expected claim (T^4 + 1, no real roots) and certificate rejects.
        let m_no_roots = poly(&[1, 0, 0, 0, 1]);
        assert_eq!(
            verify_hermite_localized_sign_4x4(&m_no_roots, &p, br34, &full_cert),
            CertVerdict::Reject
        );
        // Bracket mismatch between expected claim and certificate also rejects (lo, hi, den).
        assert_eq!(
            verify_hermite_localized_sign_4x4(&m, &p, bracket(2, 4, 1), &full_cert),
            CertVerdict::Reject
        );
        assert_eq!(
            verify_hermite_localized_sign_4x4(&m, &p, bracket(3, 5, 1), &full_cert),
            CertVerdict::Reject
        );
        assert_eq!(
            verify_hermite_localized_sign_4x4(&m, &p, bracket(6, 8, 2), &full_cert),
            CertVerdict::Reject
        );

        // Provenance guard: swapping congruence certificates or changing query rejects.
        let mut swapped = full_cert;
        swapped.cert_p = cert_one;
        assert_eq!(
            verify_hermite_localized_sign_4x4(&m, &p, br34, &swapped),
            CertVerdict::Reject
        );
        // Invertibility guard: U = V = 0, diag = 0 with inv_k = 1 satisfies scale * U^T H U = 0
        // but violates U * V = inv_k * I_4; localized verifier must reject instead of certifying Zero.
        let zero_uv = HermiteCongruence4 {
            u: [0; 16],
            v: [0; 16],
            diag: [0; 4],
            scale: 1,
            inv_k: 1,
        };
        let mut singular_query_cert = full_cert;
        singular_query_cert.cert_p = zero_uv;
        singular_query_cert.cert_p_kappa = zero_uv;
        assert_eq!(
            verify_hermite_localized_sign_4x4(&m, &p, br34, &singular_query_cert),
            CertVerdict::Reject
        );
        let wrong_q = poly(&[3, 1]);
        let mut wrong_query = full_cert;
        wrong_query.query = wrong_q;
        assert_eq!(
            verify_hermite_localized_sign_4x4(&m, &wrong_q, br34, &wrong_query),
            CertVerdict::Reject
        );

        // Endpoint-root regression test:
        // m_ep = T(T - 1)(T^2 + 1) = T^4 - T^3 + T^2 - T on bracket (0, 1) with p = 1.
        // Its four genuine Hermite signatures are (2, 0, 2, 0), so sig_one + sig_kappa == 2
        // even though (0, 1) contains ZERO interior roots (both 0 and 1 are endpoint roots).
        // Endpoint exclusion must reject this certificate.
        let m_ep = poly(&[0, -1, 1, -1, 1]);
        let br01 = bracket(0, 1, 1);
        let ep_one = HermiteCongruence4 {
            u: [
                20, -5, 0, -16, //
                0, 20, 20, 24, //
                0, 0, 20, -20, //
                0, 0, 0, 20,
            ],
            v: [
                20, 5, -5, 5, //
                0, 20, -20, -44, //
                0, 0, 20, 20, //
                0, 0, 0, 20,
            ],
            diag: [1600, -500, 1600, 320],
            scale: 1,
            inv_k: 400,
        };
        let ep_kappa = HermiteCongruence4 {
            u: [
                1, 1, 1, 0, //
                0, 1, 0, 1, //
                0, 0, 1, 0, //
                0, 0, 0, 1,
            ],
            v: [
                1, -1, -1, 1, //
                0, 1, 0, -1, //
                0, 0, 1, 0, //
                0, 0, 0, 1,
            ],
            diag: [2, -4, 0, 0],
            scale: 1,
            inv_k: 1,
        };
        let ep_cert = HermiteLocalizedCert4 {
            modulus: m_ep,
            query: BoundedPoly::one(),
            bracket: br01,
            cert_one: ep_one,
            cert_kappa: ep_kappa,
            cert_p: ep_one,
            cert_p_kappa: ep_kappa,
        };
        assert_eq!(
            verify_hermite_localized_sign_4x4(&m_ep, &BoundedPoly::one(), br01, &ep_cert),
            CertVerdict::Reject
        );

        // Multi-root isolation regression test:
        // m = (T^2 - 1)^2 = T^4 - 2 T^2 + 1 on (-2, 2) has TWO distinct interior roots (-1 and +1)
        // and no endpoint roots. With p = 0, all four Hermite forms are valid with signatures
        // (2, 2, 0, 0), giving isolation sum 4 != 2 and query sum 0. Must be rejected.
        let m_two = poly(&[1, 0, -2, 0, 1]);
        let br_m2_2 = bracket(-2, 2, 1);
        let u_two = [
            1, 0, -1, 0, //
            0, 1, 0, -1, //
            0, 0, 1, 0, //
            0, 0, 0, 1,
        ];
        let v_two = [
            1, 0, 1, 0, //
            0, 1, 0, 1, //
            0, 0, 1, 0, //
            0, 0, 0, 1,
        ];
        let id4 = [
            1, 0, 0, 0, //
            0, 1, 0, 0, //
            0, 0, 1, 0, //
            0, 0, 0, 1,
        ];
        let two_one = HermiteCongruence4 {
            u: u_two,
            v: v_two,
            diag: [4, 4, 0, 0],
            scale: 1,
            inv_k: 1,
        };
        let two_kappa = HermiteCongruence4 {
            u: u_two,
            v: v_two,
            diag: [12, 12, 0, 0],
            scale: 1,
            inv_k: 1,
        };
        let two_zero = HermiteCongruence4 {
            u: id4,
            v: id4,
            diag: [0, 0, 0, 0],
            scale: 1,
            inv_k: 1,
        };
        let two_cert = HermiteLocalizedCert4 {
            modulus: m_two,
            query: BoundedPoly::zero(),
            bracket: br_m2_2,
            cert_one: two_one,
            cert_kappa: two_kappa,
            cert_p: two_zero,
            cert_p_kappa: two_zero,
        };
        assert_eq!(
            verify_hermite_localized_sign_4x4(&m_two, &BoundedPoly::zero(), br_m2_2, &two_cert),
            CertVerdict::Reject
        );

        // Accepted exact-zero case at a repeated root:
        // m = T^4 on (-1/2, 1/2) with p = T. Only distinct real root is 0 (multiplicity 4),
        // kappa(T) = (2T + 1)(1 - 2T) = 1 - 4 T^2 has kappa(0) = 1 > 0, so
        // H_m(1) = H_m(kappa) = diag(4, 0, 0, 0) (sig = +1 each => sum = 2), while
        // H_m(T) = H_m(T * kappa) = 0 (sig = 0 each => sum = 0 => Accept(Zero)).
        let m_t4 = poly(&[0, 0, 0, 0, 1]);
        let p_t = poly(&[0, 1]);
        let br_half = bracket(-1, 1, 2);
        let t4_diag4 = HermiteCongruence4 {
            u: id4,
            v: id4,
            diag: [4, 0, 0, 0],
            scale: 1,
            inv_k: 1,
        };
        let t4_zero_cert = HermiteLocalizedCert4 {
            modulus: m_t4,
            query: p_t,
            bracket: br_half,
            cert_one: t4_diag4,
            cert_kappa: t4_diag4,
            cert_p: two_zero,
            cert_p_kappa: two_zero,
        };
        assert_eq!(
            verify_hermite_localized_sign_4x4(&m_t4, &p_t, br_half, &t4_zero_cert),
            CertVerdict::Accept(RootSign::Zero)
        );

        // Non-monic degree-4 modulus must also be rejected.
        let m_non_monic = poly(&[2, 0, -20, 0, 2]);
        let mut non_monic = full_cert;
        non_monic.modulus = m_non_monic;
        assert_eq!(
            verify_hermite_localized_sign_4x4(&m_non_monic, &p, br34, &non_monic),
            CertVerdict::Reject
        );
    }

    #[test]
    fn tarski_three_query_root_counts_validates_invariants_and_extremes() {
        // Exact valid partitions: N = 4, S = 1, U = 3 => pos = 2, neg = 1, zero = 1.
        let CertVerdict::Accept(c) = combine_tarski_root_counts(4, 1, 3) else {
            panic!("expected valid three-query root sign partition");
        };
        assert_eq!(c.total(), 4);
        assert_eq!(c.pos(), 2);
        assert_eq!(c.neg(), 1);
        assert_eq!(c.zero(), 1);
        assert_eq!(c.pos() + c.neg() + c.zero(), c.total());

        // All zero roots: N = 3, S = 0, U = 0 => zero = 3.
        let CertVerdict::Accept(c0) = combine_tarski_root_counts(3, 0, 0) else {
            panic!("expected valid all-zero partition");
        };
        assert_eq!((c0.total(), c0.pos(), c0.neg(), c0.zero()), (3, 0, 0, 3));

        // Empty interval: N = 0, S = 0, U = 0.
        let CertVerdict::Accept(ce) = combine_tarski_root_counts(0, 0, 0) else {
            panic!("expected valid empty partition");
        };
        assert_eq!((ce.total(), ce.pos(), ce.neg(), ce.zero()), (0, 0, 0, 0));

        // Reject inconsistent triples and extreme i32::MIN without overflow.
        assert_eq!(combine_tarski_root_counts(-1, 0, 0), CertVerdict::Reject);
        assert_eq!(combine_tarski_root_counts(2, 0, -1), CertVerdict::Reject);
        assert_eq!(combine_tarski_root_counts(2, 0, 3), CertVerdict::Reject);
        assert_eq!(combine_tarski_root_counts(2, 3, 2), CertVerdict::Reject);
        assert_eq!(combine_tarski_root_counts(2, -3, 2), CertVerdict::Reject);
        assert_eq!(combine_tarski_root_counts(2, 1, 2), CertVerdict::Reject);
        assert_eq!(
            combine_tarski_root_counts(i32::MAX, i32::MIN, i32::MAX),
            CertVerdict::Reject
        );
        assert_eq!(
            combine_tarski_root_counts(i32::MIN, i32::MIN, i32::MIN),
            CertVerdict::Reject
        );
    }

    #[test]
    fn hermite_open_tarski_and_root_counts_handle_endpoints_multiplicities_and_quadratics() {
        let one = BoundedPoly::one();
        let p_t = poly(&[0, 1]);
        let p_t2 = poly(&[0, 0, 1]);

        // 1. Endpoint-root correction:
        // m(T) = T(T - 1)(T^2 + 1) = T^4 - T^3 + T^2 - T on (0, 1) has BOTH endpoints
        // as roots and ZERO interior roots. Unlike verify_hermite_localized_sign_4x4 (which
        // rejects endpoint roots), verify_hermite_open_tarski_4x4 subtracts E_0 = +1 and
        // E_1 = +1 from sig H_m(1) + sig H_m(kappa) = 2 + 0 to return Accept(0).
        let m_ep = poly(&[0, -1, 1, -1, 1]);
        let br01 = bracket(0, 1, 1);
        let m2_1 = HermiteCongruence4 {
            u: [
                20, -5, 0, -16, //
                0, 20, 20, 24, //
                0, 0, 20, -20, //
                0, 0, 0, 20,
            ],
            v: [
                20, 5, -5, 5, //
                0, 20, -20, -44, //
                0, 0, 20, 20, //
                0, 0, 0, 20,
            ],
            diag: [1600, -500, 1600, 320],
            scale: 1,
            inv_k: 400,
        };
        let ep_kappa_01 = HermiteCongruence4 {
            u: [
                1, 1, 1, 0, //
                0, 1, 0, 1, //
                0, 0, 1, 0, //
                0, 0, 0, 1,
            ],
            v: [
                1, -1, -1, 1, //
                0, 1, 0, -1, //
                0, 0, 1, 0, //
                0, 0, 0, 1,
            ],
            diag: [2, -4, 0, 0],
            scale: 1,
            inv_k: 1,
        };
        let cert_ep01 = HermiteTarskiCert4 {
            modulus: m_ep,
            query: one,
            bracket: br01,
            cert_p: m2_1,
            cert_p_kappa: ep_kappa_01,
        };
        assert_eq!(
            verify_hermite_open_tarski_4x4(&m_ep, &one, br01, &cert_ep01),
            CertVerdict::Accept(0)
        );

        // 2. Single right endpoint root + interior root + irreducible quadratic factor:
        // m(T) = T(T - 1)(T^2 + 1) on (-1, 1) has unique interior root 0 (where p(0) = 0),
        // endpoint root 1 (where p(1) = 1 > 0), and irreducible quadratic T^2 + 1 (sig 0).
        let br_m1_1 = bracket(-1, 1, 1);
        let m2_k = HermiteCongruence4 {
            u: [
                5, 0, 4, 0, //
                0, 5, 0, 5, //
                0, 0, 5, 0, //
                0, 0, 0, 5,
            ],
            v: [
                5, 0, -4, 0, //
                0, 5, 0, -5, //
                0, 0, 5, 0, //
                0, 0, 0, 5,
            ],
            diag: [125, -100, 20, 0],
            scale: 1,
            inv_k: 25,
        };
        let m2_p = HermiteCongruence4 {
            u: [
                2, -6, 1, -2, //
                0, 0, 0, 2, //
                0, 0, 2, -2, //
                0, 2, -1, 2,
            ],
            v: [
                2, -2, 2, 6, //
                0, -1, 1, 2, //
                0, 2, 2, 0, //
                0, 2, 0, 0,
            ],
            diag: [4, -32, 8, 0],
            scale: 1,
            inv_k: 4,
        };
        let m2_pk = HermiteCongruence4 {
            u: [
                2, -1, 2, 0, //
                2, 1, 0, 2, //
                0, 0, 2, 0, //
                0, 0, 0, 2,
            ],
            v: [
                1, 1, -1, -1, //
                -2, 2, 2, -2, //
                0, 0, 2, 0, //
                0, 0, 0, 2,
            ],
            diag: [-32, 8, 0, 0],
            scale: 1,
            inv_k: 4,
        };
        let m2_p2 = HermiteCongruence4 {
            u: [
                1, 1, 2, -1, //
                0, 1, -1, 1, //
                0, 0, 1, -1, //
                0, 0, 0, 1,
            ],
            v: [
                1, -1, -3, -1, //
                0, 1, 1, 0, //
                0, 0, 1, 1, //
                0, 0, 0, 1,
            ],
            diag: [-1, 4, 4, 0],
            scale: 1,
            inv_k: 1,
        };
        let m2_p2k = HermiteCongruence4 {
            u: [
                1, 0, 1, 0, //
                0, 1, 0, 1, //
                0, 0, 1, 0, //
                0, 0, 0, 1,
            ],
            v: [
                1, 0, -1, 0, //
                0, 1, 0, -1, //
                0, 0, 1, 0, //
                0, 0, 0, 1,
            ],
            diag: [-4, 4, 0, 0],
            scale: 1,
            inv_k: 1,
        };
        let c_m2_one = HermiteTarskiCert4 {
            modulus: m_ep,
            query: one,
            bracket: br_m1_1,
            cert_p: m2_1,
            cert_p_kappa: m2_k,
        };
        let c_m2_p = HermiteTarskiCert4 {
            modulus: m_ep,
            query: p_t,
            bracket: br_m1_1,
            cert_p: m2_p,
            cert_p_kappa: m2_pk,
        };
        let c_m2_p2 = HermiteTarskiCert4 {
            modulus: m_ep,
            query: p_t2,
            bracket: br_m1_1,
            cert_p: m2_p2,
            cert_p_kappa: m2_p2k,
        };
        let CertVerdict::Accept(counts_m2) =
            verify_hermite_open_root_counts_4x4(&m_ep, &p_t, br_m1_1, &c_m2_one, &c_m2_p, &c_m2_p2)
        else {
            panic!("expected endpoint-corrected root counts for T(T-1)(T^2+1) on (-1, 1)");
        };
        assert_eq!(counts_m2.modulus(), m_ep);
        assert_eq!(counts_m2.query(), p_t);
        assert_eq!(counts_m2.bracket(), br_m1_1);
        assert_eq!(
            (
                counts_m2.total(),
                counts_m2.pos(),
                counts_m2.neg(),
                counts_m2.zero()
            ),
            (1, 0, 0, 1)
        );
        assert_eq!(counts_m2.counts().total(), 1);

        // 2b. Negative query value at endpoint root with shared denominator den = 2 > 1:
        // m(T) = T(T - 1)(T^2 + 1) on (-2/2, 2/2) = (-1, 1) with p(T) = -T.
        // At hi = 2/2 = 1: m(1) = 0 and p(1) = -1 < 0, so E_hi = -1 (subtracting -1 adds +1).
        // With den = 2, kappa(T) = (2T + 2)(2 - 2T) = 4(1 - T^2), scaling kappa diagonals by 4
        // and negating p diagonals.
        let br_m2_2_den2 = bracket(-2, 2, 2);
        let p_neg_t = poly(&[0, -1]);
        let scale_diag = |c: HermiteCongruence4, factor: i128| HermiteCongruence4 {
            diag: [
                c.diag[0] * factor,
                c.diag[1] * factor,
                c.diag[2] * factor,
                c.diag[3] * factor,
            ],
            ..c
        };
        let c_m2_den2_one = HermiteTarskiCert4 {
            modulus: m_ep,
            query: one,
            bracket: br_m2_2_den2,
            cert_p: m2_1,
            cert_p_kappa: scale_diag(m2_k, 4),
        };
        let c_m2_den2_negp = HermiteTarskiCert4 {
            modulus: m_ep,
            query: p_neg_t,
            bracket: br_m2_2_den2,
            cert_p: scale_diag(m2_p, -1),
            cert_p_kappa: scale_diag(m2_pk, -4),
        };
        let c_m2_den2_p2 = HermiteTarskiCert4 {
            modulus: m_ep,
            query: p_t2,
            bracket: br_m2_2_den2,
            cert_p: m2_p2,
            cert_p_kappa: scale_diag(m2_p2k, 4),
        };
        assert_eq!(
            verify_hermite_open_tarski_4x4(&m_ep, &p_neg_t, br_m2_2_den2, &c_m2_den2_negp),
            CertVerdict::Accept(0)
        );
        let CertVerdict::Accept(counts_m2_den2) = verify_hermite_open_root_counts_4x4(
            &m_ep,
            &p_neg_t,
            br_m2_2_den2,
            &c_m2_den2_one,
            &c_m2_den2_negp,
            &c_m2_den2_p2,
        ) else {
            panic!("expected den=2 negative-endpoint root counts");
        };
        assert_eq!(
            (
                counts_m2_den2.total(),
                counts_m2_den2.pos(),
                counts_m2_den2.neg(),
                counts_m2_den2.zero()
            ),
            (1, 0, 0, 1)
        );

        // 3. Repeated real roots (multiplicity invariance):
        // m(T) = (T^2 - 1)^2 on (-2, 2) with p(T) = T has 2 distinct roots (-1 and +1,
        // each of multiplicity 2) with signs -1 and +1.
        let m_two = poly(&[1, 0, -2, 0, 1]);
        let br_m2_2 = bracket(-2, 2, 1);
        let u_two = [
            1, 0, -1, 0, //
            0, 1, 0, -1, //
            0, 0, 1, 0, //
            0, 0, 0, 1,
        ];
        let v_two = [
            1, 0, 1, 0, //
            0, 1, 0, 1, //
            0, 0, 1, 0, //
            0, 0, 0, 1,
        ];
        let c_m1_one = HermiteTarskiCert4 {
            modulus: m_two,
            query: one,
            bracket: br_m2_2,
            cert_p: HermiteCongruence4 {
                u: u_two,
                v: v_two,
                diag: [4, 4, 0, 0],
                scale: 1,
                inv_k: 1,
            },
            cert_p_kappa: HermiteCongruence4 {
                u: u_two,
                v: v_two,
                diag: [12, 12, 0, 0],
                scale: 1,
                inv_k: 1,
            },
        };
        let u_m1p = [
            2, -1, -2, 0, //
            2, 1, 0, -2, //
            0, 0, 2, 0, //
            0, 0, 0, 2,
        ];
        let v_m1p = [
            1, 1, 1, 1, //
            -2, 2, -2, 2, //
            0, 0, 2, 0, //
            0, 0, 0, 2,
        ];
        let c_m1_p = HermiteTarskiCert4 {
            modulus: m_two,
            query: p_t,
            bracket: br_m2_2,
            cert_p: HermiteCongruence4 {
                u: u_m1p,
                v: v_m1p,
                diag: [32, -8, 0, 0],
                scale: 1,
                inv_k: 4,
            },
            cert_p_kappa: HermiteCongruence4 {
                u: u_m1p,
                v: v_m1p,
                diag: [96, -24, 0, 0],
                scale: 1,
                inv_k: 4,
            },
        };
        let c_m1_p2 = HermiteTarskiCert4 {
            modulus: m_two,
            query: p_t2,
            bracket: br_m2_2,
            cert_p: HermiteCongruence4 {
                u: u_two,
                v: v_two,
                diag: [4, 4, 0, 0],
                scale: 1,
                inv_k: 1,
            },
            cert_p_kappa: HermiteCongruence4 {
                u: u_two,
                v: v_two,
                diag: [12, 12, 0, 0],
                scale: 1,
                inv_k: 1,
            },
        };
        let CertVerdict::Accept(counts_m1) = verify_hermite_open_root_counts_4x4(
            &m_two, &p_t, br_m2_2, &c_m1_one, &c_m1_p, &c_m1_p2,
        ) else {
            panic!("expected repeated-root counts for (T^2 - 1)^2 on (-2, 2)");
        };
        assert_eq!(
            (
                counts_m1.total(),
                counts_m1.pos(),
                counts_m1.neg(),
                counts_m1.zero()
            ),
            (2, 1, 1, 0)
        );

        // 4. Forged query-square mismatch and degree > 4 must Reject (not Accept or Overflow).
        assert_eq!(
            verify_hermite_open_root_counts_4x4(
                &m_two, &p_t, br_m2_2, &c_m1_one, &c_m1_p, &c_m1_one,
            ),
            CertVerdict::Reject
        );
        let p_deg5 = poly(&[0, 0, 0, 0, 0, 1]);
        assert_eq!(
            verify_hermite_open_root_counts_4x4(
                &m_two, &p_deg5, br_m2_2, &c_m1_one, &c_m1_p, &c_m1_p2,
            ),
            CertVerdict::Reject
        );

        // 5. Cleared endpoint evaluation overflow returns Overflow.
        let br_ovf = bracket(0, 1i128 << 40, 1i128 << 40);
        let mut c_ovf = cert_ep01;
        c_ovf.bracket = br_ovf;
        assert_eq!(
            verify_hermite_open_tarski_4x4(&m_ep, &one, br_ovf, &c_ovf),
            CertVerdict::Overflow
        );
    }

    #[test]
    fn bernstein_identity_property_checks_across_degrees_0_to_8() {
        // Deterministic PRNG checking exact polynomial identity:
        // den^n * p((lo + (hi - lo) * u_num / u_den) / den) ==
        //   (1 / u_den^n) * sum_{j=0}^n C_j * u_num^j * (u_den - u_num)^(n - j)
        let mut state: u64 = 0x517c_c1b7_2722_0a95;
        let mut next_i128 = |bound: i128| -> i128 {
            state = state
                .wrapping_mul(6_364_136_223_846_793_005)
                .wrapping_add(1);
            let raw = ((state >> 33) as i128) % (2 * bound + 1);
            raw - bound
        };

        for deg in 0..=MAX_ORACLE_DEG {
            for _ in 0..8 {
                let mut coeffs = [0i128; POLY_SLOTS];
                for c in coeffs.iter_mut().take(deg + 1) {
                    *c = next_i128(5);
                }
                if deg > 0 && coeffs[deg] == 0 {
                    coeffs[deg] = 1;
                }
                let CertVerdict::Accept(p) = BoundedPoly::new(deg, coeffs) else {
                    panic!("expected valid poly");
                };
                let den = (next_i128(2).abs()) + 1;
                let lo = next_i128(3);
                let hi = lo + (next_i128(2).abs()) + 1;
                let br = bracket(lo, hi, den);
                let CertVerdict::Accept(bc) = compute_bernstein_coeffs(&p, br) else {
                    panic!("bernstein should fit i128 for small coefficients");
                };
                // Test at u = u_num / u_den in {0/1, 1/3, 1/2, 2/3, 1/1}.
                for &(u_num, u_den) in &[(0i128, 1i128), (1, 3), (1, 2), (2, 3), (1, 1)] {
                    // x = (lo * u_den + (hi - lo) * u_num) / (den * u_den)
                    let x_num = lo * u_den + (hi - lo) * u_num;
                    let x_den = den * u_den;
                    let CertVerdict::Accept(lhs) = eval_cleared_poly(&p, x_num, x_den) else {
                        panic!("cleared eval failed");
                    };
                    let mut rhs = 0i128;
                    for j in 0..=deg {
                        let term = bc.coeffs()[j]
                            * u_num.pow(j as u32)
                            * (u_den - u_num).pow((deg - j) as u32);
                        rhs += term;
                    }
                    assert_eq!(lhs, rhs, "Bernstein identity mismatch at deg={deg}");
                }
            }
        }
    }
}
