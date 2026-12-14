//! Exact fixed-stack checkers for Eisenstein ramified `p`-adic quotient models,
//! formal quadratic pair rings `Z[T]/(T^2 - D)` (identifying with `Z[sqrt(D)]`
//! when `D > 0` is nonsquare), and H1c three-log relation elimination.
//!
//! All kernels are `#![no_std]`, zero-heap, zero-float, loop-safe for dual-profile
//! Charon/Aeneas extraction, and return `CertVerdict<T>` with structural `Reject`
//! checks strictly preceding any arithmetic `Overflow`.

use crate::CertVerdict;
use crate::wide_uint::U256;

/// Maximum Eisenstein ramification degree supported on fixed stack (`e in 1..=4`).
pub const MAX_EISENSTEIN_DEGREE: usize = 4;

/// Validated Eisenstein quotient specification for the additive coordinate
/// representation `R / (pi^k_pi) = oplus_{j < e} (Z / p^(s_j) Z) * pi^j`,
/// where ring multiplication uses the Eisenstein polynomial relation
/// `pi^e = -sum_{j < e} c_j pi^j`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct VerifiedEisensteinQuotient {
    /// Strict isometry disk threshold `s = floor(e / (p - 1)) + 1`.
    pub strict_disk_start: u64,
    /// Per-coordinate `p`-adic exponent moduli `s_j = ceil((k_pi - j) / e)` (`0` for `j >= e`).
    pub coord_exponents: [u64; MAX_EISENSTEIN_DEGREE],
}

const fn mod_mul_u64(a: u64, b: u64, m: u64) -> u64 {
    (((a as u128) * (b as u128)) % (m as u128)) as u64
}

const fn mod_pow_u64(base: u64, exp: u64, m: u64) -> u64 {
    let mut acc: u64 = 1;
    let mut b: u64 = base % m;
    let mut e: u64 = exp;
    while e > 0 {
        if (e & 1) != 0 {
            acc = mod_mul_u64(acc, b, m);
        }
        b = mod_mul_u64(b, b, m);
        e >>= 1;
    }
    acc
}

const fn miller_rabin_witness_passes(n: u64, d: u64, s: u32, a: u64) -> bool {
    let base = a % n;
    if base == 0 {
        return true;
    }
    let mut x = mod_pow_u64(base, d, n);
    let mut passed = x == 1 || x == n - 1;
    let mut r: u32 = 1;
    while r < s && !passed {
        x = mod_mul_u64(x, x, n);
        if x == n - 1 {
            passed = true;
        }
        r += 1;
    }
    passed
}

/// Deterministic Miller-Rabin primality test exact for every `u64`
/// (the 12 prime bases `2..=37` have smallest strong pseudoprime
/// `318_665_857_834_031_151_167_461`, Sorenson & Webster 2015, which strictly exceeds `u64::MAX`).
#[allow(clippy::manual_is_multiple_of)]
pub(crate) const fn is_prime_u64(n: u64) -> bool {
    if n < 2 {
        return false;
    }
    if n == 2 || n == 3 || n == 5 || n == 7 {
        return true;
    }
    if (n & 1) == 0 || n % 3 == 0 || n % 5 == 0 || n % 7 == 0 {
        return false;
    }
    let mut d = n - 1;
    let mut s: u32 = 0;
    while (d & 1) == 0 {
        d >>= 1;
        s += 1;
    }
    miller_rabin_witness_passes(n, d, s, 2)
        && miller_rabin_witness_passes(n, d, s, 3)
        && miller_rabin_witness_passes(n, d, s, 5)
        && miller_rabin_witness_passes(n, d, s, 7)
        && miller_rabin_witness_passes(n, d, s, 11)
        && miller_rabin_witness_passes(n, d, s, 13)
        && miller_rabin_witness_passes(n, d, s, 17)
        && miller_rabin_witness_passes(n, d, s, 19)
        && miller_rabin_witness_passes(n, d, s, 23)
        && miller_rabin_witness_passes(n, d, s, 29)
        && miller_rabin_witness_passes(n, d, s, 31)
        && miller_rabin_witness_passes(n, d, s, 37)
}

#[allow(clippy::manual_is_multiple_of)]
const fn eisenstein_coeff_valid(
    p_i128: i128,
    degree: usize,
    coeffs: [i128; MAX_EISENSTEIN_DEGREE],
    j: usize,
) -> bool {
    if j < degree {
        coeffs[j] % p_i128 == 0
    } else {
        coeffs[j] == 0
    }
}

const fn eisenstein_coord_exp(k_pi: u64, degree: usize, idx: usize) -> u64 {
    if idx < degree && k_pi > idx as u64 {
        (k_pi - idx as u64 - 1) / (degree as u64) + 1
    } else {
        0
    }
}

/// Validates a monic Eisenstein polynomial `E(X) = X^e + sum_{j < e} c_j X^j`
/// over `Z_p` (`p` prime, `1 <= e <= 4`, `p | c_j` for all `j < e`, `p^2 nmid c_0`,
/// zero padding for `j >= e`) and a target uniformizer precision `k_pi >= s`
/// (`s = floor(e / (p - 1)) + 1`), returning exact per-coordinate additive moduli
/// `s_j` satisfying `sum_{j < e} s_j == k_pi`.
///
/// Enforces `k_pi >= strict_disk_start` to prevent small-`K` precision instability
/// when evaluating `log(1 + x)` on pre-reduced representatives. Tests `p^2 nmid c_0`
/// via `(c_0 / p) % p != 0` so arbitrarily large `u64` primes never overflow `p^2`.
#[must_use]
#[allow(clippy::manual_is_multiple_of)]
pub const fn verify_eisenstein_spec(
    p: u64,
    degree: usize,
    coeffs: [i128; MAX_EISENSTEIN_DEGREE],
    k_pi: u64,
) -> CertVerdict<VerifiedEisensteinQuotient> {
    if degree == 0 || degree > MAX_EISENSTEIN_DEGREE || !is_prime_u64(p) {
        return CertVerdict::Reject;
    }
    let strict_disk_start = (degree as u64) / (p - 1) + 1;
    if k_pi < strict_disk_start {
        return CertVerdict::Reject;
    }
    let p_i128 = p as i128;
    if !eisenstein_coeff_valid(p_i128, degree, coeffs, 0)
        || !eisenstein_coeff_valid(p_i128, degree, coeffs, 1)
        || !eisenstein_coeff_valid(p_i128, degree, coeffs, 2)
        || !eisenstein_coeff_valid(p_i128, degree, coeffs, 3)
        || (coeffs[0] / p_i128) % p_i128 == 0
    {
        return CertVerdict::Reject;
    }

    CertVerdict::Accept(VerifiedEisensteinQuotient {
        strict_disk_start,
        coord_exponents: [
            eisenstein_coord_exp(k_pi, degree, 0),
            eisenstein_coord_exp(k_pi, degree, 1),
            eisenstein_coord_exp(k_pi, degree, 2),
            eisenstein_coord_exp(k_pi, degree, 3),
        ],
    })
}

/// Element `x + y * T` of the formal quadratic pair ring `Z[T]/(T^2 - D)`.
///
/// Equality (`PartialEq`) and the quadratic norm `x^2 - D * y^2` are defined on the
/// formal pair ring `Z[T]/(T^2 - D)`; identifying this ring with the real subring
/// `Z[sqrt(D)]` requires `D > 0` to be nonsquare.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PellPair {
    /// Rational integer coordinate `x`.
    pub x: i128,
    /// `T`-coordinate `y`.
    pub y: i128,
}

/// Exact multiplication `(a.x + a.y * T) * (b.x + b.y * T)` in the formal pair ring
/// `Z[T]/(T^2 - d)` for `d > 0` (which identifies with `Z[sqrt(d)]` when `d` is nonsquare).
#[must_use]
pub const fn pell_pair_mul(d: i128, a: PellPair, b: PellPair) -> CertVerdict<PellPair> {
    if d <= 0 {
        return CertVerdict::Reject;
    }
    let Some(ac) = a.x.checked_mul(b.x) else {
        return CertVerdict::Overflow;
    };
    let Some(bd) = a.y.checked_mul(b.y) else {
        return CertVerdict::Overflow;
    };
    let Some(dbd) = d.checked_mul(bd) else {
        return CertVerdict::Overflow;
    };
    let Some(nx) = ac.checked_add(dbd) else {
        return CertVerdict::Overflow;
    };
    let Some(ad) = a.x.checked_mul(b.y) else {
        return CertVerdict::Overflow;
    };
    let Some(bc) = a.y.checked_mul(b.x) else {
        return CertVerdict::Overflow;
    };
    let Some(ny) = ad.checked_add(bc) else {
        return CertVerdict::Overflow;
    };
    CertVerdict::Accept(PellPair { x: nx, y: ny })
}

/// Verifies `pair.x^2 - d * pair.y^2 == 1` with `d > 0`, `pair.x > 0`, `pair.y > 0`.
#[must_use]
pub const fn verify_pell_norm_plus_one(d: i128, pair: PellPair) -> CertVerdict<()> {
    if d <= 0 || pair.x <= 0 || pair.y <= 0 {
        return CertVerdict::Reject;
    }
    let Some(x2) = pair.x.checked_mul(pair.x) else {
        return CertVerdict::Overflow;
    };
    let Some(y2) = pair.y.checked_mul(pair.y) else {
        return CertVerdict::Overflow;
    };
    let Some(dy2) = d.checked_mul(y2) else {
        return CertVerdict::Overflow;
    };
    let Some(norm) = x2.checked_sub(dy2) else {
        return CertVerdict::Overflow;
    };
    if norm == 1 {
        CertVerdict::Accept(())
    } else {
        CertVerdict::Reject
    }
}

/// Integer square root `floor(sqrt(n))` for `n >= 0` using binary search on `u128`.
const fn isqrt_u128(n: u128) -> u128 {
    if n < 2 {
        return n;
    }
    let mut lo: u128 = 1;
    let mut hi: u128 = 1u128 << 64;
    if n < hi {
        hi = n;
    }
    while lo + 1 < hi {
        let mid = lo + (hi - lo) / 2;
        if mid <= n / mid {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    lo
}

const fn is_perfect_square_u128(n: u128) -> bool {
    let r = isqrt_u128(n);
    r * r == n
}

/// Certifies that `(x1, y1)` is the **fundamental** positive solution of
/// `x^2 - d * y^2 == 1` (Lehmer's exact non-square scan over `1 <= y < y1`,
/// requiring `y1 - 1` candidate checks).
///
/// Rejects non-solutions and non-fundamental powers such as `(17, 12)` for `d = 2`.
/// Returns `CertVerdict::Overflow` either when `u128` intermediate arithmetic
/// overflows or when `y1 - 1 > max_scan` exhausts the caller's explicit scan budget
/// (callers should increase `max_scan` rather than arithmetic width when `y1 - 1 > max_scan`).
#[must_use]
pub const fn verify_pell_fundamental_plus_one(
    d: u64,
    x1: u64,
    y1: u64,
    max_scan: u64,
) -> CertVerdict<()> {
    if d <= 1 || x1 <= 1 || y1 == 0 {
        return CertVerdict::Reject;
    }
    let d128 = d as u128;
    let x128 = x1 as u128;
    let y128 = y1 as u128;
    let Some(x2) = x128.checked_mul(x128) else {
        return CertVerdict::Overflow;
    };
    let Some(y2) = y128.checked_mul(y128) else {
        return CertVerdict::Overflow;
    };
    let Some(dy2) = d128.checked_mul(y2) else {
        return CertVerdict::Overflow;
    };
    if dy2 >= x2 || x2 - dy2 != 1 {
        return CertVerdict::Reject;
    }
    if y1 - 1 > max_scan {
        return CertVerdict::Overflow;
    }

    let mut y: u64 = 1;
    let mut found_smaller = false;
    let mut overflow = false;
    while y < y1 && !found_smaller && !overflow {
        let yv = y as u128;
        if let Some(yy) = yv.checked_mul(yv) {
            if let Some(dyy) = d128.checked_mul(yy) {
                if let Some(cand) = dyy.checked_add(1) {
                    if is_perfect_square_u128(cand) {
                        found_smaller = true;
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
        y += 1;
    }
    if found_smaller {
        CertVerdict::Reject
    } else if overflow {
        CertVerdict::Overflow
    } else {
        CertVerdict::Accept(())
    }
}

/// Linear height propagation bounds `(h_gamma2, h_gamma3)` computed from exact
/// H1c three-log relation elimination `u_1 * b_1 + u_2 * b_2 + u_3 * b_3 == 0`.
///
/// Both bounds are conditional on caller-supplied preconditions:
/// - `(alpha_1, alpha_2, alpha_3)` are nonzero algebraic numbers (so negative
///   powers in `gamma_2 = alpha_2^(u_1) alpha_1^(-u_2)` and
///   `gamma_3 = alpha_3^(u_1) alpha_1^(u_3)` are well-defined);
/// - `heights = [h_1, h_2, h_3]` are valid nonnegative upper bounds for the heights
///   of `(alpha_1, alpha_2, alpha_3)` at a common positive integer scale;
/// - for the ordinary real-logarithm identity `u_1 Lambda = b_2 log gamma_2 - b_3 log gamma_3`,
///   `(alpha_1, alpha_2, alpha_3)` are strictly positive real numbers.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct EliminatedTwoLogHeights {
    /// Propagated upper bound `|u_1| * h_2 + |u_2| * h_1` for `gamma_2 = alpha_2^(u_1) alpha_1^(-u_2)`
    /// (conditional on nonzero algebraic `alpha_i` and valid caller-supplied scaled height bounds).
    pub h_gamma2: i128,
    /// Propagated upper bound `|u_1| * h_3 + |u_3| * h_1` for `gamma_3 = alpha_3^(u_1) alpha_1^(u_3)`
    /// (conditional on nonzero algebraic `alpha_i` and valid caller-supplied scaled height bounds).
    pub h_gamma3: i128,
}

const fn checked_abs_i128(x: i128) -> Option<i128> {
    if x >= 0 {
        Some(x)
    } else {
        0i128.checked_sub(x)
    }
}

/// Verifies an exact three-log integral relation `u_1 * b_1 + u_2 * b_2 + u_3 * b_3 == 0`
/// (`u_1 != 0`) eliminating `b_1` from `b_1 log alpha_1 + b_2 log alpha_2 - b_3 log alpha_3`
/// into `u_1 Lambda = b_2 log gamma_2 - b_3 log gamma_3`, and propagates linear height
/// upper bounds from caller-supplied nonnegative scaled integer height bounds
/// `heights = [h_1, h_2, h_3] >= 0`.
///
/// The checker verifies nonnegativity of `heights` and the exact linear relation
/// `u . b == 0`. Soundness of the returned `EliminatedTwoLogHeights` as upper bounds on
/// `h(gamma_2)` and `h(gamma_3)` is conditional on caller-supplied preconditions that
/// `(alpha_1, alpha_2, alpha_3)` are nonzero algebraic numbers whose heights are bounded
/// above by `heights` at a common positive scale (and strictly positive real numbers for
/// the ordinary real-logarithm elimination identity).
#[must_use]
pub const fn verify_h1c_relation_reduction(
    u: [i128; 3],
    b: [i128; 3],
    heights: [i128; 3],
) -> CertVerdict<EliminatedTwoLogHeights> {
    if u[0] == 0 || heights[0] < 0 || heights[1] < 0 || heights[2] < 0 {
        return CertVerdict::Reject;
    }
    let Some(t0) = u[0].checked_mul(b[0]) else {
        return CertVerdict::Overflow;
    };
    let Some(t1) = u[1].checked_mul(b[1]) else {
        return CertVerdict::Overflow;
    };
    let Some(t2) = u[2].checked_mul(b[2]) else {
        return CertVerdict::Overflow;
    };
    let Some(s01) = t0.checked_add(t1) else {
        return CertVerdict::Overflow;
    };
    let Some(rel) = s01.checked_add(t2) else {
        return CertVerdict::Overflow;
    };
    if rel != 0 {
        return CertVerdict::Reject;
    }
    let Some(au0) = checked_abs_i128(u[0]) else {
        return CertVerdict::Overflow;
    };
    let Some(au1) = checked_abs_i128(u[1]) else {
        return CertVerdict::Overflow;
    };
    let Some(au2) = checked_abs_i128(u[2]) else {
        return CertVerdict::Overflow;
    };
    let Some(g2a) = au0.checked_mul(heights[1]) else {
        return CertVerdict::Overflow;
    };
    let Some(g2b) = au1.checked_mul(heights[0]) else {
        return CertVerdict::Overflow;
    };
    let Some(h_gamma2) = g2a.checked_add(g2b) else {
        return CertVerdict::Overflow;
    };
    let Some(g3a) = au0.checked_mul(heights[2]) else {
        return CertVerdict::Overflow;
    };
    let Some(g3b) = au2.checked_mul(heights[0]) else {
        return CertVerdict::Overflow;
    };
    let Some(h_gamma3) = g3a.checked_add(g3b) else {
        return CertVerdict::Overflow;
    };
    CertVerdict::Accept(EliminatedTwoLogHeights { h_gamma2, h_gamma3 })
}

const fn ramified_cutoff_cand(
    e128: u128,
    a128: u128,
    km1: u128,
    r: u128,
    pr: u128,
) -> Option<u128> {
    let Some(er) = e128.checked_mul(r) else {
        return None;
    };
    let Some(num) = km1.checked_add(er) else {
        return None;
    };
    let Some(den) = a128.checked_mul(pr) else {
        return None;
    };
    pr.checked_mul(num / den)
}

/// Computes the exact termwise truncation cutoff
/// `N_*(p, e, a, k_pi) = max({ n >= 1 : a * n - e * v_p(n) < k_pi } U { 0 })`
/// for evaluating `log(1 + pi^a * y) mod pi^(k_pi)` for integral `y` (`v_pi(y) >= 0`,
/// i.e., perturbation valuation `v_pi(x) >= a`) on the strict isometry disk
/// `(p - 1) * a > e`.
///
/// Rejects non-prime `p`, `e == 0`, or inputs outside the strict disk
/// `(p - 1) * a <= e`. Uses exact integer `ilog` (zero floating-point calls).
#[must_use]
pub const fn exact_ramified_log_cutoff(p: u64, e: u64, a: u64, k_pi: u64) -> CertVerdict<u64> {
    if e == 0 || !is_prime_u64(p) {
        return CertVerdict::Reject;
    }
    let pm1 = (p - 1) as u128;
    let a128 = a as u128;
    let e128 = e as u128;
    let Some(lhs) = a128.checked_mul(pm1) else {
        return CertVerdict::Overflow;
    };
    if lhs <= e128 {
        return CertVerdict::Reject;
    }
    if k_pi <= a {
        return CertVerdict::Accept(0);
    }
    let delta = lhs - e128;
    let Some(km1_pm1) = ((k_pi - 1) as u128).checked_mul(pm1) else {
        return CertVerdict::Overflow;
    };
    let numer_t = km1_pm1 - e128;
    let t_bound = numer_t / delta;
    let p128 = p as u128;
    let km1 = (k_pi - 1) as u128;

    let mut best = 0u128;
    let mut r = 0u128;
    let mut pr = 1u128;
    let mut done = false;
    let mut overflow = false;
    while !done && !overflow {
        if let Some(cand) = ramified_cutoff_cand(e128, a128, km1, r, pr) {
            if cand > best {
                best = cand;
            }
            if pr > t_bound / p128 {
                done = true;
            } else {
                pr *= p128;
                r += 1;
            }
        } else {
            overflow = true;
        }
    }
    if overflow || best > u64::MAX as u128 {
        return CertVerdict::Overflow;
    }
    CertVerdict::Accept(best as u64)
}

/// Computes the sharp uniform lower envelope `B(p, e)` on `v_pi(L(alpha))`
/// over all totally ramified degree-`e` extensions of `Q_p` (residue field `F_p`)
/// and all principal units `alpha in 1 + pi R`:
///
/// ```text
/// r_0 = min { r >= 0 : (p - 1) * p^r >= e },
/// B(p, e) = (p^(r_0) - e * r_0) + 1_[p == 2 and e == 2^k].
/// ```
///
/// The `+1` bonus at `p == 2` and `e == 2^k` requires residue field `F_2`
/// (it does not hold over unramified extensions with residue degree `f >= 2`).
#[must_use]
pub const fn extended_log_lower_envelope(p: u64, e: u64) -> CertVerdict<i128> {
    if e == 0 || !is_prime_u64(p) {
        return CertVerdict::Reject;
    }
    let pm1 = (p - 1) as u128;
    let p128 = p as u128;
    let e128 = e as u128;

    let mut r = 0u128;
    let mut pr = 1u128;
    let mut done = false;
    let mut overflow = false;
    while !done && !overflow {
        if let Some(prod) = pm1.checked_mul(pr) {
            if prod >= e128 {
                done = true;
            } else if let Some(next_pr) = pr.checked_mul(p128) {
                pr = next_pr;
                r += 1;
            } else {
                overflow = true;
            }
        } else {
            overflow = true;
        }
    }
    if overflow || pr > i128::MAX as u128 {
        return CertVerdict::Overflow;
    }
    let Some(er) = e128.checked_mul(r) else {
        return CertVerdict::Overflow;
    };
    if er > i128::MAX as u128 {
        return CertVerdict::Overflow;
    }
    let Some(b0) = (pr as i128).checked_sub(er as i128) else {
        return CertVerdict::Overflow;
    };
    let is_pow2 = (e & (e - 1)) == 0;
    let bonus = if p == 2 && is_pow2 { 1i128 } else { 0i128 };
    let Some(out) = b0.checked_add(bonus) else {
        return CertVerdict::Overflow;
    };
    CertVerdict::Accept(out)
}

#[inline(never)]
#[allow(clippy::manual_is_multiple_of)]
const fn strip_prime_factor(mut rem: u128, p: u128) -> u128 {
    while rem % p == 0 {
        rem /= p;
    }
    rem
}

#[inline(never)]
const fn validate_smooth_primes(primes: &[u64; 8], count: usize) -> bool {
    if count > 8 {
        return false;
    }
    let mut i = 0;
    let mut ok = true;
    while i < 8 && ok {
        if i < count {
            if !is_prime_u64(primes[i]) {
                ok = false;
            }
        } else if primes[i] != 0 {
            ok = false;
        }
        i += 1;
    }
    ok
}

/// Exact prime-division `S`-smoothness predicate for positive `u128` integers,
/// supporting early nonsmooth-`y_1` Pell pruning (`y_1 | y_n`).
///
/// Validates `value > 0`, `count <= 8`, every active `primes[i]` (`i < count`)
/// is prime, and trailing `primes[i] == 0` for `i >= count`.
#[must_use]
pub const fn verify_s_smooth_u128(
    value: u128,
    primes: &[u64; 8],
    count: usize,
) -> CertVerdict<bool> {
    if value == 0 || !validate_smooth_primes(primes, count) {
        return CertVerdict::Reject;
    }
    let mut rem = value;
    let mut j = 0;
    while j < count {
        rem = strip_prime_factor(rem, primes[j] as u128);
        j += 1;
    }
    CertVerdict::Accept(rem == 1)
}

/// Maximum continued-fraction period supported by `verify_pell_cf_fundamental_u128`.
pub const MAX_PELL_CF_PERIOD: usize = 32;

/// Nonnegative coordinate pair `(x, y)` in `U256 x U256` for wide Pell orbits
/// `x^2 - d * y^2 = +/- norm_abs`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PellPairU256 {
    /// Nonnegative `x` coordinate.
    pub x: U256,
    /// Nonnegative `y` coordinate.
    pub y: U256,
}

#[inline(never)]
const fn validate_cf_structure(
    period: usize,
    partial_quotients: &[u64; MAX_PELL_CF_PERIOD],
    q_denoms: &[u64; MAX_PELL_CF_PERIOD],
) -> bool {
    if period == 0 || period > MAX_PELL_CF_PERIOD {
        return false;
    }
    let mut i = 0usize;
    let mut ok = true;
    while i < MAX_PELL_CF_PERIOD && ok {
        if i < period {
            if partial_quotients[i] == 0 {
                ok = false;
            }
            if i + 1 == period {
                if q_denoms[i] != 1 {
                    ok = false;
                }
            } else if q_denoms[i] <= 1 {
                ok = false;
            }
        } else if partial_quotients[i] != 0 || q_denoms[i] != 0 {
            ok = false;
        }
        i += 1;
    }
    ok
}

#[derive(Clone, Copy)]
struct PellCfPqState {
    p_prev: u128,
    q_prev: u128,
    a_prev: u128,
}

#[derive(Clone, Copy)]
struct PellCfConvState {
    x_prev2: u128,
    y_prev2: u128,
    x_prev1: u128,
    y_prev1: u128,
}

/// Validates one `(P_k, Q_k, a_k)` step of the continued fraction of `sqrt(d)`.
///
/// Because `d <= u64::MAX` implies `a_0 < 2^32`, `P_k <= a_0 < 2^32`,
/// `Q_k <= u64::MAX`, and `a_k <= 2 * a_0 < 2^33`, every intermediate product
/// stays strictly below `2^128` after rejecting `a_cur > 2 * a_0`, so this pass
/// never overflows on any `u64` inputs and always returns `Reject` on malformed traces.
#[inline(never)]
const fn pell_cf_pq_step(
    d128: u128,
    a0: u128,
    is_final: bool,
    q_cur: u128,
    a_cur: u128,
    st: PellCfPqState,
) -> Option<PellCfPqState> {
    let aq = st.a_prev * st.q_prev;
    let Some(p_cur) = aq.checked_sub(st.p_prev) else {
        return None;
    };
    if p_cur == 0 || p_cur > a0 {
        return None;
    }
    let p_sq = p_cur * p_cur;
    let q_prod = q_cur * st.q_prev;
    if p_sq >= d128 || d128 - p_sq != q_prod {
        return None;
    }
    if is_final {
        if q_cur == 1 && p_cur == a0 {
            return Some(st);
        }
        return None;
    }
    let num = p_cur + a0;
    if a_cur == 0 || q_cur <= 1 || a_cur > num {
        return None;
    }
    let lo = a_cur * q_cur;
    let hi = (a_cur + 1) * q_cur;
    if lo > num || num >= hi {
        return None;
    }
    Some(PellCfPqState {
        p_prev: p_cur,
        q_prev: q_cur,
        a_prev: a_cur,
    })
}

#[inline(never)]
const fn pell_cf_conv_step(a_cur: u128, st: PellCfConvState) -> Option<PellCfConvState> {
    let Some(ax) = a_cur.checked_mul(st.x_prev1) else {
        return None;
    };
    let Some(ay) = a_cur.checked_mul(st.y_prev1) else {
        return None;
    };
    let Some(nx) = ax.checked_add(st.x_prev2) else {
        return None;
    };
    let Some(ny) = ay.checked_add(st.y_prev2) else {
        return None;
    };
    Some(PellCfConvState {
        x_prev2: st.x_prev1,
        y_prev2: st.y_prev1,
        x_prev1: nx,
        y_prev1: ny,
    })
}

/// Division-free continued-fraction verifier certifying that `(claimed_x, claimed_y)`
/// is the fundamental norm-`+1` Pell unit `x^2 - d * y^2 == 1` for a nonsquare
/// integer `d > 1`.
///
/// Validates the complete minimal-period continued-fraction trace of `sqrt(d)`
/// using only checked integer multiplications and additions (zero division inside
/// the recurrence):
/// - `partial_quotients[0..period]` holds `[a_0, a_1, ..., a_{period - 1}]`,
/// - `q_denoms[0..period]` holds `[Q_1, Q_2, ..., Q_{period}]` with `Q_k > 1`
///   for `k < period` and `Q_{period} == 1`,
/// - `P_k = a_{k-1} Q_{k-1} - P_{k-1}`, `Q_k * Q_{k-1} == d - P_k^2`, and
///   `a_k * Q_k <= P_k + a_0 < (a_k + 1) * Q_k` for `1 <= k < period`.
///
/// For even `period`, the convergent `(x_{period-1}, y_{period-1})` is the
/// fundamental norm-`+1` unit; for odd `period`, `(x_{period-1}, y_{period-1})`
/// has norm `-1` and its square `(x^2 + d y^2, 2 x y)` is the fundamental norm-`+1` unit.
#[must_use]
pub const fn verify_pell_cf_fundamental_u128(
    d: u64,
    partial_quotients: &[u64; MAX_PELL_CF_PERIOD],
    q_denoms: &[u64; MAX_PELL_CF_PERIOD],
    period: usize,
    claimed_x: u128,
    claimed_y: u128,
) -> CertVerdict<()> {
    if d <= 1
        || claimed_x == 0
        || claimed_y == 0
        || !validate_cf_structure(period, partial_quotients, q_denoms)
    {
        return CertVerdict::Reject;
    }
    let a0 = partial_quotients[0] as u128;
    let d128 = d as u128;
    // Reject malformed a0 == 0 or a0^2 >= d BEFORE squaring a0 + 1 so structural
    // rejection strictly precedes arithmetic overflow (e.g., a0 = u64::MAX, d = 2).
    let a0_sq = a0 * a0;
    if a0 == 0 || a0_sq >= d128 {
        return CertVerdict::Reject;
    }
    let a0p1 = a0 + 1;
    let a0p1_sq = a0p1 * a0p1;
    if d128 >= a0p1_sq {
        return CertVerdict::Reject;
    }

    // Pass 1: validate the entire `(P_k, Q_k, a_k)` recurrence across `1..=period`
    // before accumulating convergents, so any malformed trace returns `Reject` even
    // if an earlier convergent would exceed `u128`.
    let mut pq_st = PellCfPqState {
        p_prev: 0,
        q_prev: 1,
        a_prev: a0,
    };
    let mut step = 1usize;
    let mut pq_ok = true;
    while step <= period && pq_ok {
        let is_final = step == period;
        let a_cur = if is_final {
            0
        } else {
            partial_quotients[step] as u128
        };
        if let Some(next_pq) =
            pell_cf_pq_step(d128, a0, is_final, q_denoms[step - 1] as u128, a_cur, pq_st)
        {
            pq_st = next_pq;
        } else {
            pq_ok = false;
        }
        step += 1;
    }
    if !pq_ok {
        return CertVerdict::Reject;
    }

    // Pass 2: accumulate convergents `(x_k, y_k)` for the validated CF trace.
    let mut conv_st = PellCfConvState {
        x_prev2: 1,
        y_prev2: 0,
        x_prev1: a0,
        y_prev1: 1,
    };
    let mut cstep = 1usize;
    let mut conv_overflow = false;
    while cstep < period && !conv_overflow {
        if let Some(next_conv) = pell_cf_conv_step(partial_quotients[cstep] as u128, conv_st) {
            conv_st = next_conv;
        } else {
            conv_overflow = true;
        }
        cstep += 1;
    }
    if conv_overflow {
        return CertVerdict::Overflow;
    }

    let (fund_x, fund_y) = if (period & 1) == 0 {
        (conv_st.x_prev1, conv_st.y_prev1)
    } else {
        let Some(x2) = conv_st.x_prev1.checked_mul(conv_st.x_prev1) else {
            return CertVerdict::Overflow;
        };
        let Some(y2) = conv_st.y_prev1.checked_mul(conv_st.y_prev1) else {
            return CertVerdict::Overflow;
        };
        let Some(dy2) = d128.checked_mul(y2) else {
            return CertVerdict::Overflow;
        };
        let Some(fx) = x2.checked_add(dy2) else {
            return CertVerdict::Overflow;
        };
        let Some(xy) = conv_st.x_prev1.checked_mul(conv_st.y_prev1) else {
            return CertVerdict::Overflow;
        };
        let Some(fy) = xy.checked_mul(2) else {
            return CertVerdict::Overflow;
        };
        (fx, fy)
    };

    if fund_x == claimed_x && fund_y == claimed_y {
        CertVerdict::Accept(())
    } else {
        CertVerdict::Reject
    }
}

const fn check_pell_norm_u256(
    d: u64,
    pair: PellPairU256,
    norm_abs: u64,
    norm_neg: bool,
) -> CertVerdict<()> {
    let Some(x2) = pair.x.checked_mul(pair.x) else {
        return CertVerdict::Overflow;
    };
    let Some(y2) = pair.y.checked_mul(pair.y) else {
        return CertVerdict::Overflow;
    };
    let Some(dy2) = y2.checked_mul_u64(d) else {
        return CertVerdict::Overflow;
    };
    let target = U256::from_u64(norm_abs);
    if norm_neg {
        // x^2 - d * y^2 == -norm_abs  <=>  x^2 + norm_abs == d * y^2.
        let Some(lhs) = x2.checked_add(target) else {
            return CertVerdict::Overflow;
        };
        if lhs.eq_u256(dy2) {
            CertVerdict::Accept(())
        } else {
            CertVerdict::Reject
        }
    } else {
        // x^2 - d * y^2 == +norm_abs  <=>  d * y^2 + norm_abs == x^2.
        let Some(rhs) = dy2.checked_add(target) else {
            return CertVerdict::Overflow;
        };
        if x2.eq_u256(rhs) {
            CertVerdict::Accept(())
        } else {
            CertVerdict::Reject
        }
    }
}

const fn pell_step_u256(d: u64, cur: PellPairU256, unit: PellPairU256) -> Option<PellPairU256> {
    let Some(xu) = cur.x.checked_mul(unit.x) else {
        return None;
    };
    let Some(yv) = cur.y.checked_mul(unit.y) else {
        return None;
    };
    let Some(dyv) = yv.checked_mul_u64(d) else {
        return None;
    };
    let Some(nx) = xu.checked_add(dyv) else {
        return None;
    };
    let Some(xv) = cur.x.checked_mul(unit.y) else {
        return None;
    };
    let Some(yu) = cur.y.checked_mul(unit.x) else {
        return None;
    };
    let Some(ny) = xv.checked_add(yu) else {
        return None;
    };
    Some(PellPairU256 { x: nx, y: ny })
}

/// Maximum supported step count for [`verify_pell_orbit_u256`].
///
/// Requests with `step_count > MAX_PELL_ORBIT_STEPS` return [`CertVerdict::Overflow`]
/// (work-budget exhaustion) after structural and norm checks succeed.
pub const MAX_PELL_ORBIT_STEPS: usize = 64;

/// Verifies a `U256` Pell orbit step chain `(x_0, y_0) * (u, v)^(step_count) == claimed_final`
/// with one-time seed norm (`x_0^2 - d y_0^2 == +/- norm_abs`) and unit norm
/// (`u^2 - d v^2 == 1`) checks.
///
/// Because Brahmagupta's identity guarantees `N(cur * unit) == N(cur) * N(unit) == N(cur)`
/// algebraically (proved in `ModularAlgebraSoundness.brahmagupta_norm_invariant`),
/// avoiding per-step re-squaring drops peak online width across all six norms
/// `{+1, -1, +2, -2, +4, -4}` for S13 and S17 from 367 bits to at most 184 bits,
/// fitting completely in `U256`.
///
/// Bounded by [`MAX_PELL_ORBIT_STEPS`] (`64`): chains with
/// `step_count > MAX_PELL_ORBIT_STEPS` return [`CertVerdict::Overflow`] after
/// structural and seed/unit norm validation succeed.
#[must_use]
pub const fn verify_pell_orbit_u256(
    d: u64,
    norm_abs: u64,
    norm_neg: bool,
    seed: PellPairU256,
    unit: PellPairU256,
    step_count: usize,
    claimed_final: PellPairU256,
) -> CertVerdict<()> {
    if d <= 1 || norm_abs == 0 || unit.x.is_zero() || unit.y.is_zero() {
        return CertVerdict::Reject;
    }
    match check_pell_norm_u256(d, seed, norm_abs, norm_neg) {
        CertVerdict::Accept(()) => {}
        CertVerdict::Reject => return CertVerdict::Reject,
        CertVerdict::Overflow => return CertVerdict::Overflow,
    }
    match check_pell_norm_u256(d, unit, 1, false) {
        CertVerdict::Accept(()) => {}
        CertVerdict::Reject => return CertVerdict::Reject,
        CertVerdict::Overflow => return CertVerdict::Overflow,
    }
    if step_count > MAX_PELL_ORBIT_STEPS {
        return CertVerdict::Overflow;
    }
    let mut cur = seed;
    let mut step = 0usize;
    let mut overflow = false;
    while step < step_count && !overflow {
        if let Some(next) = pell_step_u256(d, cur, unit) {
            cur = next;
        } else {
            overflow = true;
        }
        step += 1;
    }
    if overflow {
        return CertVerdict::Overflow;
    }
    if cur.x.eq_u256(claimed_final.x) && cur.y.eq_u256(claimed_final.y) {
        CertVerdict::Accept(())
    } else {
        CertVerdict::Reject
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn eisenstein_spec_validates_per_coordinate_moduli_and_precision_guard() {
        // Q_2(sqrt(3)): true uniformizer pi = sqrt(3) - 1 has E(X) = X^2 + 2X - 2.
        // At K = 3, strict_disk_start = floor(2/1) + 1 = 3, coord exponents = [2, 1] (sum = 3, |R/(pi^3)| = 8).
        let q = verify_eisenstein_spec(2, 2, [-2, 2, 0, 0], 3);
        assert_eq!(
            q,
            CertVerdict::Accept(VerifiedEisensteinQuotient {
                strict_disk_start: 3,
                coord_exponents: [2, 1, 0, 0],
            })
        );
        // Reject K < strict_disk_start (small-K log precision trap at p=2, e=4, K=3 < 5).
        assert_eq!(
            verify_eisenstein_spec(2, 4, [2, 4, 6, 4], 3),
            CertVerdict::Reject
        );
        // Accept K = 5 for wild degree-4 cyclotomic Eisenstein E = X^4 + 4X^3 + 6X^2 + 4X + 2.
        assert_eq!(
            verify_eisenstein_spec(2, 4, [2, 4, 6, 4], 5),
            CertVerdict::Accept(VerifiedEisensteinQuotient {
                strict_disk_start: 5,
                coord_exponents: [2, 1, 1, 1],
            })
        );
        // Reject non-Eisenstein (p^2 | c_0 or p nmid c_1).
        assert_eq!(
            verify_eisenstein_spec(2, 2, [4, 2, 0, 0], 3),
            CertVerdict::Reject
        );
        assert_eq!(
            verify_eisenstein_spec(2, 2, [2, 3, 0, 0], 3),
            CertVerdict::Reject
        );
        // Reject composite p (X^2 - 4 factors over Z_2; Carmichael 561; strong pseudoprime 341_550_071_728_321).
        assert_eq!(
            verify_eisenstein_spec(4, 2, [-4, 0, 0, 0], 1),
            CertVerdict::Reject
        );
        assert_eq!(
            verify_eisenstein_spec(9, 2, [-9, 0, 0, 0], 1),
            CertVerdict::Reject
        );
        assert_eq!(
            verify_eisenstein_spec(561, 1, [-561, 0, 0, 0], 1),
            CertVerdict::Reject
        );
        assert_eq!(
            verify_eisenstein_spec(341_550_071_728_321, 1, [-341_550_071_728_321, 0, 0, 0], 1),
            CertVerdict::Reject
        );
        // Largest u64 prime: invalid precision / zero constant returns Reject (never Overflow),
        // and a valid Eisenstein spec succeeds without squaring p.
        let big_p: u64 = 18_446_744_073_709_551_557;
        assert_eq!(
            verify_eisenstein_spec(big_p, 1, [0, 0, 0, 0], 0),
            CertVerdict::Reject
        );
        assert_eq!(
            verify_eisenstein_spec(big_p, 1, [-(big_p as i128), 0, 0, 0], 1),
            CertVerdict::Accept(VerifiedEisensteinQuotient {
                strict_disk_start: 1,
                coord_exponents: [1, 0, 0, 0],
            })
        );
    }

    #[test]
    fn pell_fundamental_accepts_lehmer_max_and_rejects_powers() {
        // Fundamental solution for D = 2 is (3, 2), which scans 1 <= y < 2 (1 candidate):
        // budget 0 returns Overflow, exact budget 1 returns Accept.
        assert_eq!(
            verify_pell_fundamental_plus_one(2, 3, 2, 0),
            CertVerdict::Overflow
        );
        assert_eq!(
            verify_pell_fundamental_plus_one(2, 3, 2, 1),
            CertVerdict::Accept(())
        );
        assert_eq!(
            verify_pell_fundamental_plus_one(2, 3, 2, 100),
            CertVerdict::Accept(())
        );
        assert_eq!(
            verify_pell_fundamental_plus_one(2, 17, 12, 100),
            CertVerdict::Reject
        );
        // Lehmer 11-smooth hardest radicand: D = 1540, fundamental (95831, 2442).
        assert_eq!(
            verify_pell_fundamental_plus_one(1540, 95_831, 2_442, 3_000),
            CertVerdict::Accept(())
        );
        // Pair-ring squaring of (3, 2) over D = 2 yields (17, 12) with norm +1.
        let p1 = PellPair { x: 3, y: 2 };
        let p2 = match pell_pair_mul(2, p1, p1) {
            CertVerdict::Accept(p) => p,
            other => panic!("expected Accept, got {other:?}"),
        };
        assert_eq!(p2, PellPair { x: 17, y: 12 });
        assert_eq!(verify_pell_norm_plus_one(2, p2), CertVerdict::Accept(()));
    }

    #[test]
    fn h1c_relation_reduction_checks_identity_and_linear_heights() {
        // Relation 1*3 + (-1)*1 + (-1)*2 = 0 on b = (3, 1, 2).
        let res = verify_h1c_relation_reduction([1, -1, -1], [3, 1, 2], [7, 11, 16]);
        assert_eq!(
            res,
            CertVerdict::Accept(EliminatedTwoLogHeights {
                h_gamma2: 18,
                h_gamma3: 23,
            })
        );
        // Nonzero relation fails.
        assert_eq!(
            verify_h1c_relation_reduction([1, -1, -1], [3, 1, 1], [7, 11, 16]),
            CertVerdict::Reject
        );
        // Zero u_1 fails.
        assert_eq!(
            verify_h1c_relation_reduction([0, 2, -1], [3, 1, 2], [7, 11, 16]),
            CertVerdict::Reject
        );
    }

    #[test]
    fn exact_cutoff_extended_envelope_and_smooth_pruning() {
        // L5 benchmark cutoffs: notice (2,4,5,16) gives 4 (naive floor(16/5) = 3 misses n = 4).
        assert_eq!(
            exact_ramified_log_cutoff(2, 4, 5, 16),
            CertVerdict::Accept(4)
        );
        assert_eq!(
            exact_ramified_log_cutoff(2, 4, 5, 32),
            CertVerdict::Accept(8)
        );
        assert_eq!(
            exact_ramified_log_cutoff(2, 4, 5, 100),
            CertVerdict::Accept(20)
        );
        assert_eq!(
            exact_ramified_log_cutoff(2, 2, 3, 64),
            CertVerdict::Accept(21)
        );
        assert_eq!(
            exact_ramified_log_cutoff(3, 4, 3, 64),
            CertVerdict::Accept(21)
        );
        assert_eq!(
            exact_ramified_log_cutoff(5, 4, 2, 64),
            CertVerdict::Accept(31)
        );
        assert_eq!(
            exact_ramified_log_cutoff(2, 4, 5, 5),
            CertVerdict::Accept(0)
        );
        // Outside strict disk (p - 1) * a <= e rejected.
        assert_eq!(exact_ramified_log_cutoff(2, 4, 4, 16), CertVerdict::Reject);
        assert_eq!(exact_ramified_log_cutoff(4, 2, 5, 16), CertVerdict::Reject);

        // L9-L10 sharp uniform lower envelope table for e = 1..=4.
        assert_eq!(extended_log_lower_envelope(2, 1), CertVerdict::Accept(2));
        assert_eq!(extended_log_lower_envelope(2, 2), CertVerdict::Accept(1));
        assert_eq!(extended_log_lower_envelope(2, 3), CertVerdict::Accept(-2));
        assert_eq!(extended_log_lower_envelope(2, 4), CertVerdict::Accept(-3));
        assert_eq!(extended_log_lower_envelope(3, 1), CertVerdict::Accept(1));
        assert_eq!(extended_log_lower_envelope(3, 2), CertVerdict::Accept(1));
        assert_eq!(extended_log_lower_envelope(3, 3), CertVerdict::Accept(0));
        assert_eq!(extended_log_lower_envelope(3, 4), CertVerdict::Accept(-1));
        assert_eq!(extended_log_lower_envelope(5, 4), CertVerdict::Accept(1));
        assert_eq!(extended_log_lower_envelope(2, 0), CertVerdict::Reject);

        // Early nonsmooth-y_1 pruning for 13-smooth Lehmer Pell pairs.
        let s13 = [2, 3, 5, 7, 11, 13, 0, 0];
        assert_eq!(
            verify_s_smooth_u128(2 * 3 * 5 * 7 * 11 * 13, &s13, 6),
            CertVerdict::Accept(true)
        );
        // D = 1540 fundamental y_1 = 2442 = 2 * 3 * 11 * 37 is NOT 13-smooth (pruned early!).
        assert_eq!(
            verify_s_smooth_u128(2_442, &s13, 6),
            CertVerdict::Accept(false)
        );
        assert_eq!(verify_s_smooth_u128(0, &s13, 6), CertVerdict::Reject);
        let bad_p = [2, 4, 0, 0, 0, 0, 0, 0];
        assert_eq!(verify_s_smooth_u128(8, &bad_p, 2), CertVerdict::Reject);
    }

    #[test]
    fn pell_cf_fundamental_and_brahmagupta_u256_orbit() {
        use crate::wide_uint::test_util::parse_u256;

        // D = 154:
        // sqrt(154) = [12; 2, 2, 3, 1, 2, 1, 3, 2, 2, 24], period 10.
        // Q = [10, 9, 6, 15, 7, 15, 6, 9, 10, 1], fundamental norm +1 unit = (21295, 1716).
        let mut a154 = [0u64; MAX_PELL_CF_PERIOD];
        a154[0] = 12;
        a154[1] = 2;
        a154[2] = 2;
        a154[3] = 3;
        a154[4] = 1;
        a154[5] = 2;
        a154[6] = 1;
        a154[7] = 3;
        a154[8] = 2;
        a154[9] = 2;
        let mut q154 = [0u64; MAX_PELL_CF_PERIOD];
        q154[0] = 10;
        q154[1] = 9;
        q154[2] = 6;
        q154[3] = 15;
        q154[4] = 7;
        q154[5] = 15;
        q154[6] = 6;
        q154[7] = 9;
        q154[8] = 10;
        q154[9] = 1;
        assert_eq!(
            verify_pell_cf_fundamental_u128(154, &a154, &q154, 10, 21_295, 1_716),
            CertVerdict::Accept(())
        );
        // Tampered fundamental unit must Reject.
        assert_eq!(
            verify_pell_cf_fundamental_u128(154, &a154, &q154, 10, 21_296, 1_716),
            CertVerdict::Reject
        );

        // Odd-period radicand D = 130: sqrt(130) = [11; 2, 2, 22], period 3.
        // Q = [9, 9, 1]; convergent (x_2, y_2) = (57, 5) has norm -1 -> fundamental norm +1 = (6499, 570).
        let mut a130 = [0u64; MAX_PELL_CF_PERIOD];
        a130[0] = 11;
        a130[1] = 2;
        a130[2] = 2;
        let mut q130 = [0u64; MAX_PELL_CF_PERIOD];
        q130[0] = 9;
        q130[1] = 9;
        q130[2] = 1;
        assert_eq!(
            verify_pell_cf_fundamental_u128(130, &a130, &q130, 3, 6_499, 570),
            CertVerdict::Accept(())
        );

        // Brahmagupta U256 orbit for D = 154 up to index 7:
        // seed = unit = (21295, 1716), 6 steps reaches index 7:
        // x_7 = 127093541956970404490944662053935 (107 bits), y_7 = 10241489468824992383313419995884 (104 bits).
        let u154 = PellPairU256 {
            x: U256::from_u64(21_295),
            y: U256::from_u64(1_716),
        };
        let p7_154 = PellPairU256 {
            x: parse_u256("127093541956970404490944662053935"),
            y: parse_u256("10241489468824992383313419995884"),
        };
        assert_eq!(
            verify_pell_orbit_u256(154, 1, false, u154, u154, 6, p7_154),
            CertVerdict::Accept(())
        );
        // Negative-norm orbit D = 130, norm -1, seed = (57, 5), unit = (6499, 570), 3 steps reaches index 7:
        // x_7 = 125180839445943, y_7 = 10979085909965 (matches pell_norm_summary.json exact digits!).
        let seed130 = PellPairU256 {
            x: U256::from_u64(57),
            y: U256::from_u64(5),
        };
        let unit130 = PellPairU256 {
            x: U256::from_u64(6_499),
            y: U256::from_u64(570),
        };
        let p7_130 = PellPairU256 {
            x: U256::from_u64(125_180_839_445_943),
            y: U256::from_u64(10_979_085_909_965),
        };
        assert_eq!(
            verify_pell_orbit_u256(130, 1, true, seed130, unit130, 3, p7_130),
            CertVerdict::Accept(())
        );
        // Reject-before-overflow regression: a0 = u64::MAX, d = 2, period = 1, Q_1 = 1
        // has a0^2 >= d (structurally invalid floor(sqrt(d))) and MUST Reject rather than Overflow.
        let mut a_max = [0u64; MAX_PELL_CF_PERIOD];
        a_max[0] = u64::MAX;
        let mut q_one = [0u64; MAX_PELL_CF_PERIOD];
        q_one[0] = 1;
        assert_eq!(
            verify_pell_cf_fundamental_u128(2, &a_max, &q_one, 1, 3, 2),
            CertVerdict::Reject
        );

        // Reject-before-overflow regression 2: overflowing convergent prefix (sixth
        // convergent needs ~156 bits) paired with malformed final denominator `Q_7 = 0`
        // (and separately malformed final denominator `Q_7 = 2`) MUST Reject in Pass 1
        // before Pass 2 convergent accumulation ever overflows `u128`.
        let d_big = (4_294_967_295u64 * 4_294_967_295u64) + 12;
        let mut a_big = [0u64; MAX_PELL_CF_PERIOD];
        a_big[0] = 4_294_967_295;
        a_big[1] = 715_827_882;
        a_big[2] = 1;
        a_big[3] = 1;
        a_big[4] = 2_147_483_647;
        a_big[5] = 2_863_311_530;
        a_big[6] = 2_147_483_647;
        let mut q_big_bad0 = [0u64; MAX_PELL_CF_PERIOD];
        q_big_bad0[0] = 12;
        q_big_bad0[1] = 4_294_967_293;
        q_big_bad0[2] = 4_294_967_297;
        q_big_bad0[3] = 4;
        q_big_bad0[4] = 3;
        q_big_bad0[5] = 4;
        q_big_bad0[6] = 0;
        assert_eq!(
            verify_pell_cf_fundamental_u128(d_big, &a_big, &q_big_bad0, 7, 1, 1),
            CertVerdict::Reject
        );
        // Even with a syntactically valid final `Q_7 = 1` that violates the recurrence
        // (by tampering `a_big[6]`), Pass 1 still Rejects before Pass 2 overflows.
        let mut q_big_bad_rec = q_big_bad0;
        q_big_bad_rec[6] = 1;
        let mut a_big_bad = a_big;
        a_big_bad[6] = 1;
        assert_eq!(
            verify_pell_cf_fundamental_u128(d_big, &a_big_bad, &q_big_bad_rec, 7, 1, 1),
            CertVerdict::Reject
        );

        // Wrong seed norm sign (+1 instead of -1) must Reject!
        assert_eq!(
            verify_pell_orbit_u256(130, 1, false, seed130, unit130, 3, p7_130),
            CertVerdict::Reject
        );

        // Work-budget boundary regression on d = 2, seed = (1, 0), unit = (3, 2):
        // Independently computed (3 + 2 sqrt(2))^64 (~162 bits, norm +1) and
        // (3 + 2 sqrt(2))^65 (~165 bits, norm +1) verify >128-bit high-limb arithmetic
        // without calling `pell_step_u256`:
        // - step_count == MAX_PELL_ORBIT_STEPS (64) Accepts exact endpoint and Rejects
        //   when a high limb (limb 2, bits 128..191) is perturbed;
        // - step_count == MAX_PELL_ORBIT_STEPS + 1 (65) returns Overflow (work budget);
        // - invalid seed norm with step_count == 65 still Rejects first.
        let seed2 = PellPairU256 {
            x: U256::ONE,
            y: U256::ZERO,
        };
        let unit2 = PellPairU256 {
            x: U256::from_u64(3),
            y: U256::from_u64(2),
        };
        let p64 = PellPairU256 {
            x: parse_u256("4946041176255201878775086487573351061418968498177"),
            y: parse_u256("3497379255757941172020851852070562919437964212608"),
        };
        let p65 = PellPairU256 {
            x: parse_u256("28827640551797370324408666871002304862008762344963"),
            y: parse_u256("20384220119784227273612728531358390881151829634178"),
        };
        assert_ne!(p64.x.0[2], 0);
        assert_eq!(
            verify_pell_orbit_u256(2, 1, false, seed2, unit2, MAX_PELL_ORBIT_STEPS, p64),
            CertVerdict::Accept(())
        );
        let mut p64_bad_hi = p64;
        p64_bad_hi.x.0[2] ^= 1;
        assert_eq!(
            verify_pell_orbit_u256(2, 1, false, seed2, unit2, MAX_PELL_ORBIT_STEPS, p64_bad_hi),
            CertVerdict::Reject
        );
        assert_eq!(
            verify_pell_orbit_u256(2, 1, false, seed2, unit2, MAX_PELL_ORBIT_STEPS + 1, p65),
            CertVerdict::Overflow
        );
        assert_eq!(
            verify_pell_orbit_u256(2, 1, true, seed2, unit2, MAX_PELL_ORBIT_STEPS + 1, p65),
            CertVerdict::Reject
        );
    }
}
