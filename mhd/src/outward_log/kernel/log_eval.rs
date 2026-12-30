//! Outward-rounded 256-bit `ln(a / b)`, Biermann logarithmic mean `L(a, b)`, and
//! planar conducting-subshock entropy cut verification.

use super::u256_div::{
    div_pow2_scaled_round, u256_add, u256_cmp, u256_from_u64, u256_from_u128, u256_mul,
    u256_mul_shr_round, u256_mul_u64, u256_pow2, u256_shl_checked,
};
use super::{
    ARG_CAP, CUT_CAP, LogPrecision, LogReject, SubshockCutOutcome, SubshockCutQuery, U256,
};

/// Verified outward fixed-point bracket enclosing `ln(a / b)` in units `2^-p`.
///
/// Private fields guarantee `abs_lo <= abs_hi` and `negative == false` when `a == b`.
/// - When `is_negative()` is `false` (`a >= b`): `abs_lo * 2^-p <= ln(a / b) <= abs_hi * 2^-p`.
/// - When `is_negative()` is `true` (`a < b`): `-abs_hi * 2^-p <= ln(a / b) <= -abs_lo * 2^-p`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LogRatioBracket {
    precision: LogPrecision,
    negative: bool,
    abs_lo: U256,
    abs_hi: U256,
}

impl LogRatioBracket {
    /// Fixed-point fractional precision `p` (`2^-p` units).
    pub const fn precision(&self) -> LogPrecision {
        self.precision
    }

    /// True iff `a < b` (so `ln(a / b) < 0`).
    pub const fn is_negative(&self) -> bool {
        self.negative
    }

    /// Lower bound on `|ln(a / b)| * 2^p`.
    pub const fn abs_lo(&self) -> U256 {
        self.abs_lo
    }

    /// Upper bound on `|ln(a / b)| * 2^p`.
    pub const fn abs_hi(&self) -> U256 {
        self.abs_hi
    }
}

/// Kernel outcome used by [`log_ratio`](super::super::log_ratio).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LogRatioOutcome {
    /// Outward bracket rigorously enclosing `ln(a / b)`.
    Accepted(LogRatioBracket),
    /// Input or arithmetic failed closed.
    Rejected(LogReject),
}

/// Verified outward fixed-point bracket enclosing the Biermann logarithmic mean
/// `L(a, b) = (a - b) / ln(a / b)` (`L(a, a) = a`) in units `2^-p`.
///
/// Private fields guarantee `lo <= hi` and `lo * 2^-p <= L(a, b) <= hi * 2^-p`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LogMeanBracket {
    precision: LogPrecision,
    lo: U256,
    hi: U256,
}

impl LogMeanBracket {
    /// Fixed-point fractional precision `p` (`2^-p` units).
    pub const fn precision(&self) -> LogPrecision {
        self.precision
    }

    /// Lower bound on `L(a, b) * 2^p`.
    pub const fn lo(&self) -> U256 {
        self.lo
    }

    /// Upper bound on `L(a, b) * 2^p`.
    pub const fn hi(&self) -> U256 {
        self.hi
    }
}

/// Kernel outcome used by [`log_mean`](super::super::log_mean).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LogMeanOutcome {
    /// Outward bracket rigorously enclosing `L(a, b)`.
    Accepted(LogMeanBracket),
    /// Input or arithmetic failed closed.
    Rejected(LogReject),
}

/// Exact outward bracket `[lo, hi]` for `2 * atanh(n / d)` in units `2^-p`,
/// assuming `0 <= n <= d / 3` and `0 < d < 2^63`.
const fn atanh_2x_series(n: u64, d: u64, precision: LogPrecision) -> Option<(U256, U256)> {
    if n == 0 {
        return Some(([0, 0, 0, 0], [0, 0, 0, 0]));
    }
    let p = precision.bits();
    let num = u256_from_u64(n);
    let den = u256_from_u64(d);
    let Some(zl) = div_pow2_scaled_round(num, p, den, false) else {
        return None;
    };
    let Some(zu) = div_pow2_scaled_round(num, p, den, true) else {
        return None;
    };
    let Some(sl) = u256_mul_shr_round(zl, zl, p, false) else {
        return None;
    };
    let Some(su) = u256_mul_shr_round(zu, zu, p, true) else {
        return None;
    };
    let mut l = zl;
    let mut u = zu;
    let mut lo = [0_u64; 4];
    let mut hi = [0_u64; 4];
    let terms = precision.series_terms();
    let mut j = 0_u32;
    while j < terms {
        let odd = u256_from_u64(2 * (j as u64) + 1);
        let Some(al) = div_pow2_scaled_round(l, 0, odd, false) else {
            return None;
        };
        let Some(au) = div_pow2_scaled_round(u, 0, odd, true) else {
            return None;
        };
        let Some(next_lo) = u256_add(lo, al) else {
            return None;
        };
        let Some(next_hi) = u256_add(hi, au) else {
            return None;
        };
        lo = next_lo;
        hi = next_hi;
        let Some(next_l) = u256_mul_shr_round(l, sl, p, false) else {
            return None;
        };
        let Some(next_u) = u256_mul_shr_round(u, su, p, true) else {
            return None;
        };
        l = next_l;
        u = next_u;
        j += 1;
    }
    let Some(lo2) = u256_add(lo, lo) else {
        return None;
    };
    let Some(hi2) = u256_add(hi, hi) else {
        return None;
    };
    let Some(hi2_tail) = u256_add(hi2, u256_from_u64(1)) else {
        return None;
    };
    Some((lo2, hi2_tail))
}

/// Exact outward bracket `[lo, hi]` for `S(z^2) = atanh(z) / z = sum_{j>=0} z^(2j) / (2j + 1)`
/// in units `2^-p`, assuming `0 < n <= d / 3` (`z = n / d in (0, 1/3]`).
const fn atanh_over_z_series(n: u64, d: u64, precision: LogPrecision) -> Option<(U256, U256)> {
    let p = precision.bits();
    let num = u256_from_u64(n);
    let den = u256_from_u64(d);
    let Some(zl) = div_pow2_scaled_round(num, p, den, false) else {
        return None;
    };
    let Some(zu) = div_pow2_scaled_round(num, p, den, true) else {
        return None;
    };
    let Some(sl) = u256_mul_shr_round(zl, zl, p, false) else {
        return None;
    };
    let Some(su) = u256_mul_shr_round(zu, zu, p, true) else {
        return None;
    };
    let one = u256_pow2(p);
    let mut l = one;
    let mut u = one;
    let mut lo = [0_u64; 4];
    let mut hi = [0_u64; 4];
    let terms = precision.series_terms();
    let mut j = 0_u32;
    while j < terms {
        let odd = u256_from_u64(2 * (j as u64) + 1);
        let Some(al) = div_pow2_scaled_round(l, 0, odd, false) else {
            return None;
        };
        let Some(au) = div_pow2_scaled_round(u, 0, odd, true) else {
            return None;
        };
        let Some(next_lo) = u256_add(lo, al) else {
            return None;
        };
        let Some(next_hi) = u256_add(hi, au) else {
            return None;
        };
        lo = next_lo;
        hi = next_hi;
        let Some(next_l) = u256_mul_shr_round(l, sl, p, false) else {
            return None;
        };
        let Some(next_u) = u256_mul_shr_round(u, su, p, true) else {
            return None;
        };
        l = next_l;
        u = next_u;
        j += 1;
    }
    let Some(hi_tail) = u256_add(hi, u256_from_u64(1)) else {
        return None;
    };
    Some((lo, hi_tail))
}

/// Compute a rigorous outward fixed-point bracket enclosing `ln(a / b)` in units `2^-p`
/// for positive integers `1 <= a, b < ARG_CAP`.
///
/// Uses binary range reduction `a / b = 2^k * (a / b')` with `1 <= a / b' < 2`,
/// a static 1-ULP `ln(2)` bracket table for `k > 0`, and outward-rounded odd-power
/// `2 * atanh((a - b') / (a + b'))` evaluation on `[0, 1/3)`.
pub const fn log_ratio(a: u64, b: u64, precision: LogPrecision) -> LogRatioOutcome {
    if a == 0 || b == 0 || a >= ARG_CAP || b >= ARG_CAP {
        return LogRatioOutcome::Rejected(LogReject::Domain);
    }
    if a == b {
        return LogRatioOutcome::Accepted(LogRatioBracket {
            precision,
            negative: false,
            abs_lo: [0, 0, 0, 0],
            abs_hi: [0, 0, 0, 0],
        });
    }
    let (hi_arg, mut lo_arg, negative) = if a < b { (b, a, true) } else { (a, b, false) };
    let mut k = 0_u64;
    while lo_arg <= hi_arg / 2 {
        lo_arg *= 2;
        k += 1;
    }
    let Some((mut abs_lo, mut abs_hi)) =
        atanh_2x_series(hi_arg - lo_arg, hi_arg + lo_arg, precision)
    else {
        return LogRatioOutcome::Rejected(LogReject::Overflow);
    };
    if k > 0 {
        let (ln2_lo, ln2_hi) = precision.ln2_bounds();
        let Some(k_lo) = u256_mul_u64(ln2_lo, k) else {
            return LogRatioOutcome::Rejected(LogReject::Overflow);
        };
        let Some(k_hi) = u256_mul_u64(ln2_hi, k) else {
            return LogRatioOutcome::Rejected(LogReject::Overflow);
        };
        let Some(sum_lo) = u256_add(abs_lo, k_lo) else {
            return LogRatioOutcome::Rejected(LogReject::Overflow);
        };
        let Some(sum_hi) = u256_add(abs_hi, k_hi) else {
            return LogRatioOutcome::Rejected(LogReject::Overflow);
        };
        abs_lo = sum_lo;
        abs_hi = sum_hi;
    }
    LogRatioOutcome::Accepted(LogRatioBracket {
        precision,
        negative,
        abs_lo,
        abs_hi,
    })
}

/// Compute a rigorous outward fixed-point bracket enclosing the symmetric Biermann
/// logarithmic mean `L(a, b) = (a - b) / ln(a / b)` (`L(a, a) = a`) in units `2^-p`
/// for positive integers `1 <= a, b < ARG_CAP`.
///
/// Automatically selects between two cancellation-free branches:
/// - Close branch (`max(a, b) <= 2 * min(a, b)`): evaluates `L(a, b) = ((a + b) / 2) / S(z^2)`
///   where `z = |a - b| / (a + b) <= 1/3` and `S(z^2) = atanh(z) / z in [1, 1.04)`, avoiding
///   `0 / 0` precision loss as `a -> b`.
/// - Wide branch (`max(a, b) > 2 * min(a, b)`): evaluates `|a - b| / ln(max / min)` via
///   [`log_ratio`] (where `ln(max / min) >= ln(2)` has full relative precision).
pub const fn log_mean(a: u64, b: u64, precision: LogPrecision) -> LogMeanOutcome {
    if a == 0 || b == 0 || a >= ARG_CAP || b >= ARG_CAP {
        return LogMeanOutcome::Rejected(LogReject::Domain);
    }
    let p = precision.bits();
    if a == b {
        let Some(exact) = u256_shl_checked(u256_from_u64(a), p) else {
            return LogMeanOutcome::Rejected(LogReject::Overflow);
        };
        return LogMeanOutcome::Accepted(LogMeanBracket {
            precision,
            lo: exact,
            hi: exact,
        });
    }
    let (hi_arg, lo_arg) = if a >= b { (a, b) } else { (b, a) };
    let diff = hi_arg - lo_arg;
    let sum = hi_arg + lo_arg;

    if lo_arg > hi_arg / 2 || hi_arg == lo_arg * 2 {
        let Some((s_lo, s_hi)) = atanh_over_z_series(diff, sum, precision) else {
            return LogMeanOutcome::Rejected(LogReject::Overflow);
        };
        let shift = 2 * p - 1;
        let Some(lo) = div_pow2_scaled_round(u256_from_u64(sum), shift, s_hi, false) else {
            return LogMeanOutcome::Rejected(LogReject::Overflow);
        };
        let Some(hi) = div_pow2_scaled_round(u256_from_u64(sum), shift, s_lo, true) else {
            return LogMeanOutcome::Rejected(LogReject::Overflow);
        };
        return LogMeanOutcome::Accepted(LogMeanBracket { precision, lo, hi });
    }

    let log_bracket = match log_ratio(hi_arg, lo_arg, precision) {
        LogRatioOutcome::Accepted(br) => br,
        LogRatioOutcome::Rejected(reason) => return LogMeanOutcome::Rejected(reason),
    };
    let shift = 2 * p;
    let Some(lo) = div_pow2_scaled_round(u256_from_u64(diff), shift, log_bracket.abs_hi, false)
    else {
        return LogMeanOutcome::Rejected(LogReject::Overflow);
    };
    let Some(hi) = div_pow2_scaled_round(u256_from_u64(diff), shift, log_bracket.abs_lo, true)
    else {
        return LogMeanOutcome::Rejected(LogReject::Overflow);
    };
    LogMeanOutcome::Accepted(LogMeanBracket { precision, lo, hi })
}

/// Verify or refute the planar continuous-`T_e` conducting-subshock entropy cut inequality
/// `m * ln(r) <= (q_right - q_left - q_source) / (flux_den * T_*)` using exact `U256` products
/// and outward-rounded [`log_ratio`].
pub const fn verify_subshock_cut(
    query: SubshockCutQuery,
    precision: LogPrecision,
) -> SubshockCutOutcome {
    let cap_i64 = CUT_CAP as i64;
    if query.q_left <= -cap_i64
        || query.q_left >= cap_i64
        || query.q_right <= -cap_i64
        || query.q_right >= cap_i64
        || query.q_source <= -cap_i64
        || query.q_source >= cap_i64
        || query.flux_den == 0
        || query.flux_den >= CUT_CAP
        || !query.mass_flux.is_valid()
        || !query.trace_temp.is_valid()
        || !query.compression.is_valid()
        || query.compression.num <= query.compression.den
    {
        return SubshockCutOutcome::Invalid;
    }

    let net = (query.q_right as i128) - (query.q_left as i128) - (query.q_source as i128);
    if net <= 0 {
        return SubshockCutOutcome::Refuted;
    }

    let lhs_base = u256_from_u128(net as u128);
    let Some(lhs_1) = u256_mul_u64(lhs_base, query.trace_temp.den) else {
        return SubshockCutOutcome::Invalid;
    };
    let Some(lhs_2) = u256_mul_u64(lhs_1, query.mass_flux.den) else {
        return SubshockCutOutcome::Invalid;
    };
    let Some(left) = u256_shl_checked(lhs_2, precision.bits()) else {
        return SubshockCutOutcome::Invalid;
    };

    let rhs_base = u256_from_u64(query.mass_flux.num);
    let Some(rhs_1) = u256_mul_u64(rhs_base, query.flux_den) else {
        return SubshockCutOutcome::Invalid;
    };
    let Some(rhs_coeff) = u256_mul_u64(rhs_1, query.trace_temp.num) else {
        return SubshockCutOutcome::Invalid;
    };

    let log_r = match log_ratio(query.compression.num, query.compression.den, precision) {
        LogRatioOutcome::Accepted(br) => br,
        LogRatioOutcome::Rejected(_) => return SubshockCutOutcome::Invalid,
    };
    let Some(lower) = u256_mul(rhs_coeff, log_r.abs_lo) else {
        return SubshockCutOutcome::Invalid;
    };
    let Some(upper) = u256_mul(rhs_coeff, log_r.abs_hi) else {
        return SubshockCutOutcome::Invalid;
    };

    if u256_cmp(left, upper) >= 0 {
        SubshockCutOutcome::Certified
    } else if u256_cmp(left, lower) < 0 {
        SubshockCutOutcome::Refuted
    } else {
        SubshockCutOutcome::Inconclusive
    }
}
