//! Pure safe `core`-only Tier-1 kernels for outward-rounded 256-bit
//! logarithms (`ln(a / b)`), Biermann logarithmic means (`(a - b) / ln(a / b)`),
//! and planar conducting-subshock entropy cut closure verification.
//!
//! Designed as a `core`-only source module for Charon/Aeneas extraction (no
//! `std` items, zero heap allocations, explicit `while` loops, zero closures,
//! zero floats, and zero 128-bit integer division intrinsics); exposed in this
//! package through the `mhd` crate.
//!
//! All divisions use pure `u64` binary restoring long division so the compiled
//! object imports no `__udivti3`, `__umodti3`, `__divti3`, or `__modti3`
//! compiler-rt helpers.

#![allow(clippy::question_mark, clippy::manual_abs_diff)]

mod log_eval;
mod u256_div;

pub use log_eval::{
    LogMeanBracket, LogMeanOutcome, LogRatioBracket, LogRatioOutcome, log_mean, log_ratio,
    verify_subshock_cut,
};
#[cfg(test)]
pub(super) use u256_div::{
    div_pow2_scaled_round, u256_add, u256_cmp, u256_from_u64, u256_from_u128, u256_mul,
    u256_mul_shr_round, u256_shl_checked,
};

/// Strict upper bound (`2^62`) on positive integer arguments `a, b` to `log_ratio` and `log_mean`.
pub const ARG_CAP: u64 = 1_u64 << 62;

/// Strict upper bound (`2^38`) on signed fluxes and positive rational parts in `verify_subshock_cut`.
pub const CUT_CAP: u64 = 1_u64 << 38;

/// Unsigned 256-bit integer stored as little-endian `[u64; 4]` limbs (`sum l_k * 2^(64 k)`).
pub type U256 = [u64; 4];

/// Supported fixed-point fractional precisions (`2^-p`) for outward-rounded log kernels.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u32)]
pub enum LogPrecision {
    /// Fixed-point unit `2^-64`.
    Bits64 = 64,
    /// Fixed-point unit `2^-96`.
    Bits96 = 96,
    /// Fixed-point unit `2^-128`.
    Bits128 = 128,
}

impl LogPrecision {
    /// Fractional bit count `p in {64, 96, 128}`.
    pub const fn bits(self) -> u32 {
        self as u32
    }

    /// Series term count `N = (p + 6) / 3` guaranteeing tail `< 2^-(p + 14)` on `[0, 1/3]`.
    pub(super) const fn series_terms(self) -> u32 {
        (self.bits() + 6) / 3
    }

    /// Exact 1-ULP outward `[floor(ln(2) * 2^p), ceil(ln(2) * 2^p)]` table for `ln(2)`.
    pub const fn ln2_bounds(self) -> (U256, U256) {
        match self {
            Self::Bits64 => (
                [0xb172_17f7_d1cf_79ab, 0, 0, 0],
                [0xb172_17f7_d1cf_79ac, 0, 0, 0],
            ),
            Self::Bits96 => (
                [0xd1cf_79ab_c9e3_b398, 0x0000_0000_b172_17f7, 0, 0],
                [0xd1cf_79ab_c9e3_b399, 0x0000_0000_b172_17f7, 0, 0],
            ),
            Self::Bits128 => (
                [0xc9e3_b398_03f2_f6af, 0xb172_17f7_d1cf_79ab, 0, 0],
                [0xc9e3_b398_03f2_f6b0, 0xb172_17f7_d1cf_79ab, 0, 0],
            ),
        }
    }
}

/// Fail-closed rejection reason for [`log_ratio`](super::log_ratio) and [`log_mean`](super::log_mean).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LogReject {
    /// An argument was zero or `>= ARG_CAP`.
    Domain,
    /// Checked fixed-width `U256` arithmetic overflowed.
    Overflow,
}

/// Positive rational ratio `num / den` for planar conducting-subshock cut queries.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PositiveRatio {
    /// Strictly positive numerator (`1 <= num < CUT_CAP`).
    pub num: u64,
    /// Strictly positive denominator (`1 <= den < CUT_CAP`).
    pub den: u64,
}

impl PositiveRatio {
    /// Return `true` iff both `num` and `den` lie in `1..CUT_CAP`.
    pub const fn is_valid(self) -> bool {
        self.num > 0 && self.num < CUT_CAP && self.den > 0 && self.den < CUT_CAP
    }
}

/// Exact integer inputs to the planar continuous-`T_e` conducting-subshock cut inequality
/// `m * ln(r) <= (q_right - q_left - q_source) / (flux_den * T_*)`.
///
/// The caller is responsible for physical upstream/downstream binding, local subshock
/// compression identification (`r = r_sub > 1`, not far-field `r_tot`), and continuous
/// electron trace temperature `T_e = T_* > 0` across the cut.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SubshockCutQuery {
    /// Upstream conductive heat flux numerator (`|q_left| < CUT_CAP`).
    pub q_left: i64,
    /// Downstream conductive heat flux numerator (`|q_right| < CUT_CAP`).
    pub q_right: i64,
    /// Integrated non-conductive / source offset numerator in the same heat-flux units as
    /// `q_left` and `q_right` (`q_source / flux_den = T_* * S_e^Q`, `|q_source| < CUT_CAP`).
    pub q_source: i64,
    /// Shared positive denominator for `q_left`, `q_right`, and `q_source` (`1 <= flux_den < CUT_CAP`).
    pub flux_den: u64,
    /// Positive mass flux `m = mass_flux.num / mass_flux.den`.
    pub mass_flux: PositiveRatio,
    /// Positive common electron trace temperature `T_* = trace_temp.num / trace_temp.den`.
    pub trace_temp: PositiveRatio,
    /// Local subshock compression ratio `r = compression.num / compression.den > 1`.
    pub compression: PositiveRatio,
}

/// Decision returned by [`verify_subshock_cut`](super::verify_subshock_cut).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SubshockCutOutcome {
    /// Rigorously proves `m * ln(r) <= (q_right - q_left - q_source) / (flux_den * T_*)`.
    Certified,
    /// Rigorously proves `m * ln(r) > (q_right - q_left - q_source) / (flux_den * T_*)`.
    Refuted,
    /// Exact comparison falls inside the outward `ln(r)` bracket at this precision.
    Inconclusive,
    /// Domain, cap, or arithmetic validity check failed closed.
    Invalid,
}
