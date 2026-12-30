//! Exact outward-rounded 256-bit logarithms, Biermann logarithmic means, and
//! planar conducting-subshock entropy cut verification.
//!
//! Wraps the `core`-only Charon/Aeneas-ready `kernel` source module (no `std`
//! items, zero heap allocations, zero floats, explicit `while` loops, zero
//! closures, and zero 128-bit integer division intrinsics) with typed errors
//! ([`OutwardLogError`]) and ergonomic Rust entry points.

use thiserror::Error;

pub(crate) mod kernel;

pub use kernel::{
    ARG_CAP, CUT_CAP, LogMeanBracket, LogMeanOutcome, LogPrecision, LogRatioBracket,
    LogRatioOutcome, LogReject, PositiveRatio, SubshockCutOutcome, SubshockCutQuery, U256,
};

/// Typed domain error returned by [`crate::outward_log`] entry points.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Error)]
pub enum OutwardLogError {
    /// An argument violated its positivity or static cap domain (`1 <= a, b < ARG_CAP`).
    #[error("outward log argument outside valid domain (1..ARG_CAP)")]
    Domain,
    /// Checked fixed-width 256-bit integer arithmetic overflowed.
    #[error("checked 256-bit integer overflow in outward log kernel")]
    Overflow,
}

impl From<LogReject> for OutwardLogError {
    fn from(reject: LogReject) -> Self {
        match reject {
            LogReject::Domain => Self::Domain,
            LogReject::Overflow => Self::Overflow,
        }
    }
}

/// Compute a rigorous outward fixed-point bracket enclosing `ln(a / b)` in units `2^-p`
/// for positive integers `1 <= a, b < ARG_CAP`.
pub fn log_ratio(
    a: u64,
    b: u64,
    precision: LogPrecision,
) -> Result<LogRatioBracket, OutwardLogError> {
    match kernel::log_ratio(a, b, precision) {
        LogRatioOutcome::Accepted(bracket) => Ok(bracket),
        LogRatioOutcome::Rejected(reason) => Err(reason.into()),
    }
}

/// Compute a rigorous outward fixed-point bracket enclosing the symmetric Biermann
/// logarithmic mean `L(a, b) = (a - b) / ln(a / b)` (`L(a, a) = a`) in units `2^-p`
/// for positive integers `1 <= a, b < ARG_CAP`.
pub fn log_mean(
    a: u64,
    b: u64,
    precision: LogPrecision,
) -> Result<LogMeanBracket, OutwardLogError> {
    match kernel::log_mean(a, b, precision) {
        LogMeanOutcome::Accepted(bracket) => Ok(bracket),
        LogMeanOutcome::Rejected(reason) => Err(reason.into()),
    }
}

/// Verify or refute the planar continuous-`T_e` conducting-subshock entropy cut inequality
/// `m * ln(r) <= (q_right - q_left - q_source) / (flux_den * T_*)`.
///
/// The caller binds `q_left`, `q_right`, `q_source`, `mass_flux`, `trace_temp`, and local
/// subshock compression `compression = r_sub > 1` to the physical cut.
pub fn verify_subshock_cut(query: SubshockCutQuery, precision: LogPrecision) -> SubshockCutOutcome {
    kernel::verify_subshock_cut(query, precision)
}

#[cfg(test)]
mod tests;
