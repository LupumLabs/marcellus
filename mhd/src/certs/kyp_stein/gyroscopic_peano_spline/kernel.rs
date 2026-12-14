//! Core-only, Charon/Aeneas-ready verification kernels for the frontier verifiers:
//! - [`verify_gyroscopic_strong_skew_kyp`] / [`verify_symmetric_interval_collapse_bound`]:
//!   full symmetric `2 x 2` gyroscopic KYP lifting `C = [[c1, g], [g, c2]]` at fixed signed skew
//!   `omega` (with `J = [[0, -1], [1, 0]]`, `[C, J] = C J - J C`) certifying `L(C, t_op, +omega) > 0`
//!   and comparing `t_op` against a caller-supplied benchmark fraction `t_bench` and against the
//!   canonical (`alpha = 1, kappa^2 = 1, E_p = diag(2, 1/2), E_d = diag(0, -1)`) strong-skew limit
//!   `(37 + sqrt(601)) / 48` (`24 t^2 - 37 t + 8 = 0`), contrasted against the quantitative
//!   symmetric-interval `[-omega, +omega]` commutator pinning law
//!   `4 omega^2 ((c1 - c2)^2 + 4 g^2) <= (4 alpha^2 kappa^2 - 1)^2`.
//! - [`verify_sharp_peano_compactness`]: exact sharp Peano-kernel `W^{4,inf}` derivative-ceiling
//!   constants `(1/1920, 1/120, 1/10, 1/2)` tightening `(S22)` by `18x / 4.75x / 1.625x`,
//!   simultaneous degree-4 attainment verification on `q_*(t)`, and exact `(S23)-(S24)` Lipschitz
//!   sampling remainder speedup over the baseline.
//! - [`verify_zero_integral_j2_repair_spline`]: exact 5-piece piecewise-constant `j = 2` compact
//!   endpoint repair spline verifier certifying all five moments `int_0^1 t^k u = delta_{k,1}`
//!   (eliminating the `+7920 |b| delta^3` compensating bump while beating `||r^{(4)}||_inf = 120`
//!   and the degree-8 zero-integral polynomial `300`) together with an exact quartic dual `L^1`
//!   lower bound valid for every measurable zero-integral repair function.
//!
//! Designed for Charon/Aeneas extraction: `core`-only, zero heap allocations, explicit `while`
//! loops, zero closures, zero `?`, zero floats, and zero 128-bit division.

#![allow(
    clippy::manual_is_multiple_of,
    clippy::manual_range_contains,
    clippy::question_mark,
    clippy::too_many_arguments
)]

mod gyroscopic_kyp;
mod sharp_peano_compactness;
mod zero_integral_repair_spline;

pub use gyroscopic_kyp::{
    GyroscopicKypAudit, GyroscopicKypParams, MAX_GYRO_KYP_ENTRY, SymmetricIntervalCollapseAudit,
    SymmetricIntervalCollapseParams, verify_gyroscopic_strong_skew_kyp,
    verify_symmetric_interval_collapse_bound,
};
pub use sharp_peano_compactness::{
    MAX_PEANO_PARAM, SharpPeanoCompactnessAudit, SharpPeanoCompactnessParams,
    verify_sharp_peano_compactness,
};
pub use zero_integral_repair_spline::{
    MAX_REPAIR_BOUND_PARAM, MAX_REPAIR_HEIGHT_DEN, MAX_REPAIR_HEIGHT_NUM, MAX_REPAIR_KNOT_DEN,
    ZeroIntegralRepairAudit, ZeroIntegralRepairParams, verify_zero_integral_j2_repair_spline,
};

/// Rejection codes returned by `gyroscopic_kyp_peano_spline_cert::kernel` routines.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GyroscopicKypPeanoSplineReject {
    /// Positivity, ordering, symmetry, SPD, or documented parameter cap failed.
    Domain,
    /// Certificate inequality, identity, moment, or Sylvester minor check failed.
    MarginFailed,
    /// Checked fixed-width integer arithmetic overflowed.
    Overflow,
}

/// Exact magnitude of an `i64` as `u64` without invoking opaque `core::num` intrinsics
/// so Charon/Aeneas extraction emits zero external axioms.
pub(super) fn abs_u64(x: i64) -> u64 {
    if x == -9_223_372_036_854_775_807_i64 - 1 {
        9_223_372_036_854_775_808_u64
    } else if x < 0 {
        (-x) as u64
    } else {
        x as u64
    }
}

/// Exact magnitude of an `i128` as `u128` without invoking opaque `core::num` intrinsics
/// so Charon/Aeneas extraction emits zero external axioms.
pub(super) fn abs_u128(x: i128) -> u128 {
    if x == -170_141_183_460_469_231_731_687_303_715_884_105_727_i128 - 1 {
        170_141_183_460_469_231_731_687_303_715_884_105_728_u128
    } else if x < 0 {
        (-x) as u128
    } else {
        x as u128
    }
}
