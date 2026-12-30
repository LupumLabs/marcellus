//! Pure safe `core`-only Tier-1 verification kernels for outward dyadic
//! interval arithmetic (`F44`), quantized-basis accretive repair, two-sided
//! Woodbury-Schur inverse bounds, and `d x d` complex Bloch block inverses.
//!
//! Designed as a `core`-only source module for Charon/Aeneas extraction (no
//! `std` items, zero heap allocations, explicit `while` loops, zero closures,
//! zero `?`, zero floats, and zero 128-bit integer division intrinsics);
//! exposed in this package through the `mhd` crate.
//!
//! All fixed-point quantities use signed F44 units (`value = raw / 2^44`) with
//! private-field [`Interval`] invariants preventing invalid (`lo > hi`) or
//! uncapped intervals from entering any arithmetic operation.

#![allow(clippy::question_mark, clippy::manual_abs_diff)]

mod basis_shift;
mod bloch;
mod dense_woodbury;
mod f44_interval;
mod woodbury;

pub use basis_shift::{
    BasisShiftOutcome, BasisShiftSummary, PerturbationTubeSummary, verify_perturbation_tube,
    verify_quantized_basis_shift,
};
pub use bloch::{BlochBlockOutcome, BlochBlockSummary, verify_bloch_block_inverse};
pub use dense_woodbury::{
    DenseWoodburyOutcome, DenseWoodburySummary, verify_dense_two_sided_woodbury_repair,
};
pub use f44_interval::{ComplexInterval, Interval};
#[cfg(test)]
pub(super) use f44_interval::{ceil_sqrt_u128_checked, floor_sqrt_u128, u256_from_u128};
#[cfg(test)]
pub(super) use woodbury::column_matrix_gram_norm_upper_f44;
pub use woodbury::{
    WoodburyCertificateInput, WoodburyCertificateSummary, WoodburyOutcome,
    verify_two_sided_woodbury_certificate,
};

/// Fixed-point fractional bit width (`2^-44` units, matching F44 certificates).
pub const FRAC_BITS: u32 = 44;

/// Fixed-point unit `1.0` in F44 (`2^44`).
pub const ONE_F44: i64 = 1_i64 << FRAC_BITS;

/// Inclusive magnitude cap (`2^60`) on every [`Interval`] endpoint so pairwise products fit in `i128`.
pub const ENDPOINT_CAP: i64 = 1_i64 << 60;

/// Maximum supported dense block order for [`verify_bloch_block_inverse`](super::verify_bloch_block_inverse) (matches `12 x 12` orbits).
pub const MAX_BLOCH_DIM: usize = 12;

/// Maximum supported matrix order `dim` (and rank `rank <= dim`) in [`verify_dense_two_sided_woodbury_repair`](super::verify_dense_two_sided_woodbury_repair).
pub const MAX_DENSE_DIM: usize = 256;

/// Maximum scalar multiply-accumulate count (`rows * cols * cols <= 2^24`) allowed in
/// `column_matrix_gram_norm_upper_f44`, bounding runtime even for wide matrices.
pub const MAX_GRAM_OPS: usize = 1 << 24;

/// Unsigned 256-bit integer stored as little-endian `[u64; 4]` limbs (`sum l_k * 2^(64 k)`).
pub type U256 = [u64; 4];

/// Fail-closed rejection reason from Tier-1 accretive-repair and Bloch kernels.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RepairReject {
    /// Invalid interval ordering (`lo > hi`), invalid dimensions, or slice length mismatch.
    Shape,
    /// An endpoint, matrix entry, or parameter violated its static cap or sign domain.
    Cap,
    /// Checked integer arithmetic overflowed its fixed-width capacity.
    Overflow,
    /// Attempted square root of an interval with negative lower endpoint.
    NegativeSqrt,
    /// Reciprocal enclosure check failed (`0` in divisor or outward product mismatch).
    ReciprocalMismatch,
    /// Accretivity margin `m_lower` or contraction margin `m * (1 - d) - beta * r_t * u * e_y` was nonpositive.
    MarginFailed,
    /// Certified singular-value lower bound `gamma_lower` exceeded the verified Woodbury or Bloch bound.
    BoundFailed,
    /// Bloch defect `max(||I - P B||_1, ||I - P B||_inf)` exceeded `theta_max` (or `theta_max >= 1`).
    DefectExceeded,
    /// Perturbation tube `[gamma_0 - delta, beta_0 + delta]` collapsed or failed containment.
    TubeFailed,
}
