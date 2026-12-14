//! Core-only, Charon/Aeneas-ready verification kernels for finite-band KYP barriers, anisotropic
//! corner Stokes bounds, period-4 Gram-anchored cyclic Stein witnesses, and conducting-box Peano
//! / shock radii-polynomial extractors:
//! - [`verify_finite_band_kyp_barrier_and_dual`]: exact `u128` dual-barrier comparison
//!   `64 * W^2 * rho * (7 - 5 * rho)` vs. `147`, onset test `W^2 > 147 / 128`, and exact rational
//!   lifted `6 x 6` linear dual parameterization `(W(h), V(h), lambda(h), gamma(h))` along
//!   `27 * h^2 < 2`.
//! - [`verify_stokes_layer_hanging_and_corner`]: exact `Q_4` moment-map mass/stiffness Gram PSD
//!   checks, two-stage Fortin assembly (`3/118`), 5-cell hanging-face Hadamard eigenvalue cap
//!   (`268`), and independent-width corner scaling `cornerUpper4(ex, ey)` distinguishing isotropic
//!   `O(eps)` collapse from parabolic Hartmann-Shercliff breakdown (`> 25/3`).
//! - [`verify_period4_gram_anchored_stein`]: straight-line division-free `i64`/`i128` 4-phase
//!   `4 x 4` Gram-anchored cyclic Stein verifier (`A_0 * A_0^{-1} = I_4`, invertible upper-triangular
//!   `U`, 4-block Gram anchor `N_j = (anchor * U)^T (anchor * U) + sum B_{j,t}^T B_{j,t}`, exact
//!   cyclic residuals `4 N_j - A_j^T N_{j+1} A_j = residual_scale * (U^T U)`, row-0 Gershgorin
//!   margin, and rank-2 dual constant-metric refutation).
//! - [`verify_conducting_box_peano_and_shock_radii`]: symmetric degree-10 conducting-box mask
//!   unit-integral identity, relaxed single-cell observable cap bracket (`10 < pt <= cap <= 1318/125`),
//!   Peano curvature-distance consistency (`b^3 <= 36 * N * e_max^2`), and two-temperature shock
//!   radii-polynomial threshold extractor (`lam <= min(L, m / (4 d))`).
//!
//! Designed for Charon/Aeneas extraction: `core`-only, zero heap allocations, loop-free, zero
//! closures, zero `?`, zero floats, and zero integer division.

#![allow(
    clippy::manual_range_contains,
    clippy::question_mark,
    clippy::too_many_arguments
)]

pub mod conducting_box_shock_peano;
pub mod finite_band_kyp;
pub mod period4_gram_stein;
pub mod stokes_corner_hanging;

pub use conducting_box_shock_peano::{
    ConductingBoxPeanoRadiiAudit, ConductingBoxPeanoRadiiParams, MAX_BOX_CAP_PARAM,
    MAX_MASK_COEFF_DEN, MAX_MASK_COEFF_NUM_ABS, MAX_PEANO_RADII_PARAM,
    verify_conducting_box_peano_and_shock_radii,
};
pub use finite_band_kyp::{
    FiniteBandKypAudit, FiniteBandKypParams, MAX_KYP_BAND_PARAM,
    verify_finite_band_kyp_barrier_and_dual,
};
pub use period4_gram_stein::{
    MAX_STEIN4_ANCHOR_SCALE, MAX_STEIN4_GRAM_ENTRY, MAX_STEIN4_METRIC_ENTRY,
    MAX_STEIN4_RESIDUAL_SCALE, MAX_STEIN4_SMALL_ENTRY, Mat4, Period4GramSteinAudit,
    Period4GramSteinParams, verify_period4_gram_anchored_stein,
};
pub use stokes_corner_hanging::{
    MAX_CORNER_DEN, MAX_STOKES_PARAM, StokesLayerCornerAudit, StokesLayerCornerParams,
    verify_stokes_layer_hanging_and_corner,
};

/// Rejection reason returned by `finite_band_kyp_stokes_box_cert::kernel` entry points.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FiniteBandKypStokesBoxReject {
    /// Positivity, ordering, triangularity, or documented parameter cap failed.
    Domain,
    /// Matrix identity, Gram anchor, or cyclic Stein residual verification failed.
    MarginFailed,
}

pub(crate) fn in_range_u64(v: u64, lo: u64, hi: u64) -> bool {
    v >= lo && v <= hi
}
