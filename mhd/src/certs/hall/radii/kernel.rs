//! Pure safe `core`-only Tier-1 kernels for periodic Yee Cartan ideal/Hodge
//! coercivity, two-sided Woodbury-Schur margins, and nonlinear radii-polynomial
//! step enclosures, two-endpoint propagation, compatible solenoidal cardinal-spline
//! Miranda/Krawczyk null certification, and scalar current-persistence bar survival.
//!
//! Designed as a `core`-only source module for Charon/Aeneas extraction (no `std` items,
//! zero heap allocations, explicit `while` loops, zero closures, zero `?`, zero floats,
//! and zero 128-bit integer division intrinsics).

#![allow(clippy::question_mark, clippy::too_many_arguments)]

mod cartan;
mod radii;
mod topology;

pub use cartan::{
    CartanSummary, PeriodicGridSpec, TwoSidedWoodburyParams, certify_cartan_hodge_penalty,
    certify_cartan_rank_zero_ideal, summarize_periodic_cartan_from_potential,
    validate_cartan_hodge_scalars, validate_cartan_ideal_scalars, verify_two_sided_woodbury_margin,
};
pub use radii::{
    HallDiscriminantParams, HorizonStepParams, RadiiBallParams, RadiiBallSummary,
    TwoEndpointParams, verify_general_radii_ball, verify_hall_ct_energy_discriminant,
    verify_horizon_step, verify_one_sided_cayley_gain, verify_two_endpoint_step_enclosure,
};
pub use topology::{
    DeterminantSignEnclosure, FaceInterval, MirandaDegreeSummary, PersistenceBarParams,
    verify_cardinal_spline_div_free_stencil, verify_current_persistence_bar_threshold,
    verify_interval_jacobian_det_sign, verify_krawczyk_null_uniqueness, verify_miranda_face_degree,
};
/// Inclusive upper bound (`2^32`) on `|a_pot_f32|` entries in [`certify_periodic_cartan_ideal`](super::certify_periodic_cartan_ideal) and [`certify_periodic_cartan_hodge`](super::certify_periodic_cartan_hodge).
pub const POT_F32_CAP: i64 = 1_i64 << 32;

/// Inclusive upper bound (`2^25`) on `|k_f24|` entries in [`certify_periodic_cartan_ideal`](super::certify_periodic_cartan_ideal) and [`certify_periodic_cartan_hodge`](super::certify_periodic_cartan_hodge).
pub const HALL_K_F24_CAP: i64 = 1_i64 << 25;

/// Inclusive upper bound (`2^60`) on intermediate F56 drift numerators `|g|` in Cartan summaries.
pub const DRIFT_F56_CAP: i128 = 1_i128 << 60;

/// Inclusive upper bound (`2^50`) on F44 time-step numerators `tau_f44`.
pub const TAU_F44_CAP: u64 = 1_u64 << 50;

/// Inclusive upper bound (`2^32`) on F32 rank-0 singular-margin numerators `gamma_f32`.
pub const GAMMA_F32_CAP: u64 = 1_u64 << 32;

/// Inclusive upper bound (`2^52`) on F32 ambient Hodge weight numerators `alpha_f32`.
pub const ALPHA_F32_CAP: u64 = 1_u64 << 52;

/// Inclusive upper bound (`2^36`) on F32 ambient Hodge penalty numerators `eps_f32`.
pub const EPS_F32_CAP: u64 = 1_u64 << 36;

/// Inclusive upper bound (`64`) on periodic cubic grid size `n` in [`PeriodicGridSpec`].
pub const MAX_CARTAN_GRID_N: usize = 64;

/// Inclusive upper bound (`1024`) on periodic grid size `n` in [`verify_hall_ct_energy_discriminant`](super::verify_hall_ct_energy_discriminant).
pub const MAX_HALL_GRID_N: u64 = 1_024;

/// Inclusive upper bound (`2^40`) on signed integer preconditioner/Jacobian entries in `3x3`
/// Miranda degree and trace-zero hyperbolicity checks so `i128` determinants never overflow.
pub const PRECOND_ENTRY_CAP: i64 = 1_i64 << 40;

/// Fail-closed rejection reason shared across `hall_radii_cert` Tier-1 kernels.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CertReject {
    /// Grid dimensions, exponents, or input slice lengths violated the static profile.
    Shape,
    /// Positivity, strict-ordering (`n >= 3`, `alpha > nu`, `a*s < 1`), or entry bound failed.
    Domain,
    /// Intermediate F56 drift exceeded [`DRIFT_F56_CAP`].
    DriftRange,
    /// Margin, radii-polynomial, step-enclosure, contraction, or persistence threshold failed.
    MarginFailed,
    /// Discrete divergence `D_2 f = 0` or trace-zero consistency failed on a stencil/Jacobian.
    DivergenceFailed,
    /// Failed to establish strictly opposite Miranda face signs or a nonzero `3x3` Jacobian
    /// determinant sign.
    SignAmbiguous,
    /// Checked fixed-width integer arithmetic overflowed.
    Overflow,
}
