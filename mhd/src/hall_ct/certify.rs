//! Push-button Tier-3 certification bridges connecting live `HallCt` runs
//! to the committed Tier-1 exact verifiers in
//! [`crate::signed_current_replay::native_ct::helicity`], plus mesh-uniform
//! resistive Hall midpoint coercivity certification.
//!
//! Producer code in this module uses compensated `ScaledPairErr` arithmetic
//! and outward-rounded `ScaledVal` operator bounds to synthesize exact
//! integer witnesses, then submits them to the fail-closed fixed-width Tier-1
//! verifiers ([`BranchVerifier`](helicity::branch::BranchVerifier) and
//! [`verify_midpoint`](helicity::verify_midpoint)).
//!
//! ## Trust boundaries
//!
//! - **Local time error** ([`super::PreparedHallStep::certify_temporal`]):
//!   Bounds the difference from the exact grid ODE after one duration.
//!   Current variation and defect samples use the same trusted native
//!   stencils and floating enclosures as the directional certificate.
//! - **Layered material** ([`super::PreparedHallStep::certify_material`]):
//!   Compares every live layer with outward two-cell reciprocal integrals.
//!   Profile provenance, registration and live callback wiring remain trusted.
//! - **Layered inputs** ([`super::PreparedHallStep::certify_layered`]):
//!   Checks exact physical units and material, the installed flux and a
//!   componentwise enclosure of the candidate flux. The live buffer selection,
//!   site traversal, unforced flag and floating error readout are trusted.
//! - **Directional stress** ([`super::PreparedHallStep::certify_directional`]):
//!   Uses first differences of the coefficient-weighted midpoint current.
//!   Aeneas covers the integer square accumulation. The native residual,
//!   dyadic encoding, current stencil and floating enclosures remain trusted.
//! - **Frozen magnetic factor** ([`super::PreparedHallStep::certify_frozen`]):
//!   Checks sufficient inequalities for the real-valued Lean theorems.
//!   The native current, residual and directed rounding are trusted. This
//!   independent check does not use the fixed-width replay verifier.
//! - **Floating-point branch certification** ([`certify_midpoint_branch`]):
//!   [`BranchVerifier`](helicity::branch::BranchVerifier) verifies fixed-width scalar inequalities and adjacent-slab
//!   linkage conditional on the producer-established physical anchor, within-slab
//!   center-curve continuity, chart-to-physical lift, slab residual/derivative,
//!   and point-attachment premises. This bridge binds the live model, unforced
//!   control, initial state, exact binary64 timestep, terminal midpoint, and
//!   installed endpoint (including the outward-encoded `l2` reconstruction
//!   mismatch to `2 * m_cert - b_0`) into [`BranchCertification`].
//! - **Live exact integer midpoint certification** ([`certify_live_integer_midpoint`]):
//!   Enforces exact mathematical equality (without rounding) between a live
//!   unforced pure-Hall step and every Tier-1 integer/rational input, and
//!   anchors `GuideHistory` to zero at `step == 0` or to an immediately
//!   preceding verified receipt from the same origin-anchored run.
//! - **Standalone exact integer helpers** ([`compute_exact_hall_emf_numerators`],
//!   [`verify_exact_integer_midpoint`]): Verify pre-built integer
//!   [`Checkpoint`](helicity::Checkpoint) pairs directly without live-step or
//!   origin-chain binding.

use crate::signed_current_replay::native_ct::helicity::{self, branch::BranchError};

use super::HallCtError;

mod branch;
mod coercivity;
mod directional;
mod frozen;
mod geometry;
mod integer_midpoint;
mod layer;
mod measure;
mod scaled_bounds;
mod square;
mod temporal;
pub mod wave;

pub use branch::{
    BranchCertification, BranchCertifyConfig, LiveBranchStep, certify_midpoint_branch,
};
pub(super) use coercivity::check_resistive_coercivity;
pub use coercivity::{ResistiveCoercivityCertificate, certify_resistive_midpoint_coercivity};
pub(super) use directional::check_directional;
pub use directional::{DirectionalCertificate, DirectionalError};
pub(super) use frozen::check_frozen;
pub use frozen::{FrozenCertificate, FrozenCriterion, FrozenError};
pub use integer_midpoint::{
    IntegerHistoryAnchor, LiveIntegerMidpointCertification, LiveIntegerMidpointStep,
    certify_live_integer_midpoint, compute_exact_hall_emf_numerators,
    verify_exact_integer_midpoint,
};
pub(super) use layer::check_layered;
pub(super) use layer::material::check_material;
pub use layer::material::{MaterialCertificate, MaterialChains, MaterialError};
pub use layer::{LayerCertificate, LayerError, LayerWitness};
pub use temporal::{TemporalCertificate, TemporalError};
pub(super) use temporal::{TemporalInput, TemporalScratch};

#[cfg(test)]
use branch::finalize_branch_certification;
#[cfg(test)]
use scaled_bounds::{
    ceil_scaled_u64, ceil_scaled_u128, exact_f64_equals_ratio, one_minus_down, sqrt_scaled_up,
    u64_to_scaled_down, u64_to_scaled_pair, u64_to_scaled_up, u128_to_scaled_up,
};

/// Failure while synthesizing or verifying a Hall midpoint certificate.
#[derive(Debug, thiserror::Error)]
pub enum CertifyError {
    /// Pure-Hall certification requires `resistivity == 0`.
    #[error("pure-Hall certification requires resistivity == 0")]
    NonzeroResistivity,
    /// Pure-Hall certification requires absent or identically zero external EMF.
    #[error("pure-Hall certification requires absent or zero external EMF")]
    NonzeroExternalEmf,
    /// Resistive coercivity certification requires strictly positive resistivity (`resistivity > 0`).
    #[error("resistive coercivity certification requires resistivity > 0")]
    ZeroResistivity,
    /// Supplied timestep was non-finite or non-positive.
    #[error("timestep must be finite and strictly positive")]
    InvalidTimestep,
    /// Live binary64 timestep did not equal the declared exact rational step without rounding.
    #[error("live binary64 timestep does not exactly match declared rational step")]
    TimestepMismatch,
    /// A live model parameter or flux lacked exact correspondence in the Tier-1 integer format.
    #[error("live model or flux value lacks exact integer correspondence")]
    ExactCorrespondence,
    /// Supplied `HallCtState` has no committed transition (unstepped, cloned, or restored).
    #[error("Hall-CT state has no committed step to certify")]
    UncommittedStep,
    /// Run-origin or predecessor history chaining did not match the supplied step or checkpoint.
    #[error("guide history origin or predecessor checkpoint binding mismatch")]
    HistoryOriginMismatch,
    /// Input field shape did not match the model site count.
    #[error("expected {expected} field rows, received {actual}")]
    FieldShape {
        /// Model site count.
        expected: usize,
        /// Supplied field length.
        actual: usize,
    },
    /// Supplied field contained a non-finite (`NaN` or infinite) component.
    #[error("input field contains a non-finite component")]
    NonFiniteField,
    /// The sufficient analytic infinity-norm Picard contraction bound failed to certify `< 1`.
    #[error(
        "analytic Picard contraction bound refused certification at slab {slab} (bound = {bound})"
    )]
    ContractionBoundFailed {
        /// Zero-based slab index where the contraction factor reached or exceeded 1.
        slab: u32,
        /// Outward upper bound on the sufficient contraction factor (`>= 1.0`).
        bound: f64,
    },
    /// The slab uniqueness radius capped by contraction could not exceed the previous slab's
    /// endpoint coordinate error to glue the seam.
    #[error(
        "slab radius selection failed at slab {slab} (proposed_radius = {proposed_radius}, previous_endpoint_error = {previous_endpoint_error})"
    )]
    SlabRadiusSelectionFailed {
        /// Zero-based slab index where radius selection could not exceed the incoming seam error.
        slab: u32,
        /// Candidate uniqueness radius capped by contraction (`<= previous_endpoint_error`).
        proposed_radius: f64,
        /// Incoming certified endpoint coordinate error from the preceding slab.
        previous_endpoint_error: f64,
    },
    /// The sufficient mesh-uniform resistive coercivity margin bound failed to certify `> 0`.
    #[error(
        "mesh-uniform resistive coercivity bound refused certification (shear bound L <= {shear_bound}, deficit bound <= {coercivity_deficit})"
    )]
    CoercivityBoundFailed {
        /// Outward upper bound on the Hall shear constant `L`.
        shear_bound: f64,
        /// Outward upper bound on the dimensionless deficit `(dt / 2) L^2 / (4 eta)`.
        coercivity_deficit: f64,
    },
    /// Quantization or outward arithmetic overflowed fixed-width integer or `f64` capacity.
    #[error("outward bound quantization overflowed capacity")]
    QuantizationOverflow,
    /// Fallible buffer allocation failed.
    #[error("failed to allocate certification buffer")]
    Allocation,
    /// Runtime solver, budget, cancellation, or workspace check failed.
    #[error("Hall-CT runtime check failed: {0}")]
    Solver(#[from] HallCtError),
    /// The Tier-1 fixed-width [`BranchVerifier`](helicity::branch::BranchVerifier) rejected the synthesized evidence.
    #[error("Tier-1 branch verifier rejected certificate: {0}")]
    Branch(#[from] BranchError),
    /// The Tier-1 fixed-width [`verify_midpoint`](helicity::verify_midpoint) checker rejected the integer midpoint step.
    #[error("Tier-1 helicity verifier rejected step: {0}")]
    Helicity(#[from] helicity::Error),
}

#[cfg(test)]
mod tests;
