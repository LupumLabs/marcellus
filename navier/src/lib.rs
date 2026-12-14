//! Conservative transport, Stokes flow, and physical simulation with discrete
//! interventions.
//!
//! The default `simulation` feature combines numerical operators with owned
//! workflows that check a candidate against its source and record the committed
//! state and work. Periodic ring transport evolves a discrete finite-volume
//! generator. The Cartesian APIs cover projection, viscosity, linear Stokes
//! stepping, and selected nonlinear momentum transport on supported grids.
//!
//! # Features
//!
//! - `simulation` (default) adds the transport, flow, and hybrid APIs and
//!   includes `maxwell` and `tube`.
//! - `maxwell` adds low-induction face currents, Lorentz force, and heating.
//!   This feature uses `alloc`.
//! - `surface` adds the bounded free-surface, reference, and stationary
//!   observation certificate APIs.
//!   `surface-response` enables the same feature.
//! - `periodic-reference` adds integer reference bounds for periodic transport
//!   endpoints and includes `surface`.
//! - `tube` adds rational free-surface error tube checks and includes `surface`.
//!
//! The crate uses `no_std` whenever `surface` is disabled.
//!
//! # Starting points
//!
//! - [`film`] provides the bounded drop model in every configuration.
//! - [`unit_sign`] replays exact sign certificates for polynomials on `[0, 1]` in every
//!   configuration.
#![cfg_attr(
    feature = "simulation",
    doc = "
- [`periodic::PeriodicTransport`] evolves a field on a uniform ring.
- [`cartesian::PeriodicStokes3`] advances periodic, staggered-grid velocity.
- [`hybrid::ReferenceEpisode`] carries a stored-model reference through an owned episode.
"
)]
#![cfg_attr(
    feature = "surface",
    doc = "
- [`free_surface`] documents the finite-slab producer and its operators.
- [`residue_sign`] certifies the sign of a bounded exact rational comparison.
"
)]
#![cfg_attr(
    feature = "maxwell",
    doc = "- [`maxwell::Circuit`] evaluates oriented face currents and their energy accounting."
)]
//!
//! # Numerical evidence
//!
//! Numerical diagnostics, checked installation, and mathematical certificates
//! have separate contracts. Each certificate applies to its stated model and
//! premises. Selected implementation correspondences are developed in the
//! separate Lean workspace.
#![forbid(unsafe_code)]
#![cfg_attr(not(feature = "surface"), no_std)]

#[cfg(feature = "maxwell")]
extern crate alloc;
#[cfg(test)]
extern crate std;

pub mod film;
#[cfg(feature = "maxwell")]
pub mod maxwell;
#[doc(inline)]
pub use navier_arith::unit_sign;

#[cfg(feature = "surface")]
mod binary64;

#[cfg(feature = "simulation")]
pub mod barrier;
#[cfg(feature = "simulation")]
pub mod cartesian;
#[cfg(feature = "surface")]
pub mod free_surface;
#[cfg(feature = "simulation")]
pub mod hybrid;
#[cfg(feature = "simulation")]
pub mod inventory;
#[cfg(feature = "surface")]
pub mod observation_certificates;
#[cfg(feature = "simulation")]
pub mod periodic;
#[cfg(feature = "surface")]
pub mod reference;
#[cfg(feature = "surface")]
pub mod residue_sign;
#[cfg(feature = "simulation")]
pub mod separation;
#[cfg(feature = "simulation")]
pub mod stokes;

#[cfg(feature = "simulation")]
pub use rustfft::num_complex::Complex64;

/// Invalid physical data or unrepresentable numerical results.
#[derive(Debug, Clone, PartialEq, thiserror::Error)]
#[cfg(feature = "simulation")]
pub enum NumericalError {
    /// A parameter failed the operation's physical or representability check.
    #[error("invalid parameter: {0}")]
    Parameter(&'static str),
    /// The field size disagrees with the operator's grid.
    #[error("expected {expected} field values, received {actual}")]
    Shape {
        /// Number of field values required by the grid.
        expected: usize,
        /// Number of field values supplied by the caller.
        actual: usize,
    },
    /// A nonfinite value or a result outside the operation's representable range,
    /// including a nonzero result that rounds to zero.
    #[error("nonfinite numerical value")]
    Nonfinite,
    /// A checked physical state contained a negative dissolved amount.
    #[error("negative dissolved amount at cell {cell}: {value}")]
    Negative {
        /// Index of the offending cell.
        cell: usize,
        /// Dissolved amount stored at that cell.
        value: f64,
    },
    /// Magnitude of an inverse FFT imaginary residual beyond its tolerance.
    #[error("inverse FFT has an imaginary residual of {0}")]
    ImaginaryResidual(f64),
}

#[cfg(feature = "simulation")]
pub(crate) fn positive(x: f64, name: &'static str) -> Result<(), NumericalError> {
    if x.is_finite() && x > 0.0 {
        Ok(())
    } else {
        Err(NumericalError::Parameter(name))
    }
}

#[cfg(feature = "simulation")]
pub mod electrolyte;
#[cfg(feature = "simulation")]
mod scaled;

#[cfg(all(test, feature = "simulation"))]
mod public_session_tests;
