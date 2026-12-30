//! Shared exact arithmetic and the checked tangent used by the coupled solver.
//!
//! See [`crate::signed_current_replay`] for the individual replay contracts
//! and [`crate::certs`] for the mathematical certificate families.

pub mod common;

/// Constrained-transport induction.
pub mod ct_induction {
    /// Exact tangent and work replay for constrained transport on a periodic MAC grid.
    ///
    /// The caller supplies the integer velocity, flux, pressure, guide and
    /// axis lengths. See [`crate::signed_current_replay::native_ct`] for units.
    pub mod tangent {
        pub use crate::signed_current_replay::native_ct::{
            InputField, NativeCtError, NativeCtTangent, Shape, WorkLedger, evaluate,
        };
    }
}
