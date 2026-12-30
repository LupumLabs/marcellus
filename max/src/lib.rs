#![cfg_attr(not(feature = "std"), no_std)]
#![cfg_attr(feature = "std", doc = include_str!("library.md"))]
#![cfg_attr(
    not(feature = "std"),
    doc = "Freestanding feedback control in [`governor`]. Enable `std` for circuits and experiments."
)]
#![cfg_attr(
    all(feature = "proof-capture", not(test)),
    expect(
        dead_code,
        unused_imports,
        reason = "Charon selects private kernels without their test callers"
    )
)]

#[cfg(feature = "std")]
mod block;
#[cfg(all(feature = "std", any(test, feature = "proof-capture")))]
mod certificate_replay;
#[cfg(feature = "std")]
mod circuit;
#[cfg(all(feature = "std", any(test, feature = "proof-capture")))]
mod collective_fracture;
#[cfg(feature = "cert")]
mod contact_heat;
#[cfg(all(feature = "std", any(test, feature = "proof-capture")))]
mod curl_budget;
#[cfg(all(feature = "std", any(test, feature = "proof-capture")))]
mod ellipsoid_curl;
#[cfg(feature = "std")]
mod error;
#[cfg(all(feature = "std", any(test, feature = "proof-capture")))]
mod euler_word;
#[cfg(feature = "std")]
pub mod experiment;
#[cfg(all(feature = "std", any(test, feature = "proof-capture")))]
mod exterior_cancellation;
#[cfg(feature = "field")]
pub mod field;
#[cfg(all(feature = "std", any(test, feature = "proof-capture")))]
mod fracture_load_interval;
#[cfg(all(feature = "std", any(test, feature = "proof-capture")))]
mod frozen_work;
pub mod governor;
#[cfg(all(feature = "std", any(test, feature = "proof-capture")))]
mod guard_face_envelope_replay;
#[cfg(all(feature = "std", any(test, feature = "proof-capture")))]
mod guard_face_euler_word;
/// Bounds on total power and heat in a marked branch.
#[cfg(feature = "std")]
pub mod heat;
#[cfg(all(feature = "std", any(test, feature = "proof-capture")))]
mod implicit_euler_rows;
#[cfg(all(feature = "std", any(test, feature = "proof-capture")))]
mod ledger_step;
#[cfg(all(feature = "std", any(test, feature = "proof-capture")))]
mod patch_curl;
#[cfg(all(feature = "std", any(test, feature = "proof-capture")))]
mod planar_pec_bank;
#[cfg(all(feature = "std", any(test, feature = "proof-capture")))]
mod rational_envelope_violation;
#[cfg(all(feature = "std", any(test, feature = "proof-capture")))]
mod reciprocal_gradient;
#[cfg(all(feature = "std", any(test, feature = "proof-capture")))]
mod replay;
#[cfg(feature = "cert")]
mod resistance_patch;
#[cfg(all(feature = "std", any(test, feature = "proof-capture")))]
mod rotation_polygon;
#[cfg(feature = "std")]
mod solve;
#[cfg(feature = "std")]
mod state;
#[cfg(all(
    feature = "std",
    any(test, feature = "cert", feature = "proof-capture")
))]
mod strided;
#[cfg(feature = "std")]
mod sum;
#[cfg(all(feature = "std", any(test, feature = "proof-capture")))]
mod switched_quadratic_read;
#[cfg(feature = "std")]
mod tetrahedral;
#[cfg(feature = "std")]
mod transfer;
#[cfg(all(feature = "std", any(test, feature = "proof-capture")))]
mod two_bath_covariance;
#[cfg(all(feature = "std", any(test, feature = "proof-capture")))]
mod whitney_remesh;
#[cfg(all(feature = "std", any(test, feature = "proof-capture")))]
mod work_curl;

/// Exact checks for discrete circuits.
///
/// Offline research witnesses stay private, including the former root imports.
///
/// ```compile_fail,E0432
/// use max::WorkCurlSystem;
/// ```
///
/// ```compile_fail,E0432
/// use max::ledger_step;
/// ```
///
/// ```compile_fail,E0432
/// use max::cert::curl;
/// ```
///
/// ```compile_fail,E0432
/// use max::cert::circuit::TwoBathFrame;
/// ```
#[cfg(feature = "cert")]
pub mod cert {
    /// Resistance updates and heat from simultaneous capacitor contacts.
    pub mod circuit {
        pub use crate::contact_heat::{
            CapacitorContactEvent, Contact, ContactCapacitor, ContactClosingLaw, ContactEventError,
            ContactHeatWitness, ContactJoules, SimultaneousContactHeat,
        };
        pub use crate::resistance_patch::{
            ExactResistanceValue, PreparedResistancePatch, ResistanceEdit, ResistancePatchError,
            ResistancePatchWitness, ResistanceReplayLoad, ResistanceUnitResponses,
            VerifiedResistancePatch,
        };
    }
}

#[cfg(feature = "std")]
pub use block::{Block, BlockCircuit, BlockError, Span, Wall};
#[cfg(feature = "std")]
pub use circuit::{Axis, Circuit, Face, Inputs, Limits, Node};
#[cfg(feature = "std")]
pub use error::{Error, Field, Stage};
#[cfg(feature = "std")]
pub use solve::{PotentialInputs, PotentialSolution, SolveError, SolveOptions};
#[cfg(feature = "std")]
pub use state::{CurrentState, FaceState, Power};

/// Exact transfers between meshes and checks of rigid motion.
#[cfg(feature = "std")]
pub mod mesh {
    pub use crate::tetrahedral::{
        AffineFieldCounts, TetraMesh, TetraOverlapPiece, TetraTransfer, TetraTransferError,
        TetrahedronMotion, TetrahedronMotionError, TickTetrahedron,
    };
    pub use crate::transfer::{
        BoxIndex, BoxTransfer, BoxTransferError, RigidMotionChart, RigidMotionError,
        RigidMotionProbe, RigidMotionRow, RigidMotionSample, RigidMotionTerm, RigidMotionTransfer,
    };
}

#[cfg(all(test, feature = "std"))]
mod cert_namespace_tests {
    #[test]
    fn cert_curl_namespace_matches_checker_types() {
        assert_eq!(
            std::any::TypeId::of::<crate::replay::curl::WorkCurlSystem<'static>>(),
            std::any::TypeId::of::<crate::work_curl::WorkCurlSystem<'static>>()
        );
        assert_eq!(
            std::any::TypeId::of::<crate::replay::curl::RationalValue>(),
            std::any::TypeId::of::<crate::ellipsoid_curl::RationalValue>()
        );
        assert_eq!(
            std::any::TypeId::of::<crate::replay::curl::FrozenWorkTest<'static>>(),
            std::any::TypeId::of::<crate::frozen_work::FrozenWorkTest<'static>>()
        );
        assert_eq!(
            std::any::TypeId::of::<crate::replay::curl::ReciprocalGradientSystem<'static>>(),
            std::any::TypeId::of::<crate::reciprocal_gradient::ReciprocalGradientSystem<'static>>()
        );
    }

    #[test]
    fn cert_whitney_namespace_matches_checker_types() {
        assert_eq!(
            std::any::TypeId::of::<crate::replay::whitney::WhitneyPatchGraphCurlSystem>(),
            std::any::TypeId::of::<crate::patch_curl::WhitneyPatchGraphCurlSystem>()
        );
        assert_eq!(
            std::any::TypeId::of::<crate::replay::whitney::PlanarWhitneyRemap>(),
            std::any::TypeId::of::<crate::whitney_remesh::PlanarWhitneyRemap>()
        );
        assert_eq!(
            std::any::TypeId::of::<crate::replay::whitney::VerifiedPlanarPecSquareBank>(),
            std::any::TypeId::of::<crate::planar_pec_bank::VerifiedPlanarPecSquareBank>()
        );
        assert_eq!(
            std::any::TypeId::of::<crate::replay::whitney::RotationResetPolygon>(),
            std::any::TypeId::of::<crate::rotation_polygon::RotationResetPolygon>()
        );
        assert_eq!(
            std::any::TypeId::of::<crate::replay::whitney::ExteriorCancellationModel>(),
            std::any::TypeId::of::<crate::exterior_cancellation::ExteriorCancellationModel>()
        );
    }

    #[test]
    fn cert_euler_namespace_matches_checker_types() {
        assert_eq!(
            std::any::TypeId::of::<crate::replay::euler::euler_word::Error>(),
            std::any::TypeId::of::<crate::euler_word::Error>()
        );
        assert_eq!(
            std::any::TypeId::of::<crate::replay::euler::ledger_step::Error>(),
            std::any::TypeId::of::<crate::ledger_step::Error>()
        );
    }

    #[test]
    fn cert_fracture_namespace_matches_checker_types() {
        assert_eq!(
            std::any::TypeId::of::<crate::replay::fracture::collective_fracture::ReplayError>(),
            std::any::TypeId::of::<crate::collective_fracture::ReplayError>()
        );
        assert_eq!(
            std::any::TypeId::of::<crate::replay::fracture::fracture_load_interval::Error>(),
            std::any::TypeId::of::<crate::fracture_load_interval::Error>()
        );
    }

    #[cfg(feature = "cert")]
    #[test]
    fn cert_circuit_namespace_matches_checker_types() {
        assert_eq!(
            std::any::TypeId::of::<crate::cert::circuit::VerifiedResistancePatch>(),
            std::any::TypeId::of::<crate::resistance_patch::VerifiedResistancePatch>()
        );
        assert_eq!(
            std::any::TypeId::of::<crate::cert::circuit::CapacitorContactEvent>(),
            std::any::TypeId::of::<crate::contact_heat::CapacitorContactEvent>()
        );
        assert_eq!(
            std::any::TypeId::of::<crate::replay::circuit::TwoBathFrame>(),
            std::any::TypeId::of::<crate::two_bath_covariance::TwoBathFrame>()
        );
    }
}
