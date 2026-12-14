//! Conservative electric currents and certificates for discrete models.
//!
//! A [`Circuit`] takes an orthogonal finite-volume network with positive scalar
//! face conductivities, cell volumes, and prescribed-potential electrodes. The
//! caller supplies velocity and imposed magnetic induction. The normal component
//! of `J = sigma (-grad(phi) + u × B)` determines each signed face current used
//! in continuity, Lorentz force, and Ohmic heating.
//!
//! # Currents and heat
//!
//! - [`Circuit::evaluate`] computes currents from the supplied [`Inputs`].
//! - [`Circuit::solve_potential`] finds static cell potentials within an absolute
//!   current tolerance. [`PotentialSolution::continuity_residual`] includes
//!   ideal port inflows. [`CurrentState::charge_rates`] covers represented faces.
//! - [`Circuit::solve_potential_with_heat_certificate`] and
//!   [`Circuit::solve_potential_with_port_heat_certificate`] additionally try to
//!   enclose the steady heat of the exact discrete circuit. A
//!   [`HeatCheckedSolution`] retains the measured solution if certification fails.
//!   For a single marked face, see [`Circuit::certify_marked_branch_heat`].
//!
//! Face calculations use binary64. Current and power sums accumulate the
//! computed binary64 contributions exactly before rounding. A certificate
//! bounds the quantities defined by its discrete model.
//!
//! ## Evaluate a supplied potential
//!
//! This one-cell circuit has a 1 S face from the cell to a grounded electrode.
//!
//! ```
//! use max::{Axis, Circuit, Face, Inputs, Limits, Node};
//!
//! # fn main() -> Result<(), max::Error> {
//! let circuit = Circuit::new(
//!     vec![1.0],
//!     1,
//!     vec![Face {
//!         tail: Node::Cell(0),
//!         head: Node::Electrode(0),
//!         axis: Axis::X,
//!         distance: 1.0,
//!         area: 1.0,
//!         conductivity: 1.0,
//!     }],
//!     Limits {
//!         cells: 1,
//!         electrodes: 1,
//!         faces: 1,
//!     },
//! )?;
//! let state = circuit.evaluate(Inputs {
//!     cell_potential: &[2.0],
//!     electrode_potential: &[0.0],
//!     velocity: &[[0.0; 3]],
//!     magnetic_induction: &[[0.0; 3]],
//! })?;
//! assert_eq!(state.faces()[0].current(), 2.0); // A toward the electrode
//! assert_eq!(state.charge_rates(), &[-2.0]); // A of net inflow at the cell
//! assert_eq!(state.power().ohmic_heat(), 4.0); // W
//! # Ok(())
//! # }
//! ```
//!
//! # Transfer and witness checks
//!
//! - [`BoxTransfer`] and [`TetraTransfer`] register meshes for exact paired
//!   forward and transpose actions. [`RigidMotionTransfer`] checks a supplied
//!   interpolation for preservation of force and torque under transpose scatter.
//! - `Circuit::prepare_resistance_patch`, `CapacitorContactEvent`, and
//!   `TwoBathFrame` check discrete resistance edits, contact heat, and exterior
//!   covariance, respectively (enabled by `cert-circuit`, included in default `cert`).
//! - `WorkCurlSystem`, `WhitneyPatchGraphCurlSystem`, and `PlanarWhitneyRemap`
//!   check discrete work, curl budgets, and field transfers across patches or
//!   grids (enabled by `cert-curl` and `cert-whitney`, included in default `cert`).
//!   Exact checks use bounded arithmetic and can refuse out-of-range inputs or
//!   intermediates.
//! - Offline certificate checkers are grouped by domain under `cert` (`cert::curl`,
//!   `cert::whitney`, `cert::euler`, `cert::fracture`, and `cert::circuit`), with
//!   corresponding Cargo features `cert-curl`, `cert-whitney`, `cert-euler`,
//!   `cert-fracture`, and `cert-circuit` enabled together by the default `cert`
//!   umbrella feature.
//!
//! The package README gives the SI units, witness conventions, and ordered
//! face data exchange with Navier. Max requires Rust 1.98 and uses the standard
//! library alone.

#[cfg(feature = "cert-circuit")]
#[allow(
    dead_code,
    reason = "Private replay before registration has a runtime caller"
)]
mod certificate_replay;
mod circuit;
#[cfg(feature = "cert-fracture")]
pub mod collective_fracture;
#[cfg(feature = "cert-circuit")]
mod contact_heat;
#[cfg(feature = "cert-curl")]
mod curl_budget;
#[cfg(feature = "cert-curl")]
mod ellipsoid_curl;
mod error;
#[cfg(feature = "cert-euler")]
pub mod euler_word;
#[cfg(feature = "cert-whitney")]
mod exterior_cancellation;
#[cfg(feature = "cert-fracture")]
pub mod fracture_load_interval;
#[cfg(feature = "cert-curl")]
mod frozen_work;
#[cfg(feature = "cert-euler")]
pub mod guard_face_envelope_replay;
#[cfg(feature = "cert-euler")]
pub mod guard_face_euler_word;
mod heat;
#[cfg(feature = "cert-euler")]
pub mod implicit_euler_rows;
#[cfg(feature = "cert-euler")]
pub mod ledger_step;
#[cfg(feature = "cert-whitney")]
mod patch_curl;
#[cfg(feature = "cert-whitney")]
mod planar_pec_bank;
#[cfg(feature = "cert-euler")]
pub mod rational_envelope_violation;
#[cfg(feature = "cert-curl")]
mod reciprocal_gradient;
#[cfg(feature = "cert-circuit")]
mod resistance_patch;
#[cfg(feature = "cert-whitney")]
mod rotation_polygon;
mod solve;
mod state;
mod sum;
#[cfg(feature = "cert-euler")]
pub mod switched_quadratic_read;
mod tetrahedral;
mod transfer;
#[cfg(feature = "cert-circuit")]
mod two_bath_covariance;
#[cfg(feature = "cert-whitney")]
mod whitney_remesh;
#[cfg(feature = "cert-curl")]
mod work_curl;

/// Domain-grouped offline certificate and witness replay modules.
///
/// Each submodule corresponds to a granular Cargo feature (`cert-curl`,
/// `cert-whitney`, `cert-euler`, `cert-fracture`, `cert-circuit`), all of which
/// are enabled together by the default `cert` umbrella feature.
#[cfg(any(
    feature = "cert-curl",
    feature = "cert-whitney",
    feature = "cert-euler",
    feature = "cert-fracture",
    feature = "cert-circuit",
))]
pub mod cert {
    /// Discrete work-curl, curl-budget, frozen-work, ellipsoid-curl, and
    /// reciprocal-gradient certificate checkers.
    #[cfg(feature = "cert-curl")]
    pub mod curl {
        pub use crate::curl_budget::{
            CurlBudgetAdjoint, CurlBudgetError, CurlBudgetMetric, CurlBudgetPrimal,
            CurlBudgetSystem, CurlBudgetVector, ReceiptCurlBudgetError, ReceiptCurlBudgetSystem,
            SquaredCurlBudget,
        };
        pub use crate::ellipsoid_curl::{
            EllipsoidCurlCheck, EllipsoidCurlDimension, EllipsoidCurlError, EllipsoidCurlInput,
            EllipsoidCurlMetric, EllipsoidCurlPair, EllipsoidCurlSupport, EllipsoidCurlTable,
            EllipsoidCurlUpper, EllipsoidParameterMetric, RationalChunk, RationalValue,
            ReachableEllipsoidCurl, ReceiptEllipsoidCurlSystem,
        };
        pub use crate::frozen_work::{
            FrozenWorkCoordinates, FrozenWorkError, FrozenWorkGram, FrozenWorkReceipt,
            FrozenWorkSource, FrozenWorkTest, FrozenWorkValue,
        };
        pub use crate::reciprocal_gradient::{
            GradientDefectBlock, GradientDefectError, GradientDefectMinimum,
            GradientDefectResidual, GradientDefectRows, GradientDefectWeight,
            GradientDefectWitness, ReciprocalGradientSystem,
        };
        pub use crate::work_curl::{WorkCurlBlock, WorkCurlError, WorkCurlRows, WorkCurlSystem};
    }

    /// Whitney patch-curl, planar remeshing, PEC square-bank, rotation-polygon,
    /// and exterior-cancellation certificate checkers.
    #[cfg(feature = "cert-whitney")]
    pub mod whitney {
        pub use crate::exterior_cancellation::{
            ExteriorCancellationError, ExteriorCancellationModel, ExteriorCancellationWitness,
            ExteriorDefectRow, ExteriorFactorTerm, ExteriorModelError, ExteriorPathError,
            ExteriorPathVertex, ExteriorPositivePath, ExteriorPrefixCertificate,
            ExteriorPrefixError, ExteriorPrefixWitness, ExteriorRowOwner, ExteriorStencilTerm,
        };
        pub use crate::patch_curl::{
            PatchSide, WhitneyChartEvidence, WhitneyChartIdentity, WhitneyEdge,
            WhitneyGeometryError, WhitneyMesh, WhitneyPatchAdjoint, WhitneyPatchChainAdjoint,
            WhitneyPatchChainCharts, WhitneyPatchChainCheck, WhitneyPatchChainCurlSystem,
            WhitneyPatchChainError, WhitneyPatchChainGeometry, WhitneyPatchChainSource,
            WhitneyPatchChainVector, WhitneyPatchCharts, WhitneyPatchCheck,
            WhitneyPatchCoordinates, WhitneyPatchCurlSystem, WhitneyPatchError,
            WhitneyPatchGeometry, WhitneyPatchGraphAdjoint, WhitneyPatchGraphCharts,
            WhitneyPatchGraphCurlSystem, WhitneyPatchGraphError, WhitneyPatchGraphGeometry,
            WhitneyPatchGraphSource, WhitneyPatchSource, WhitneyPatchTreeAdjoint,
            WhitneyPatchTreeCharts, WhitneyPatchTreeCurlSystem, WhitneyPatchTreeError,
            WhitneyPatchTreeGeometry, WhitneyPatchTreeSource, WhitneyPatchVector, WhitneyPort,
            WhitneyTickLength,
        };
        pub use crate::planar_pec_bank::{
            CapturedPlanarPecSquareBank, PlanarPecSquareBankError, PlanarPecSquareBankForm,
            PlanarPecSquareBankWitness, PlanarPecSquareField, PlanarPecSquarePrefix,
            PlanarPecSquareRead, PlanarPecSquareValue, VerifiedPlanarPecSquareBank,
        };
        pub use crate::rotation_polygon::{
            CompiledPolygonWitness, PolygonCompileError, PolygonInteger, PolygonLimits,
            PolygonMatrix, PolygonRegistration, PolygonRegistrationError, PolygonReplayError,
            PolygonRotationRow, PolygonRowError, PolygonVertex, PolygonWeight, PolygonWitness,
            PolygonWord, RotationResetPolygon,
        };
        pub use crate::whitney_remesh::{
            CapturedPlanarLoop, CapturedPlanarLoopWord, PlanarApplyError, PlanarCoarseField,
            PlanarFineField, PlanarHarmonicAmplitude, PlanarHarmonicWitness, PlanarLoopCirculation,
            PlanarLoopEstimates, PlanarLoopObservationError, PlanarLoopObservationWitness,
            PlanarLoopPrefixEstimate, PlanarLoopRetention, PlanarLoopWord, PlanarLoopWordError,
            PlanarLoopWordEstimates, PlanarLoopWordRetention, PlanarMeshError, PlanarMeshLevel,
            PlanarTimeEdgeError, PlanarTimeEdgeResult, PlanarVacuumEndpoint, PlanarVacuumStep,
            PlanarWhitneyRemap, PlanarWhitneySplit, PlanarWhitneyTriangle, PlanarWriteError,
            PlanarWriteWitness, VerifiedPlanarHarmonicTimeEdge, VerifiedPlanarLoopObservation,
            VerifiedPlanarLoopTimeEdge, VerifiedPlanarLoopWord, VerifiedPlanarWrite,
        };
    }

    /// Backward-Euler word, guard-face envelope, implicit-row, ledger-step,
    /// rational-envelope, and switched-quadratic certificate modules.
    #[cfg(feature = "cert-euler")]
    pub mod euler {
        pub use crate::{
            euler_word, guard_face_envelope_replay, guard_face_euler_word, implicit_euler_rows,
            ledger_step, rational_envelope_violation, switched_quadratic_read,
        };
    }

    /// Collective fracture and fracture-load-interval certificate modules.
    #[cfg(feature = "cert-fracture")]
    pub mod fracture {
        pub use crate::{collective_fracture, fracture_load_interval};
    }

    /// Circuit resistance-patch, capacitor contact-heat, and two-bath
    /// covariance certificate checkers.
    #[cfg(feature = "cert-circuit")]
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
        pub use crate::two_bath_covariance::{
            Bath, TwoBathCovarianceError, TwoBathCovarianceReceipt, TwoBathExteriorForm,
            TwoBathFrame, TwoBathHotGram, TwoBathVariances,
        };
    }
}

pub use circuit::{Axis, Circuit, Face, Inputs, Limits, Node};
#[cfg(feature = "cert-circuit")]
pub use contact_heat::{
    CapacitorContactEvent, Contact, ContactCapacitor, ContactClosingLaw, ContactEventError,
    ContactHeatWitness, ContactJoules, SimultaneousContactHeat,
};
#[cfg(feature = "cert-curl")]
pub use curl_budget::{
    CurlBudgetAdjoint, CurlBudgetError, CurlBudgetMetric, CurlBudgetPrimal, CurlBudgetSystem,
    CurlBudgetVector, ReceiptCurlBudgetError, ReceiptCurlBudgetSystem, SquaredCurlBudget,
};
#[cfg(feature = "cert-curl")]
pub use ellipsoid_curl::{
    EllipsoidCurlCheck, EllipsoidCurlDimension, EllipsoidCurlError, EllipsoidCurlInput,
    EllipsoidCurlMetric, EllipsoidCurlPair, EllipsoidCurlSupport, EllipsoidCurlTable,
    EllipsoidCurlUpper, EllipsoidParameterMetric, RationalChunk, RationalValue,
    ReachableEllipsoidCurl, ReceiptEllipsoidCurlSystem,
};
pub use error::{Error, Field, Stage};
#[cfg(feature = "cert-whitney")]
pub use exterior_cancellation::{
    ExteriorCancellationError, ExteriorCancellationModel, ExteriorCancellationWitness,
    ExteriorDefectRow, ExteriorFactorTerm, ExteriorModelError, ExteriorPathError,
    ExteriorPathVertex, ExteriorPositivePath, ExteriorPrefixCertificate, ExteriorPrefixError,
    ExteriorPrefixWitness, ExteriorRowOwner, ExteriorStencilTerm,
};
#[cfg(feature = "cert-curl")]
pub use frozen_work::{
    FrozenWorkCoordinates, FrozenWorkError, FrozenWorkGram, FrozenWorkReceipt, FrozenWorkSource,
    FrozenWorkTest, FrozenWorkValue,
};
pub use heat::{
    BranchHeatCutoff, BranchHeatDecision, BranchHeatProbeCertificate, BranchHeatProbeError,
    BranchHeatProbes, BranchHeatRun, HeatCertificate, HeatCertificateError, HeatCheckedSolution,
    WattInterval,
};
#[cfg(feature = "cert-whitney")]
pub use patch_curl::{
    PatchSide, WhitneyChartEvidence, WhitneyChartIdentity, WhitneyEdge, WhitneyGeometryError,
    WhitneyMesh, WhitneyPatchAdjoint, WhitneyPatchChainAdjoint, WhitneyPatchChainCharts,
    WhitneyPatchChainCheck, WhitneyPatchChainCurlSystem, WhitneyPatchChainError,
    WhitneyPatchChainGeometry, WhitneyPatchChainSource, WhitneyPatchChainVector,
    WhitneyPatchCharts, WhitneyPatchCheck, WhitneyPatchCoordinates, WhitneyPatchCurlSystem,
    WhitneyPatchError, WhitneyPatchGeometry, WhitneyPatchGraphAdjoint, WhitneyPatchGraphCharts,
    WhitneyPatchGraphCurlSystem, WhitneyPatchGraphError, WhitneyPatchGraphGeometry,
    WhitneyPatchGraphSource, WhitneyPatchSource, WhitneyPatchTreeAdjoint, WhitneyPatchTreeCharts,
    WhitneyPatchTreeCurlSystem, WhitneyPatchTreeError, WhitneyPatchTreeGeometry,
    WhitneyPatchTreeSource, WhitneyPatchVector, WhitneyPort, WhitneyTickLength,
};
#[cfg(feature = "cert-whitney")]
pub use planar_pec_bank::{
    CapturedPlanarPecSquareBank, PlanarPecSquareBankError, PlanarPecSquareBankForm,
    PlanarPecSquareBankWitness, PlanarPecSquareField, PlanarPecSquarePrefix, PlanarPecSquareRead,
    PlanarPecSquareValue, VerifiedPlanarPecSquareBank,
};
#[cfg(feature = "cert-curl")]
pub use reciprocal_gradient::{
    GradientDefectBlock, GradientDefectError, GradientDefectMinimum, GradientDefectResidual,
    GradientDefectRows, GradientDefectWeight, GradientDefectWitness, ReciprocalGradientSystem,
};
#[cfg(feature = "cert-circuit")]
pub use resistance_patch::{
    ExactResistanceValue, PreparedResistancePatch, ResistanceEdit, ResistancePatchError,
    ResistancePatchWitness, ResistanceReplayLoad, ResistanceUnitResponses, VerifiedResistancePatch,
};
#[cfg(feature = "cert-whitney")]
pub use rotation_polygon::{
    CompiledPolygonWitness, PolygonCompileError, PolygonInteger, PolygonLimits, PolygonMatrix,
    PolygonRegistration, PolygonRegistrationError, PolygonReplayError, PolygonRotationRow,
    PolygonRowError, PolygonVertex, PolygonWeight, PolygonWitness, PolygonWord,
    RotationResetPolygon,
};
pub use solve::{PotentialInputs, PotentialSolution, SolveError, SolveOptions};
pub use state::{CurrentState, FaceState, Power};
pub use tetrahedral::{
    AffineFieldCounts, TetraMesh, TetraOverlapPiece, TetraTransfer, TetraTransferError,
    TetrahedronMotion, TetrahedronMotionError, TickTetrahedron,
};
pub use transfer::{
    BoxIndex, BoxTransfer, BoxTransferError, RigidMotionChart, RigidMotionError, RigidMotionProbe,
    RigidMotionRow, RigidMotionSample, RigidMotionTerm, RigidMotionTransfer,
};
#[cfg(feature = "cert-circuit")]
pub use two_bath_covariance::{
    Bath, TwoBathCovarianceError, TwoBathCovarianceReceipt, TwoBathExteriorForm, TwoBathFrame,
    TwoBathHotGram, TwoBathVariances,
};
#[cfg(feature = "cert-whitney")]
pub use whitney_remesh::{
    CapturedPlanarLoop, CapturedPlanarLoopWord, PlanarApplyError, PlanarCoarseField,
    PlanarFineField, PlanarHarmonicAmplitude, PlanarHarmonicWitness, PlanarLoopCirculation,
    PlanarLoopEstimates, PlanarLoopObservationError, PlanarLoopObservationWitness,
    PlanarLoopPrefixEstimate, PlanarLoopRetention, PlanarLoopWord, PlanarLoopWordError,
    PlanarLoopWordEstimates, PlanarLoopWordRetention, PlanarMeshError, PlanarMeshLevel,
    PlanarTimeEdgeError, PlanarTimeEdgeResult, PlanarVacuumEndpoint, PlanarVacuumStep,
    PlanarWhitneyRemap, PlanarWhitneySplit, PlanarWhitneyTriangle, PlanarWriteError,
    PlanarWriteWitness, VerifiedPlanarHarmonicTimeEdge, VerifiedPlanarLoopObservation,
    VerifiedPlanarLoopTimeEdge, VerifiedPlanarLoopWord, VerifiedPlanarWrite,
};
#[cfg(feature = "cert-curl")]
pub use work_curl::{WorkCurlBlock, WorkCurlError, WorkCurlRows, WorkCurlSystem};

#[cfg(test)]
mod cert_namespace_tests {
    #[cfg(feature = "cert-curl")]
    #[test]
    fn cert_curl_namespace_matches_root_reexports() {
        assert_eq!(
            std::any::TypeId::of::<crate::cert::curl::WorkCurlSystem<'static>>(),
            std::any::TypeId::of::<crate::WorkCurlSystem<'static>>()
        );
        assert_eq!(
            std::any::TypeId::of::<crate::cert::curl::RationalValue>(),
            std::any::TypeId::of::<crate::RationalValue>()
        );
        assert_eq!(
            std::any::TypeId::of::<crate::cert::curl::FrozenWorkTest<'static>>(),
            std::any::TypeId::of::<crate::FrozenWorkTest<'static>>()
        );
        assert_eq!(
            std::any::TypeId::of::<crate::cert::curl::ReciprocalGradientSystem<'static>>(),
            std::any::TypeId::of::<crate::ReciprocalGradientSystem<'static>>()
        );
    }

    #[cfg(feature = "cert-whitney")]
    #[test]
    fn cert_whitney_namespace_matches_root_reexports() {
        assert_eq!(
            std::any::TypeId::of::<crate::cert::whitney::WhitneyPatchGraphCurlSystem>(),
            std::any::TypeId::of::<crate::WhitneyPatchGraphCurlSystem>()
        );
        assert_eq!(
            std::any::TypeId::of::<crate::cert::whitney::PlanarWhitneyRemap>(),
            std::any::TypeId::of::<crate::PlanarWhitneyRemap>()
        );
        assert_eq!(
            std::any::TypeId::of::<crate::cert::whitney::VerifiedPlanarPecSquareBank>(),
            std::any::TypeId::of::<crate::VerifiedPlanarPecSquareBank>()
        );
        assert_eq!(
            std::any::TypeId::of::<crate::cert::whitney::RotationResetPolygon>(),
            std::any::TypeId::of::<crate::RotationResetPolygon>()
        );
        assert_eq!(
            std::any::TypeId::of::<crate::cert::whitney::ExteriorCancellationModel>(),
            std::any::TypeId::of::<crate::ExteriorCancellationModel>()
        );
    }

    #[cfg(feature = "cert-euler")]
    #[test]
    fn cert_euler_namespace_matches_top_level_modules() {
        assert_eq!(
            std::any::TypeId::of::<crate::cert::euler::euler_word::Error>(),
            std::any::TypeId::of::<crate::euler_word::Error>()
        );
        assert_eq!(
            std::any::TypeId::of::<crate::cert::euler::ledger_step::Error>(),
            std::any::TypeId::of::<crate::ledger_step::Error>()
        );
    }

    #[cfg(feature = "cert-fracture")]
    #[test]
    fn cert_fracture_namespace_matches_top_level_modules() {
        assert_eq!(
            std::any::TypeId::of::<crate::cert::fracture::collective_fracture::ReplayError>(),
            std::any::TypeId::of::<crate::collective_fracture::ReplayError>()
        );
        assert_eq!(
            std::any::TypeId::of::<crate::cert::fracture::fracture_load_interval::Error>(),
            std::any::TypeId::of::<crate::fracture_load_interval::Error>()
        );
    }

    #[cfg(feature = "cert-circuit")]
    #[test]
    fn cert_circuit_namespace_matches_root_reexports() {
        assert_eq!(
            std::any::TypeId::of::<crate::cert::circuit::VerifiedResistancePatch>(),
            std::any::TypeId::of::<crate::VerifiedResistancePatch>()
        );
        assert_eq!(
            std::any::TypeId::of::<crate::cert::circuit::CapacitorContactEvent>(),
            std::any::TypeId::of::<crate::CapacitorContactEvent>()
        );
        assert_eq!(
            std::any::TypeId::of::<crate::cert::circuit::TwoBathFrame>(),
            std::any::TypeId::of::<crate::TwoBathFrame>()
        );
    }
}
