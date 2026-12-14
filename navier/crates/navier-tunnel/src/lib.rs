//! Steady, incompressible potential flow through a stationary voxel tunnel.
//!
//! The inlet specifies uniform velocity in +X. The outlet specifies a constant
//! velocity potential. Solid and lateral boundary faces have no normal flow.
//! The model is inviscid and irrotational and does not predict viscous drag,
//! separation, turbulence or propeller wash.

mod corridor;
mod domain;
mod first_event;
mod flow;
mod grid;
mod grounded_potential;
mod integrated_first_event;
mod probe;
mod residual_sign;
mod solver;
mod stationary_face_limits;
mod zero_normal_face;

pub use corridor::{Corridor, CorridorError, certify_corridor};
pub use domain::Domain;
pub use first_event::{
    AxisBounds, FirstEventInput, FirstEventRefusal, FirstFinishClass, check_first_event,
};
pub use flow::{Diagnostics, Flow};
pub use grid::{Face, Grid, MAX_CELLS};
pub use grounded_potential::{
    GroundedFace, GroundedFaceTrace, GroundedNumerator, GroundedPotential, GroundedPotentialError,
    GroundedPotentialWitness, GroundedSignedNumerator, GroundedVoxel, replay_grounded_potential,
};
pub use integrated_first_event::{
    IntegratedAxisBounds, IntegratedFirstEventInput, check_integrated_first_event,
};
pub use probe::{
    EdgeJunctionCertificate, EdgeJunctionContact, EdgeJunctionError, EdgeJunctionNormal,
    EdgeJunctionSector, FIRST_GATE_LENGTH_DENOMINATOR, FirstGateCell, FirstGateCertificate,
    FirstGateEpisode, FirstGateField, FirstGateRefusal, FirstGateRequest, FirstGateTransfer,
    FirstGateTransferError, GateDecision, GateFinishBounds, Probe, ProbeConfig, ProbeError,
    ProbeObservation, ProbeOutcome, ProbeTerminal, TransferFailure, TransferGuard, TransferHold,
    TransferPanel, TransferPath, TransferSide, TransferTraceCell, TransferWindow, TransferWork,
    certify_edge_junction, certify_first_gate_transfer,
};
pub use residual_sign::{
    GroundedFaceSign, GroundedFaceSignError, GroundedFaceSignWitness, certify_grounded_face_sign,
};
pub use solver::{SolverOptions, solve};
pub use stationary_face_limits::{
    MAX_STATIONARY_FACE_PANELS, StationaryFaceFamily, StationaryFaceLimitError,
    StationaryFaceLimitLabel, StationaryFacePanel, StationaryFacePanelDurations,
    StationaryFacePolynomial, StationaryFaceSchedule, certify_stationary_face_family,
};
pub use zero_normal_face::{
    ZERO_NORMAL_FACE_DENOMINATOR, ZeroNormalFaceClock, ZeroNormalFaceInput, ZeroNormalFaceMode,
    ZeroNormalFacePatch, ZeroNormalFaceRefusal, ZeroNormalFaceVerdict, check_zero_normal_face,
};

mod local_velocity;
mod local_velocity_interval;

pub use local_velocity::{
    LocalVelocityBasisCurrent, LocalVelocityCandidate, LocalVelocityError, LocalVelocityImpedance,
    LocalVelocityImpedanceError, LocalVelocityPrimal, LocalVelocityTrace, LocalVelocityTree,
    VelocityComponent, certify_local_velocity, certify_local_velocity_difference,
};
pub use local_velocity_interval::{LOCAL_VELOCITY_SCALE, LocalVelocityBounds};

use core::fmt;

/// An inadmissible setup or a solve that did not meet its convergence criteria.
#[derive(Debug, Clone, PartialEq)]
pub enum Error {
    InvalidGrid,
    TooManyCells,
    WrongMaskLength {
        expected: usize,
        actual: usize,
    },
    BlockedOpening,
    DisconnectedInlet,
    InvalidInletSpeed,
    InvalidSolverOptions,
    UnrepresentableFlow,
    SolverBreakdown,
    IterationLimit {
        iterations: usize,
        max_normalized_cell_flux_imbalance: f64,
        relative_flux_imbalance: f64,
    },
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvalidGrid => write!(f, "grid dimensions or coordinates are invalid"),
            Self::TooManyCells => write!(f, "the grid exceeds the limit of {MAX_CELLS} cells"),
            Self::WrongMaskLength { expected, actual } => {
                write!(
                    f,
                    "expected {expected} occupancy entries, received {actual}"
                )
            }
            Self::BlockedOpening => write!(f, "the inlet and outlet must be fully open"),
            Self::DisconnectedInlet => write!(f, "no fluid path connects the inlet to the outlet"),
            Self::InvalidInletSpeed => write!(f, "the inlet speed must be finite and positive"),
            Self::InvalidSolverOptions => {
                write!(f, "invalid convergence tolerance or iteration limit")
            }
            Self::UnrepresentableFlow => write!(f, "the flow exceeds the representable SI range"),
            Self::SolverBreakdown => write!(f, "conjugate gradients broke down before convergence"),
            Self::IterationLimit {
                iterations,
                max_normalized_cell_flux_imbalance,
                relative_flux_imbalance,
            } => write!(
                f,
                "after {iterations} iterations, the maximum normalized cell imbalance +                 was {max_normalized_cell_flux_imbalance:e} and the relative tunnel imbalance +                 was {relative_flux_imbalance:e}"
            ),
        }
    }
}

impl std::error::Error for Error {}
