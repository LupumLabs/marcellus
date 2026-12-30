#![doc = include_str!("../README.md")]
#![no_std]
#![forbid(unsafe_code)]

extern crate alloc;

mod grid;
mod projection;
pub mod staggered;

pub use grid::{Axis, Boundary, Face, Grid2, GridError, GridLimits};
pub use projection::{
    CellDivergence, CertifiedGradientDefect, FaceGradient, FaceVelocity, GradientDefectClaim,
    GradientDefectError, GradientDefectWitness, GradientWalkStep, PreparedProjection,
    PressurePotential, Projection2, ProjectionBudget, ProjectionError, ProjectionLimits,
    ProjectionOutcome, ProjectionReceipt, ProjectionStage,
};
