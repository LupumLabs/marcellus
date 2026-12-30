//! Runnable periodic staggered Constrained-Transport Hall-MHD runtime.
//!
//! This module implements a `'static`, allocation-reusing Hall and resistive
//! constrained-transport (CT) induction engine on a 3D periodic rectangular
//! mesh. It uses the same staggered, skew-symmetric Hall EMF discretization as
//! the integer helicity checker available with the `cert` feature.
//! This floating-point implementation is not itself verified. A committed step
//! meets the Faraday, divergence and energy limits in [`HallCtLimits`].
//!
//! Ownership and resource boundaries follow the shared prepare / commit /
//! cancel pattern:
//! - [`HallCtSpec`] is declarative, validated input data compiled into an
//!   immutable `Arc<`[`HallCtModel`]`>`.
//! - [`HallCtState`] is `'static` and owns an immutable `Arc<`[`HallCtModel`]`>`
//!   for Bevy CAD integration, agentic sweeps, and RL episodes.
//! - [`HallCtWorkspace`] owns all nonlinear solver scratch buffers so inner
//!   iterations perform zero heap allocations.
//! - [`HallCtState::prepare`] produces a [`PreparedHallStep`] that installs
//!   atomically on [`PreparedHallStep::commit`] and rolls back cleanly on
//!   drop while retaining billed [`HallCtBudget`] credits.
//!
//! ## Staggered grid layout
//!
//! Cells are indexed in x-fastest order `site = x + nx * (y + ny * z)` with
//! periodic wrapping modulo `[nx, ny, nz]`. At cell `q = [x, y, z]`:
//! - Face flux `flux[site][a]` sits on the lower `a`-normal face of cell `q`,
//!   oriented along `+e_a` (so `div(B)[q] = sum_a (b[q + e_a, a] - b[q, a])`).
//! - Edge EMF `external_emf[site][a]` sits on the `a`-edge along the two lower
//!   transverse faces of cell `q`, oriented along `+e_a`.

use std::sync::{
    Arc,
    atomic::{AtomicBool, Ordering},
};

mod arith;
pub mod certify;
pub mod coupled;
mod diagnostics;
mod energy_replay;
pub mod fluid_tangent;
mod fourier;
mod operator;
mod solver;
mod spec;
mod spectrum;

#[cfg(test)]
mod tests;

#[cfg(any(test, feature = "rlvr"))]
pub(crate) use diagnostics::fluctuation_band_distance;
#[cfg(feature = "rlvr")]
pub(crate) use diagnostics::max_current_density_upper;
pub use diagnostics::{
    HallCtCheckpoint, HallCtDiagnostics, HallCtEvaluation, HallCtFieldView, HallCtSnapshot,
};
pub(crate) use diagnostics::{
    average_pair_exact, cell_centered_current_for_flux, cell_magnetic_for_flux,
};
pub use solver::{
    HallCtLimits, HallCtReceipt, HallCtState, HallCtWorkspace, MAX_ANDERSON_DEPTH,
    MAX_KRYLOV_DIMENSION, PreparedHallStep,
};
pub use spec::{HallCtControl, HallCtGridLimits, HallCtModel, HallCtSpec};
pub use spectrum::{HallCtMode, HallCtSpectrum};

/// Cooperative cancellation token shared across stepping and background workers.
#[derive(Clone, Debug, Default)]
pub struct CancelToken {
    cancelled: Arc<AtomicBool>,
}

impl CancelToken {
    /// Create an active, uncancelled token.
    pub fn new() -> Self {
        Self::default()
    }
    /// Signal cancellation to any holder sharing this token.
    pub fn cancel(&self) {
        self.cancelled.store(true, Ordering::Release);
    }
    /// Return `true` once [`Self::cancel`] has been called.
    pub fn is_cancelled(&self) -> bool {
        self.cancelled.load(Ordering::Acquire)
    }
}

/// Logical operation credits and optional cooperative cancellation for Hall-CT stepping.
#[derive(Clone, Debug)]
pub struct HallCtBudget {
    remaining: u64,
    spent: u64,
    cancellation: Option<CancelToken>,
}

impl HallCtBudget {
    /// Admit at most `operations` logical cell-pass operations.
    pub const fn new(operations: u64) -> Self {
        Self {
            remaining: operations,
            spent: 0,
            cancellation: None,
        }
    }
    /// Create a budget paired with a shared cooperative [`CancelToken`].
    pub const fn with_cancellation(operations: u64, cancellation: CancelToken) -> Self {
        Self {
            remaining: operations,
            spent: 0,
            cancellation: Some(cancellation),
        }
    }
    /// Remaining logical operation credits.
    pub const fn remaining(&self) -> u64 {
        self.remaining
    }
    /// Total logical operation credits billed across accepted and refused attempts.
    pub const fn spent(&self) -> u64 {
        self.spent
    }
    pub(crate) fn check_cancellation(&self) -> Result<(), HallCtError> {
        if self
            .cancellation
            .as_ref()
            .is_some_and(CancelToken::is_cancelled)
        {
            return Err(HallCtError::Cancelled);
        }
        Ok(())
    }
    pub(crate) fn charge(&mut self, operations: u64) -> Result<(), HallCtError> {
        self.check_cancellation()?;
        if self.remaining < operations {
            return Err(HallCtError::BudgetExhausted {
                requested: operations,
                remaining: self.remaining,
            });
        }
        self.remaining -= operations;
        self.spent = self.spent.saturating_add(operations);
        Ok(())
    }
}

/// Stage where nonfinite floating-point arithmetic occurred.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum HallCtStage {
    /// Model material or geometry parameters.
    Model,
    /// Input state or external control values.
    Input,
    /// Discrete EMF, Faraday curl, or derived field and diagnostic evaluation.
    Operator,
    /// Nonlinear implicit midpoint update.
    Solver,
    /// Magnetic energy or dissipation accounting.
    Energy,
}

/// Refusal to build a Hall-CT model, admit a state, or advance a step.
#[derive(Debug, thiserror::Error)]
#[non_exhaustive]
pub enum HallCtError {
    /// An axis extent was zero.
    #[error("periodic axis {axis} must have positive extent")]
    EmptyAxis {
        /// Zero-based axis index (0 = x, 1 = y, 2 = z).
        axis: usize,
    },
    /// The product of grid extents overflowed `usize`.
    #[error("grid site count overflowed")]
    SiteCountOverflow,
    /// The grid site count exceeded the configured cap.
    #[error("grid site count {count} exceeds limit {limit}")]
    SiteLimit {
        /// Requested total sites.
        count: usize,
        /// Caller limit.
        limit: usize,
    },
    /// Cell lengths, squared lengths, and cell volume must be finite and strictly positive.
    #[error("cell lengths, squared lengths, and cell volume must be finite and strictly positive")]
    InvalidSpacing,
    /// Resistivity must be finite and nonnegative.
    #[error("resistivity must be finite and nonnegative")]
    InvalidResistivity,
    /// Hall coefficient table length did not match the grid site count.
    #[error("expected {expected} Hall coefficients, received {actual}")]
    HallCoefficientShape {
        /// Grid site count.
        expected: usize,
        /// Supplied count.
        actual: usize,
    },
    /// Dense field length did not match the grid site count.
    #[error("expected {expected} field rows, received {actual}")]
    FieldShape {
        /// Grid site count.
        expected: usize,
        /// Supplied count.
        actual: usize,
    },
    /// Workspace belonged to a different model geometry.
    #[error("model geometry mismatch: expected {expected:?}, received {actual:?}")]
    ModelMismatch {
        /// Expected grid extents.
        expected: [usize; 3],
        /// Supplied grid extents.
        actual: [usize; 3],
    },
    /// Checkpoint or snapshot belonged to a different compiled model specification.
    #[error("checkpoint or snapshot model parameters do not match the installed model")]
    CheckpointModelMismatch,
    /// Timestep or time sum was nonpositive, nonfinite, did not advance time, or the step counter reached `u64::MAX`.
    #[error("invalid timestep, non-advancing endpoint time, or exhausted step counter")]
    InvalidTimestep,
    /// Solver or acceptance limits were invalid.
    #[error("invalid solver or acceptance limits")]
    InvalidLimits,
    /// Storage allocation failed.
    #[error("Hall-CT allocation failed")]
    Allocation,
    /// Nonfinite floating-point value encountered.
    #[error("nonfinite floating-point value during {0:?}")]
    NonFinite(HallCtStage),
    /// Measured discrete magnetic divergence exceeded its limit.
    #[error("magnetic divergence {actual} Wb exceeds limit {limit} Wb")]
    DivergenceExceeded {
        /// Measured maximum absolute cell flux divergence in Wb.
        actual: f64,
        /// Allowed bound in Wb.
        limit: f64,
    },
    /// Implicit midpoint iteration did not reach the Faraday residual tolerance.
    #[error(
        "midpoint solve did not converge after {iterations} iterations (max Faraday residual {residual} Wb)"
    )]
    DidNotConverge {
        /// Iterations performed.
        iterations: u32,
        /// Final maximum absolute Faraday residual in Wb.
        residual: f64,
    },
    /// Discrete magnetic energy balance defect exceeded its tolerance.
    #[error("magnetic energy balance defect {defect} exceeds limit {limit}")]
    EnergyBalanceExceeded {
        /// Absolute discrete energy balance defect.
        defect: f64,
        /// Allowed bound.
        limit: f64,
    },
    /// Cooperative cancellation was signalled.
    #[error("Hall-CT step cancelled")]
    Cancelled,
    /// Logical operation budget did not cover the next charge.
    #[error("Hall-CT budget exhausted: requested {requested}, remaining {remaining}")]
    BudgetExhausted {
        /// Credits required for the next phase.
        requested: u64,
        /// Credits remaining.
        remaining: u64,
    },
}

pub(crate) fn try_vec_filled<T: Clone>(len: usize, value: T) -> Result<Vec<T>, HallCtError> {
    let mut out = Vec::new();
    out.try_reserve_exact(len)
        .map_err(|_| HallCtError::Allocation)?;
    out.resize(len, value);
    Ok(out)
}

pub(crate) fn check_finite(value: f64, stage: HallCtStage) -> Result<f64, HallCtError> {
    if value.is_finite() {
        Ok(value)
    } else {
        Err(HallCtError::NonFinite(stage))
    }
}
