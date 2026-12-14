//! Centered nonlinear channel flow with fully lagged, measured BE/Radau stages.
//! Observed residual halving is not a contraction, existence or uniqueness proof.
use super::advection_layout::CenteredBoundary3;
use super::*;

mod accuracy;

pub use accuracy::{
    AccuracyRowBudget3, CompleteStageMomentumSquares3, StageMomentumSquares3,
    StageMomentumSquares3Error, StageMomentumSquares3Outcome,
};

mod flux;
mod measure;
mod refine;
mod step;
#[cfg(test)]
mod tests;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ChannelTransportQuantity3 {
    DivergenceInheritance,
    DivergenceWork,
    ConvectionPairing,
    CutBalance,
    ResidualRounding,
}

#[derive(Debug, thiserror::Error)]
pub enum ChannelTransportError3 {
    #[error(transparent)]
    Flow(#[from] ChannelError3),
    #[error("invalid centered channel limits or iteration count")]
    Limits,
    #[error("centered topology contact failed at face {face}, {direction:?}, forward={forward}")]
    Topology {
        face: usize,
        direction: Axis3,
        forward: bool,
    },
    #[error(
        "exact outgoing CFL at iteration {iteration}, stage {stage:?}, face {face} exceeds {limit}; readout {reading}"
    )]
    Cfl {
        iteration: usize,
        stage: Option<usize>,
        face: usize,
        limit: f64,
        reading: f64,
    },
    #[error("exact CFL row refused: {0}")]
    ExactCfl(#[from] crate::reference::triple::Error),
    #[error("centered channel stage {stage:?} measured {quantity:?}={actual}, limit {limit}")]
    Diagnostic {
        stage: Option<usize>,
        quantity: ChannelTransportQuantity3,
        actual: f64,
        limit: f64,
    },
    #[error("nonlinear residual did not halve at iteration {iteration}: {previous} -> {actual}")]
    Noncontraction {
        iteration: usize,
        previous: f64,
        actual: f64,
    },
    #[error("centered channel exhausted {iterations} iterations at residual {residual}")]
    Iterations { iterations: usize, residual: f64 },
}
type Error = ChannelTransportError3;

#[derive(Debug, Clone, Copy)]
pub struct ChannelTransportLimits3 {
    /// The existing physical units apply; momentum/work gates inspect the full
    /// original nonlinear equations, not the lagged effective force.
    pub flow: ChannelLimits3,
    pub max_iterations: usize,
    /// Exact stored-word guard in (0,1/4], not an implicit stability theorem.
    pub outgoing_cfl: f64,
    pub divergence_inheritance: f64,
    pub absolute_divergence_work: f64,
    /// Work identity discrepancy in m^5/s^2 per density.
    pub convection_pairing: f64,
    /// Rate discrepancy V sum(C)+sum(cut reactions), not a cut magnitude cap.
    pub cut_balance: f64,
    /// Difference of unscaled and H-scaled acceleration residual evaluations.
    pub residual_rounding: f64,
}
impl ChannelTransportLimits3 {
    fn validate(self) -> Result<(), Error> {
        self.flow.validate()?;
        if !(1..=12).contains(&self.max_iterations)
            || !self.outgoing_cfl.is_finite()
            || self.outgoing_cfl <= 0.0
            || self.outgoing_cfl > 0.25
            || ![
                self.divergence_inheritance,
                self.absolute_divergence_work,
                self.convection_pairing,
                self.cut_balance,
                self.residual_rounding,
            ]
            .into_iter()
            .all(|x| x.is_finite() && x >= 0.0)
        {
            return Err(Error::Limits);
        }
        Ok(())
    }
}

#[derive(Debug, Clone, Copy)]
pub struct ChannelTransportCost3 {
    pub worst_case_operations: u64,
    pub minimum_workspace_values: usize,
}

#[derive(Debug, Clone, Copy, Default)]
pub struct ChannelTransportStageWork3 {
    /// Original-force, full-residual, pressure and viscous measurements.
    pub flow: ChannelStageWork3,
    pub divergence_work: f64,
    pub absolute_divergence_work: f64,
    /// Direct dt*b*V sum(u*C), independently compared with divergence work.
    pub convection_work: f64,
    pub convection_pairing_defect: f64,
    /// Signed RHS reactions on the represented normal half-cell cuts, lower
    /// then upper. These are not physical wall traction or wall advective flux.
    pub cut_reaction: [[f64; 3]; 2],
    pub absolute_cut_reaction: [[f64; 3]; 2],
    pub absolute_wall_momentum: [[f64; 3]; 2],
    pub cut_balance: [f64; 3],
}

#[derive(Debug, Clone, Copy, Default)]
pub struct ChannelTransportWork3 {
    pub old_energy: f64,
    pub energy: f64,
    pub temporal_loss: f64,
    pub interior_loss: f64,
    pub wall_loss: f64,
    pub divergence_work: f64,
    pub absolute_divergence_work: f64,
    pub convection_work: f64,
    pub convection_pairing_defect: f64,
    pub external_work: f64,
    pub absolute_external_work: f64,
    pub residual_work: f64,
    pub absolute_residual_work: f64,
    pub pressure_work: f64,
    pub absolute_pressure_work: f64,
    pub cut_impulse: [[f64; 3]; 2],
    pub absolute_cut_impulse: [[f64; 3]; 2],
    /// Includes both viscous walls and the distinct represented cut reactions.
    pub momentum_defect: [f64; 3],
    /// E-Eold+temporal+interior+wall+divergence-external-residual-pressure.
    pub defect: f64,
}

#[derive(Debug)]
pub struct ChannelTransportStageDiagnostics3 {
    flow: ChannelStageDiagnostics3,
    pub work: ChannelTransportStageWork3,
    pub divergence_inheritance: f64,
    pub residual_rounding: f64,
}
impl ChannelTransportStageDiagnostics3 {
    /// Residuals in this flow record are the full nonlinear residuals.
    pub fn flow(&self) -> &ChannelStageDiagnostics3 {
        &self.flow
    }
    pub fn momentum_residual(&self) -> &[f64] {
        self.flow.momentum_residual()
    }
    pub fn divergence(&self) -> &[f64] {
        self.flow.divergence()
    }
    pub fn maximum_momentum(&self) -> f64 {
        self.flow.maximum_momentum()
    }
    pub fn maximum_divergence(&self) -> f64 {
        self.flow.maximum_divergence()
    }
}
#[derive(Debug)]
pub struct ChannelTransportDiagnostics3 {
    stages: Vec<ChannelTransportStageDiagnostics3>,
    pub source_divergence: f64,
    pub work: ChannelTransportWork3,
}
impl ChannelTransportDiagnostics3 {
    pub fn stages(&self) -> &[ChannelTransportStageDiagnostics3] {
        &self.stages
    }
    fn residual(&self) -> f64 {
        self.stages
            .iter()
            .fold(0.0_f64, |v, s| v.max(s.maximum_momentum()))
    }
}

#[derive(Debug, Clone, Copy)]
pub struct ChannelTransportIteration3 {
    pub iteration: usize,
    /// BE uses entry zero, Radau first/endpoint use both entries.
    pub residual: [f64; 2],
    pub outgoing_cfl: [f64; 2],
    pub operations: u64,
}

/// One correction of a lagged coupled solve, at the same physical stage times.
#[derive(Debug, Clone, Copy, Default)]
pub struct ChannelTransportRefinement3 {
    pub iteration: usize,
    pub original_before: [f64; 2],
    pub original_after: [f64; 2],
    pub linear_before: [f64; 2],
    pub linear_after: [f64; 2],
    pub divergence_before: [f64; 2],
    pub divergence_after: [f64; 2],
    /// Signed transformed continuity RHS sum, real then imaginary.
    pub compatibility_sum: [[f64; 2]; 2],
    pub compatibility_first_row: [[f64; 2]; 2],
    pub compatibility_adjustment: [[f64; 2]; 2],
    pub inverse_horizontal_normalization: f64,
    pub outgoing_cfl: [f64; 2],
    pub operations: u64,
    pub workspace_values: usize,
}

#[derive(Debug)]
pub struct ChannelTransportReceipt3<'a> {
    forcing: ChannelForcing3<'a>,
    intermediate: Option<ChannelPair3<'a>>,
    timestep: f64,
    times: ChannelTimes3,
    limits: ChannelTransportLimits3,
    cost: ChannelTransportCost3,
    initial_residual: f64,
    source_cfl: f64,
    iterations: Vec<ChannelTransportIteration3>,
    refinement: Option<ChannelTransportRefinement3>,
    diagnostics: ChannelTransportDiagnostics3,
    operations: u64,
    workspace_values: usize,
}
impl<'a> ChannelTransportReceipt3<'a> {
    pub fn forcing(&self) -> &ChannelForcing3<'a> {
        &self.forcing
    }
    pub fn intermediate(&self) -> Option<&ChannelPair3<'a>> {
        self.intermediate.as_ref()
    }
    pub fn timestep(&self) -> f64 {
        self.timestep
    }
    pub fn times(&self) -> ChannelTimes3 {
        self.times
    }
    pub fn limits(&self) -> ChannelTransportLimits3 {
        self.limits
    }
    pub fn cost(&self) -> ChannelTransportCost3 {
        self.cost
    }
    pub fn initial_residual(&self) -> f64 {
        self.initial_residual
    }
    pub fn source_cfl(&self) -> f64 {
        self.source_cfl
    }
    pub fn iterations(&self) -> &[ChannelTransportIteration3] {
        &self.iterations
    }
    pub fn refinement(&self) -> Option<&ChannelTransportRefinement3> {
        self.refinement.as_ref()
    }
    pub fn diagnostics(&self) -> &ChannelTransportDiagnostics3 {
        &self.diagnostics
    }
    pub fn operations(&self) -> u64 {
        self.operations
    }
    pub fn workspace_values(&self) -> usize {
        self.workspace_values
    }
}

/// One final install; live borrows of this preparation or receipt prevent it.
/// ```compile_fail,E0505
/// use navier::cartesian::PreparedChannelTransport3;
/// fn borrowed<'s,'a>(p: PreparedChannelTransport3<'s,'a>) {
///     let diagnostics=p.receipt().diagnostics();
///     let _=p.commit();
///     let _=diagnostics.stages();
/// }
/// ```
#[derive(Debug)]
#[must_use = "dropping preserves the complete source and history; work remains spent"]
pub struct PreparedChannelTransport3<'s, 'a> {
    state: &'s mut ChannelState3<'a>,
    candidate: ChannelFrame3<'a>,
    receipt: ChannelTransportReceipt3<'a>,
}
impl<'a> PreparedChannelTransport3<'_, 'a> {
    pub fn source(&self) -> &ChannelFrame3<'a> {
        &self.state.current
    }
    pub fn candidate(&self) -> &ChannelFrame3<'a> {
        &self.candidate
    }
    pub fn receipt(&self) -> &ChannelTransportReceipt3<'a> {
        &self.receipt
    }
    pub fn commit(self) -> ChannelTransportOutcome3<'a> {
        let old = std::mem::replace(&mut self.state.current, self.candidate);
        let retired = self.state.previous.replace(old);
        ChannelTransportOutcome3 {
            receipt: self.receipt,
            retired,
        }
    }
}
#[derive(Debug)]
pub struct ChannelTransportOutcome3<'a> {
    pub receipt: ChannelTransportReceipt3<'a>,
    pub retired: Option<ChannelFrame3<'a>>,
}

fn check(
    stage: Option<usize>,
    quantity: ChannelTransportQuantity3,
    actual: f64,
    limit: f64,
) -> Result<(), Error> {
    if !actual.is_finite() || actual.abs() > limit {
        Err(Error::Diagnostic {
            stage,
            quantity,
            actual,
            limit,
        })
    } else {
        Ok(())
    }
}
