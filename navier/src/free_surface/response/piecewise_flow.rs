//! Numerical T9 Galerkin flow under prescribed exterior traction.
//!
//! This additive solver proposes a reference curve and retains its actual words.
//! Matrix solves, balances and field readouts are approximate; none supplies an
//! exact residual, continuum error bound or source-derived qualification.

use super::{Budget, BudgetCoreFailure, Loads, MODES, Parameters, Phase, Traction, WAVES};

mod basis;
mod linalg;
mod measure;
mod operator;
mod query;
mod step;
mod words;

pub mod charge;

pub use measure::{PiecewiseDiagnostics, PiecewiseEnergy, PiecewiseWork};
pub use operator::{PiecewiseModeMatrices, PiecewiseOperator, PiecewiseRadauPlan};
pub use query::{PiecewiseFieldReadout, PiecewiseReadout};
pub use step::drift;
pub use words::{PiecewiseCellWordsV1, PiecewiseModeWords};

pub const T9_ELEMENTS: usize = 9;
pub const T9_DEGREE: usize = 6;
pub const T9_BUBBLES: usize = T9_DEGREE - 1;
pub const T9_DOF: usize = T9_ELEMENTS * T9_DEGREE;
pub const T9_SYSTEM: usize = 2 * (T9_DOF + 1);

/// Conservative scalar source credits, independent of coefficient zeros.
/// These count arithmetic/inspection batches, not instructions or wall time.
pub const PIECEWISE_FLOW_OPERATOR_WORK: u64 = 1 << 27;
pub const PIECEWISE_FLOW_PLAN_WORK: u64 = 1 << 27;
pub const PIECEWISE_FLOW_STEP_WORK: u64 = 1 << 24;

/// Source scalar-storage allowance covering operator, cached plan, setup and
/// measurement temporaries. Matrices use bounded heap buffers. This does not
/// bound allocator metadata, compiler stack or process RSS.
pub const PIECEWISE_FLOW_WORKSPACE_VALUES: usize = 1 << 18;

/// Exact identity of the sole admitted depth representation. Coordinates are
/// normalized Q32 nodes; this descriptor contains no rounded physical depths.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DepthDescriptorV1;

impl DepthDescriptorV1 {
    pub const VERSION: u8 = 1;
    pub const DEGREE: usize = T9_DEGREE;
    /// Basis v1: free nodes 1..9, then element-major bubbles j=1..5,
    /// `integral_0^s P_j(2t-1) dt`. The bottom nodal value is implicit +0.
    pub const BASIS: &'static str = "shared-nodes-integrated-shifted-legendre-v1";
    pub const NODES_Q32: [u64; T9_ELEMENTS + 1] = [
        0,
        1 << 20,
        1 << 22,
        1 << 24,
        1 << 26,
        (1 << 32) - (1 << 26),
        (1 << 32) - (1 << 24),
        (1 << 32) - (1 << 22),
        (1 << 32) - (1 << 20),
        1 << 32,
    ];
}

/// Shared-node V=W' and B coordinates in the descriptor's order, plus eta.
/// V,W are in m/s, B in m^2/s and eta in m. W is the primitive of V,
/// with inherited constants rather than independently rounded coefficients.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct PiecewiseModeCoefficients {
    pub poloidal: [Phase; T9_DOF],
    pub transverse: [Phase; T9_DOF],
    pub height: Phase,
}

impl PiecewiseModeCoefficients {
    pub const ZERO: Self = Self {
        poloidal: [[0.0; 2]; T9_DOF],
        transverse: [[0.0; 2]; T9_DOF],
        height: [0.0; 2],
    };
}

pub type PiecewiseCoefficients = [PiecewiseModeCoefficients; MODES];

#[derive(Clone, Debug, PartialEq, thiserror::Error)]
pub enum PiecewiseFlowError {
    #[error("unsafe numerical range in {0}; original parameters are unchanged")]
    Range(&'static str),
    #[error("nonfinite coefficient or load")]
    Coefficient,
    #[error("piecewise flow belongs to another operator or plan")]
    Owner,
    #[error("invalid time, duration mismatch, or exhausted step counter")]
    Time,
    #[error("invalid piecewise numerical limits")]
    Limits,
    #[error("piecewise workspace needs {required} scalar slots; limit is {limit}")]
    Storage { required: usize, limit: usize },
    #[error("piecewise work budget exhausted")]
    Budget,
    #[error("piecewise preparation cancelled")]
    Cancelled,
    #[error("nonpositive or nonfinite pivot {index} in {block}")]
    Pivot { block: &'static str, index: usize },
    #[error("measured {quantity}={value} exceeds numerical limit {limit}")]
    Diagnostic {
        quantity: &'static str,
        value: f64,
        limit: f64,
    },
    #[error("query needs an admitted mode, phase, element and local coordinate")]
    Query,
}

#[derive(Clone, Copy, Debug)]
pub struct PiecewiseFlowLimits {
    pub workspace_values: usize,
    pub relative_stage_residual: f64,
    pub relative_work_balance: f64,
}

impl Default for PiecewiseFlowLimits {
    fn default() -> Self {
        Self {
            workspace_values: PIECEWISE_FLOW_WORKSPACE_VALUES,
            relative_stage_residual: 1e-9,
            relative_work_balance: 1e-9,
        }
    }
}

fn validate_limits(limits: PiecewiseFlowLimits) -> Result<(), PiecewiseFlowError> {
    if limits.workspace_values < PIECEWISE_FLOW_WORKSPACE_VALUES {
        return Err(PiecewiseFlowError::Storage {
            required: PIECEWISE_FLOW_WORKSPACE_VALUES,
            limit: limits.workspace_values,
        });
    }
    if ![limits.relative_stage_residual, limits.relative_work_balance]
        .into_iter()
        .all(|v| v.is_finite() && v >= 0.0)
    {
        return Err(PiecewiseFlowError::Limits);
    }
    Ok(())
}

fn charge(budget: &mut Budget, work: u64) -> Result<(), PiecewiseFlowError> {
    match budget.charge_core(work) {
        Ok(()) => Ok(()),
        Err(BudgetCoreFailure::Work) => Err(PiecewiseFlowError::Budget),
        Err(BudgetCoreFailure::Cancelled) => Err(PiecewiseFlowError::Cancelled),
    }
}

fn finite(value: f64, context: &'static str) -> Result<f64, PiecewiseFlowError> {
    if value.is_finite() {
        Ok(value)
    } else {
        Err(PiecewiseFlowError::Range(context))
    }
}

fn positive(value: f64, context: &'static str) -> Result<f64, PiecewiseFlowError> {
    if value.is_finite() && value > 0.0 {
        Ok(value)
    } else {
        Err(PiecewiseFlowError::Range(context))
    }
}

fn validate_values(values: &PiecewiseCoefficients) -> Result<(), PiecewiseFlowError> {
    for mode in values {
        if !mode
            .poloidal
            .iter()
            .chain(&mode.transverse)
            .flatten()
            .chain(&mode.height)
            .all(|v| v.is_finite())
        {
            return Err(PiecewiseFlowError::Coefficient);
        }
    }
    Ok(())
}

fn validate_loads(loads: &Loads) -> Result<(), PiecewiseFlowError> {
    super::validate_loads(loads).map_err(|_| PiecewiseFlowError::Coefficient)
}

#[derive(Debug)]
pub struct PiecewiseState<'o> {
    operator: &'o PiecewiseOperator,
    values: PiecewiseCoefficients,
    time: f64,
    steps: u64,
}

impl<'o> PiecewiseState<'o> {
    pub const fn operator(&self) -> &'o PiecewiseOperator {
        self.operator
    }
    pub const fn values(&self) -> &PiecewiseCoefficients {
        &self.values
    }
    pub const fn time(&self) -> f64 {
        self.time
    }
    pub const fn steps(&self) -> u64 {
        self.steps
    }
}

/// Original endpoint words define the exact affine traction on theta in `[0,1]`.
/// Floating stage evaluations are retained separately in the receipt.
#[derive(Debug)]
pub struct PiecewiseTractionCell<'o> {
    operator: &'o PiecewiseOperator,
    start: f64,
    duration: f64,
    start_load: Loads,
    end_load: Loads,
}

impl PiecewiseTractionCell<'_> {
    pub const fn start(&self) -> f64 {
        self.start
    }
    pub const fn duration(&self) -> f64 {
        self.duration
    }
    pub const fn start_load(&self) -> &Loads {
        &self.start_load
    }
    pub const fn end_load(&self) -> &Loads {
        &self.end_load
    }
    /// Approximate evaluation of the affine endpoint history.
    pub fn at(&self, theta: f64) -> Result<Loads, PiecewiseFlowError> {
        if !theta.is_finite() || !(0.0..=1.0).contains(&theta) {
            return Err(PiecewiseFlowError::Time);
        }
        let mut loads = [Traction::ZERO; MODES];
        for (m, load) in loads.iter_mut().enumerate() {
            for p in 0..2 {
                load.normal[p] = (1.0 - theta) * self.start_load[m].normal[p]
                    + theta * self.end_load[m].normal[p];
                for j in 0..2 {
                    load.shear[j][p] = (1.0 - theta) * self.start_load[m].shear[j][p]
                        + theta * self.end_load[m].shear[j][p];
                }
            }
        }
        validate_loads(&loads)?;
        Ok(loads)
    }
}

/// Owned actual numerical source/stages/loads. This is a proposal receipt,
/// with no exact residual, pressure, error-radius or continuum privilege.
#[derive(Debug)]
pub struct PiecewiseReceipt<'o> {
    operator: &'o PiecewiseOperator,
    source: PiecewiseCoefficients,
    stages: [PiecewiseCoefficients; 2],
    start: f64,
    duration: f64,
    stage_times: [f64; 2],
    start_load: Loads,
    end_load: Loads,
    stage_loads: [Loads; 2],
    diagnostics: PiecewiseDiagnostics,
}

impl<'o> PiecewiseReceipt<'o> {
    pub const fn operator(&self) -> &'o PiecewiseOperator {
        self.operator
    }
    pub const fn source(&self) -> &PiecewiseCoefficients {
        &self.source
    }
    pub const fn stages(&self) -> &[PiecewiseCoefficients; 2] {
        &self.stages
    }
    pub const fn endpoint(&self) -> &PiecewiseCoefficients {
        &self.stages[1]
    }
    pub const fn start(&self) -> f64 {
        self.start
    }
    pub const fn duration(&self) -> f64 {
        self.duration
    }
    pub const fn stage_times(&self) -> &[f64; 2] {
        &self.stage_times
    }
    pub const fn start_load(&self) -> &Loads {
        &self.start_load
    }
    pub const fn end_load(&self) -> &Loads {
        &self.end_load
    }
    pub const fn stage_loads(&self) -> &[Loads; 2] {
        &self.stage_loads
    }
    pub const fn diagnostics(&self) -> &PiecewiseDiagnostics {
        &self.diagnostics
    }
}

/// Exclusive installation authority for these exact stored candidate words.
/// Dropping/cancelling leaves the source state and spent work unchanged.
///
/// ```compile_fail
/// use navier::free_surface::response::{Budget, piecewise_flow::*};
/// fn conflict<'o>(state: &mut PiecewiseState<'o>, plan: &PiecewiseRadauPlan<'o>,
///     cell: &PiecewiseTractionCell<'o>, budget: &mut Budget) {
///     let pending = state.prepare(plan, cell, PiecewiseFlowLimits::default(), budget).unwrap();
///     let _source = state.values();
///     pending.commit();
/// }
/// ```
#[derive(Debug)]
#[must_use = "commit installs the candidate; drop/cancel preserves the source"]
pub struct PiecewisePrepared<'s, 'o> {
    state: &'s mut PiecewiseState<'o>,
    receipt: PiecewiseReceipt<'o>,
}

impl<'o> PiecewisePrepared<'_, 'o> {
    pub const fn receipt(&self) -> &PiecewiseReceipt<'o> {
        &self.receipt
    }
    pub fn cancel(self) {}
    pub fn commit(self) -> PiecewiseReceipt<'o> {
        self.state.values = *self.receipt.endpoint();
        self.state.time = self.receipt.stage_times[1];
        self.state.steps += 1;
        self.receipt
    }
}
