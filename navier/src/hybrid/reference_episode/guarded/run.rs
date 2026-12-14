//! Finite borrowed batches over one retained guarded delay and its call fuel.

use super::{
    EpisodeError, GuardedAnalysisError, GuardedDelayProgress, GuardedEpisode, PendingGuardedDelay,
    PreparedGuardedDelay,
};
use crate::{
    hybrid::program::{Fuel, MAX_INSTRUCTIONS},
    reference::{
        rhs::AuditBudget as RhsBudget,
        transport::periodic::audit::{
            CellGuardBudget, EndpointBudget, EndpointLimit,
            polygon::{PolygonBudget, PolygonCaptureBudget, PolygonSlab},
        },
    },
};

/// A borrowed instruction; a returned continuation retains no batch source.
#[derive(Debug, Clone, Copy)]
pub enum GuardedRunInstruction<'p> {
    ReplaceAnalysis(&'p [PolygonSlab<'p>]),
    Resume,
}

fn copy_instructions<'p>(
    instructions: &'p [GuardedRunInstruction<'p>],
    count: usize,
) -> [GuardedRunInstruction<'p>; MAX_INSTRUCTIONS] {
    let mut admitted = [GuardedRunInstruction::Resume; MAX_INSTRUCTIONS];
    admitted[..count].copy_from_slice(instructions);
    admitted
}

#[derive(Debug, thiserror::Error)]
pub enum GuardedBeginError {
    #[error("guarded begin has no remaining call fuel")]
    FuelExhausted,
    #[error(transparent)]
    Episode(#[from] EpisodeError),
}

/// Returns the actual call fuel after a failed begin.
pub struct GuardedBeginRefusal {
    fuel: Fuel,
    error: GuardedBeginError,
}

impl GuardedBeginRefusal {
    pub fn error(&self) -> &GuardedBeginError {
        &self.error
    }
    pub fn remaining_fuel(&self) -> usize {
        self.fuel.remaining()
    }
    pub fn into_parts(self) -> (Fuel, GuardedBeginError) {
        (self.fuel, self.error)
    }
}

impl std::fmt::Debug for GuardedBeginRefusal {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("GuardedBeginRefusal")
            .field("fuel", &self.fuel)
            .field("error", &self.error)
            .finish()
    }
}

impl std::fmt::Display for GuardedBeginRefusal {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        std::fmt::Display::fmt(&self.error, f)
    }
}

impl std::error::Error for GuardedBeginRefusal {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        Some(&self.error)
    }
}

/// A stop index is local to this batch; a subsequent batch starts at zero.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum GuardedRunStop {
    BatchEnded,
    FuelExhausted { next: usize },
}

#[derive(Debug, thiserror::Error)]
pub enum GuardedRunError {
    #[error("guarded batch has {actual} instructions; maximum is {MAX_INSTRUCTIONS}")]
    Size { actual: usize },
    #[error("guarded analysis replacement at instruction {instruction} refused: {error}")]
    Analysis {
        instruction: usize,
        #[source]
        error: GuardedAnalysisError,
    },
}

/// Every outcome owns the original call fuel or its unspent remainder.
#[allow(clippy::large_enum_variant)] // Outcomes retain bounded custody inline.
pub enum GuardedRunOutcome<'a> {
    Ready {
        prepared: PreparedGuardedDelay<'a>,
        fuel: Fuel,
    },
    Pending {
        run: GuardedRun<'a>,
        stop: GuardedRunStop,
    },
    Refused {
        run: GuardedRun<'a>,
        error: GuardedRunError,
    },
}

/// Retains one actual pending borrow and its non-replenishable call fuel.
/// Commit, cancellation and explicit release remain separate caller operations.
///
/// ```compile_fail
/// use navier::hybrid::{GuardedEpisode, GuardedRun, program::Fuel};
/// use navier::reference::{rhs::AuditBudget, transport::periodic::audit::{
///     EndpointBudget, EndpointLimit,
/// }};
/// fn overlap(owner: &mut GuardedEpisode, limit: EndpointLimit) {
///     let run = GuardedRun::begin(owner, 1.0, limit, Fuel::new(1),
///         &mut AuditBudget::new(2), &mut EndpointBudget::new(1)).unwrap();
///     let _ = owner.episode().snapshot();
///     drop(run);
/// }
/// ```
///
/// ```compile_fail
/// use navier::hybrid::GuardedRun;
/// use navier::reference::transport::periodic::audit::{CellGuardBudget,
///     polygon::{PolygonBudget, PolygonCaptureBudget}};
/// fn reuse(run: GuardedRun<'_>, polygon: &mut PolygonBudget,
///     capture: &mut PolygonCaptureBudget, guards: &mut CellGuardBudget) {
///     let first = run.run(&[], polygon, capture, guards);
///     let second = run.run(&[], polygon, capture, guards);
///     drop((first, second));
/// }
/// ```
pub struct GuardedRun<'a> {
    pending: PendingGuardedDelay<'a>,
    fuel: Fuel,
}

impl<'a> GuardedRun<'a> {
    fn from_pending(pending: PendingGuardedDelay<'a>, fuel: Fuel) -> Self {
        Self { pending, fuel }
    }

    /// Charges before invoking begin, including preflight and resource refusals.
    #[allow(clippy::result_large_err)] // Refusal returns the actual fuel and typed episode error.
    pub fn begin(
        owner: &'a mut GuardedEpisode,
        target_time: f64,
        limit: EndpointLimit,
        mut fuel: Fuel,
        rhs_budget: &mut RhsBudget,
        endpoint_budget: &mut EndpointBudget,
    ) -> Result<Self, GuardedBeginRefusal> {
        if !fuel.charge() {
            return Err(GuardedBeginRefusal {
                fuel,
                error: GuardedBeginError::FuelExhausted,
            });
        }
        match owner.begin_until_guarded(target_time, limit, rhs_budget, endpoint_budget) {
            Ok(pending) => Ok(Self::from_pending(pending, fuel)),
            Err(error) => Err(GuardedBeginRefusal {
                fuel,
                error: GuardedBeginError::Episode(error),
            }),
        }
    }

    pub fn pending(&self) -> &PendingGuardedDelay<'a> {
        &self.pending
    }
    pub fn remaining_fuel(&self) -> usize {
        self.fuel.remaining()
    }

    /// Admits the whole finite batch before charging reached calls.
    /// Ready stops before the unused suffix. Pending retains no cursor or source.
    ///
    /// Local plan and slab storage can end before the returned capability.
    ///
    /// ```
    /// use navier::hybrid::{
    ///     GuardedRun, GuardedRunInstruction, GuardedRunOutcome,
    /// };
    /// use navier::reference::{duration::Duration, operations::FiniteBinary64,
    ///     transport::periodic::audit::{CellGuardBudget,
    ///         polygon::{PolygonBudget, PolygonCaptureBudget, PolygonSlab}}};
    /// fn scoped_plan<'a>(run: GuardedRun<'a>, duration: Duration,
    ///     polygon: &mut PolygonBudget, capture: &mut PolygonCaptureBudget,
    ///     guards: &mut CellGuardBudget) -> GuardedRunOutcome<'a> {
    ///     let endpoint = [FiniteBinary64::ZERO; 3];
    ///     let slabs = [PolygonSlab::new(duration, &endpoint)];
    ///     let plan = [GuardedRunInstruction::ReplaceAnalysis(&slabs)];
    ///     run.run(&plan, polygon, capture, guards)
    /// }
    /// ```
    pub fn run(
        self,
        instructions: &[GuardedRunInstruction<'_>],
        polygon_budget: &mut PolygonBudget,
        capture_budget: &mut PolygonCaptureBudget,
        guard_budget: &mut CellGuardBudget,
    ) -> GuardedRunOutcome<'a> {
        let count = instructions.len();
        if count > MAX_INSTRUCTIONS {
            return GuardedRunOutcome::Refused {
                run: self,
                error: GuardedRunError::Size { actual: count },
            };
        }
        let admitted = copy_instructions(instructions, count);
        self.run_admitted(
            admitted,
            count,
            polygon_budget,
            capture_budget,
            guard_budget,
        )
    }

    fn run_admitted(
        self,
        instructions: [GuardedRunInstruction<'_>; MAX_INSTRUCTIONS],
        count: usize,
        polygon_budget: &mut PolygonBudget,
        capture_budget: &mut PolygonCaptureBudget,
        guard_budget: &mut CellGuardBudget,
    ) -> GuardedRunOutcome<'a> {
        let mut run = self;
        let mut instruction = 0;
        loop {
            if instruction >= count {
                break GuardedRunOutcome::Pending {
                    run,
                    stop: GuardedRunStop::BatchEnded,
                };
            }
            if !run.fuel.charge() {
                break GuardedRunOutcome::Pending {
                    run,
                    stop: GuardedRunStop::FuelExhausted { next: instruction },
                };
            }
            let selected = instructions[instruction];
            match selected {
                GuardedRunInstruction::ReplaceAnalysis(slabs) => {
                    match run
                        .pending
                        .replace_analysis(slabs, polygon_budget, capture_budget)
                    {
                        Ok(pending) => run.pending = pending,
                        Err(refusal) => {
                            let (pending, error) = refusal.into_parts();
                            run.pending = pending;
                            break GuardedRunOutcome::Refused {
                                run,
                                error: GuardedRunError::Analysis { instruction, error },
                            };
                        }
                    }
                }
                GuardedRunInstruction::Resume => match run.pending.resume(guard_budget) {
                    GuardedDelayProgress::Ready(prepared) => {
                        break GuardedRunOutcome::Ready {
                            prepared,
                            fuel: run.fuel,
                        };
                    }
                    GuardedDelayProgress::Pending(pending) => run.pending = pending,
                },
            }
            instruction += 1;
        }
    }

    /// Cancels installation without another call charge or refund.
    pub fn cancel(self) -> Fuel {
        let Self { fuel, .. } = self;
        fuel
    }
}
