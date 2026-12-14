//! Bounded, forward-only checked delays over one exclusively borrowed owner.
//!
//! Admission owns the complete source. Edges strictly increase instruction
//! indices, so a run cannot revisit an instruction.

mod audited;

pub use audited::{AuditedDispatch, AuditedOwner, AuditedReleaseResult};

use std::collections::TryReserveError;

use super::{DelayObservation, Horizon, HybridError, InventoryAcceptance, Simulation};
use crate::inventory::{InventoryBudget, InventoryPolicy};

/// Source profile limit, independent of numerical credits and evaluation fuel.
pub const MAX_INSTRUCTIONS: usize = 256;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Target {
    Stop,
    Instruction(usize),
}

/// Selection occurs only after a successful checked commit.
#[derive(Debug, Clone, Copy)]
pub enum Next {
    Always(Target),
    Observe {
        observation: DelayObservation,
        when_true: Target,
        when_false: Target,
    },
}

#[derive(Debug, Clone, Copy)]
pub struct Instruction {
    pub horizon: Horizon,
    pub next: Next,
}

#[derive(Debug, thiserror::Error)]
pub enum AdmissionError {
    #[error("program has {actual} instructions; maximum is {MAX_INSTRUCTIONS}")]
    Size { actual: usize },
    #[error("instruction {instruction} target {target} must be later and inside the program")]
    Target { instruction: usize, target: usize },
    #[error("cannot allocate admitted source")]
    Allocation(#[source] TryReserveError),
}

/// Immutable admitted source; every nonterminal edge stays inside this owner.
pub struct Program {
    instructions: Vec<Instruction>,
}

impl Program {
    /// Validates all edges, including unreachable branches, before copying source.
    /// An empty source completes without consulting cancellation or spending fuel.
    pub fn new(source: &[Instruction]) -> Result<Self, AdmissionError> {
        if source.len() > MAX_INSTRUCTIONS {
            return Err(AdmissionError::Size {
                actual: source.len(),
            });
        }
        for (index, instruction) in source.iter().enumerate() {
            let validate = |target| match target {
                Target::Instruction(target) if target <= index || target >= source.len() => {
                    Err(AdmissionError::Target {
                        instruction: index,
                        target,
                    })
                }
                _ => Ok(()),
            };
            match instruction.next {
                Next::Always(target) => validate(target)?,
                Next::Observe {
                    when_true,
                    when_false,
                    ..
                } => {
                    validate(when_true)?;
                    validate(when_false)?;
                }
            }
        }
        let mut instructions = Vec::new();
        match instructions.try_reserve_exact(source.len()) {
            Ok(()) => {}
            Err(error) => return Err(AdmissionError::Allocation(error)),
        }
        instructions.extend_from_slice(source);
        Ok(Self { instructions })
    }

    /// Runs from instruction zero. Re-execution is a fresh run against the live owner.
    ///
    /// History storage is reserved before effects. Each reached instruction checks
    /// cancellation, then charges one fuel, then invokes the public checked caller.
    /// Numerical refusal preserves its existing priority and spent credits. A
    /// terminal edge completes without another cancellation check or fuel charge.
    ///
    /// Cancellation is cooperative between calls; neither the callback nor FFT
    /// work is preempted. Callback panic follows ordinary Rust unwinding.
    pub fn execute(
        &self,
        simulation: &mut Simulation,
        policy: InventoryPolicy,
        checks: &mut InventoryBudget,
        fuel: &mut Fuel,
        mut cancelled: impl FnMut() -> bool,
    ) -> Result<Execution, TryReserveError> {
        let mut steps = Vec::new();
        steps.try_reserve_exact(self.instructions.len().min(fuel.remaining))?;
        let mut target = if self.instructions.is_empty() {
            Target::Stop
        } else {
            Target::Instruction(0)
        };
        let termination = loop {
            let Target::Instruction(index) = target else {
                break Termination::Completed(());
            };
            if cancelled() {
                break Termination::Cancelled { next: index };
            }
            if fuel.remaining == 0 {
                break Termination::FuelExhausted { next: index };
            }
            fuel.remaining -= 1;
            let instruction = &self.instructions[index];
            let receipt =
                match simulation.advance_until_checked(instruction.horizon.value(), policy, checks)
                {
                    Ok((_, receipt)) => receipt,
                    Err(error) => {
                        break Termination::Refused {
                            instruction: index,
                            error,
                        };
                    }
                };
            let readout = match instruction.next {
                Next::Always(next) => {
                    target = next;
                    None
                }
                Next::Observe {
                    observation,
                    when_true,
                    when_false,
                } => {
                    let value = observation.read(&receipt, &simulation.delay_budget(), checks);
                    target = if value { when_true } else { when_false };
                    Some(Readout { observation, value })
                }
            };
            steps.push(Step {
                instruction: index,
                receipt,
                readout,
            });
        };
        Ok(Execution { steps, termination })
    }

    /// Transfers the returned owner to the receiver only after completion.
    /// Stopped runs and allocation refusal return it without invoking the receiver.
    ///
    /// Receiver errors are completion payloads, distinct from program refusal.
    /// Panic unwinds through the owned resources; committed work is not rolled back.
    /// The receipt slice cannot escape the receiver call.
    ///
    /// ```compile_fail
    /// use navier::{hybrid::program::{Owner, Program}, inventory::InventoryPolicy};
    /// fn escape(program: &Program, owner: Owner, policy: InventoryPolicy) {
    ///     program.execute_then(owner, policy, || false, |owner, steps| (steps, owner));
    /// }
    /// ```
    pub fn execute_then<R>(
        &self,
        mut owner: Owner,
        policy: InventoryPolicy,
        cancelled: impl FnMut() -> bool,
        receive: impl FnOnce(Owner, &[Step]) -> (R, Owner),
    ) -> Dispatch<R> {
        let execution = match self.execute(
            &mut owner.simulation,
            policy,
            &mut owner.checks,
            &mut owner.fuel,
            cancelled,
        ) {
            Ok(execution) => execution,
            Err(error) => {
                return Dispatch {
                    execution: Err(error),
                    owner,
                };
            }
        };
        let termination = match execution.termination {
            Termination::Completed(()) => {
                let (value, returned) = receive(owner, &execution.steps);
                owner = returned;
                Termination::Completed(value)
            }
            Termination::Cancelled { next } => Termination::Cancelled { next },
            Termination::FuelExhausted { next } => Termination::FuelExhausted { next },
            Termination::Refused { instruction, error } => {
                Termination::Refused { instruction, error }
            }
        };
        Dispatch {
            execution: Ok(Execution {
                steps: execution.steps,
                termination,
            }),
            owner,
        }
    }
}

/// Counts reached calls, including ordinary refusals, across executions.
#[derive(Debug)]
pub struct Fuel {
    remaining: usize,
}

impl Fuel {
    pub fn new(remaining: usize) -> Self {
        Self { remaining }
    }

    pub fn remaining(&self) -> usize {
        self.remaining
    }

    pub(super) fn charge(&mut self) -> bool {
        if self.remaining == 0 {
            return false;
        }
        self.remaining -= 1;
        true
    }
}

#[derive(Debug, Clone, Copy)]
pub struct Readout {
    pub observation: DelayObservation,
    pub value: bool,
}

/// Historical receipt of a successful native call, without installation authority.
#[derive(Debug)]
pub struct Step {
    pub instruction: usize,
    pub receipt: InventoryAcceptance,
    pub readout: Option<Readout>,
}

#[derive(Debug)]
pub enum Termination<R = ()> {
    Completed(R),
    Cancelled {
        next: usize,
    },
    FuelExhausted {
        next: usize,
    },
    Refused {
        instruction: usize,
        error: HybridError,
    },
}

/// Retains the upstream prefix; completion carries the receiver output, if any.
#[derive(Debug)]
pub struct Execution<R = ()> {
    pub steps: Vec<Step>,
    pub termination: Termination<R>,
}

/// Resources transferred together between a program and its receiver.
///
/// ```compile_fail
/// use navier::{hybrid::program::{Owner, Program}, inventory::InventoryPolicy};
/// fn reuse(program: &Program, owner: Owner, policy: InventoryPolicy) {
///     program.execute_then(owner, policy, || false, |owner, _| ((), owner));
///     drop(owner);
/// }
/// ```
pub struct Owner {
    pub simulation: Simulation,
    pub checks: InventoryBudget,
    pub fuel: Fuel,
}

/// The receiver's returned owner, or the upstream owner when dispatch did not occur.
pub struct Dispatch<R> {
    pub execution: Result<Execution<R>, TryReserveError>,
    pub owner: Owner,
}
