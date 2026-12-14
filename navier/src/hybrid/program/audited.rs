//! An owned audit budget crosses the completion boundary with its simulation.

use std::collections::TryReserveError;

use super::{Execution, Owner, Program, Termination};
use crate::{
    hybrid::{Acceptance, AuditedReleaseError, ReleaseAudit, State},
    inventory::InventoryPolicy,
    reference::release::audit::AuditBudget,
};

/// Audit credit is inaccessible to callbacks while this owner is in flight.
///
/// ```compile_fail
/// use navier::{
///     hybrid::program::{AuditedOwner, Owner, Program},
///     inventory::InventoryPolicy,
///     reference::release::audit::AuditBudget,
/// };
/// fn capture(program: &Program, control: Owner, mut audit: AuditBudget, policy: InventoryPolicy) {
///     let captured = &mut audit;
///     let owner = AuditedOwner::new(control, audit);
///     program.execute_then_audited_release(owner, policy, || captured.remaining() == 0);
/// }
/// ```
pub struct AuditedOwner {
    control: Owner,
    audit: AuditBudget,
}

impl AuditedOwner {
    pub fn new(control: Owner, audit: AuditBudget) -> Self {
        Self { control, audit }
    }

    pub fn control(&self) -> &Owner {
        &self.control
    }

    pub fn audit_remaining(&self) -> usize {
        self.audit.remaining()
    }

    pub fn into_parts(self) -> (Owner, AuditBudget) {
        (self.control, self.audit)
    }

    fn release(&mut self) -> AuditedReleaseResult {
        self.control.simulation.release_audited(&mut self.audit)
    }
}

/// The installed release receipt or its ordinary refusal.
pub type AuditedReleaseResult = Result<(State, Acceptance, ReleaseAudit), AuditedReleaseError>;

/// Release refusal is a completion payload; upstream stops retain their own cause.
pub struct AuditedDispatch {
    pub execution: Result<Execution<AuditedReleaseResult>, TryReserveError>,
    pub owner: AuditedOwner,
}

impl Program {
    /// Commits an audited release only after the checked program completes.
    ///
    /// Stopped runs and allocation refusal retain audit credit without preparing
    /// a release. Release refusal retains the sender's committed prefix and its
    /// actual remaining audit credit. Panic unwinds the exclusively owned resources.
    ///
    /// ```compile_fail
    /// use navier::{hybrid::program::{AuditedOwner, Program}, inventory::InventoryPolicy};
    /// fn reuse(program: &Program, owner: AuditedOwner, policy: InventoryPolicy) {
    ///     program.execute_then_audited_release(owner, policy, || false);
    ///     drop(owner);
    /// }
    /// ```
    pub fn execute_then_audited_release(
        &self,
        mut owner: AuditedOwner,
        policy: InventoryPolicy,
        cancelled: impl FnMut() -> bool,
    ) -> AuditedDispatch {
        let execution = match self.execute(
            &mut owner.control.simulation,
            policy,
            &mut owner.control.checks,
            &mut owner.control.fuel,
            cancelled,
        ) {
            Ok(execution) => execution,
            Err(error) => {
                return AuditedDispatch {
                    execution: Err(error),
                    owner,
                };
            }
        };
        let termination = match execution.termination {
            Termination::Completed(()) => Termination::Completed(owner.release()),
            Termination::Cancelled { next } => Termination::Cancelled { next },
            Termination::FuelExhausted { next } => Termination::FuelExhausted { next },
            Termination::Refused { instruction, error } => {
                Termination::Refused { instruction, error }
            }
        };
        AuditedDispatch {
            execution: Ok(Execution {
                steps: execution.steps,
                termination,
            }),
            owner,
        }
    }
}
