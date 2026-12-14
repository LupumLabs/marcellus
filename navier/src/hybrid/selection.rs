//! Checked record selectors for one observation-dependent continuation.

use super::{DelayObservation, DelayPlan, HybridError, InventoryAcceptance, Simulation};
use crate::inventory::{InventoryBudget, InventoryPolicy};
use vav::record;

/// Immutable source and captures admitted together before numerical effects.
///
/// ```compile_fail
/// use navier::hybrid::selection::Selector;
/// use vav::record;
/// fn escape<'a>(program: &'a record::Program, consumer: &'a record::continuation::Continuation)
///     -> Selector<'a>
/// {
///     let captures = [true];
///     Selector::new(program, consumer, &captures).unwrap()
/// }
/// ```
///
/// ```compile_fail
/// use navier::hybrid::selection::Selector;
/// use vav::record;
/// fn escape(program: record::Program, consumer: record::continuation::Continuation)
///     -> Selector<'static>
/// {
///     Selector::new(&program, &consumer, &[]).unwrap()
/// }
/// ```
pub struct Selector<'a> {
    program: &'a record::Program,
    consumer: &'a record::continuation::Continuation,
    captures: &'a [bool],
}

impl<'a> Selector<'a> {
    pub fn new(
        program: &'a record::Program,
        consumer: &'a record::continuation::Continuation,
        captures: &'a [bool],
    ) -> Result<Self, record::Error> {
        if captures.len() != program.assignment().declaration().parameters() {
            return Err(record::Error::Captures);
        }
        Ok(Self {
            program,
            consumer,
            captures,
        })
    }

    fn select(self, witness: &InventoryAcceptance, readout: bool) -> Result<bool, record::Error> {
        match self.program.bind(witness, readout, self.captures) {
            Ok(record) => Ok(self.consumer.apply(&record)),
            Err(error) => Err(error),
        }
    }

    /// Selects a finite horizon after the first commit and both resource gates.
    /// Refusal retains the first receipt and the actual spent work.
    pub fn execute(
        self,
        plan: DelayPlan,
        simulation: &mut Simulation,
        policy: InventoryPolicy,
        checks: &mut InventoryBudget,
    ) -> Result<Contact, HybridError> {
        let first = match simulation.advance_until_checked(plan.first.value(), policy, checks) {
            Ok((_, receipt)) => receipt,
            Err(error) => return Err(error),
        };
        let delays = simulation.delay_budget();
        let allowances = DelayObservation::DelayAllowances.read(&first, &delays, checks);
        let credit = DelayObservation::CheckerCredit.read(&first, &delays, checks);
        if !allowances || !credit {
            return Ok(Contact {
                first,
                continuation: Continuation::Stopped,
            });
        }
        let readout = DelayObservation::ExactInventory.read(&first, &delays, checks);
        let selected = match self.select(&first, readout) {
            Ok(selected) => selected,
            Err(error) => {
                return Ok(Contact {
                    first,
                    continuation: Continuation::SelectionRefused(error),
                });
            }
        };
        let target = if selected { plan.exact } else { plan.inexact };
        let result = match simulation.advance_until_checked(target.value(), policy, checks) {
            Ok((_, receipt)) => Ok(receipt),
            Err(error) => Err(error),
        };
        Ok(Contact {
            first,
            continuation: Continuation::Called {
                readout,
                selected,
                result,
            },
        })
    }
}

/// Historical receipts; the caller retains the exclusively borrowed numerical owner.
#[derive(Debug)]
pub struct Contact {
    pub first: InventoryAcceptance,
    pub continuation: Continuation,
}

/// Keep the historical readout separate from the checked consumer's output.
#[derive(Debug)]
#[allow(clippy::large_enum_variant)] // Retain bounded receipts without allocating after selection.
pub enum Continuation {
    Stopped,
    SelectionRefused(record::Error),
    Called {
        readout: bool,
        selected: bool,
        result: Result<InventoryAcceptance, HybridError>,
    },
}
