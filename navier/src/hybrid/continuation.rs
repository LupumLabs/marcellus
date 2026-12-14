use super::{DelayObservation, Horizon, HybridError, InventoryAcceptance, Simulation};
use crate::inventory::{InventoryBudget, InventoryPolicy};

/// At most two checked calls, with three owned literals and no source arithmetic.
#[derive(Debug, Clone, Copy)]
pub struct DelayPlan {
    pub first: Horizon,
    pub exact: Horizon,
    pub inexact: Horizon,
}

/// A first committed receipt survives either a resource stop or a second refusal.
/// The caller retains the simulation and checker owner; this summary grants no authority.
#[derive(Debug)]
pub struct DelayContact {
    pub first: InventoryAcceptance,
    pub continuation: Option<DelayContinuation>,
}

/// The historical read selects the second horizon; it reserves no future credit.
#[derive(Debug)]
pub struct DelayContinuation {
    pub exact_inventory: bool,
    pub result: Result<InventoryAcceptance, HybridError>,
}

impl DelayPlan {
    /// Stops before a second call when either resource readout is false.
    /// Numerical work remains synchronous and uses the public call's debit rules.
    pub fn execute(
        self,
        simulation: &mut Simulation,
        policy: InventoryPolicy,
        checks: &mut InventoryBudget,
    ) -> Result<DelayContact, HybridError> {
        let first = match simulation.advance_until_checked(self.first.value(), policy, checks) {
            Ok((_, receipt)) => receipt,
            Err(error) => return Err(error),
        };
        let delays = simulation.delay_budget();
        let allowances = DelayObservation::DelayAllowances.read(&first, &delays, checks);
        let credit = DelayObservation::CheckerCredit.read(&first, &delays, checks);
        if !allowances || !credit {
            return Ok(DelayContact {
                first,
                continuation: None,
            });
        }
        let exact_inventory = DelayObservation::ExactInventory.read(&first, &delays, checks);
        let target = if exact_inventory {
            self.exact
        } else {
            self.inexact
        };
        let result = match simulation.advance_until_checked(target.value(), policy, checks) {
            Ok((_, receipt)) => Ok(receipt),
            Err(error) => Err(error),
        };
        Ok(DelayContact {
            first,
            continuation: Some(DelayContinuation {
                exact_inventory,
                result,
            }),
        })
    }
}
