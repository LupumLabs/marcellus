use super::{DelayBudget, InventoryAcceptance};
use crate::inventory::InventoryBudget;

mod amount;
pub use crate::reference::observation::{
    Threshold as AmountThreshold, ThresholdDecision, ThresholdError as AmountThresholdError,
};
pub use amount::{CellAmountReading, CellObservationError};

/// Discrete observations of a checked receipt and supplied resource snapshots.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DelayObservation {
    ExactInventory,
    CheckerCredit,
    DelayAllowances,
}

impl DelayObservation {
    /// Reading reserves no credit and grants no installation authority.
    pub fn read(
        self,
        receipt: &InventoryAcceptance,
        delays: &DelayBudget,
        checks: &InventoryBudget,
    ) -> bool {
        match self {
            Self::ExactInventory => receipt.inventory.is_exact(),
            Self::CheckerCredit => checks.has_credit(),
            Self::DelayAllowances => delays.has_allowances(),
        }
    }
}
