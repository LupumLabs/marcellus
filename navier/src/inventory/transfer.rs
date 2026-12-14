//! INV1 ledger over cell inventories and grain stocks.
//!
//! Cell-only INV1 refuses a transfer from stock into cells, because the cell
//! sum grows by the moved amount. The ledger adds the stock words to both
//! word lists. The proven word kernel is reused unchanged. The deposited
//! amount comes from the stock words; no caller declares it.

use super::{
    InventoryBudget, InventoryError, InventoryPolicy, InventoryReport, InventorySide, MAX_CELLS,
};

/// One side of a ledger: cell inventories and grain stocks (mol).
#[derive(Debug, Clone, Copy)]
pub struct Ledger<'a> {
    /// Stored cell inventories.
    pub cells: &'a [f64],
    /// Stored grain stocks, in any fixed order.
    pub stocks: &'a [f64],
}

/// Evidence for one ledger check. It grants no installation authority.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct LedgerReport {
    inventory: InventoryReport,
    cells: usize,
    source_stocks: usize,
    candidate_stocks: usize,
}

impl LedgerReport {
    /// The kernel report over the padded ledger words.
    pub fn inventory(&self) -> InventoryReport {
        self.inventory
    }

    /// Cell count on both sides.
    pub fn cells(&self) -> usize {
        self.cells
    }

    /// Stock counts of the source and the candidate.
    pub fn stocks(&self) -> (usize, usize) {
        (self.source_stocks, self.candidate_stocks)
    }
}

impl InventoryPolicy {
    /// Exact `|Σ(cells' ++ stocks') − Σ(cells ++ stocks)| <= numerator/denominator`.
    ///
    /// The policy dimension is the ledger width. Each side needs at most that
    /// many entries; `+0.0` words pad both sides. So one policy serves every
    /// later cut of a run in which grains only disappear. Both sides need the
    /// same cell count. One credit authorizes the whole check; refusal after
    /// the charge keeps the debit, as for [`InventoryPolicy::check`].
    pub fn check_ledger(
        self,
        source: Ledger<'_>,
        candidate: Ledger<'_>,
        budget: &mut InventoryBudget,
    ) -> Result<LedgerReport, InventoryError> {
        budget.charge()?;
        if candidate.cells.len() != source.cells.len() {
            return Err(InventoryError::Shape {
                side: InventorySide::Candidate,
                expected: source.cells.len(),
                actual: candidate.cells.len(),
            });
        }
        let width = self.cells();
        let mut source_words = [0; MAX_CELLS];
        let mut candidate_words = [0; MAX_CELLS];
        for (side, ledger, words) in [
            (InventorySide::Source, source, &mut source_words),
            (InventorySide::Candidate, candidate, &mut candidate_words),
        ] {
            let entries = ledger.cells.len().saturating_add(ledger.stocks.len());
            if entries > width {
                return Err(InventoryError::Shape {
                    side,
                    expected: width,
                    actual: entries,
                });
            }
            for (word, value) in words
                .iter_mut()
                .zip(ledger.cells.iter().chain(ledger.stocks))
            {
                *word = value.to_bits();
            }
        }
        let inventory = self.check_words(&source_words[..width], &candidate_words[..width])?;
        Ok(LedgerReport {
            inventory,
            cells: source.cells.len(),
            source_stocks: source.stocks.len(),
            candidate_stocks: candidate.stocks.len(),
        })
    }
}
