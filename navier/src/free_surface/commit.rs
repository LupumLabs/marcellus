use super::{
    CellCharge, CellReceipt, CellReconstruction, Error, InitialCore, LedgerTotals, PreparedCell,
    Producer, UpdateBudget, packet,
};

impl Producer {
    /// Charge one complete attempt, admit one packet and prepare one exact cell.
    ///
    /// The entire call is deterministic and bounded. It copies no ring, allocates
    /// no heap and invokes no callback. The budget is independent of the returned
    /// state borrow, so refusal or cancellation never restores the spent credit.
    #[expect(
        clippy::question_mark,
        reason = "Keep explicit Result branches for checked extraction of the returned mutable borrow."
    )]
    pub fn prepare<'s>(
        &'s mut self,
        bytes: &[u8],
        budget: &mut UpdateBudget,
    ) -> Result<PreparedCell<'s>, Error> {
        match budget.charge() {
            Ok(()) => (),
            Err(error) => return Err(error),
        }
        let piece = match packet::admit(bytes, self.sequence, self.current.force) {
            Ok(piece) => piece,
            Err(error) => return Err(error),
        };
        let reconstruction = match self.candidate(&piece) {
            Ok(reconstruction) => reconstruction,
            Err(error) => return Err(error),
        };
        let charge = reconstruction.chart.charge(piece.swap);
        let totals = match self.ledger.prospective(charge) {
            Ok(totals) => totals,
            Err(error) => return Err(error),
        };
        Ok(PreparedCell {
            state: self,
            reconstruction,
            charge,
            totals,
        })
    }

    /// The production caller commits the identical prepared cell.
    pub fn advance(
        &mut self,
        bytes: &[u8],
        budget: &mut UpdateBudget,
    ) -> Result<CellReceipt, Error> {
        match self.prepare(bytes, budget) {
            Ok(prepared) => Ok(prepared.commit()),
            Err(error) => Err(error),
        }
    }
}

impl PreparedCell<'_> {
    pub const fn reconstruction(&self) -> &CellReconstruction {
        &self.reconstruction
    }

    pub const fn charge(&self) -> CellCharge {
        self.charge
    }

    pub const fn totals(&self) -> LedgerTotals {
        self.totals
    }

    /// Consumes the borrow without changing committed state or refunding work.
    pub fn cancel(self) {}

    /// Installs the checked cell with no new solve, check or fallible arithmetic.
    pub fn commit(self) -> CellReceipt {
        self.state.ledger.install(self.charge, self.totals);
        self.state.current = InitialCore {
            chart: self.reconstruction.chart,
            eta: self.reconstruction.eta_end,
            force: self.reconstruction.force_end,
        };
        self.state.sequence = if self.state.sequence == u16::MAX {
            0
        } else {
            self.state.sequence + 1
        };
        CellReceipt {
            reconstruction: self.reconstruction,
            charge: self.charge,
            totals: self.totals,
        }
    }
}
