use super::{CellCharge, Error, LedgerTotals, WINDOW_CELLS};

pub(super) const F_CAP: u128 = 19_342_813_113_834_066_795;
pub(super) const R_CAP: u128 = 123_794_003_928_538_027;
pub(super) const K_CAP: u128 = 2_029_141_848_108_050;
pub(super) const D_CAP: u128 = 1_291_272_085_159_668;

const ZERO_CHARGE: CellCharge = CellCharge {
    forcing_squared: 0,
    residual_squared: 0,
    kinematic: 0,
    jump: 0,
    events: 0,
};
const ZERO_TOTALS: LedgerTotals = LedgerTotals {
    forcing_squared: 0,
    residual_squared: 0,
    kinematic: 0,
    jump: 0,
    events: 0,
};

#[derive(Debug)]
pub(super) struct Ledger {
    ring: [CellCharge; WINDOW_CELLS],
    position: usize,
    pub(super) totals: LedgerTotals,
}

fn replace(total: u128, old: u128, new: u128) -> Result<u128, Error> {
    let retained = match total.checked_sub(old) {
        Some(value) => value,
        None => return Err(Error::Arithmetic),
    };
    match retained.checked_add(new) {
        Some(value) => Ok(value),
        None => Err(Error::Arithmetic),
    }
}

impl Ledger {
    pub(super) const fn new() -> Self {
        Self {
            ring: [ZERO_CHARGE; WINDOW_CELLS],
            position: 0,
            totals: ZERO_TOTALS,
        }
    }

    pub(super) fn prospective(&self, charge: CellCharge) -> Result<LedgerTotals, Error> {
        let old = self.ring[self.position];
        let events = match self.totals.events.checked_sub(old.events) {
            Some(value) => match value.checked_add(charge.events) {
                Some(value) => value,
                None => return Err(Error::Arithmetic),
            },
            None => return Err(Error::Arithmetic),
        };
        if events > 4 {
            return Err(Error::EventLimit);
        }
        let totals = LedgerTotals {
            forcing_squared: replace(
                self.totals.forcing_squared,
                old.forcing_squared,
                charge.forcing_squared,
            )?,
            residual_squared: replace(
                self.totals.residual_squared,
                old.residual_squared,
                charge.residual_squared,
            )?,
            kinematic: replace(
                self.totals.kinematic,
                u128::from(old.kinematic),
                u128::from(charge.kinematic),
            )?,
            jump: replace(
                self.totals.jump,
                u128::from(old.jump),
                u128::from(charge.jump),
            )?,
            events,
        };
        if totals.forcing_squared > F_CAP
            || totals.residual_squared > R_CAP
            || totals.kinematic > K_CAP
            || totals.jump > D_CAP
        {
            return Err(Error::LedgerLimit);
        }
        Ok(totals)
    }

    /// Only the private prepared capability supplies already checked arguments.
    pub(super) fn install(&mut self, charge: CellCharge, totals: LedgerTotals) {
        self.ring[self.position] = charge;
        self.totals = totals;
        self.position = if self.position == WINDOW_CELLS - 1 {
            0
        } else {
            self.position + 1
        };
    }
}
