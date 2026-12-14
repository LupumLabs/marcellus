use super::model::{
    COARSE_SCALE, Coordinate, Plan, REFINED_SCALE, SupportedSplit, coarse_scores, refined_scores,
};
use super::rational::Ratio;
use std::cmp::Ordering;

const WINDOW_WORK: u32 = 1;
const PREPARE_WORK: u32 = 1;
const INSTALL_WORK: u32 = 2;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Labels {
    Middle,
    Subcell,
    Both,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Inventory {
    Coarse([Ratio; 3]),
    Refined([Ratio; 4]),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Snapshot {
    pub at: Ratio,
    pub stock: Inventory,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct FirstEvent {
    pub snapshot: Snapshot,
    pub labels: Labels,
}

#[derive(Debug, PartialEq, Eq)]
pub(super) enum Advance {
    AtSeam,
    Fired(FirstEvent),
    AtEnd,
}

#[derive(Debug, PartialEq, Eq)]
pub(super) enum AdvanceRefusal {
    Work,
    NeedsRemesh,
    Terminal,
}

#[derive(Debug, PartialEq, Eq)]
pub(super) enum RemeshRefusal {
    WrongPhase,
    PreparationWork,
    UnsupportedCut(u8),
    InstallWork,
}

#[derive(Debug, PartialEq, Eq)]
pub(super) struct WorkOverflow;

#[derive(Clone, Copy, Debug)]
enum State {
    Start([i64; 3]),
    Seam([i64; 3]),
    Refined {
        split: SupportedSplit,
        stock: [i64; 4],
    },
    End([i64; 4]),
    Fired(FirstEvent),
}

#[derive(Debug)]
pub(super) struct Episode<'plan> {
    plan: &'plan Plan,
    coordinate: Coordinate,
    work: u32,
    state: State,
}

impl<'plan> Episode<'plan> {
    pub(super) fn start(plan: &'plan Plan, coordinate: Coordinate, work: u32) -> Self {
        Self {
            plan,
            coordinate,
            work,
            state: State::Start(plan.initial(coordinate)),
        }
    }

    pub(super) fn snapshot(&self) -> Snapshot {
        let (at, stock) = match self.state {
            State::Start(stock) => (0, Inventory::Coarse(amounts(stock, COARSE_SCALE))),
            State::Seam(stock) => (1, Inventory::Coarse(amounts(stock, COARSE_SCALE))),
            State::Refined { stock, .. } => (1, Inventory::Refined(amounts(stock, REFINED_SCALE))),
            State::End(stock) => (2, Inventory::Refined(amounts(stock, REFINED_SCALE))),
            State::Fired(event) => return event.snapshot,
        };
        Snapshot {
            at: Ratio::integer(at),
            stock,
        }
    }

    pub(super) fn work(&self) -> u32 {
        self.work
    }

    pub(super) fn grant_work(&mut self, extra: u32) -> Result<(), WorkOverflow> {
        self.work = self.work.checked_add(extra).ok_or(WorkOverflow)?;
        Ok(())
    }

    /// Scan the whole reached window, including its right endpoint.
    pub(super) fn advance(&mut self) -> Result<Advance, AdvanceRefusal> {
        match self.state {
            State::Start(start) => {
                self.charge(WINDOW_WORK).ok_or(AdvanceRefusal::Work)?;
                let seam = self.plan.seam(self.coordinate);
                if let Some((cut, labels)) =
                    first_contact(coarse_scores(start), coarse_scores(seam))
                {
                    let stock = Inventory::Coarse(cut.interpolate(start, seam, COARSE_SCALE));
                    return Ok(self.fire(Snapshot { at: cut.0, stock }, labels));
                }
                self.state = State::Seam(seam);
                Ok(Advance::AtSeam)
            }
            State::Refined { split, stock } => {
                self.charge(WINDOW_WORK).ok_or(AdvanceRefusal::Work)?;
                let end = self.plan.second_end(self.coordinate, split, stock);
                if let Some((cut, labels)) =
                    first_contact(refined_scores(stock), refined_scores(end))
                {
                    let at = cut.in_second_window();
                    let stock = Inventory::Refined(cut.interpolate(stock, end, REFINED_SCALE));
                    return Ok(self.fire(Snapshot { at, stock }, labels));
                }
                self.state = State::End(end);
                Ok(Advance::AtEnd)
            }
            State::Seam(_) => Err(AdvanceRefusal::NeedsRemesh),
            State::End(_) | State::Fired(_) => Err(AdvanceRefusal::Terminal),
        }
    }

    /// Exact absence through the closed old window is the entry to preparation.
    /// Reaching preparation spends its credit even on refusal or cancellation.
    pub(super) fn prepare_remesh(
        &mut self,
        cut: u8,
    ) -> Result<PreparedRemesh<'_, 'plan>, RemeshRefusal> {
        let State::Seam(stock) = self.state else {
            return Err(RemeshRefusal::WrongPhase);
        };
        self.charge(PREPARE_WORK)
            .ok_or(RemeshRefusal::PreparationWork)?;
        let split = SupportedSplit::at(cut).ok_or(RemeshRefusal::UnsupportedCut(cut))?;
        if self.work < INSTALL_WORK {
            return Err(RemeshRefusal::InstallWork);
        }
        Ok(PreparedRemesh {
            candidate: split.apply(stock),
            owner: self,
            split,
        })
    }

    fn charge(&mut self, cost: u32) -> Option<()> {
        self.work = self.work.checked_sub(cost)?;
        Some(())
    }

    fn fire(&mut self, snapshot: Snapshot, labels: Labels) -> Advance {
        let event = FirstEvent { snapshot, labels };
        self.state = State::Fired(event);
        Advance::Fired(event)
    }
}

#[derive(Debug)]
#[must_use]
pub(super) struct PreparedRemesh<'owner, 'plan> {
    owner: &'owner mut Episode<'plan>,
    split: SupportedSplit,
    candidate: [i64; 4],
}

impl<'owner, 'plan> PreparedRemesh<'owner, 'plan> {
    pub(super) fn cancel(self) -> &'owner mut Episode<'plan> {
        self.owner
    }

    pub(super) fn commit(self) -> &'owner mut Episode<'plan> {
        // Admission guarantees this debit. The exclusive borrow prevents
        // intervening credit or state changes.
        self.owner.work -= INSTALL_WORK;
        self.owner.state = State::Refined {
            split: self.split,
            stock: self.candidate,
        };
        self.owner
    }
}

fn amounts<const N: usize>(stock: [i64; N], scale: u64) -> [Ratio; N] {
    stock.map(|amount| Ratio::new(u64::try_from(amount).expect("nonnegative stock"), scale))
}

/// A contact fraction in [0, 1].
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct WindowCut(Ratio);

impl WindowCut {
    fn at_contact(from: i64, to: i64) -> Option<Self> {
        if from >= 0 {
            Some(Self(Ratio::integer(0)))
        } else if to >= 0 {
            Some(Self(Ratio::new(
                from.unsigned_abs(),
                (to - from).unsigned_abs(),
            )))
        } else {
            None
        }
    }

    fn in_second_window(self) -> Ratio {
        let (numerator, denominator) = self.0.parts();
        Ratio::new(numerator + denominator, denominator)
    }

    fn interpolate<const N: usize>(self, start: [i64; N], end: [i64; N], scale: u64) -> [Ratio; N] {
        let (numerator, denominator) = self.0.parts();
        let remaining = denominator - numerator;
        // The admitted i16 amount rows bound each endpoint and contact
        // denominator below 2^23, including the refined scale.
        std::array::from_fn(|i| {
            let before = u64::try_from(start[i]).expect("nonnegative source stock");
            let after = u64::try_from(end[i]).expect("nonnegative target stock");
            Ratio::new(remaining * before + numerator * after, denominator * scale)
        })
    }
}

fn first_contact(start: [i64; 2], end: [i64; 2]) -> Option<(WindowCut, Labels)> {
    let [middle, subcell] = std::array::from_fn(|i| WindowCut::at_contact(start[i], end[i]));
    match (middle, subcell) {
        (Some(a), Some(b)) => Some(match a.cmp(&b) {
            Ordering::Less => (a, Labels::Middle),
            Ordering::Equal => (a, Labels::Both),
            Ordering::Greater => (b, Labels::Subcell),
        }),
        (Some(a), None) => Some((a, Labels::Middle)),
        (None, Some(b)) => Some((b, Labels::Subcell)),
        (None, None) => None,
    }
}
