//! An exact, two-parcel episode on a sealed delivery plan.

use std::num::NonZeroU32;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(super) struct Tick(pub u16);

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) struct Dispatch {
    pub at: Tick,
    pub mass: NonZeroU32,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) struct Guards {
    pub valve: u64,
    pub alarm: u64,
}

#[derive(Debug, PartialEq, Eq)]
pub(super) enum AdmissionError {
    DeliveryBeforeDispatch { parcel: usize },
    GuardThresholds,
}

#[derive(Debug, PartialEq, Eq)]
pub(super) struct BackdatedDispatch;

#[derive(Debug, PartialEq, Eq)]
pub(super) struct WorkOverflow;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Location {
    Donor,
    Escrow,
    OldOutlet,
    NewOutlet,
}

impl Location {
    fn delivered(self) -> bool {
        matches!(self, Self::OldOutlet | Self::NewOutlet)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Events {
    Waiting,
    Valve(Tick),
    ValveThenAlarm(Tick),
}

impl Events {
    fn valve_at(self) -> Option<Tick> {
        match self {
            Self::Waiting => None,
            Self::Valve(at) | Self::ValveThenAlarm(at) => Some(at),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) struct Checkpoint {
    pub donor_through: Option<Tick>,
    pub receiver_through: Option<Tick>,
    pub locations: [Location; 2],
    pub events: Events,
}

#[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
pub(super) struct Inventory {
    pub donor: u64,
    pub escrow: u64,
    pub old_outlet: u64,
    pub new_outlet: u64,
}

#[derive(Debug, PartialEq, Eq)]
pub(super) enum Refusal {
    PreparationWork(Tick),
    Unsealed(Tick),
    CommitWork { at: Tick, required: u32 },
}

#[derive(Debug)]
#[must_use]
pub(super) enum Receive {
    Committed(Episode),
    Complete(Episode),
    Refused { owner: Episode, reason: Refusal },
}

#[derive(Debug, PartialEq, Eq)]
pub(super) enum Incomparable {
    DifferentManifest,
    DifferentGuards,
    Unfinished,
}

#[derive(Debug, PartialEq, Eq)]
pub(super) struct Comparison {
    pub events: [Events; 2],
    pub delivery_lag: u16,
    pub valve_lag: u16,
    pub crossed_mass: u64,
    pub old_outlet_difference: u64,
}

/// Slot index is the admitted parcel identity. Its location is the sole stock record.
#[derive(Debug)]
pub(super) struct Episode {
    dispatches: [Dispatch; 2],
    arrivals: [Tick; 2],
    guards: Guards,
    checkpoint: Checkpoint,
    work: u32,
}

impl Episode {
    pub fn admit(
        dispatches: [Dispatch; 2],
        arrivals: [Tick; 2],
        guards: Guards,
        work: u32,
    ) -> Result<Self, AdmissionError> {
        for (parcel, (dispatch, arrival)) in dispatches.iter().zip(arrivals).enumerate() {
            if arrival < dispatch.at {
                return Err(AdmissionError::DeliveryBeforeDispatch { parcel });
            }
        }
        let total: u64 = dispatches.iter().map(|d| u64::from(d.mass.get())).sum();
        if guards.valve == 0 || guards.valve >= guards.alarm || guards.alarm > total {
            return Err(AdmissionError::GuardThresholds);
        }
        Ok(Self {
            dispatches,
            arrivals,
            guards,
            checkpoint: Checkpoint {
                donor_through: None,
                receiver_through: None,
                locations: [Location::Donor; 2],
                events: Events::Waiting,
            },
            work,
        })
    }

    pub fn checkpoint(&self) -> Checkpoint {
        self.checkpoint
    }

    pub fn work(&self) -> u32 {
        self.work
    }

    pub fn grant_work(&mut self, amount: u32) -> Result<(), WorkOverflow> {
        self.work = self.work.checked_add(amount).ok_or(WorkOverflow)?;
        Ok(())
    }

    pub fn inventory(&self) -> Inventory {
        let mut inventory = Inventory::default();
        for (dispatch, location) in self.dispatches.iter().zip(self.checkpoint.locations) {
            let bin = match location {
                Location::Donor => &mut inventory.donor,
                Location::Escrow => &mut inventory.escrow,
                Location::OldOutlet => &mut inventory.old_outlet,
                Location::NewOutlet => &mut inventory.new_outlet,
            };
            *bin += u64::from(dispatch.mass.get());
        }
        inventory
    }

    pub fn dispatch_through(&mut self, through: Tick) -> Result<(), BackdatedDispatch> {
        if self
            .checkpoint
            .donor_through
            .is_some_and(|last| through < last)
        {
            return Err(BackdatedDispatch);
        }
        for (dispatch, location) in self.dispatches.iter().zip(&mut self.checkpoint.locations) {
            if dispatch.at <= through && *location == Location::Donor {
                *location = Location::Escrow;
            }
        }
        self.checkpoint.donor_through = Some(through);
        Ok(())
    }

    fn next_arrival(&self) -> Option<Tick> {
        self.arrivals
            .into_iter()
            .zip(self.checkpoint.locations)
            .filter_map(|(at, location)| (!location.delivered()).then_some(at))
            .min()
    }

    /// The manifest seals a batch only when every due parcel is in escrow.
    /// Reached preparation costs one credit. Installation costs one per parcel.
    pub fn receive(mut self) -> Receive {
        let Some(at) = self.next_arrival() else {
            return Receive::Complete(self);
        };
        let Some(after_preparation) = self.work.checked_sub(1) else {
            return Receive::Refused {
                owner: self,
                reason: Refusal::PreparationWork(at),
            };
        };
        self.work = after_preparation;

        let due = self.arrivals.map(|arrival| arrival == at);
        if due
            .into_iter()
            .zip(self.checkpoint.locations)
            .any(|(is_due, location)| is_due && location != Location::Escrow)
        {
            return Receive::Refused {
                owner: self,
                reason: Refusal::Unsealed(at),
            };
        }
        let required = due.into_iter().map(u32::from).sum();
        let Some(after_commit) = self.work.checked_sub(required) else {
            return Receive::Refused {
                owner: self,
                reason: Refusal::CommitWork { at, required },
            };
        };

        let outlet = match self.checkpoint.events {
            Events::Waiting => Location::OldOutlet,
            Events::Valve(_) | Events::ValveThenAlarm(_) => Location::NewOutlet,
        };
        for (is_due, location) in due.into_iter().zip(&mut self.checkpoint.locations) {
            if is_due {
                *location = outlet;
            }
        }
        // Both guards observe the whole batch in its pre-switch outlet.
        if outlet == Location::OldOutlet {
            let old_mass = self.inventory().old_outlet;
            if old_mass >= self.guards.alarm {
                self.checkpoint.events = Events::ValveThenAlarm(at);
            } else if old_mass >= self.guards.valve {
                self.checkpoint.events = Events::Valve(at);
            }
        }
        self.checkpoint.receiver_through = Some(at);
        self.work = after_commit;
        Receive::Committed(self)
    }

    pub fn compare(&self, other: &Self) -> Result<Comparison, Incomparable> {
        if self.dispatches != other.dispatches {
            return Err(Incomparable::DifferentManifest);
        }
        if self.guards != other.guards {
            return Err(Incomparable::DifferentGuards);
        }
        if self.next_arrival().is_some() || other.next_arrival().is_some() {
            return Err(Incomparable::Unfinished);
        }
        let events = [self.checkpoint.events, other.checkpoint.events];
        let [Some(left), Some(right)] = events.map(Events::valve_at) else {
            return Err(Incomparable::Unfinished);
        };
        let crossed_mass = self
            .dispatches
            .iter()
            .zip(
                self.checkpoint
                    .locations
                    .into_iter()
                    .zip(other.checkpoint.locations),
            )
            .filter_map(|(dispatch, (left, right))| {
                (left != right).then_some(u64::from(dispatch.mass.get()))
            })
            .sum();
        Ok(Comparison {
            events,
            delivery_lag: self.arrivals[0]
                .0
                .abs_diff(other.arrivals[0].0)
                .max(self.arrivals[1].0.abs_diff(other.arrivals[1].0)),
            valve_lag: left.0.abs_diff(right.0),
            crossed_mass,
            old_outlet_difference: self
                .inventory()
                .old_outlet
                .abs_diff(other.inventory().old_outlet),
        })
    }
}
