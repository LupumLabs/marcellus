//! Delay construction: endpoint scan, localization on time words, measured check.
//!
//! Closed laws use their analytic stock flow. Midpoint steps use a fixed
//! affine interpolant, whose stock readings are nonincreasing. Minerva's
//! `CrossingSearch` checks samples and keeps the bracket on that trajectory;
//! Navier only proposes split words.

use minerva::metis::{
    CrossingBracket, CrossingError, CrossingFlow, CrossingOutcome, CrossingSearch,
};

use super::{
    Arrival, Bracket, Context, DelayReceipt, Grain, GrainId, GuardRefusal, Pending, SubstepBudget,
    SuspensionError, SuspensionState,
    flow::{Cut, Fault, Step, Stepper, Trajectory},
};
use crate::NumericalError;

/// Halvings allowed in one scan sub-step.
const MAX_HALVINGS: u32 = 16;
/// Evaluations of the ulp walk after the closed-form seed.
const WALK: u32 = 16;
/// Relative slack that lets the last sub-step end at the target word.
const SLACK: f64 = 1.0 / (1u64 << 30) as f64;

/// Measured acceptance of one candidate.
pub(super) struct Measured {
    pub(super) total_salt: f64,
    pub(super) mass_error: f64,
    pub(super) minimum_dissolved: f64,
    pub(super) minimum_stock: Option<f64>,
}

/// Shape, finiteness, sign, domain and measured drift of a candidate.
pub(super) fn measure(
    context: &Context,
    state: &SuspensionState,
) -> Result<Measured, SuspensionError> {
    let transport = context.model.transport();
    if state.dissolved.len() != transport.cells() {
        let (expected, actual) = (transport.cells(), state.dissolved.len());
        return Err(NumericalError::Shape { expected, actual }.into());
    }
    let mut minimum_dissolved = f64::INFINITY;
    for (cell, &value) in state.dissolved.iter().enumerate() {
        if !value.is_finite() {
            return Err(NumericalError::Nonfinite.into());
        }
        if value < 0.0 {
            return Err(NumericalError::Negative { cell, value }.into());
        }
        minimum_dissolved = minimum_dissolved.min(value);
    }
    let mut minimum_stock: Option<f64> = None;
    for grain in &state.grains {
        if !grain.stock.is_finite() || grain.stock <= 0.0 {
            return Err(NumericalError::Parameter("positive finite grain stock").into());
        }
        if !(0.0..transport.length()).contains(&grain.position) {
            return Err(NumericalError::Parameter("grain position in [0,L)").into());
        }
        minimum_stock = Some(minimum_stock.map_or(grain.stock, |value| value.min(grain.stock)));
    }
    let total_salt = state.total_salt();
    let initial = context.initial_inventory;
    let mass_error = (total_salt - initial).abs();
    let allowed = context.tolerance.absolute + context.tolerance.relative * initial;
    if !total_salt.is_finite() || !allowed.is_finite() {
        return Err(NumericalError::Nonfinite.into());
    }
    if mass_error > allowed {
        let error = mass_error;
        return Err(SuspensionError::Inventory { error, allowed });
    }
    Ok(Measured {
        total_salt,
        mass_error,
        minimum_dissolved,
        minimum_stock,
    })
}

/// `min_i (s_i − s_min)`; positive when every guard is inactive.
fn gap(grains: &[Grain], residual: f64) -> f64 {
    let gaps = grains.iter().map(|grain| grain.stock - residual);
    gaps.fold(f64::INFINITY, f64::min)
}

/// Guard count: the largest present id plus one.
fn guards(grains: &[Grain]) -> usize {
    grains
        .last()
        .map_or(0, |grain| usize::from(grain.id.get()) + 1)
}

/// Writes the stock of grain id `i` to guard `i`; an absent id reads `+∞`.
fn stocks(grains: &[Grain], readings: &mut [f64]) -> Result<(), SuspensionError> {
    readings.fill(f64::INFINITY);
    for grain in grains {
        let Some(reading) = readings.get_mut(usize::from(grain.id.get())) else {
            return Err(NumericalError::Parameter("grain id inside the guard family").into());
        };
        *reading = grain.stock;
    }
    Ok(())
}

/// Maps a checker refusal. A flow failure passes through unchanged.
pub(super) fn refusal(error: CrossingError<SuspensionError>) -> SuspensionError {
    let parameter = |name| NumericalError::Parameter(name).into();
    let (guard, refusal) = match error {
        CrossingError::Flow(error) => return error,
        CrossingError::Guards => return parameter("at most 64 grains"),
        CrossingError::Order => return parameter("crossing ticks in order"),
        CrossingError::Allocation => return parameter("crossing reading storage"),
        CrossingError::Crossed { guard } => (guard, None),
        CrossingError::Increasing { guard, from, to } => {
            let (from, to) = (f64::from_bits(from), f64::from_bits(to));
            (guard, Some(GuardRefusal::Increasing { from, to }))
        }
        CrossingError::Incomparable { guard, tick } => {
            let at = f64::from_bits(tick);
            (guard, Some(GuardRefusal::Incomparable { at }))
        }
    };
    let Some(grain) = u8::try_from(guard).ok().and_then(GrainId::new) else {
        return parameter("guard index below 64");
    };
    match refusal {
        None => SuspensionError::PendingExtinction { grain },
        Some(refusal) => SuspensionError::CrossingCheck { grain, refusal },
    }
}

/// Grain-stock guards on one scan sub-step, read by the Minerva checker.
///
/// Ticks are time-word bits: for nonnegative finite words, bit order is value
/// order. End reads return stored cuts; interior reads use the fixed step's
/// trajectory. An active interior cut replaces `upper` and stays with the
/// caller when the checker releases the flow.
struct Stocks<'s, 'a, 'w> {
    delay: &'s Delay<'a>,
    start: &'s Cut,
    step: &'s Step,
    upper: &'s mut Option<Cut>,
    work: &'s mut Work<'w>,
    /// Last read words without and with an active guard; `EventUnresolved` reports them.
    bracket: (f64, f64),
}

impl CrossingFlow for Stocks<'_, '_, '_> {
    type Value = f64;
    type Error = SuspensionError;

    fn read(&mut self, tick: u64, readings: &mut [f64]) -> Result<(), SuspensionError> {
        if tick == self.start.time.to_bits() {
            return stocks(&self.start.grains, readings);
        }
        if tick == self.step.cut.time.to_bits() {
            return stocks(&self.step.cut.grains, readings);
        }
        if let Some(upper) = self.upper.as_ref()
            && tick == upper.time.to_bits()
        {
            return stocks(&upper.grains, readings);
        }
        let word = f64::from_bits(tick);
        let cut = self
            .delay
            .trial(self.start, self.step, word, self.bracket, self.work)?;
        stocks(&cut.grains, readings)?;
        if gap(&cut.grains, self.delay.context.model.residual()) > 0.0 {
            self.bracket.0 = word;
        } else {
            self.bracket.1 = word;
            *self.upper = Some(cut);
        }
        #[cfg(test)]
        if let Some(tamper) = self.delay.stepper.provider.tamper {
            tamper(word, readings);
        }
        Ok(())
    }
}

/// End word of the next scan sub-step.
fn next_end(start: f64, target: f64, cap: f64) -> Result<f64, SuspensionError> {
    let end = start + cap;
    if target - start <= cap * (1.0 + SLACK) || end >= target {
        Ok(target)
    } else if end > start {
        Ok(end)
    } else {
        Err(NumericalError::Parameter("sub-step below the time resolution").into())
    }
}

/// Work allowance and the counters of one delay.
struct Work<'w> {
    budget: &'w mut SubstepBudget,
    substeps: u32,
    halvings: u32,
    trials: u32,
    fraction: f64,
}

/// One admitted delay request.
pub(super) struct Delay<'a> {
    context: &'a Context,
    stepper: Stepper<'a>,
    target: f64,
}

impl<'a> Delay<'a> {
    pub(super) fn new(context: &'a Context, target: f64) -> Self {
        let stepper = Stepper {
            model: &context.model,
            laws: &context.laws,
            provider: context.provider,
        };
        Self {
            context,
            stepper,
            target,
        }
    }

    /// Scans, localizes the first crossing, and checks the candidate.
    pub(super) fn build(
        self,
        source: &SuspensionState,
        budget: &mut SubstepBudget,
    ) -> Result<(SuspensionState, DelayReceipt), SuspensionError> {
        let residual = self.context.model.residual();
        let mut work = Work {
            budget,
            substeps: 0,
            halvings: 0,
            trials: 0,
            fraction: 0.0,
        };
        let mut cut = Cut {
            time: source.time,
            origin: source.time,
            field: source.dissolved.clone(),
            grains: source.grains.clone(),
        };
        // Without grains no guard exists, and the checker refuses an empty family.
        let thresholds = vec![residual; guards(&source.grains)];
        let (last, arrival) = loop {
            let step = self.scan(&cut, &mut work)?;
            if !thresholds.is_empty() {
                let ticks = (cut.time.to_bits(), step.cut.time.to_bits());
                let mut upper = None;
                let flow = Stocks {
                    delay: &self,
                    start: &cut,
                    bracket: (cut.time, step.cut.time),
                    step: &step,
                    upper: &mut upper,
                    work: &mut work,
                };
                let found = match CrossingSearch::locate(flow, &thresholds, ticks.0, ticks.1) {
                    Ok(CrossingOutcome::Clear(_)) => None,
                    Ok(CrossingOutcome::Found(search)) => Some(self.localize(search, &cut)?),
                    Err(error) => return Err(refusal(error)),
                };
                if let Some(bracket) = found {
                    let next = upper.unwrap_or(step.cut);
                    let arrival = event(bracket, &next)?;
                    break (next, arrival);
                }
            }
            let next = step.cut;
            let reached = next.time == self.target;
            cut = next;
            if reached {
                break (cut, Arrival::Horizon { at: self.target });
            }
        };
        let (time, dissolved, grains) = self.stepper.finish(last)?;
        let candidate = SuspensionState {
            time,
            dissolved,
            grains,
        };
        let measured = measure(self.context, &candidate)?;
        let mut deposited = 0.0;
        for (before, after) in source.grains.iter().zip(&candidate.grains) {
            // Nonnegative finite words: bit order is value order.
            if before.id != after.id || after.stock.to_bits() > before.stock.to_bits() {
                return Err(NumericalError::Parameter("nonincreasing grain stock").into());
            }
            deposited += before.stock - after.stock;
        }
        let receipt = DelayReceipt {
            from: source.time,
            arrival,
            substeps: work.substeps,
            halvings: work.halvings,
            event_trials: work.trials,
            deposited,
            total_salt: measured.total_salt,
            mass_error: measured.mass_error,
            minimum_dissolved: measured.minimum_dissolved,
            minimum_stock: measured.minimum_stock,
            max_cell_fraction: work.fraction,
        };
        Ok((candidate, receipt))
    }

    /// One accepted scan sub-step, halving on excessive loss or rate decrease.
    fn scan(&self, cut: &Cut, work: &mut Work<'_>) -> Result<Step, SuspensionError> {
        let mut cap = self.stepper.cap(&cut.grains)?;
        let mut halvings = 0;
        loop {
            let end = next_end(cut.time, self.target, cap)?;
            work.budget.spend()?;
            match self.stepper.step(cut, end) {
                Ok(step) => {
                    work.substeps = work.substeps.saturating_add(1);
                    work.fraction = work.fraction.max(step.fraction);
                    return Ok(step);
                }
                Err(Fault::Long) if halvings < MAX_HALVINGS => {
                    halvings += 1;
                    work.halvings = work.halvings.saturating_add(1);
                    // The horizon may have shortened the attempted interval.
                    cap = (end - cut.time) / 2.0;
                }
                Err(Fault::Long) => return Err(SuspensionError::StepTooLong),
                Err(Fault::Refused(error)) => return Err(error),
            }
        }
    }

    /// One localization reading on the accepted step's trajectory.
    fn trial(
        &self,
        start: &Cut,
        step: &Step,
        word: f64,
        (lo, hi): (f64, f64),
        work: &mut Work<'_>,
    ) -> Result<Cut, SuspensionError> {
        if work.trials >= self.context.model.stepping().max_event_iterations {
            return Err(SuspensionError::EventUnresolved { lo, hi });
        }
        work.budget.spend()?;
        work.trials += 1;
        if let Trajectory::Midpoint(displacements) = &step.trajectory {
            return self
                .stepper
                .interpolate(start, &step.cut, displacements, word);
        }
        match self.stepper.step(start, word) {
            Ok(step) => Ok(step.cut),
            Err(Fault::Long) => Err(SuspensionError::StepTooLong),
            Err(Fault::Refused(error)) => Err(error),
        }
    }

    /// Splits at `word`; a word outside `(lo, hi)` falls back to the tick midpoint.
    ///
    /// Returns `true` when the read word is the new `lo`.
    fn split<F>(&self, search: &mut CrossingSearch<F>, word: f64) -> Result<bool, SuspensionError>
    where
        F: CrossingFlow<Value = f64, Error = SuspensionError>,
    {
        let lo = search.bracket().lo();
        #[cfg(test)]
        let word = self.stepper.provider.propose.map_or(word, |propose| {
            let hi = f64::from_bits(search.bracket().hi());
            propose(f64::from_bits(lo), hi, word)
        });
        match search.split(word.to_bits()) {
            Err(CrossingError::Order) => search.bisect(1).map(drop),
            split => split,
        }
        .map_err(refusal)?;
        Ok(search.bracket().lo() != lo)
    }

    /// Narrows the checked bracket `(start, scan end]` and returns it.
    ///
    /// Closed-form seed and ulp walk when every law is a sink law; then
    /// Illinois with a bisection fallback. Values come from the checked readings.
    fn localize<F>(
        &self,
        mut search: CrossingSearch<F>,
        start: &Cut,
    ) -> Result<CrossingBracket<f64>, SuspensionError>
    where
        F: CrossingFlow<Value = f64, Error = SuspensionError>,
    {
        let residual = self.context.model.residual();
        let tolerance = self.context.model.stepping().event_time_tolerance;
        let settled = |lo: f64, hi: f64| hi - lo <= tolerance || lo.next_up() >= hi;
        let ends = |b: &CrossingBracket<f64>| (f64::from_bits(b.lo()), f64::from_bits(b.hi()));
        // Signs use every guard. Secant values use only the grains that cross at
        // the scan end, so a grain far from its threshold adds no kink.
        let crossing = search.bracket().crossed();
        let value = |stocks: &[f64]| {
            let crossed = stocks.iter().enumerate();
            let crossed = crossed.filter(|&(id, _)| crossing & (1 << id) != 0);
            crossed.fold(f64::INFINITY, |least, (_, stock)| {
                least.min(stock - residual)
            })
        };
        let (mut lo, mut hi) = ends(search.bracket());
        let (mut f_lo, mut f_hi) = (
            value(search.bracket().lower()),
            value(search.bracket().upper()),
        );
        if !settled(lo, hi)
            && let Some(duration) = self.stepper.crossing(&start.grains)?
        {
            let mut word = (start.time + duration).clamp(lo.next_up(), hi.next_down());
            for _ in 0..WALK {
                let below = self.split(&mut search, word)?;
                (lo, hi) = ends(search.bracket());
                if below {
                    f_lo = value(search.bracket().lower());
                    word = lo.next_up();
                } else {
                    f_hi = value(search.bracket().upper());
                    word = hi.next_down();
                }
                if settled(lo, hi) || word <= lo || word >= hi {
                    break;
                }
            }
        }
        // Illinois: halve the retained end value after two moves of the same end.
        // A zero value at `hi` puts the secant root on `hi`; probe the word below once.
        let (mut moved_lo, mut bisect, mut nudged) = (None, false, false);
        let mut window = (hi - lo, 0u8);
        while !settled(lo, hi) {
            let width = hi - lo;
            let mut word = f64::NAN;
            if f_hi == 0.0 && !nudged {
                (word, nudged) = (hi.next_down(), true);
            } else if !bisect && f_lo > 0.0 && f_hi < 0.0 {
                word = hi - f_hi * (width / (f_hi - f_lo));
            }
            if word.is_nan() || word <= lo || word >= hi {
                word = lo + width / 2.0;
                if word <= lo || word >= hi {
                    word = lo.next_up();
                }
            }
            let below = self.split(&mut search, word)?;
            (lo, hi) = ends(search.bracket());
            if below {
                f_lo = value(search.bracket().lower());
                if moved_lo == Some(true) {
                    f_hi /= 2.0;
                }
                moved_lo = Some(true);
            } else {
                f_hi = value(search.bracket().upper());
                if moved_lo == Some(false) {
                    f_lo /= 2.0;
                }
                moved_lo = Some(false);
            }
            window.1 += 1;
            bisect = false;
            if window.1 == 3 {
                bisect = hi - lo > 0.5 * window.0;
                window = (hi - lo, 0);
            }
        }
        Ok(search.finish().1)
    }
}

/// The event arrival at the checked `hi`; `upper` is the cut there.
///
/// Guard `i` is grain id `i`, so the least index in contact is the smallest
/// pending id and the contact mask is the pending set.
fn event(crossing: CrossingBracket<f64>, upper: &Cut) -> Result<Arrival, SuspensionError> {
    let least = crossing.least();
    let grain = u8::try_from(least).ok().and_then(GrainId::new);
    let ends = (crossing.lower().get(least), crossing.upper().get(least));
    let (Some(grain), (Some(&stock_lo), Some(&stock_hi))) = (grain, ends) else {
        return Err(NumericalError::Parameter("event without a pending grain").into());
    };
    if upper.time.to_bits() != crossing.hi() {
        return Err(NumericalError::Parameter("event cut at the bracket end").into());
    }
    let bracket = Bracket {
        lo: f64::from_bits(crossing.lo()),
        hi: upper.time,
        stock_lo,
        stock_hi,
        crossing,
    };
    Ok(Arrival::Event {
        at: upper.time,
        grain,
        pending: Pending(bracket.crossing.crossed()),
        bracket,
    })
}

#[cfg(test)]
impl Delay<'_> {
    /// Reads the guards at `ticks` through a fresh flow on the sub-step from `start`.
    pub(super) fn reread(
        &self,
        start: &Cut,
        ticks: &[u64],
        budget: &mut SubstepBudget,
    ) -> Result<Vec<Vec<f64>>, SuspensionError> {
        let mut work = Work {
            budget,
            substeps: 0,
            halvings: 0,
            trials: 0,
            fraction: 0.0,
        };
        let step = self.scan(start, &mut work)?;
        let mut upper = None;
        let mut flow = Stocks {
            delay: self,
            start,
            step: &step,
            upper: &mut upper,
            work: &mut work,
            bracket: (start.time, self.target),
        };
        let width = guards(&start.grains);
        let read = |&tick: &u64| {
            let mut readings = vec![0.0; width];
            flow.read(tick, &mut readings).map(|()| readings)
        };
        ticks.iter().map(read).collect()
    }
}
