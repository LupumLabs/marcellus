//! Sampling at fixed physical times independently of the solver step.

mod grid;

use std::{
    iter::{FusedIterator, Peekable},
    ops::Range,
};

use super::{Flow, StepError, StepReport, TimeStep};

/// Why a schedule could not be used. No step has been attempted.
#[derive(Debug, Clone, Copy, PartialEq, thiserror::Error)]
#[non_exhaustive]
pub enum SamplingError {
    #[error("a sampling time must be finite and nonnegative, got {0} s")]
    Time(f64),
    #[error("the sampling interval must be finite and positive, got {0} s")]
    Interval(f64),
    #[error("a schedule needs at least one sample")]
    Empty,
    #[error("{count} intervals of {interval} s from {origin} s exceed the clock range")]
    Range {
        origin: f64,
        interval: f64,
        count: u32,
    },
    #[error("the clock cannot reliably separate samples {interval} s apart through {end} s")]
    Resolution { end: f64, interval: f64 },
    #[error(transparent)]
    Step(#[from] StepError),
}

/// A finite grid of times in seconds. Clone it to repeat an experiment.
///
/// The `k`th target is `origin + k * interval` for `k = 1..=count`, rounded
/// once. The origin itself is excluded. Solver steps can be adjusted to
/// land at a target, so changing the schedule can change the solution.
#[derive(Clone, Debug)]
pub struct SampleTimes {
    origin: f64,
    interval: f64,
    indices: Range<u32>,
}

impl SampleTimes {
    /// Checks the full time range in constant space and time. The interval
    /// must exceed the final clock spacing or be exactly one spacing with
    /// the origin aligned to it.
    pub fn new(origin: f64, interval: f64, count: u32) -> Result<Self, SamplingError> {
        check_time(origin)?;
        if !interval.is_finite() || interval <= 0.0 {
            return Err(SamplingError::Interval(interval));
        }
        if count == 0 {
            return Err(SamplingError::Empty);
        }
        let times = Self {
            origin,
            interval,
            indices: 0..count,
        };
        let end = times.target(count - 1);
        if !end.is_finite() {
            return Err(SamplingError::Range {
                origin,
                interval,
                count,
            });
        }
        // A rounding cell is at most this wide. At equal spacing two
        // successive midpoints could round to the same even word.
        let spacing = if end == f64::MAX {
            end - end.next_down()
        } else {
            end.next_up() - end
        };
        if !grid::resolves(interval, spacing, || origin % spacing == 0.0) {
            return Err(SamplingError::Resolution { end, interval });
        }
        Ok(times)
    }

    fn target(&self, index: u32) -> f64 {
        f64::from(index + 1).mul_add(self.interval, self.origin)
    }

    /// Keep only the remaining targets strictly after `time`. The original
    /// origin stays fixed even when resuming from a checkpoint between samples.
    pub fn after(mut self, time: f64) -> Result<Self, SamplingError> {
        check_time(time)?;
        self.indices.start = grid::first_after(self.indices.start, self.indices.end, |i| {
            self.target(i) <= time
        });
        Ok(self)
    }

    /// Run through the future targets only. Starting a run takes no steps.
    pub fn run<const D: usize>(
        self,
        flow: &mut Flow<D>,
        size: TimeStep,
    ) -> Result<Samples<'_, D>, SamplingError> {
        size.validate()?;
        let times = self.after(flow.time())?.peekable();
        Ok(Samples { flow, times, size })
    }
}

fn check_time(time: f64) -> Result<(), SamplingError> {
    if time.is_finite() && time >= 0.0 {
        Ok(())
    } else {
        Err(SamplingError::Time(time))
    }
}

impl Iterator for SampleTimes {
    type Item = f64;

    fn next(&mut self) -> Option<f64> {
        let index = self.indices.next()?;
        Some(self.target(index))
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        self.indices.size_hint()
    }
}

impl ExactSizeIterator for SampleTimes {}
impl FusedIterator for SampleTimes {}

/// A run that lends the live flow at one output time at a time. Dropping
/// it stops the run and leaves every committed step in place.
#[must_use = "advance the run with next_sample"]
pub struct Samples<'a, const D: usize> {
    flow: &'a mut Flow<D>,
    times: Peekable<SampleTimes>,
    size: TimeStep,
}

impl<const D: usize> Samples<'_, D> {
    /// How many outputs remain, including a target interrupted by a step error.
    pub fn remaining(&self) -> usize {
        self.times.len()
    }

    /// Lend the flow until the next call. `None` means all targets were reached.
    pub fn next_sample(&mut self) -> Result<Option<&Flow<D>>, StepError> {
        self.next_sample_with(|_, _| {})
    }

    /// Also inspect every committed solver step, for example to accumulate work.
    /// A failed step leaves the target pending and retains earlier steps.
    pub fn next_sample_with(
        &mut self,
        observe: impl FnMut(&Flow<D>, &StepReport),
    ) -> Result<Option<&Flow<D>>, StepError> {
        let Some(&end) = self.times.peek() else {
            return Ok(None);
        };
        self.flow.run_until(end, self.size, observe)?;
        self.times.next();
        Ok(Some(self.flow))
    }
}

impl<const D: usize> Flow<D> {
    /// Sample every `interval` seconds starting one interval from now.
    /// To preserve a time grid across restarts, use [`SampleTimes::run`].
    ///
    /// ```
    /// use navier::flow::{Domain, Flow, TimeStep, Viscosity};
    ///
    /// let mut flow = Flow::at_rest(Domain::periodic([1.0; 2])?, [8; 2], Viscosity::ZERO)?;
    /// let mut profile = flow.profile_averager(1)?;
    /// let mut run = flow.sample_every(0.125, 8, TimeStep::Fixed(0.05))?;
    /// while let Some(state) = run.next_sample()? {
    ///     profile.record_flow(state)?;
    /// }
    /// assert_eq!(profile.samples(), 8);
    /// assert_eq!(flow.time(), 1.0);
    /// # Ok::<(), Box<dyn std::error::Error>>(())
    /// ```
    pub fn sample_every(
        &mut self,
        interval: f64,
        count: u32,
        size: TimeStep,
    ) -> Result<Samples<'_, D>, SamplingError> {
        SampleTimes::new(self.time(), interval, count)?.run(self, size)
    }
}
