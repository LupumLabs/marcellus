//! Bounded time series of a single measured quantity.

use std::collections::TryReserveError;

use super::{ExactSum, Oscillation};
use crate::flow::ratio;

mod kernel;

/// A rejected measurement or query leaves the trace intact.
#[derive(Debug, thiserror::Error)]
#[non_exhaustive]
pub enum TraceError {
    #[error("a trace needs space for at least one measurement")]
    Empty,
    #[error("not enough memory for the trace")]
    Memory(#[from] TryReserveError),
    #[error("the trace already holds its limit of {0} measurements")]
    Full(usize),
    #[error("the measurement time must be finite, got {0}")]
    Time(f64),
    #[error("time {time} must follow the last measurement at {previous}")]
    Order { previous: f64, time: f64 },
    #[error("the measured value must be finite, got {0}")]
    Value(f64),
    #[error(
        "a window needs at least two samples and must fit the trace of capacity {capacity}, got {last}"
    )]
    Window { last: usize, capacity: usize },
    #[error(
        "tolerances must be finite and nonnegative, got absolute {absolute} and relative {relative}"
    )]
    Tolerance { absolute: f64, relative: f64 },
}

/// A scalar time series with a fixed sample limit. Recording never grows
/// the allocation or evicts old measurements.
///
/// ```
/// use navier::flow::{Domain, Flow, TimeStep, Viscosity, diagnostics::Trace};
///
/// let channel = Domain::channel([2.0, 1.0])?;
/// let mut flow = Flow::at_rest(channel, [16, 8], Viscosity::new(0.1)?)?
///     .with_force([0.8, 0.0])?;
/// let mut energy = Trace::new(40)?;
/// let mut run = flow.sample_every(0.5, 40, TimeStep::Cfl(0.8))?;
/// while let Some(state) = run.next_sample()? {
///     energy.record(state.time(), state.kinetic_energy())?;
///     if energy.is_steady(6, 1e-10, 1e-5)? == Some(true) {
///         break;
///     }
/// }
/// assert_eq!(energy.is_steady(6, 1e-10, 1e-5)?, Some(true));
/// # Ok::<(), Box<dyn std::error::Error>>(())
/// ```
#[derive(Debug)]
pub struct Trace {
    samples: Vec<(f64, f64)>,
    capacity: usize,
}

/// A contiguous suffix of at least two readings in strictly increasing time.
struct Window<'a> {
    readings: &'a [(f64, f64)],
}

impl Window<'_> {
    fn twice_duration(&self) -> ExactSum {
        let start = self.readings[0].0;
        let end = self.readings[self.readings.len() - 1].0;
        let mut elapsed = ExactSum::ZERO;
        elapsed.add_scaled_difference(2.0, end, start);
        elapsed
    }

    fn twice_area(&self) -> ExactSum {
        let mut area = ExactSum::ZERO;
        kernel::trapezoids(
            self.readings[0],
            &self.readings[1..],
            &mut |value, end, start| {
                area.add_scaled_difference(value, end, start);
            },
        );
        area
    }
}

impl Trace {
    /// Reserve all storage for at most `capacity` measurements.
    pub fn new(capacity: usize) -> Result<Self, TraceError> {
        if capacity == 0 {
            return Err(TraceError::Empty);
        }
        let mut samples = Vec::new();
        samples.try_reserve_exact(capacity)?;
        Ok(Self { samples, capacity })
    }

    pub fn capacity(&self) -> usize {
        self.capacity
    }

    /// All (time, value) pairs in increasing time order.
    pub fn samples(&self) -> &[(f64, f64)] {
        &self.samples
    }

    /// Discard the measurements and reuse the storage for a new run.
    pub fn reset(&mut self) {
        self.samples.clear();
    }

    /// Append one finite observation. Times must rise strictly and may be uneven.
    pub fn record(&mut self, time: f64, value: f64) -> Result<(), TraceError> {
        if self.samples.len() == self.capacity {
            return Err(TraceError::Full(self.capacity));
        }
        if !time.is_finite() {
            return Err(TraceError::Time(time));
        }
        if let Some(&(previous, _)) = self.samples.last()
            && time <= previous
        {
            return Err(TraceError::Order { previous, time });
        }
        if !value.is_finite() {
            return Err(TraceError::Value(value));
        }
        self.samples.push((time, value));
        Ok(())
    }

    /// Measure complete periods when [`Oscillation::of`] can resolve them.
    pub fn oscillation(&self) -> Option<Oscillation> {
        Oscillation::of(self.samples())
    }

    fn window(&self, last: usize) -> Result<Option<Window<'_>>, TraceError> {
        if !(2..=self.capacity).contains(&last) {
            return Err(TraceError::Window {
                last,
                capacity: self.capacity,
            });
        }
        Ok(self.samples.len().checked_sub(last).map(|start| Window {
            readings: &self.samples[start..],
        }))
    }

    /// Mean over the last `last` readings with linear interpolation in time. A short step carries less weight than a long one.
    ///
    /// The quotient rounds once, even if the integral or the elapsed time
    /// would overflow. Choose 2 through the trace capacity. Returns `None`
    /// until enough readings exist.
    ///
    /// ```
    /// use navier::flow::diagnostics::Trace;
    /// let mut speed = Trace::new(3)?;
    /// for (t, u) in [(0.0, 0.0), (1.0, 2.0), (4.0, 8.0)] {
    ///     speed.record(t, u)?;
    /// }
    /// assert_eq!(speed.time_mean(3)?, Some(4.0));
    /// assert_eq!(speed.time_integral(3)?, Some(16.0));
    /// # Ok::<(), Box<dyn std::error::Error>>(())
    /// ```
    pub fn time_mean(&self, last: usize) -> Result<Option<f64>, TraceError> {
        Ok(self
            .window(last)?
            .map(|window| ratio::quotient(window.twice_area(), &window.twice_duration())))
    }

    /// Signed time integral over the same window as [`Self::time_mean`].
    /// Uses the trapezoidal rule with a single final rounding. An integral
    /// outside the rounding range becomes signed infinity.
    pub fn time_integral(&self, last: usize) -> Result<Option<f64>, TraceError> {
        Ok(self
            .window(last)?
            .map(|window| window.twice_area().scaled_total(0.5, 1.0)))
    }

    /// Is the range over the last `last` readings at most
    /// `absolute + relative * max(|reading|)` in that window?
    ///
    /// The comparison is exact on the supplied binary64 values. Both
    /// tolerances must be finite and nonnegative. The window must fit in
    /// this trace and contain at least two readings. Returns `None` until
    /// it fills. This checks one sampled signal. It cannot detect motion
    /// between observations or establish convergence of the flow.
    pub fn is_steady(
        &self,
        last: usize,
        absolute: f64,
        relative: f64,
    ) -> Result<Option<bool>, TraceError> {
        let window = self.window(last)?;
        if !(absolute.is_finite() && absolute >= 0.0 && relative.is_finite() && relative >= 0.0) {
            return Err(TraceError::Tolerance { absolute, relative });
        }
        let Some(Window { readings }) = window else {
            return Ok(None);
        };
        Ok(Some(kernel::steady(
            readings[0].1,
            &readings[1..],
            absolute,
            relative,
            |(a, b, c), (x, y)| {
                // A range and its threshold can both exceed f64::MAX.
                let mut excess = ExactSum::new();
                excess.add_terms([a, b, c]);
                excess.add_scaled_product(1.0, x, y);
                excess.is_finite() && excess.sign() <= 0
            },
        )))
    }
}
