//! Bounded field and lumped circuit experiments on a fixed time grid.
//!
//! A schedule selects states after completed steps. It leaves the caller
//! in control of each step, including the drive, errors and checkpointing.

use std::fmt;

mod clock;
mod coupled;
mod estimate;
mod meter;
mod series;
mod transient;

pub use coupled::{CoupledLoops, CoupledRun, CoupledStep, LoopDrive};
pub use series::{SeriesRlc, SeriesRun, SeriesState, SeriesStep};
pub use transient::{CircuitEnergy, TransientError};

/// A sampling period in seconds on a bounded uniform time grid.
///
/// The grid includes step zero. For each nonnegative integer `k`, take the
/// state nearest to `k * period`. An exact halfway case uses the earlier
/// state. The last step includes its whole half-step window. No state is
/// used twice. Selection treats both binary64 durations as exact numbers.
///
/// Use the solver's absolute step number, including after loading a
/// checkpoint. Neither elapsed-time sums nor a sampling cursor are needed.
///
/// ```
/// use max::experiment::Schedule;
///
/// let plan = Schedule::new(0.25, 0.625, 10)?;
/// let steps: Vec<_> = (0..=plan.steps())
///     .filter_map(|n| plan.at(n).map(|sample| sample.step()))
///     .collect();
/// assert_eq!(steps, [0, 2, 5, 7, 10]);
/// assert_eq!(plan.at(7).unwrap().index(), 3);
/// # Ok::<(), max::experiment::ScheduleError>(())
/// ```
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Schedule {
    dt: f64,
    period: f64,
    steps: u64,
}

/// One observation. Use the integer indices for identity at large times
/// where adjacent binary64 timestamps can coincide.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Sample {
    index: u64,
    step: u64,
    target: f64,
    time: f64,
}

impl Sample {
    /// Observation number, starting at zero.
    pub const fn index(&self) -> u64 {
        self.index
    }

    /// Absolute solver step.
    pub const fn step(&self) -> u64 {
        self.step
    }

    /// Requested time in s, rounded for display.
    pub const fn target(&self) -> f64 {
        self.target
    }

    /// Actual time of the state in s, rounded for display.
    pub const fn time(&self) -> f64 {
        self.time
    }
}

/// Why a sampling grid cannot be used.
#[derive(Clone, Copy, Debug, PartialEq)]
#[non_exhaustive]
pub enum ScheduleError {
    /// The time step in s was nonpositive or nonfinite.
    TimeStep(f64),
    /// The period in s was nonfinite or shorter than one step.
    Period {
        /// Time step in s.
        dt: f64,
        /// Requested period in s.
        period: f64,
    },
    /// More than 2^53 steps were requested.
    Steps(u64),
    /// An observation time or the end of the run would overflow.
    Time,
}

impl fmt::Display for ScheduleError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::TimeStep(dt) => write!(f, "expected a finite positive time step, got {dt} s"),
            Self::Period { dt, period } => {
                write!(
                    f,
                    "expected a finite period of at least {dt} s, got {period} s"
                )
            }
            Self::Steps(n) => write!(f, "{n} steps exceed the sampling limit of 2^53"),
            Self::Time => f.write_str("sampling times exceed the range of finite seconds"),
        }
    }
}

impl std::error::Error for ScheduleError {}

impl Schedule {
    /// Sample every `period` seconds, through `steps` steps of `dt` seconds.
    /// A run of zero steps samples only its initial state.
    pub fn new(dt: f64, period: f64, steps: u64) -> Result<Self, ScheduleError> {
        if !dt.is_finite() || dt <= 0.0 {
            return Err(ScheduleError::TimeStep(dt));
        }
        if !period.is_finite() || period < dt {
            return Err(ScheduleError::Period { dt, period });
        }
        if steps > 1 << 53 {
            return Err(ScheduleError::Steps(steps));
        }
        let plan = Self { dt, period, steps };
        if !(steps as f64 * dt).is_finite() || !((plan.samples() - 1) as f64 * period).is_finite() {
            return Err(ScheduleError::Time);
        }
        Ok(plan)
    }

    /// Time step in seconds.
    pub fn dt(&self) -> f64 {
        self.dt
    }

    /// Nominal interval between observations in seconds.
    pub fn period(&self) -> f64 {
        self.period
    }

    /// Number of steps in the run.
    pub fn steps(&self) -> u64 {
        self.steps
    }

    /// Total number of observations, including the initial state.
    pub fn samples(&self) -> u64 {
        clock::through(self.steps, self.dt.to_bits(), self.period.to_bits()) + 1
    }

    /// The observation at this step, if selected and within the run.
    pub fn at(&self, step: u64) -> Option<Sample> {
        if step > self.steps {
            return None;
        }
        let index = clock::sample(step, self.dt.to_bits(), self.period.to_bits())?;
        Some(Sample {
            index,
            step,
            target: index as f64 * self.period,
            time: step as f64 * self.dt,
        })
    }
}
