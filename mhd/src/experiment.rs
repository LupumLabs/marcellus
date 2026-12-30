//! Bounded stepping to physical output times.
//!
//! The solver owns the clock and the application owns the observations.
//! [`Run`] returns one ordinary receipt per accepted step. Stop anywhere to
//! inspect the state, change the drive, cancel work or publish a snapshot.
//! Changing the observation times can change the numerical trajectory.
//!
//! ```
//! use mhd::{case::{Case, grid}, experiment::{PeriodicSample, Run}};
//!
//! let case = Case::uniform(grid([3; 3], [3.0; 3])?, 2.0, 0.125, 3.0, [0.0, 1.0, 0.0])?;
//! let mut state = case.uniform_state([1.0, 0.0, 0.0], 0.0)?;
//! let mut run = Run::new(0.04, 10)?;
//! let mut trace = Vec::new();
//! for target in [0.1, 0.2, 0.3] {
//!     while let Some(receipt) = run.step(state.time(), target, |dt| {
//!         state.advance(dt, case.limits(), &mut case.budget()?)
//!     })? {
//!         trace.push(PeriodicSample::from(&receipt));
//!     }
//!     assert_eq!(state.time(), target);
//! }
//! assert!(trace.windows(2).all(|w| w[0].endpoint_time() == w[1].source_time()));
//! # Ok::<(), Box<dyn std::error::Error>>(())
//! ```

use num_rational::BigRational as Q;

use crate::{
    EnergyLedger, OwnedStepReceipt, StepReceipt, binary64,
    eddy::{Drive, EddyError, EddyState, Receipt},
};

mod drift;
#[cfg(test)]
mod tests;

pub use drift::{CoupledTrajectory, DriftBounds, DriftOverflow};

/// A clock refusal occurs before calling the solver.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
#[non_exhaustive]
pub enum ClockError {
    /// The step cap is invalid.
    #[error("maximum timestep must be finite and positive")]
    StepSize,
    /// Physical times must be finite, nonnegative and ordered.
    #[error("expected finite times with 0 <= current <= target")]
    Time,
    /// Rounding prevents a strictly later time at or below the target.
    #[error("no representable progress toward the target under the step cap")]
    Resolution,
    /// The run exhausted its accepted-step allowance.
    #[error("step limit exhausted before reaching the target")]
    Exhausted,
}

/// Failure of a single attempt. Earlier accepted steps remain installed.
#[derive(Debug, thiserror::Error)]
#[non_exhaustive]
pub enum RunError<E> {
    /// No solver work was attempted.
    #[error(transparent)]
    Clock(#[from] ClockError),
    /// The solver retains its own refusal and work accounting semantics.
    #[error("step refused: {0}")]
    Step(#[source] E),
}

/// A timestep ceiling in seconds and a shared count of accepted steps.
/// Numerical limits, cancellation and work budgets stay with the native solve.
#[derive(Debug)]
pub struct Run {
    max_dt: f64,
    remaining: u32,
}

impl Run {
    /// Bound each solver duration and the total number of accepted steps.
    pub fn new(max_dt: f64, steps: u32) -> Result<Self, ClockError> {
        if !max_dt.is_finite() || max_dt <= 0.0 {
            return Err(ClockError::StepSize);
        }
        Ok(Self {
            max_dt,
            remaining: steps,
        })
    }

    /// Number of further steps this run may accept across all targets.
    pub const fn remaining(&self) -> u32 {
        self.remaining
    }

    /// Advance once toward `target` in s, or return `None` exactly at target.
    ///
    /// Supply the actual state time before each call. On success `advance`
    /// must install `time + dt` with ordinary binary64 rounding, as the
    /// periodic, Hall-CT and coupled Hall solvers do. On refusal this run
    /// keeps its allowance. Retry with the same target and the live clock.
    ///
    /// Use the largest allowed duration for the interior. Split the final
    /// two steps evenly when possible to avoid a very short last step.
    pub fn step<T, E>(
        &mut self,
        time: f64,
        target: f64,
        advance: impl FnOnce(f64) -> Result<T, E>,
    ) -> Result<Option<T>, RunError<E>> {
        if !(time.is_finite() && target.is_finite() && 0.0 <= time && time <= target) {
            return Err(ClockError::Time.into());
        }
        if time == target {
            return Ok(None);
        }
        let dt = duration(time, target, self.max_dt)?;
        self.attempt(dt, advance).map(Some)
    }

    /// Advance one exact winding step toward a binary64 target time in s.
    /// The winding clock is rational. A remaining gap that cannot be
    /// represented by one duration is filled over successive calls.
    pub fn eddy(
        &mut self,
        state: &mut EddyState<'_>,
        target: f64,
        drive: &[Drive],
    ) -> Result<Option<Receipt>, RunError<EddyError>> {
        let target = Q::from_float(target).ok_or(ClockError::Time)?;
        let now = state.time().ratio();
        if target < *now {
            return Err(ClockError::Time.into());
        }
        if target == *now {
            return Ok(None);
        }
        let gap = target - now;
        let cap = Q::from_float(self.max_dt).expect("finite step cap");
        let dt = if gap > cap {
            self.max_dt
        } else {
            // All accepted durations are dyadic multiples of the least
            // subnormal. Round down to stay inside the exact interval.
            let word = binary64::nearest(gap.numer().clone(), gap.denom().magnitude(), 0);
            if Q::from_float(word).expect("bounded gap") > gap {
                word.next_down()
            } else {
                word
            }
        };
        self.attempt(dt, |dt| state.advance(dt, drive)).map(Some)
    }

    fn attempt<T, E>(
        &mut self,
        dt: f64,
        advance: impl FnOnce(f64) -> Result<T, E>,
    ) -> Result<T, RunError<E>> {
        let next = self.remaining.checked_sub(1).ok_or(ClockError::Exhausted)?;
        let receipt = advance(dt).map_err(RunError::Step)?;
        self.remaining = next;
        Ok(receipt)
    }
}

fn duration(time: f64, target: f64, cap: f64) -> Result<f64, ClockError> {
    let gap = target - time;
    let full = gap.min(cap);
    let endpoint = time + full;
    if endpoint == target {
        return Ok(full);
    }
    if endpoint <= time {
        return Err(ClockError::Resolution);
    }
    // Even a rounded subtraction followed by addition can miss the target.
    // A halfway point puts the next subtraction in the exact Sterbenz range.
    let split = (gap * 0.5).min(cap);
    let mid = time + split;
    // Rounding down at the midpoint can leave more than a capped step.
    if time < mid && mid <= target && mid + (target - mid).min(cap) == target {
        Ok(split)
    } else if endpoint < target {
        Ok(full)
    } else {
        Err(ClockError::Resolution)
    }
}

/// Compact quasi-static trajectory row without the mesh or per-cell fields.
/// The two Hall solvers already return owned scalar step receipts.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct PeriodicSample {
    source_time: f64,
    endpoint_time: f64,
    duration: f64,
    step: u64,
    coupling_iterations: u32,
    max_momentum_residual: f64,
    max_divergence: f64,
    max_current_residual_amperes: f64,
    energy: EnergyLedger,
    energy_balance_ceiling: f64,
}

impl PeriodicSample {
    /// Start of the accepted step in s.
    pub const fn source_time(&self) -> f64 {
        self.source_time
    }

    /// Installed time in s.
    pub const fn endpoint_time(&self) -> f64 {
        self.endpoint_time
    }

    /// Solver duration before clock rounding in s.
    pub const fn duration(&self) -> f64 {
        self.duration
    }

    /// Installed step index.
    pub const fn step(&self) -> u64 {
        self.step
    }

    /// Trials used.
    pub const fn coupling_iterations(&self) -> u32 {
        self.coupling_iterations
    }

    /// Maximum momentum residual in m/s².
    pub const fn max_momentum_residual(&self) -> f64 {
        self.max_momentum_residual
    }

    /// Maximum velocity divergence in 1/s.
    pub const fn max_divergence(&self) -> f64 {
        self.max_divergence
    }

    /// Maximum continuity residual in A.
    pub const fn max_current_residual_amperes(&self) -> f64 {
        self.max_current_residual_amperes
    }

    /// Energy and measured work in J.
    pub const fn energy(&self) -> &EnergyLedger {
        &self.energy
    }

    /// Outward bound on the full step balance magnitude in J.
    pub const fn energy_balance_ceiling(&self) -> f64 {
        self.energy_balance_ceiling
    }
}

impl From<&StepReceipt<'_>> for PeriodicSample {
    fn from(r: &StepReceipt<'_>) -> Self {
        Self {
            source_time: r.source_time(),
            endpoint_time: r.endpoint_time(),
            duration: r.duration(),
            step: r.step(),
            coupling_iterations: r.coupling_iterations(),
            max_momentum_residual: r.max_momentum_residual(),
            max_divergence: r.max_divergence(),
            max_current_residual_amperes: r.electric().max_residual_amperes(),
            energy: *r.energy(),
            energy_balance_ceiling: r.energy_balance_ceiling(),
        }
    }
}

impl From<&OwnedStepReceipt> for PeriodicSample {
    fn from(r: &OwnedStepReceipt) -> Self {
        Self {
            source_time: r.source_time(),
            endpoint_time: r.endpoint_time(),
            duration: r.duration(),
            step: r.step(),
            coupling_iterations: r.coupling_iterations(),
            max_momentum_residual: r.max_momentum_residual(),
            max_divergence: r.max_divergence(),
            max_current_residual_amperes: r.max_current_residual_amperes(),
            energy: *r.energy(),
            energy_balance_ceiling: r.energy_balance_ceiling(),
        }
    }
}
