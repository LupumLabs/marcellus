//! A signed error sample in, a signed regulation request out.
//!
//! Callers choose a scale and a sampling interval. The governor owns
//! its history. It has no clock and does not apply the requested action.

/// Error for one sampling interval, in signed counts.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Impulse(pub i16);

/// Requested correction, in the same counts as the input.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Action(pub i16);

/// A regulator advanced by exactly one sample per call.
///
/// The signal types bound each exchange. Stability depends on the
/// implementation and on how the caller closes the feedback loop.
///
/// # Examples
///
/// A dispatcher targets 32 queued jobs. Each tick it adds the requested
/// correction to a baseline of eight admissions and enforces a cap of 16.
/// Reuse the governor across ticks so earlier samples still contribute.
///
/// ```
/// use max::governor::{Action, CoupledGovernor, Governor, Impulse};
///
/// fn admission_budget(governor: &mut impl Governor, queued: u8) -> u16 {
///     let error = 32 - i16::from(queued);
///     let Action(delta) = governor.step(Impulse(error));
///     8_u16.saturating_add_signed(delta).min(16)
/// }
///
/// let mut governor = CoupledGovernor::default();
/// assert_eq!(admission_budget(&mut governor, 48), 2);
/// assert_eq!(admission_budget(&mut governor, 32), 5); // At target, still below baseline.
/// assert_eq!(admission_budget(&mut governor, 0), 16);
/// assert_eq!(admission_budget(&mut governor, 96), 0);
/// ```
pub trait Governor {
    /// Consume one error sample and return the new regulation request.
    fn step(&mut self, error: Impulse) -> Action;
}

/// Two damped modes, initially at rest.
///
/// The slow mode moves one quarter of the way toward the input and
/// the fast mode moves halfway. Each new mode and their mean round
/// toward zero. The mean is the requested action.
///
/// The modes stay within the largest input magnitude seen so far.
/// From any state, 37 consecutive zero samples suffice to reach rest.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct CoupledGovernor {
    slow: i16,
    fast: i16,
}

impl Governor for CoupledGovernor {
    fn step(&mut self, error: Impulse) -> Action {
        let input = i32::from(error.0);
        let slow = (3 * i32::from(self.slow) + input) / 4;
        let fast = (i32::from(self.fast) + input) / 2;
        let mean = (slow + fast) / 2;
        // The widened sums use at most four i16 terms. Each truncated
        // average lies between its operands, so narrowing is exact.
        *self = Self {
            slow: slow as i16,
            fast: fast as i16,
        };
        Action(mean as i16)
    }
}

/// A capped integral controller with a quiet band around zero.
///
/// Outside the band the excess error changes the stored bias, limited
/// by `rise` or `fall` per sample. Saturation discards the excess. The
/// action follows the bias only when it agrees with the error's sign.
/// The rate limits apply to the bias while integrating. A sign change
/// or a sample in the band can silence the action immediately.
///
/// Inside the band the bias halves toward zero, reaching rest in at
/// most 15 samples. Sustained demand beyond the opposite edge of the
/// band reverses the action within `limit + 1` samples.
///
/// # Examples
///
/// Start with a budget of eight admissions. Allow an error of two
/// queued jobs and cut admissions faster than they recover.
///
/// ```
/// use max::governor::{Action, BoundedGovernor, Governor, Impulse};
///
/// let mut regulator = BoundedGovernor::new(8, 2, 1, 4).unwrap();
/// let mut budget = |queued: u8| {
///     let Action(delta) = regulator.step(Impulse(32 - i16::from(queued)));
///     8 + delta
/// };
/// assert_eq!(budget(42), 4);
/// assert_eq!(budget(34), 8);
/// assert_eq!(budget(20), 8);
/// assert_eq!(budget(20), 8);
/// assert_eq!(budget(20), 9);
/// ```
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BoundedGovernor {
    limit: i16,
    deadband: i16,
    rise: i16,
    fall: i16,
    bias: i16,
}

impl BoundedGovernor {
    /// Start at rest. The symmetric limit and both rates must be positive.
    /// The inclusive deadband radius must leave room for demand of either
    /// sign, so it must be in `0..i16::MAX`. All parameters are counts.
    pub const fn new(limit: i16, deadband: i16, rise: i16, fall: i16) -> Option<Self> {
        if limit <= 0 || deadband < 0 || deadband == i16::MAX || rise <= 0 || fall <= 0 {
            return None;
        }
        Some(Self {
            limit,
            deadband,
            rise,
            fall,
            bias: 0,
        })
    }

    /// Signed history retained for the next sample, even when the action is zero.
    pub const fn bias(&self) -> i16 {
        self.bias
    }
}

impl Governor for BoundedGovernor {
    fn step(&mut self, error: Impulse) -> Action {
        use core::cmp::{max, min};

        let input = i32::from(error.0);
        let band = i32::from(self.deadband);
        let bias = i32::from(self.bias);
        let (delta, rising) = if input > band {
            (min(input - band, i32::from(self.rise)), true)
        } else if input < -band {
            (max(input + band, -i32::from(self.fall)), false)
        } else {
            self.bias /= 2;
            return Action(0);
        };
        // The sum of two signed 16-bit counts fits before the clamp.
        let limit = i32::from(self.limit);
        let next = (bias + delta).clamp(-limit, limit);
        self.bias = next as i16;
        Action(if rising {
            max(0, self.bias)
        } else {
            min(0, self.bias)
        })
    }
}
