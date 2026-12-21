//! Stateless, policy-level RLVR graders strictly separated from verification.
//!
//! Graders consume only verified [`Verdict`] outcomes and exact [`WorkUsage`],
//! enforcing reward dominance invariants: a mathematically settled outcome
//! (`Certified` or `Refuted`) strictly outscores any `Inconclusive` or `Refused`
//! attempt regardless of work spent.

use navier_core::{Verdict, WorkBudget, WorkUsage};
use num_bigint::BigUint;
use num_integer::Integer;
use num_traits::{ToPrimitive, Zero};
use thiserror::Error;

/// Invalid configuration for a reward grader.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum GraderError {
    /// Base settled reward must be finite and strictly positive.
    #[error("settled_reward must be finite and strictly positive")]
    InvalidSettledReward,
    /// Efficiency penalty fraction must lie in `[0.0, 0.5)` so settled outcomes
    /// always retain at least half the base reward (`>= 0.5 * settled_reward > 0.0`).
    #[error("efficiency_fraction must be finite and in [0.0, 0.5)")]
    InvalidEfficiencyFraction,
}

/// Pure scalar grading output produced from a verified outcome and usage.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct GradedOutcome {
    /// Final scalar reward for RL optimization.
    pub reward: f64,
    /// Whether the underlying mathematical claim was settled (`Certified` or `Refuted`).
    pub settled: bool,
    /// Efficiency penalty subtracted from a settled reward (`0.0` when unsettled).
    pub work_penalty: f64,
}

/// Binary verifiable reward grader with optional bounded work-efficiency shaping.
///
/// Invariant:
/// - `Certified` or `Refuted`: `reward = max(settled_reward * (1 - efficiency_fraction * work_ratio), 0.5 * settled_reward)`,
///   guaranteed `>= 0.5 * settled_reward > 0.0` in IEEE-754 floating-point arithmetic.
/// - `Inconclusive` or `Refused`: `reward = 0.0`.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct BinaryVerdictGrader {
    settled_reward: f64,
    efficiency_fraction: f64,
}

impl Default for BinaryVerdictGrader {
    fn default() -> Self {
        Self {
            settled_reward: 1.0,
            efficiency_fraction: 0.0,
        }
    }
}

impl BinaryVerdictGrader {
    /// Constructs a validated grader.
    pub fn new(settled_reward: f64, efficiency_fraction: f64) -> Result<Self, GraderError> {
        if !settled_reward.is_finite() || settled_reward <= 0.0 {
            return Err(GraderError::InvalidSettledReward);
        }
        if !efficiency_fraction.is_finite() || !(0.0..0.5).contains(&efficiency_fraction) {
            return Err(GraderError::InvalidEfficiencyFraction);
        }
        Ok(Self {
            settled_reward,
            efficiency_fraction,
        })
    }

    /// Configured base reward for a settled verdict.
    pub const fn settled_reward(&self) -> f64 {
        self.settled_reward
    }

    /// Configured maximum work-efficiency deduction fraction in `[0.0, 0.5)`.
    pub const fn efficiency_fraction(&self) -> f64 {
        self.efficiency_fraction
    }

    /// Grades a single verdict against cumulative usage and declared budget.
    pub fn grade<C, W, I, R>(
        &self,
        verdict: &Verdict<C, W, I, R>,
        usage: WorkUsage,
        budget: WorkBudget,
    ) -> GradedOutcome {
        if !verdict.is_settled() {
            return GradedOutcome {
                reward: 0.0,
                settled: false,
                work_penalty: 0.0,
            };
        }
        let work_ratio = normalized_work_ratio(usage, budget);
        let work_penalty = self.settled_reward * self.efficiency_fraction * work_ratio;
        let reward = (self.settled_reward - work_penalty).max(0.5 * self.settled_reward);
        GradedOutcome {
            reward,
            settled: true,
            work_penalty,
        }
    }
}

/// Computes the mean normalized utilization in `[0.0, 1.0]` over every finite,
/// nonzero resource ceiling in `budget`. Returns `0.0` if every ceiling is
/// zero or `u64::MAX` (`WorkBudget::UNBOUNDED`).
pub fn normalized_work_ratio(usage: WorkUsage, budget: WorkBudget) -> f64 {
    let mut sum = 0.0;
    let mut dims = 0u32;
    for (used, max) in [
        (usage.read_words, budget.max_read_words),
        (usage.rounds, budget.max_rounds),
        (usage.actions, budget.max_actions),
    ] {
        if max > 0 && max < u64::MAX {
            sum += (used.min(max) as f64) / (max as f64);
            dims += 1;
        }
    }
    if dims == 0 {
        0.0
    } else {
        (sum / f64::from(dims)).clamp(0.0, 1.0)
    }
}

/// Converts an exact positive rational `0 < num <= den` to `f64` with a single
/// correctly rounded IEEE-754 round-to-nearest-even rounding. Because RNE is
/// monotone non-decreasing, exact rational ordering is never inverted.
pub(crate) fn unit_ratio_to_f64_rne(num: &BigUint, den: &BigUint) -> f64 {
    debug_assert!(!num.is_zero() && num <= den);
    if num == den {
        return 1.0;
    }
    let n_bits = num.bits();
    let d_bits = den.bits();
    let k = d_bits.saturating_sub(n_bits);
    if k > 1076 {
        return 0.0;
    }
    let shifted_k = num << (k as usize);
    let mut exp: i32 = if &shifted_k >= den {
        -(k as i32)
    } else {
        -(k as i32) - 1
    };
    if exp < -1075 {
        return 0.0;
    }

    let is_normal = exp >= -1022;
    let shift: usize = if is_normal { (52 - exp) as usize } else { 1074 };
    let scaled_num = num << shift;
    let (q_big, rem) = scaled_num.div_rem(den);
    let mut q = q_big
        .to_u64()
        .expect("unit ratio scaled to <= 53 bits fits u64");

    // Round to nearest, ties to even: compare `2 * rem` against `den`.
    let twice_rem = rem << 1usize;
    match twice_rem.cmp(den) {
        core::cmp::Ordering::Greater => q += 1,
        core::cmp::Ordering::Equal if (q & 1) == 1 => q += 1,
        _ => {}
    }

    if is_normal {
        if q == (1u64 << 53) {
            q >>= 1;
            exp += 1;
        }
        if exp == 0 && q == (1u64 << 52) {
            return 1.0;
        }
        let biased = (exp + 1023) as u64;
        f64::from_bits((biased << 52) | (q & 0x000f_ffff_ffff_ffff))
    } else {
        f64::from_bits(q)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use proptest::prelude::*;

    #[test]
    fn grader_rejects_invalid_parameters() {
        assert_eq!(
            BinaryVerdictGrader::new(0.0, 0.1),
            Err(GraderError::InvalidSettledReward)
        );
        assert_eq!(
            BinaryVerdictGrader::new(f64::NAN, 0.1),
            Err(GraderError::InvalidSettledReward)
        );
        assert_eq!(
            BinaryVerdictGrader::new(1.0, 0.5),
            Err(GraderError::InvalidEfficiencyFraction)
        );
        assert_eq!(
            BinaryVerdictGrader::new(1.0, -0.01),
            Err(GraderError::InvalidEfficiencyFraction)
        );
    }

    #[test]
    fn near_half_efficiency_fraction_at_full_usage_stays_at_floor() {
        let grader = BinaryVerdictGrader::new(1.0, 0.499_999_999_999_999_94).unwrap();
        let budget = WorkBudget::new(10, 10, 10);
        let full = WorkUsage {
            read_words: 10,
            rounds: 10,
            actions: 10,
        };
        let out = grader.grade(&Verdict::<(), (), (), ()>::Certified(()), full, budget);
        assert!(out.reward >= 0.5);
    }

    proptest! {
        #[test]
        fn settled_verdict_strictly_dominates_unsettled(
            settled_reward in 0.01f64..100.0,
            efficiency_fraction in 0.0f64..0.499,
            max_r in 1u64..10_000,
            max_o in 1u64..10_000,
            max_a in 1u64..10_000,
            used_r in 0u64..10_000,
            used_o in 0u64..10_000,
            used_a in 0u64..10_000,
        ) {
            let grader = BinaryVerdictGrader::new(settled_reward, efficiency_fraction).unwrap();
            let budget = WorkBudget::new(max_r, max_o, max_a);
            let usage = WorkUsage {
                read_words: used_r.min(max_r),
                rounds: used_o.min(max_o),
                actions: used_a.min(max_a),
            };
            let cert = grader.grade(&Verdict::<(), (), (), ()>::Certified(()), usage, budget);
            let refut = grader.grade(&Verdict::<(), (), (), ()>::Refuted(()), usage, budget);
            let inconcl = grader.grade(&Verdict::<(), (), (), ()>::Inconclusive(()), usage, budget);
            let refused = grader.grade(&Verdict::<(), (), (), ()>::Refused(()), usage, budget);

            prop_assert!(cert.settled);
            prop_assert!(refut.settled);
            prop_assert!(!inconcl.settled);
            prop_assert!(!refused.settled);
            prop_assert!(cert.reward > 0.0);
            prop_assert_eq!(cert.reward, refut.reward);
            prop_assert_eq!(inconcl.reward, 0.0);
            prop_assert_eq!(refused.reward, 0.0);
            prop_assert!(cert.reward >= 0.5 * settled_reward);
            prop_assert!(cert.reward <= settled_reward);
        }
    }
}
