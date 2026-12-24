//! Stateless, policy-level RLVR graders strictly separated from verification.
//!
//! Graders consume only verified [`Verdict`] outcomes and exact [`WorkUsage`],
//! enforcing reward dominance invariants: a mathematically settled outcome
//! (`Certified` or `Refuted`) strictly outscores any `Inconclusive` or `Refused`
//! attempt regardless of work spent.

use core::convert::Infallible;

use navier_core::{CanonicalId, Verdict, WorkBudget, WorkUsage};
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

const UNSETTLED: GradedOutcome = GradedOutcome {
    reward: 0.0,
    settled: false,
    work_penalty: 0.0,
};

/// Settling receipt that names the task it settles, so a grader can refuse one
/// earned on another task.
pub trait TaskBoundReceipt {
    /// Canonical identity of the settled task.
    fn task_id(&self) -> &CanonicalId;
}

impl TaskBoundReceipt for Infallible {
    fn task_id(&self) -> &CanonicalId {
        match *self {}
    }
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
    ///
    /// Does not check which task the receipt settles: a verdict earned on
    /// another task is paid in full. Use [`Self::grade_for_task`] when the
    /// verdict does not come straight from the assigned episode.
    pub fn grade<C, W, I, R>(
        &self,
        verdict: &Verdict<C, W, I, R>,
        usage: WorkUsage,
        budget: WorkBudget,
    ) -> GradedOutcome {
        if !verdict.is_settled() {
            return UNSETTLED;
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

    /// [`Self::grade`], but a receipt for any task other than
    /// `expected_task_id` grades as unsettled.
    pub fn grade_for_task<C: TaskBoundReceipt, W: TaskBoundReceipt, I, R>(
        &self,
        expected_task_id: &CanonicalId,
        verdict: &Verdict<C, W, I, R>,
        usage: WorkUsage,
        budget: WorkBudget,
    ) -> GradedOutcome {
        let settled_task_id = match verdict {
            Verdict::Certified(receipt) => receipt.task_id(),
            Verdict::Refuted(receipt) => receipt.task_id(),
            Verdict::Inconclusive(_) | Verdict::Refused(_) => return UNSETTLED,
        };
        if settled_task_id != expected_task_id {
            return UNSETTLED;
        }
        self.grade(verdict, usage, budget)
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

    /// `x * 2^1074`, an integer for every finite nonnegative `f64`.
    fn units(x: f64) -> BigUint {
        let bits = x.to_bits();
        let fraction = bits & ((1 << 52) - 1);
        match bits >> 52 {
            0 => BigUint::from(fraction),
            exponent => BigUint::from(fraction | 1 << 52) << (exponent - 1),
        }
    }

    /// Definition of round-to-nearest-even: `num / den` lies between the exact
    /// midpoints around `x`, touching one only if the significand of `x` is even.
    fn is_nearest_even(num: &BigUint, den: &BigUint, x: f64) -> bool {
        let value = num << 1075usize;
        let even = x.to_bits() & 1 == 0;
        let within = |inner: &BigUint, outer: &BigUint| inner < outer || (even && inner == outer);
        within(&value, &((units(x) + units(x.next_up())) * den))
            && (x == 0.0 || within(&((units(x) + units(x.next_down())) * den), &value))
    }

    /// `(2q + 1) / 2^shift + nudge / (3 * 2^shift)`: a midpoint of adjacent
    /// `f64`s when `nudge == 0`, and just off one otherwise.
    fn near_midpoint(q: u64, shift: usize, nudge: i8) -> (BigUint, BigUint) {
        let num = BigUint::from(2 * u128::from(q) + 1) * 3u8;
        let num = match nudge {
            0 => num,
            1.. => num + 1u8,
            _ => num - 1u8,
        };
        (num, BigUint::from(3u8) << shift)
    }

    #[test]
    fn unit_ratio_rounds_boundary_values_to_nearest_even() {
        const MIN_NORMAL: u64 = 1 << 52;
        // Subnormal midpoints: zero, the smallest subnormals, and the step into
        // the normal range. Normal midpoints: both ends of a binade, up to 1.
        let subnormal = [0, 1, 2, MIN_NORMAL - 2, MIN_NORMAL - 1].map(|q| (q, 1075));
        let normal = [MIN_NORMAL, MIN_NORMAL + 1, 2 * MIN_NORMAL - 1]
            .into_iter()
            .flat_map(|q| [54, 55, 700, 1074].map(|shift| (q, shift)));
        for (q, shift) in subnormal.into_iter().chain(normal) {
            for nudge in [-1, 0, 1] {
                let (num, den) = near_midpoint(q, shift, nudge);
                let x = unit_ratio_to_f64_rne(&num, &den);
                assert!(is_nearest_even(&num, &den, x), "{q} {shift} {nudge}: {x:e}");
            }
        }
        // Far below the smallest subnormal, and exactly one.
        let one = BigUint::from(1u8);
        assert_eq!(unit_ratio_to_f64_rne(&one, &(&one << 5000usize)), 0.0);
        assert_eq!(unit_ratio_to_f64_rne(&one, &one), 1.0);
        // The oracle itself rejects both neighbours of a correct rounding.
        let three = BigUint::from(3u8);
        assert!(is_nearest_even(&one, &three, 1.0 / 3.0));
        assert!(!is_nearest_even(&one, &three, (1.0f64 / 3.0).next_up()));
        assert!(!is_nearest_even(&one, &three, (1.0f64 / 3.0).next_down()));
    }

    proptest! {
        #[test]
        fn unit_ratio_is_the_nearest_even_f64(
            a in 1u128..,
            b in 1u128..,
            shift in 0usize..1200,
            q in 0u64..(1 << 53),
            midpoint_shift in 54usize..=1075,
            nudge in -1i8..=1,
        ) {
            let (num, den) = (BigUint::from(a.min(b)), BigUint::from(a.max(b)) << shift);
            let x = unit_ratio_to_f64_rne(&num, &den);
            prop_assert!(is_nearest_even(&num, &den, x), "{num} / {den} -> {x:e}");

            let (num, den) = near_midpoint(q, midpoint_shift, nudge);
            let x = unit_ratio_to_f64_rne(&num, &den);
            prop_assert!(is_nearest_even(&num, &den, x), "{num} / {den} -> {x:e}");
        }

        #[test]
        fn reward_never_increases_with_work_and_stops_at_the_floor(
            settled_reward in 1e-3f64..1e3,
            fraction in prop_oneof![0.0f64..0.5, Just(0.5f64.next_down())],
            max in proptest::array::uniform3(1u64..),
            used in proptest::array::uniform3(any::<u64>()),
            extra in proptest::array::uniform3(any::<u64>()),
        ) {
            let grader = BinaryVerdictGrader::new(settled_reward, fraction).unwrap();
            let budget = WorkBudget::new(max[0], max[1], max[2]);
            let grade = |used: [u64; 3]| {
                let usage = WorkUsage { read_words: used[0], rounds: used[1], actions: used[2] };
                grader.grade(&Verdict::<(), (), (), ()>::Certified(()), usage, budget)
            };
            let floor = 0.5 * settled_reward;
            let less = grade(used);
            let more = grade(std::array::from_fn(|i| used[i].saturating_add(extra[i])));
            prop_assert!(more.reward <= less.reward);
            prop_assert!(more.work_penalty >= less.work_penalty);
            for outcome in [less, more] {
                prop_assert_eq!(
                    outcome.reward,
                    (settled_reward - outcome.work_penalty).max(floor)
                );
            }
            // Full use at the largest admissible fraction lands on the floor,
            // up to the one rounding of the penalty.
            if fraction == 0.5f64.next_down() {
                let full = grade(max).reward;
                prop_assert!(full == floor || full == floor.next_up());
            }
        }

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
