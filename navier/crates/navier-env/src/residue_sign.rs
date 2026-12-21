//! Verifiable RLVR environment for `navier::residue_sign` exact CRT
//! modular-residue rational sign certification.
//!
//! Each episode assigns a validated rational comparison `sum(terms) - candidate`
//! bound to a canonical [`navier_core::CanonicalId`]. The policy submits a
//! claimed exact [`Sign`] together with a positive scaling (`Scale::Product` or
//! `Scale::Common`) and a coprime CRT modulus + cofactor-inverse schedule.
//! Exact work charges (`read_words` and `rounds`) mirror
//! [`navier::residue_sign::certify_sign`].

use std::convert::Infallible;
use std::io;
use std::num::NonZeroU64;
use std::sync::Arc;

use navier::residue_sign::{
    Limits, MAX_MODULI, MAX_TERMS, Modulus, Refusal as KernelRefusal, Scale, Sign, Term, Usage,
    certify_sign_with_usage,
};
use navier_core::{
    BudgetExceeded, CanonicalId, FrameError, FrameWriter, Owner, OwnerCounters, PrepareError,
    Verdict, WorkBudget, WorkUsage,
};
use thiserror::Error;

use crate::protocol::{
    Difficulty, Environment, EpisodeStatus, SplitMix64, StepOutcome, eval_batch_parallel,
};

/// Domain separator for canonical `ResidueSignTask` identities.
pub const RESIDUE_SIGN_TASK_ID_TAG: &str = "navier-env.residue_sign.task.v1";

/// Maximum framed byte length for canonical `ResidueSignTask` identities.
pub const MAX_RESIDUE_SIGN_TASK_ID_BYTES: usize = 128 * 1024;

/// Default work budget for one interactive [`ResidueSignEnv`] episode.
pub const DEFAULT_RESIDUE_SIGN_BUDGET: WorkBudget = WorkBudget::new(500_000, 10_000, 32);

/// Errors constructing a [`ResidueSignTask`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Error)]
pub enum ResidueSignTaskError {
    /// Term list must contain between `1` and `MAX_TERMS` entries.
    #[error("residue_sign task requires 1..={MAX_TERMS} rational terms")]
    InvalidTermCount,
    /// Canonical task framing failed.
    #[error("failed to frame canonical residue_sign task identity: {0}")]
    Frame(#[from] FrameError),
}

/// Immutable, validated, canonically identified `residue_sign` RLVR task.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ResidueSignTask {
    terms: Vec<Term>,
    candidate: Term,
    task_id: CanonicalId,
}

impl ResidueSignTask {
    /// Validates `terms` and `candidate` and computes their canonical task identity.
    pub fn new(terms: Vec<Term>, candidate: Term) -> Result<Self, ResidueSignTaskError> {
        if terms.is_empty() || terms.len() > MAX_TERMS {
            return Err(ResidueSignTaskError::InvalidTermCount);
        }
        let task_id = frame_task_id(&terms, candidate)?;
        Ok(Self {
            terms,
            candidate,
            task_id,
        })
    }

    /// Rational summands whose sum is compared against [`Self::candidate`].
    pub fn terms(&self) -> &[Term] {
        &self.terms
    }

    /// Candidate rational subtracted from `sum(terms)`.
    pub const fn candidate(&self) -> Term {
        self.candidate
    }

    /// Canonical task identity binding every term and the candidate.
    pub const fn task_id(&self) -> &CanonicalId {
        &self.task_id
    }
}

fn frame_task_id(terms: &[Term], candidate: Term) -> Result<CanonicalId, FrameError> {
    let mut writer = FrameWriter::new(RESIDUE_SIGN_TASK_ID_TAG, MAX_RESIDUE_SIGN_TASK_ID_BYTES)?;
    writer.write_u64(terms.len() as u64)?;
    for term in terms {
        writer.write_i64(term.numerator)?;
        writer.write_u64(term.denominator.get())?;
    }
    writer.write_i64(candidate.numerator)?;
    writer.write_u64(candidate.denominator.get())?;
    Ok(writer.finish())
}

/// Policy action for one [`ResidueSignEnv`] turn.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ResidueSignAction {
    /// Submit a claimed exact sign together with a scaling and coprime CRT schedule.
    SubmitSchedule {
        /// Exact sign claimed for `sum(terms) - candidate`.
        claimed_sign: Sign,
        /// Positive scaling choice (`Product` or `Common(s)`).
        scale: Scale,
        /// Coprime moduli and canonical modular cofactor inverses.
        schedule: Vec<Modulus>,
    },
}

/// Unforgeable receipt proving `sum(terms) - candidate` has the certified exact sign.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ResidueSignReceipt {
    task_id: CanonicalId,
    sign: Sign,
    scale: Scale,
    schedule_len: usize,
    kernel_usage: Usage,
}

impl ResidueSignReceipt {
    /// Canonical identity of the settled task.
    pub const fn task_id(&self) -> &CanonicalId {
        &self.task_id
    }

    /// Certified exact sign of `sum(terms) - candidate`.
    pub const fn sign(&self) -> Sign {
        self.sign
    }

    /// Scaling used by the accepted certificate.
    pub const fn scale(&self) -> Scale {
        self.scale
    }

    /// Number of moduli in the accepted coprime schedule.
    pub const fn schedule_len(&self) -> usize {
        self.schedule_len
    }

    /// Exact logical work billed by `navier::residue_sign::certify_sign`.
    pub const fn kernel_usage(&self) -> Usage {
        self.kernel_usage
    }
}

/// Structured refusal reasons for one [`ResidueSignEnv`] step.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Error)]
pub enum ResidueSignRefusal {
    /// Episode already settled or exhausted its action budget.
    #[error("episode is already closed")]
    EpisodeClosed,
    /// Resource ceiling exceeded before or during CRT replay.
    #[error("work budget exceeded: {0}")]
    Budget(#[from] BudgetExceeded),
    /// Schedule validly certified a sign, but it disagreed with `claimed_sign`.
    #[error("certified sign disagrees with claimed_sign")]
    SignMismatch,
    /// Underlying `navier::residue_sign::certify_sign` refusal.
    #[error("residue_sign kernel refused: {0}")]
    Kernel(KernelRefusal),
}

/// Verification verdict emitted by [`ResidueSignEnv::step`].
pub type ResidueSignVerdict =
    Verdict<ResidueSignReceipt, Infallible, Infallible, ResidueSignRefusal>;

/// Structured observation visible to a policy without spending work.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ResidueSignObservation {
    /// Canonical task identity.
    pub task_id: CanonicalId,
    /// Number of rational terms in the sum.
    pub term_count: usize,
    /// Current lifecycle status.
    pub status: EpisodeStatus,
    /// Total preparation attempts so far.
    pub attempts: u64,
    /// Settled exact sign, once certified.
    pub settled_sign: Option<Sign>,
    /// Most recent refusal, if any.
    pub last_refusal: Option<ResidueSignRefusal>,
}

#[derive(Clone, Debug, Default)]
struct ResidueSignState {
    settled: Option<ResidueSignReceipt>,
}

/// Interactive, forkable, work-metered RLVR environment for `navier::residue_sign`.
#[derive(Clone, Debug)]
pub struct ResidueSignEnv {
    task: Arc<ResidueSignTask>,
    owner: Owner<ResidueSignState>,
    last_refusal: Option<ResidueSignRefusal>,
}

impl ResidueSignEnv {
    /// Creates a fresh episode for `task` with `budget`.
    pub fn new(task: ResidueSignTask, budget: WorkBudget) -> Self {
        Self::from_shared(Arc::new(task), budget)
    }

    /// Creates a fresh episode sharing an `Arc<ResidueSignTask>`.
    pub fn from_shared(task: Arc<ResidueSignTask>, budget: WorkBudget) -> Self {
        Self {
            task,
            owner: Owner::new(ResidueSignState::default(), budget),
            last_refusal: None,
        }
    }

    /// Returns the certified receipt once the episode is settled.
    pub fn settled_receipt(&self) -> Option<&ResidueSignReceipt> {
        self.owner.state().settled.as_ref()
    }

    /// Executes one metered step from a borrowed action without cloning schedule buffers.
    pub fn step_ref(
        &mut self,
        action: &ResidueSignAction,
    ) -> StepOutcome<ResidueSignObservation, ResidueSignVerdict> {
        let (verdict, step_usage) = self.step_verdict_ref(action);
        StepOutcome {
            observation: self.observation(),
            verdict,
            status: self.status(),
            step_usage,
            total_usage: self.usage(),
            remaining: self.remaining(),
            counters: self.counters(),
        }
    }

    fn step_verdict_ref(&mut self, action: &ResidueSignAction) -> (ResidueSignVerdict, WorkUsage) {
        if self.status().is_done() {
            let reason = ResidueSignRefusal::EpisodeClosed;
            self.last_refusal = Some(reason);
            return (Verdict::Refused(reason), WorkUsage::ZERO);
        }

        let usage_before = self.owner.meter().used();
        let rem_before = self.owner.meter().remaining();
        let task = Arc::clone(&self.task);

        let prepared = self.owner.prepare(|state, charge| {
            let ResidueSignAction::SubmitSchedule {
                claimed_sign,
                scale,
                schedule,
            } = action;

            if schedule.is_empty() || schedule.len() > MAX_MODULI {
                let words = 2u64.min(rem_before.read_words);
                charge
                    .charge_read_words(words)
                    .map_err(PrepareError::Budget)?;
                return Err(PrepareError::Rejected(ResidueSignRefusal::Kernel(
                    KernelRefusal::ScheduleSize,
                )));
            }

            let limits = Limits {
                read_words: rem_before.read_words,
                rounds: rem_before.rounds.min(u64::from(u32::MAX)) as u32,
            };

            let checked =
                certify_sign_with_usage(task.terms(), task.candidate(), *scale, schedule, limits);
            let k_usage = checked.usage;

            // Always charge exact kernel work accumulated before success or refusal.
            if k_usage.read_words > 0 || k_usage.rounds > 0 {
                charge
                    .charge(WorkUsage {
                        read_words: k_usage.read_words,
                        rounds: u64::from(k_usage.rounds),
                        actions: 0,
                    })
                    .map_err(PrepareError::Budget)?;
            }

            match checked.result {
                Ok(cert) => {
                    if cert.sign() == *claimed_sign {
                        let receipt = ResidueSignReceipt {
                            task_id: task.task_id().clone(),
                            sign: cert.sign(),
                            scale: *scale,
                            schedule_len: schedule.len(),
                            kernel_usage: cert.usage(),
                        };
                        let mut next = state.clone();
                        next.settled = Some(receipt.clone());
                        Ok((next, Verdict::Certified(receipt)))
                    } else {
                        Err(PrepareError::Rejected(ResidueSignRefusal::SignMismatch))
                    }
                }
                Err(KernelRefusal::ReadLimit { used, needed, .. }) => {
                    charge
                        .charge_read_words(needed.max(1))
                        .map_err(PrepareError::Budget)?;
                    Err(PrepareError::Rejected(ResidueSignRefusal::Kernel(
                        KernelRefusal::ReadLimit {
                            limit: limits.read_words,
                            used,
                            needed,
                        },
                    )))
                }
                Err(KernelRefusal::RoundLimit { used }) => {
                    if rem_before.rounds <= u64::from(used) {
                        charge
                            .charge(WorkUsage {
                                read_words: 0,
                                rounds: 1,
                                actions: 0,
                            })
                            .map_err(PrepareError::Budget)?;
                    }
                    Err(PrepareError::Rejected(ResidueSignRefusal::Kernel(
                        KernelRefusal::RoundLimit { used },
                    )))
                }
                Err(other) => Err(PrepareError::Rejected(ResidueSignRefusal::Kernel(other))),
            }
        });

        match prepared {
            Ok(prep) => {
                let receipt = prep.commit();
                self.last_refusal = None;
                (receipt.metadata, receipt.charged)
            }
            Err(PrepareError::Budget(exceeded)) => {
                let reason = ResidueSignRefusal::Budget(exceeded);
                self.last_refusal = Some(reason);
                let step_usage = self
                    .owner
                    .meter()
                    .used()
                    .checked_sub(usage_before)
                    .expect("WorkMeter usage is strictly monotonic");
                (Verdict::Refused(reason), step_usage)
            }
            Err(PrepareError::Rejected(reason)) => {
                self.last_refusal = Some(reason);
                let step_usage = self
                    .owner
                    .meter()
                    .used()
                    .checked_sub(usage_before)
                    .expect("WorkMeter usage is strictly monotonic");
                (Verdict::Refused(reason), step_usage)
            }
        }
    }
}

impl Environment for ResidueSignEnv {
    type Task = ResidueSignTask;
    type Action = ResidueSignAction;
    type Observation = ResidueSignObservation;
    type Verdict = ResidueSignVerdict;

    fn task(&self) -> &Self::Task {
        &self.task
    }

    fn task_id(&self) -> &CanonicalId {
        self.task.task_id()
    }

    fn status(&self) -> EpisodeStatus {
        if self.owner.state().settled.is_some() {
            EpisodeStatus::Settled
        } else if self.owner.meter().remaining().actions == 0 {
            EpisodeStatus::Truncated
        } else {
            EpisodeStatus::Running
        }
    }

    fn budget(&self) -> WorkBudget {
        self.owner.meter().budget()
    }

    fn usage(&self) -> WorkUsage {
        self.owner.meter().used()
    }

    fn remaining(&self) -> WorkUsage {
        self.owner.meter().remaining()
    }

    fn counters(&self) -> OwnerCounters {
        self.owner.counters()
    }

    fn observation(&self) -> Self::Observation {
        ResidueSignObservation {
            task_id: self.task.task_id().clone(),
            term_count: self.task.terms().len(),
            status: self.status(),
            attempts: self.owner.counters().attempted,
            settled_sign: self.settled_receipt().map(ResidueSignReceipt::sign),
            last_refusal: self.last_refusal,
        }
    }

    fn step(&mut self, action: Self::Action) -> StepOutcome<Self::Observation, Self::Verdict> {
        self.step_ref(&action)
    }
}

/// One item in a parallel `residue_sign` batch verification call.
#[derive(Clone, Debug)]
pub struct ResidueSignBatchItem {
    /// Task to verify.
    pub task: ResidueSignTask,
    /// Policy action to evaluate.
    pub action: ResidueSignAction,
    /// Work budget for this single-step verification.
    pub budget: WorkBudget,
}

/// Verifies a batch of `(task, action, budget)` triples in parallel across up
/// to `max_workers` worker threads, preserving input order.
pub fn verify_residue_sign_batch(
    items: &[ResidueSignBatchItem],
    max_workers: usize,
) -> io::Result<Vec<StepOutcome<ResidueSignObservation, ResidueSignVerdict>>> {
    eval_batch_parallel(items, max_workers, |item| {
        let mut env = ResidueSignEnv::new(item.task.clone(), item.budget);
        env.step_ref(&item.action)
    })
}

/// Output of [`generate_residue_sign_task`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GeneratedResidueSignTask {
    /// Validated `residue_sign` task.
    pub task: ResidueSignTask,
    /// Seed used to generate the task.
    pub seed: u64,
    /// Curriculum difficulty level.
    pub difficulty: Difficulty,
    /// Ground-truth exact sign of `sum(terms) - candidate`.
    pub expected_sign: Sign,
    /// Common scale `L` divisible by every denominator in `terms` and `candidate`.
    pub common_scale: NonZeroU64,
}

fn gcd_u128(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a
}

/// Deterministically generates a calibrated `ResidueSignTask` for `(seed, difficulty)`.
///
/// - `Easy`: 4..=8 terms over small denominators (`lcm <= 2520`), both `Product`
///   and `Common` scales are feasible.
/// - `Medium`: 12..=20 terms with prime-power denominators (`lcm ~ 10^8..10^11`)
///   and `+/- 1 / lcm` near-cancellation discrepancies.
/// - `Hard`: 24..=48 terms with prime-power denominators (`lcm > 2^53`) producing
///   exact `Zero` or `+/- 1 / lcm` cancellations below IEEE-754 `f64` resolution
///   where `Scale::Common(lcm)` is dramatically more efficient than `Scale::Product`.
pub fn generate_residue_sign_task(seed: u64, difficulty: Difficulty) -> GeneratedResidueSignTask {
    let mut rng = SplitMix64::new(seed ^ 0x5245_5349_4455_4531);

    let (term_count, factors, max_coeff): (usize, Vec<u64>, i64) = match difficulty {
        Difficulty::Easy => {
            let n = rng.gen_range_usize(4, 8);
            let pool: &[&[u64]] = &[&[3, 4, 5], &[4, 5, 7], &[5, 8, 9], &[3, 7, 8, 5]];
            let chosen = pool[rng.gen_range_usize(0, pool.len() - 1)].to_vec();
            (n, chosen, 12)
        }
        Difficulty::Medium => {
            let n = rng.gen_range_usize(12, 20);
            // 5 consecutive primes yield LCM in [2.59e8, 9.08e8] (strictly in 10^8..10^12).
            let primes: [u64; 8] = [41, 43, 47, 53, 59, 61, 67, 71];
            let start = rng.gen_range_usize(0, 3);
            let chosen = primes[start..start + 5].to_vec();
            (n, chosen, 64)
        }
        Difficulty::Hard => {
            // Reserve 1 slot for the integer cancellation anchor so total terms stay in 24..=48.
            let n = rng.gen_range_usize(23, 47);
            // 6 consecutive primes yield LCM in [1.14e16, 1.46e16] (> 2^53) while
            // staying well below i64::MAX / 500 when every denominator uses >= 2 factors.
            let primes: [u64; 9] = [461, 463, 467, 479, 487, 491, 499, 503, 509];
            let start = rng.gen_range_usize(0, 3);
            let chosen = primes[start..start + 6].to_vec();
            (n, chosen, 128)
        }
    };

    let common_scale_u64: u64 = factors
        .iter()
        .copied()
        .fold(1u64, |acc, f| acc.checked_mul(f).expect("LCM fits in u64"));
    let common_scale = NonZeroU64::new(common_scale_u64).expect("positive LCM");

    let expected_sign = match rng.gen_range_usize(0, 2) {
        0 => Sign::Negative,
        1 => Sign::Zero,
        _ => Sign::Positive,
    };

    // Build terms whose denominators are proper/full products of `factors` so every
    // prime factor appears at least once and `lcm(denominators) == common_scale`.
    let mut terms = Vec::with_capacity(term_count);
    let mut scaled_sum: i128 = 0;

    for idx in 0..term_count {
        let den = if idx < factors.len() {
            // Guarantee every prime factor appears in the term denominators.
            let next_f = factors[(idx + 1) % factors.len()];
            factors[idx] * next_f
        } else {
            let mask_max = (1usize << factors.len()) - 1;
            let mut mask = rng.gen_range_usize(1, mask_max);
            // Ensure at least two prime factors in Hard so `common_scale / den` stays
            // compact and the scaled sum never approaches `i64::MAX`.
            if difficulty == Difficulty::Hard && mask.count_ones() < 2 {
                let extra_bit = (mask.trailing_zeros() as usize + 1) % factors.len();
                mask |= 1usize << extra_bit;
            }
            let mut d = 1u64;
            for (bit, &f) in factors.iter().enumerate() {
                if (mask & (1 << bit)) != 0 {
                    d *= f;
                }
            }
            d
        };
        let mut num = rng.gen_range_i128(-i128::from(max_coeff), i128::from(max_coeff)) as i64;
        if num == 0 {
            num = if idx % 2 == 0 { 1 } else { -1 };
        }
        let mult = i128::from(common_scale_u64 / den);
        scaled_sum += i128::from(num) * mult;
        terms.push(Term {
            numerator: num,
            denominator: NonZeroU64::new(den).expect("nonzero denominator"),
        });
    }

    // For Hard, anchor the sum around magnitude 8..=16 so the exact +/- 1 / L
    // discrepancy sits >10x below the local IEEE-754 f64 ULP of the candidate.
    if difficulty == Difficulty::Hard {
        let sign = if rng.next_u64() & 1 == 0 {
            1i128
        } else {
            -1i128
        };
        let anchor = sign * rng.gen_range_i128(8, 16);
        scaled_sum += anchor * i128::from(common_scale_u64);
        terms.push(Term {
            numerator: i64::try_from(anchor).expect("anchor fits i64"),
            denominator: NonZeroU64::MIN,
        });
    }

    // Offset candidate by +/-1 (or 0) in units of 1 / common_scale so sum - candidate
    // has exact sign `expected_sign` with minimal possible rational discrepancy.
    let delta: i128 = match expected_sign {
        Sign::Zero => 0,
        Sign::Positive => -1,
        Sign::Negative => 1,
    };
    let raw_cand_num = scaled_sum + delta;
    let g = gcd_u128(raw_cand_num.unsigned_abs(), u128::from(common_scale_u64));
    let cand_num = i64::try_from(raw_cand_num / (g as i128)).expect("candidate numerator fits i64");
    let cand_den_u64 =
        u64::try_from(u128::from(common_scale_u64) / g).expect("reduced denominator fits u64");
    let cand_den = NonZeroU64::new(cand_den_u64).expect("reduced denominator positive");
    let candidate = Term {
        numerator: cand_num,
        denominator: cand_den,
    };

    let task =
        ResidueSignTask::new(terms, candidate).expect("generated residue_sign task is valid");
    GeneratedResidueSignTask {
        task,
        seed,
        difficulty,
        expected_sign,
        common_scale,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::grader::BinaryVerdictGrader;
    use crate::protocol::replay_episode;
    use num_bigint::BigUint;

    /// Reference CRT modulus + cofactor-inverse schedule builder for test verification.
    fn build_reference_schedule(task: &ResidueSignTask, common_scale: NonZeroU64) -> Vec<Modulus> {
        // Compute conservative upper bound `B` on the scaled integer discrepancy.
        let l = u128::from(common_scale.get());
        let mut bound: u128 = 0;
        for term in task.terms() {
            let mult = l / u128::from(term.denominator.get());
            bound = bound.saturating_add(u128::from(term.numerator.unsigned_abs()) * mult);
        }
        let cand_mult = l / u128::from(task.candidate().denominator.get());
        bound =
            bound.saturating_add(u128::from(task.candidate().numerator.unsigned_abs()) * cand_mult);
        let needed = BigUint::from(bound) * 2u32 + 2u32;

        // Large pairwise-coprime primes just below 2^62 (each product mod fits u128).
        const PRIMES: [u64; 8] = [
            4_611_686_018_427_387_847,
            4_611_686_018_427_387_817,
            4_611_686_018_427_387_769,
            4_611_686_018_427_387_733,
            4_611_686_018_427_387_707,
            4_611_686_018_427_387_661,
            4_611_686_018_427_387_649,
            4_611_686_018_427_387_619,
        ];

        let mut mods = Vec::new();
        let mut prod = BigUint::from(1u32);
        for &p in &PRIMES {
            mods.push(p);
            prod *= p;
            if prod > needed {
                break;
            }
        }
        assert!(prod > needed, "prime table covers generated task bound");

        // Compute canonical cofactor inverse `((M / m_i) mod m_i)^(-1) mod m_i`.
        mods.iter()
            .enumerate()
            .map(|(i, &m)| {
                let mut cofactor_mod = 1u128;
                for (j, &other) in mods.iter().enumerate() {
                    if i != j {
                        cofactor_mod = (cofactor_mod * u128::from(other % m)) % u128::from(m);
                    }
                }
                let inv = mod_inv_u64(cofactor_mod as u64, m);
                Modulus {
                    modulus: m,
                    cofactor_inverse: inv,
                }
            })
            .collect()
    }

    fn mod_inv_u64(a: u64, m: u64) -> u64 {
        let (mut t, mut new_t): (i128, i128) = (0, 1);
        let (mut r, mut new_r): (i128, i128) = (i128::from(m), i128::from(a % m));
        while new_r != 0 {
            let q = r / new_r;
            (t, new_t) = (new_t, t - q * new_t);
            (r, new_r) = (new_r, r - q * new_r);
        }
        assert_eq!(r, 1, "modulus and cofactor must be coprime");
        if t < 0 {
            t += i128::from(m);
        }
        t as u64
    }

    #[test]
    fn generated_tasks_across_all_difficulties_certify_and_reject_wrong_sign() {
        let grader = BinaryVerdictGrader::new(1.0, 0.2).unwrap();
        for difficulty in [Difficulty::Easy, Difficulty::Medium, Difficulty::Hard] {
            for seed in 0..12u64 {
                let generated = generate_residue_sign_task(seed, difficulty);
                let schedule = build_reference_schedule(&generated.task, generated.common_scale);

                // Wrong sign claim is refused without settling, and bills real kernel work.
                let wrong_sign = match generated.expected_sign {
                    Sign::Positive => Sign::Negative,
                    Sign::Negative => Sign::Zero,
                    Sign::Zero => Sign::Positive,
                };
                let mut env =
                    ResidueSignEnv::new(generated.task.clone(), DEFAULT_RESIDUE_SIGN_BUDGET);
                let wrong = env.step(ResidueSignAction::SubmitSchedule {
                    claimed_sign: wrong_sign,
                    scale: Scale::Common(generated.common_scale),
                    schedule: schedule.clone(),
                });
                assert_eq!(
                    wrong.verdict,
                    Verdict::Refused(ResidueSignRefusal::SignMismatch)
                );
                assert_eq!(wrong.status, EpisodeStatus::Running);
                assert!(wrong.step_usage.read_words > 0);
                assert_eq!(env.counters().refused, 1);

                // Fork before submitting the correct claim.
                let mut branch = env.fork();
                let right = branch.step(ResidueSignAction::SubmitSchedule {
                    claimed_sign: generated.expected_sign,
                    scale: Scale::Common(generated.common_scale),
                    schedule,
                });
                assert_eq!(right.status, EpisodeStatus::Settled);
                match &right.verdict {
                    Verdict::Certified(receipt) => {
                        assert_eq!(receipt.task_id(), generated.task.task_id());
                        assert_eq!(receipt.sign(), generated.expected_sign);
                    }
                    other => panic!("expected Certified, got {other:?}"),
                }
                let graded = grader.grade(&right.verdict, branch.usage(), branch.budget());
                assert!(graded.settled);
                assert!(graded.reward > 0.5);
                // Original unbranched env remains running.
                assert_eq!(env.status(), EpisodeStatus::Running);
            }
        }
    }

    #[test]
    fn tight_budget_batch_and_replay_preserve_invariants() {
        let generated = generate_residue_sign_task(7, Difficulty::Medium);
        let schedule = build_reference_schedule(&generated.task, generated.common_scale);
        let action = ResidueSignAction::SubmitSchedule {
            claimed_sign: generated.expected_sign,
            scale: Scale::Common(generated.common_scale),
            schedule,
        };

        // Tight read_words budget refuses cleanly with BudgetExceeded.
        let mut tight = ResidueSignEnv::new(generated.task.clone(), WorkBudget::new(4, 10, 4));
        let out = tight.step_ref(&action);
        assert!(matches!(
            out.verdict,
            Verdict::Refused(ResidueSignRefusal::Budget(_))
        ));
        assert_eq!(out.counters.refused, 1);

        // Parallel batch matches sequential replay identically.
        let batch = vec![
            ResidueSignBatchItem {
                task: generated.task.clone(),
                action: action.clone(),
                budget: DEFAULT_RESIDUE_SIGN_BUDGET,
            },
            ResidueSignBatchItem {
                task: generated.task.clone(),
                action: ResidueSignAction::SubmitSchedule {
                    claimed_sign: generated.expected_sign,
                    scale: Scale::Common(generated.common_scale),
                    schedule: vec![],
                },
                budget: DEFAULT_RESIDUE_SIGN_BUDGET,
            },
        ];
        let results = verify_residue_sign_batch(&batch, 2).unwrap();
        assert_eq!(results[0].status, EpisodeStatus::Settled);
        assert!(matches!(
            results[1].verdict,
            Verdict::Refused(ResidueSignRefusal::Kernel(KernelRefusal::ScheduleSize))
        ));

        let replay = replay_episode(
            ResidueSignEnv::new(generated.task.clone(), DEFAULT_RESIDUE_SIGN_BUDGET),
            vec![action.clone()],
        );
        assert_eq!(replay.final_status, EpisodeStatus::Settled);
        assert_eq!(replay.total_usage, results[0].total_usage);

        // Single-action budget settles on step 1 and trailing steps after settlement
        // or truncation return EpisodeClosed with WorkUsage::ZERO and unchanged counters.
        let mut one_shot =
            ResidueSignEnv::new(generated.task.clone(), WorkBudget::new(100_000, 10_000, 1));
        let settled = one_shot.step_ref(&action);
        assert_eq!(settled.status, EpisodeStatus::Settled);
        assert_eq!(settled.step_usage.actions, 1);
        let usage_s = one_shot.usage();
        let counters_s = one_shot.counters();
        let after_s = one_shot.step_ref(&action);
        assert_eq!(
            after_s.verdict,
            Verdict::Refused(ResidueSignRefusal::EpisodeClosed)
        );
        assert_eq!(after_s.step_usage, WorkUsage::ZERO);
        assert_eq!(one_shot.usage(), usage_s);
        assert_eq!(one_shot.counters(), counters_s);

        let mut trunc = ResidueSignEnv::new(generated.task, WorkBudget::new(100_000, 10_000, 1));
        let bad_action = ResidueSignAction::SubmitSchedule {
            claimed_sign: generated.expected_sign,
            scale: Scale::Common(generated.common_scale),
            schedule: vec![],
        };
        let first_ref = trunc.step_ref(&bad_action);
        assert_eq!(first_ref.status, EpisodeStatus::Truncated);
        assert_eq!(first_ref.step_usage.actions, 1);
        let usage_t = trunc.usage();
        let counters_t = trunc.counters();
        let after_t = trunc.step_ref(&action);
        assert_eq!(
            after_t.verdict,
            Verdict::Refused(ResidueSignRefusal::EpisodeClosed)
        );
        assert_eq!(after_t.step_usage, WorkUsage::ZERO);
        assert_eq!(trunc.usage(), usage_t);
        assert_eq!(trunc.counters(), counters_t);
    }

    #[test]
    fn refused_kernel_work_is_charged_exactly_across_all_failure_modes() {
        // 1. Late invalid modulus on a 4096-term task must bill all 8194+ source words.
        let one = NonZeroU64::new(1).unwrap();
        let many_terms = vec![
            Term {
                numerator: 1,
                denominator: one,
            };
            MAX_TERMS
        ];
        let big_task = ResidueSignTask::new(
            many_terms,
            Term {
                numerator: 0,
                denominator: one,
            },
        )
        .unwrap();
        let mut env = ResidueSignEnv::new(big_task, WorkBudget::new(100_000, 1000, 4));
        let bad_mod = env.step(ResidueSignAction::SubmitSchedule {
            claimed_sign: Sign::Positive,
            scale: Scale::Common(one),
            schedule: vec![Modulus {
                modulus: 1,
                cofactor_inverse: 0,
            }],
        });
        assert!(matches!(
            bad_mod.verdict,
            Verdict::Refused(ResidueSignRefusal::Kernel(KernelRefusal::InvalidModulus {
                index: 0
            }))
        ));
        assert!(
            bad_mod.step_usage.read_words >= 2 * (MAX_TERMS as u64 + 1) + 2,
            "expected full source + schedule admission words, got {}",
            bad_mod.step_usage.read_words
        );

        // 2. Round exhaustion and read exhaustion after completed rounds preserve both dimensions.
        // With M = 7 * 11 * 13 = 1001 and exact discrepancy +1, the fractional
        // value 1/1001 requires multiple doubling rounds to clear the seam.
        let small_task = ResidueSignTask::new(
            vec![Term {
                numerator: 1,
                denominator: one,
            }],
            Term {
                numerator: 0,
                denominator: one,
            },
        )
        .unwrap();
        let mods = [7u64, 11u64, 13u64];
        let schedule: Vec<Modulus> = mods
            .iter()
            .enumerate()
            .map(|(i, &m)| {
                let mut cof = 1u64;
                for (j, &other) in mods.iter().enumerate() {
                    if i != j {
                        cof = (cof * (other % m)) % m;
                    }
                }
                Modulus {
                    modulus: m,
                    cofactor_inverse: mod_inv_u64(cof, m),
                }
            })
            .collect();
        let full = certify_sign_with_usage(
            small_task.terms(),
            small_task.candidate(),
            Scale::Common(one),
            &schedule,
            Limits {
                read_words: 10_000,
                rounds: 1_000,
            },
        );
        assert!(full.result.is_ok());
        assert!(
            full.usage.rounds >= 3,
            "expected >= 3 fractional rounds for 1/1001, got {}",
            full.usage.rounds
        );
        let action = ResidueSignAction::SubmitSchedule {
            claimed_sign: Sign::Positive,
            scale: Scale::Common(one),
            schedule: schedule.clone(),
        };

        // RoundLimit after 2 completed rounds charges full source + schedule + 2 rounds.
        let mut round_env = ResidueSignEnv::new(small_task.clone(), WorkBudget::new(500_000, 2, 4));
        let r_out = round_env.step_ref(&action);
        assert!(matches!(
            r_out.verdict,
            Verdict::Refused(ResidueSignRefusal::Budget(_))
        ));
        assert_eq!(r_out.step_usage.rounds, 2);
        let expected_round_check = certify_sign_with_usage(
            small_task.terms(),
            small_task.candidate(),
            Scale::Common(one),
            &schedule,
            Limits {
                read_words: 500_000,
                rounds: 2,
            },
        );
        assert_eq!(
            r_out.step_usage.read_words,
            expected_round_check.usage.read_words
        );

        // ReadLimit mid-replay after >= 1 completed round preserves BOTH completed rounds and reads.
        let mid_reads = expected_round_check.usage.read_words - 1;
        let mut read_env = ResidueSignEnv::new(small_task, WorkBudget::new(mid_reads, 10_000, 4));
        let rd_out = read_env.step_ref(&action);
        assert!(matches!(
            rd_out.verdict,
            Verdict::Refused(ResidueSignRefusal::Budget(_))
        ));
        assert!(rd_out.step_usage.rounds >= 1);
        assert!(rd_out.step_usage.read_words <= mid_reads);
        assert!(rd_out.step_usage.read_words < full.usage.read_words);
    }

    #[test]
    fn generator_curriculum_satisfies_documented_scale_regimes() {
        let mut f64_failures = 0usize;
        for seed in 0..32u64 {
            let easy = generate_residue_sign_task(seed, Difficulty::Easy);
            assert!(easy.common_scale.get() <= 2520);

            let med = generate_residue_sign_task(seed, Difficulty::Medium);
            assert!(
                (100_000_000..=1_000_000_000_000).contains(&med.common_scale.get()),
                "medium common_scale {} out of [10^8, 10^12]",
                med.common_scale.get()
            );

            let hard = generate_residue_sign_task(seed, Difficulty::Hard);
            assert!(
                hard.common_scale.get() > (1u64 << 53),
                "hard common_scale {} must exceed 2^53",
                hard.common_scale.get()
            );
            let cand = hard.task.candidate();
            let cand_f64 = (cand.numerator as f64) / (cand.denominator.get() as f64);
            let local_ulp = (cand_f64.next_up() - cand_f64).abs();
            let discrepancy = 1.0 / (hard.common_scale.get() as f64);
            assert!(
                discrepancy < local_ulp * 0.1,
                "hard discrepancy {discrepancy:e} must sit well below local f64 ULP {local_ulp:e}"
            );

            // Confirm naive f64 evaluation fails to recover the exact sign on Hard tasks.
            let approx_sum: f64 = hard
                .task
                .terms()
                .iter()
                .map(|t| (t.numerator as f64) / (t.denominator.get() as f64))
                .sum();
            let approx_diff = approx_sum - cand_f64;
            let approx_sign = if approx_diff > 0.0 {
                Sign::Positive
            } else if approx_diff < 0.0 {
                Sign::Negative
            } else {
                Sign::Zero
            };
            if approx_sign != hard.expected_sign {
                f64_failures += 1;
            }
        }
        assert!(
            f64_failures >= 10,
            "expected naive f64 summation to fail frequently on Hard tasks, only failed {f64_failures}/32"
        );
    }

    #[test]
    fn task_id_distinguishes_terms_and_candidate() {
        let d2 = NonZeroU64::new(2).unwrap();
        let d3 = NonZeroU64::new(3).unwrap();
        let a = ResidueSignTask::new(
            vec![Term {
                numerator: 1,
                denominator: d2,
            }],
            Term {
                numerator: 1,
                denominator: d3,
            },
        )
        .unwrap();
        let b = ResidueSignTask::new(
            vec![Term {
                numerator: 1,
                denominator: d3,
            }],
            Term {
                numerator: 1,
                denominator: d2,
            },
        )
        .unwrap();
        assert_ne!(a.task_id(), b.task_id());
        assert_eq!(
            ResidueSignTask::new(
                vec![],
                Term {
                    numerator: 0,
                    denominator: d2
                }
            )
            .unwrap_err(),
            ResidueSignTaskError::InvalidTermCount
        );
    }
}
