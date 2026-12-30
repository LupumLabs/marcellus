//! Core RLVR environment protocol, deterministic replay, PRNG, and stack-safe
//! parallel batch execution.

use std::io;
use std::panic::resume_unwind;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::thread;

use hce::{CanonicalId, OwnerCounters, WorkBudget, WorkUsage};
use thiserror::Error;

/// Explicit stack size (2 MiB) for worker threads executing deep exact kernels
/// such as `navier_arith::unit_sign` (whose peak frames reach ~460 KiB in
/// unoptimized builds).
pub const WORKER_STACK_BYTES: usize = 2 * 1024 * 1024;

/// Lifecycle state of an interactive RLVR episode.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum EpisodeStatus {
    /// Episode accepts further actions and has remaining action budget.
    Running,
    /// Episode reached a verified terminal outcome (`Certified` or `Refuted`,
    /// or explicit caller stop where supported).
    ///
    /// Not a success flag: a film episode also settles when its horizon passes
    /// with the goal missed, under an `Inconclusive` verdict. Read the verdict.
    Settled,
    /// Action budget was exhausted without settling the task.
    Truncated,
}

impl EpisodeStatus {
    /// Returns `true` when no further state-changing actions will be admitted.
    ///
    /// A step on a done episode is refused for free: it changes only the
    /// observation's `last_refusal`, never status, usage, or counters.
    pub const fn is_done(self) -> bool {
        !matches!(self, Self::Running)
    }
}

/// Complete, auditable result of one environment step.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StepOutcome<O, V> {
    /// Updated observation visible to the policy.
    pub observation: O,
    /// Exact verification outcome for this step.
    pub verdict: V,
    /// Lifecycle status after this step.
    pub status: EpisodeStatus,
    /// Logical work billed strictly during this step (including on refusal).
    pub step_usage: WorkUsage,
    /// Cumulative work billed across the episode so far.
    pub total_usage: WorkUsage,
    /// Remaining work allowance after this step.
    pub remaining: WorkUsage,
    /// Monotonic owner lifecycle counters (`attempted == committed + cancelled + refused`).
    pub counters: OwnerCounters,
}

/// Uniform interactive contract shared by Navier RLVR environments.
///
/// Environments are deterministic, work-metered, canonically bound to a task
/// identity, and cheaply forkable via `Clone` for tree-search and group-rollout
/// algorithms (such as GRPO/MCTS).
pub trait Environment: Clone {
    /// Immutable problem specification.
    type Task;
    /// Policy action submitted on each turn.
    type Action;
    /// Structured observation exposed to the policy.
    type Observation;
    /// Exact step verdict.
    type Verdict;

    /// Borrows the immutable task specification.
    fn task(&self) -> &Self::Task;

    /// Canonical byte identity of the assigned task.
    fn task_id(&self) -> &CanonicalId;

    /// Current episode lifecycle status.
    fn status(&self) -> EpisodeStatus;

    /// Configured work budget ceilings.
    fn budget(&self) -> WorkBudget;

    /// Cumulative logical work billed so far.
    fn usage(&self) -> WorkUsage;

    /// Remaining logical work allowance.
    fn remaining(&self) -> WorkUsage;

    /// Monotonic owner lifecycle counters.
    fn counters(&self) -> OwnerCounters;

    /// Current observation without advancing state or spending budget.
    fn observation(&self) -> Self::Observation;

    /// Executes one metered step. Never panics on malformed policy actions;
    /// invalid inputs or budget exhaustion return a refused verdict while
    /// preserving monotonic work accounting.
    fn step(&mut self, action: Self::Action) -> StepOutcome<Self::Observation, Self::Verdict>;

    /// Forks the episode at its current committed state and remaining budget.
    fn fork(&self) -> Self {
        self.clone()
    }
}

/// Deterministic replay output for auditing a recorded action trajectory.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReplaySummary<V> {
    /// Canonical identity of the replayed task.
    pub task_id: CanonicalId,
    /// Final episode status after applying all actions.
    pub final_status: EpisodeStatus,
    /// Cumulative logical work billed across the replayed trace.
    pub total_usage: WorkUsage,
    /// Final owner lifecycle counters.
    pub counters: OwnerCounters,
    /// Per-step verdicts in exact execution order.
    pub step_verdicts: Vec<V>,
}

/// Replays a sequence of actions deterministically against `env`.
///
/// Totals are those of `env` after the last action, so they include any work
/// and attempts already billed to it. Pass a fresh environment to audit a trace.
pub fn replay_episode<E: Environment>(
    mut env: E,
    actions: impl IntoIterator<Item = E::Action>,
) -> ReplaySummary<E::Verdict> {
    let mut step_verdicts = Vec::new();
    for action in actions {
        let outcome = env.step(action);
        step_verdicts.push(outcome.verdict);
    }
    ReplaySummary {
        task_id: env.task_id().clone(),
        final_status: env.status(),
        total_usage: env.usage(),
        counters: env.counters(),
        step_verdicts,
    }
}

/// Curriculum difficulty tier for seeded procedural task generators.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Difficulty {
    /// Low-degree / coarse instances suitable for warmup and smoke tests.
    Easy,
    /// Moderate degree, tighter margins, and multi-feature structure.
    Medium,
    /// High-degree, narrow margins, grazing roots, or strong anisotropy.
    Hard,
}

/// Deterministic, portable 64-bit SplitMix PRNG used strictly by procedural
/// task generators (never inside verifiers or environment step dynamics).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SplitMix64 {
    state: u64,
}

impl SplitMix64 {
    /// Creates a deterministic generator from `seed`.
    pub const fn new(seed: u64) -> Self {
        Self { state: seed }
    }

    /// Advances the stream and returns the next 64-bit word.
    pub fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    /// Advances the stream twice and returns a 128-bit word.
    pub fn next_u128(&mut self) -> u128 {
        let hi = u128::from(self.next_u64()) << 64;
        let lo = u128::from(self.next_u64());
        hi | lo
    }

    /// Uniform integer in `[0, bound)` using rejection sampling (no modulo bias).
    pub fn gen_below(&mut self, bound: u64) -> u64 {
        assert!(bound > 0, "SplitMix64::gen_below requires bound > 0");
        let zone = u64::MAX - (u64::MAX % bound);
        loop {
            let v = self.next_u64();
            if v < zone {
                return v % bound;
            }
        }
    }

    /// Uniform 128-bit integer in `[0, bound)` using unbiased rejection sampling.
    pub fn gen_below_u128(&mut self, bound: u128) -> u128 {
        assert!(bound > 0, "SplitMix64::gen_below_u128 requires bound > 0");
        if let Ok(small) = u64::try_from(bound) {
            return u128::from(self.gen_below(small));
        }
        let zone = u128::MAX - (u128::MAX % bound);
        loop {
            let v = self.next_u128();
            if v < zone {
                return v % bound;
            }
        }
    }

    /// Uniform integer in `[low, high]` inclusive, supporting arbitrary ordered
    /// `i128` intervals including `(i128::MIN, i128::MAX)` without overflow.
    pub fn gen_range_i128(&mut self, low: i128, high: i128) -> i128 {
        assert!(
            low <= high,
            "SplitMix64::gen_range_i128 requires low <= high"
        );
        let span = high.abs_diff(low);
        if span == u128::MAX {
            return self.next_u128() as i128;
        }
        let offset = self.gen_below_u128(span + 1);
        low.wrapping_add_unsigned(offset)
    }

    /// Uniform `usize` in `[low, high]` inclusive, supporting arbitrary ordered
    /// `usize` intervals including `(0, usize::MAX)` without overflow.
    pub fn gen_range_usize(&mut self, low: usize, high: usize) -> usize {
        assert!(
            low <= high,
            "SplitMix64::gen_range_usize requires low <= high"
        );
        let span = (high - low) as u128;
        let offset = self.gen_below_u128(span + 1);
        low + (offset as usize)
    }

    /// Uniform `bool`.
    pub fn gen_bool(&mut self) -> bool {
        (self.next_u64() & 1) == 1
    }
}

/// Runs `f` on a scoped worker thread with an explicit [`WORKER_STACK_BYTES`]
/// (2 MiB) stack so callers on small-stack threads never overflow deep exact
/// verification kernels. Returns an [`io::Error`] if the OS refuses to spawn
/// the worker thread.
///
/// # Panics
///
/// Re-raises a panic of `f` with its original payload.
pub fn run_on_worker_stack<R: Send>(f: impl FnOnce() -> R + Send) -> io::Result<R> {
    thread::scope(|scope| {
        let handle = thread::Builder::new()
            .name("navier-env-worker".into())
            .stack_size(WORKER_STACK_BYTES)
            .spawn_scoped(scope, f)?;
        Ok(handle
            .join()
            .unwrap_or_else(|payload| resume_unwind(payload)))
    })
}

/// Disjoint dataset partition for RLVR training, validation, and held-out evaluation.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum DatasetSplit {
    /// Training split.
    Train,
    /// Validation split for checkpoint selection and curriculum tuning.
    Validation,
    /// Held-out test split for final evaluation.
    Test,
}

/// Environment family identifier used for domain-separated seed derivation.
///
/// Every build names all six, but only `Film` runs without the `certificates`
/// feature.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum EnvironmentDomain {
    /// Polynomial sign certification and refutation on `[0, 1]`.
    UnitSign,
    /// Exact rational optimal-control duality brackets (`navier-action`).
    Action,
    /// Discrete conserved physical film control (`navier::film`).
    Film,
    /// Exact CRT modular-residue rational sign certification (`navier::residue_sign`).
    ResidueSign,
    /// Stationary Markov-chain Poisson and conic variance certification (`navier::observation_certificates`).
    Observation,
    /// Moving-sphere PDE cumulative barrier enclosure certification (`navier::barrier`).
    Barrier,
}

impl EnvironmentDomain {
    /// Largest `index` whose [`split_seed`] stays inside this domain's own
    /// lane: `2^58 - 1` for `Barrier`, `2^60 - 1` for every other domain.
    pub const fn max_split_index(self) -> u64 {
        match self {
            Self::UnitSign | Self::Action | Self::Film | Self::ResidueSign | Self::Observation => {
                (1 << 60) - 1
            }
            Self::Barrier => (1 << 58) - 1,
        }
    }
}

/// An `index` past [`EnvironmentDomain::max_split_index`], whose seed would
/// belong to another `(split, domain)` lane.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Error)]
#[error(
    "{domain:?} split_seed index {index} must be < 2^{} to stay in its own split lane",
    (.domain.max_split_index() + 1).ilog2()
)]
pub struct SplitSeedError {
    /// Domain whose lane was exceeded.
    pub domain: EnvironmentDomain,
    /// Rejected index.
    pub index: u64,
}

/// [`split_seed`] restricted to the indices for which splits are disjoint.
pub const fn try_split_seed(
    split: DatasetSplit,
    domain: EnvironmentDomain,
    index: u64,
) -> Result<u64, SplitSeedError> {
    if index > domain.max_split_index() {
        return Err(SplitSeedError { domain, index });
    }
    Ok(split_seed(split, domain, index))
}

/// Derives a deterministic, domain-separated seed for `(split, domain, index)`.
///
/// Preserves the original 4-bit top lane packing (`split_tag * 5 + domain_tag`
/// in `0..15`, injective for all `index < 2^60`) for the five initial domains
/// (`UnitSign`, `Action`, `Film`, `ResidueSign`, `Observation`). The expanded
/// `Barrier` domain occupies the previously unused top 4-bit lane `15` with
/// `split_tag` in bits `58..60`, making it strictly injective for all
/// `index < 2^58` and provably disjoint from every legacy `(split, domain,
/// index < 2^60)` triple. SplitMix64's bijective avalanche finalizer preserves
/// injectivity across all 18 `(split, domain)` lanes.
///
/// `index` is not range-checked: past [`EnvironmentDomain::max_split_index`]
/// the seed aliases another lane, so a training index can reproduce a held-out
/// task. Use [`try_split_seed`] unless the index is already bounded.
///
/// Note that distinct seeds can still sample identical tasks in small
/// finite-parameter procedural generators; when curating strict held-out
/// evaluation sets, deduplicate by canonical `task_id()`.
pub const fn split_seed(split: DatasetSplit, domain: EnvironmentDomain, index: u64) -> u64 {
    let split_tag: u64 = match split {
        DatasetSplit::Train => 0,
        DatasetSplit::Validation => 1,
        DatasetSplit::Test => 2,
    };
    let pre = match domain {
        EnvironmentDomain::UnitSign => ((split_tag * 5) << 60) ^ index,
        EnvironmentDomain::Action => ((split_tag * 5 + 1) << 60) ^ index,
        EnvironmentDomain::Film => ((split_tag * 5 + 2) << 60) ^ index,
        EnvironmentDomain::ResidueSign => ((split_tag * 5 + 3) << 60) ^ index,
        EnvironmentDomain::Observation => ((split_tag * 5 + 4) << 60) ^ index,
        EnvironmentDomain::Barrier => (15u64 << 60) ^ (split_tag << 58) ^ index,
    };
    let mut z = pre.wrapping_add(0x9e37_79b9_7f4a_7c15);
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

/// Evaluates `items` in parallel across up to `max_workers` scoped threads,
/// each with an explicit [`WORKER_STACK_BYTES`] stack, returning results in
/// exact input order.
///
/// If spawning a worker after the first fails (for example under OS thread
/// limits), the already-started workers complete the remaining batch cleanly.
/// Returns `Err` only if zero worker threads could be spawned.
///
/// # Panics
///
/// A panic of `f` is a kernel bug, not a failed item, so it fails the whole
/// batch: once every worker has been joined it is re-raised with its original
/// payload (one of them, if several items panicked).
pub fn eval_batch_parallel<T, R, F>(items: &[T], max_workers: usize, f: F) -> io::Result<Vec<R>>
where
    T: Sync,
    R: Send,
    F: Fn(&T) -> R + Sync,
{
    let n = items.len();
    if n == 0 {
        return Ok(Vec::new());
    }
    let hw = thread::available_parallelism()
        .map(|p| p.get())
        .unwrap_or(1);
    let workers = max_workers.max(1).min(hw).min(n);

    if workers == 1 {
        return run_on_worker_stack(|| items.iter().map(&f).collect());
    }

    let next_index = AtomicUsize::new(0);
    let f_ref = &f;
    let next_ref = &next_index;

    let shards: Vec<Vec<(usize, R)>> =
        thread::scope(|scope| -> io::Result<Vec<Vec<(usize, R)>>> {
            let mut handles = Vec::with_capacity(workers);
            for worker_id in 0..workers {
                let spawn_res = thread::Builder::new()
                    .name(format!("navier-env-batch-{worker_id}"))
                    .stack_size(WORKER_STACK_BYTES)
                    .spawn_scoped(scope, move || {
                        let mut local = Vec::new();
                        loop {
                            let idx = next_ref.fetch_add(1, Ordering::Relaxed);
                            if idx >= n {
                                break;
                            }
                            local.push((idx, f_ref(&items[idx])));
                        }
                        local
                    });
                match spawn_res {
                    Ok(handle) => handles.push(handle),
                    Err(err) if handles.is_empty() => return Err(err),
                    Err(_) => break,
                }
            }
            let joined: Vec<_> = handles.into_iter().map(|h| h.join()).collect();
            Ok(joined
                .into_iter()
                .map(|shard| shard.unwrap_or_else(|payload| resume_unwind(payload)))
                .collect())
        })?;

    let mut ordered: Vec<Option<R>> = (0..n).map(|_| None).collect();
    for shard in shards {
        for (idx, value) in shard {
            ordered[idx] = Some(value);
        }
    }
    Ok(ordered
        .into_iter()
        .map(|slot| slot.expect("every batch item produced exactly one result"))
        .collect())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn splitmix64_is_deterministic_and_handles_full_width_bounds() {
        let mut a = SplitMix64::new(42);
        let mut b = SplitMix64::new(42);
        for _ in 0..64 {
            assert_eq!(a.next_u64(), b.next_u64());
            let v = a.gen_range_i128(-10, 10);
            let w = b.gen_range_i128(-10, 10);
            assert_eq!(v, w);
            assert!((-10..=10).contains(&v));
        }

        // Full-width and extreme boundary ranges must not overflow.
        let mut rng = SplitMix64::new(99);
        assert_eq!(rng.gen_range_i128(i128::MIN, i128::MIN), i128::MIN);
        assert_eq!(rng.gen_range_i128(i128::MAX, i128::MAX), i128::MAX);
        assert_eq!(rng.gen_range_usize(usize::MAX, usize::MAX), usize::MAX);
        for _ in 0..32 {
            let _ = rng.gen_range_i128(i128::MIN, i128::MAX);
            let neg = rng.gen_range_i128(i128::MIN, 0);
            assert!(neg <= 0);
            let pos = rng.gen_range_i128(0, i128::MAX);
            assert!(pos >= 0);
            let _ = rng.gen_range_usize(0, usize::MAX);
        }
    }

    #[test]
    fn eval_batch_parallel_preserves_exact_order() {
        let inputs: Vec<usize> = (0..128).collect();
        let out = eval_batch_parallel(&inputs, 4, |&x| x * x + 3).unwrap();
        let expected: Vec<usize> = inputs.iter().map(|&x| x * x + 3).collect();
        assert_eq!(out, expected);
        assert!(
            eval_batch_parallel::<usize, usize, _>(&[], 4, |&x| x)
                .unwrap()
                .is_empty()
        );
    }

    #[test]
    fn split_seed_is_disjoint_across_splits_and_domains() {
        use std::collections::HashSet;

        let splits = [
            DatasetSplit::Train,
            DatasetSplit::Validation,
            DatasetSplit::Test,
        ];
        let domains = [
            EnvironmentDomain::UnitSign,
            EnvironmentDomain::Action,
            EnvironmentDomain::Film,
            EnvironmentDomain::ResidueSign,
            EnvironmentDomain::Observation,
            EnvironmentDomain::Barrier,
        ];
        let mut seen = HashSet::new();
        for split in splits {
            for domain in domains {
                for index in 0..64u64 {
                    let seed = split_seed(split, domain, index);
                    assert_eq!(seed, split_seed(split, domain, index));
                    assert!(
                        seen.insert(seed),
                        "collision for ({split:?}, {domain:?}, {index})"
                    );
                }
            }
        }

        // Preserve exact legacy golden seed vectors and full 2^60 boundary disjointness.
        fn legacy_seed(split_tag: u64, domain_tag: u64, index: u64) -> u64 {
            let pre = ((split_tag * 5 + domain_tag) << 60) ^ index;
            let mut z = pre.wrapping_add(0x9e37_79b9_7f4a_7c15);
            z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
            z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
            z ^ (z >> 31)
        }
        assert_eq!(
            split_seed(DatasetSplit::Train, EnvironmentDomain::UnitSign, 0),
            legacy_seed(0, 0, 0)
        );
        assert_eq!(
            split_seed(DatasetSplit::Train, EnvironmentDomain::Action, 0),
            legacy_seed(0, 1, 0)
        );
        assert_eq!(
            split_seed(
                DatasetSplit::Validation,
                EnvironmentDomain::ResidueSign,
                1u64 << 59
            ),
            legacy_seed(1, 3, 1u64 << 59)
        );
        assert_eq!(
            split_seed(
                DatasetSplit::Test,
                EnvironmentDomain::Observation,
                (1u64 << 60) - 1
            ),
            legacy_seed(2, 4, (1u64 << 60) - 1)
        );

        // Boundary collision checks across legacy 2^60 endpoints and Barrier 2^58 endpoints.
        let mut boundary_seeds = HashSet::new();
        for split in splits {
            for domain in [
                EnvironmentDomain::UnitSign,
                EnvironmentDomain::Action,
                EnvironmentDomain::Film,
                EnvironmentDomain::ResidueSign,
                EnvironmentDomain::Observation,
            ] {
                for index in [
                    0u64,
                    1,
                    (1u64 << 58) - 1,
                    1u64 << 58,
                    1u64 << 59,
                    (1u64 << 60) - 1,
                ] {
                    assert!(boundary_seeds.insert(split_seed(split, domain, index)));
                }
            }
            for index in [0u64, 1, (1u64 << 58) - 1] {
                assert!(boundary_seeds.insert(split_seed(
                    split,
                    EnvironmentDomain::Barrier,
                    index
                )));
            }
        }
    }

    #[test]
    fn try_split_seed_admits_exactly_the_injective_lane() {
        use DatasetSplit::{Test, Train, Validation};
        use EnvironmentDomain::{Action, Barrier, Film, Observation, ResidueSign, UnitSign};

        for split in [Train, Validation, Test] {
            for (domain, bits) in [
                (UnitSign, 60),
                (Action, 60),
                (Film, 60),
                (ResidueSign, 60),
                (Observation, 60),
                (Barrier, 58),
            ] {
                let max = (1u64 << bits) - 1;
                assert_eq!(domain.max_split_index(), max);
                for index in [0, max] {
                    assert_eq!(
                        try_split_seed(split, domain, index),
                        Ok(split_seed(split, domain, index))
                    );
                }
                for index in [max + 1, u64::MAX] {
                    let err = try_split_seed(split, domain, index).unwrap_err();
                    assert_eq!(err, SplitSeedError { domain, index });
                    assert!(err.to_string().contains(&format!("2^{bits}")));
                }
            }
        }

        // The aliasing that the checked form exists to refuse.
        assert_eq!(split_seed(Train, Film, 14 << 60), split_seed(Test, Film, 0));
        assert_eq!(
            split_seed(Train, Barrier, 1 << 58),
            split_seed(Validation, Barrier, 0)
        );
    }

    #[test]
    fn worker_panics_keep_their_original_payload() {
        use std::collections::HashSet;
        use std::panic::{AssertUnwindSafe, catch_unwind};
        use std::sync::Mutex;

        // `resume_unwind` panics without printing through the panic hook.
        let payload = catch_unwind(|| {
            run_on_worker_stack(|| -> () { resume_unwind(Box::new(41u32)) }).unwrap()
        })
        .unwrap_err();
        assert_eq!(payload.downcast_ref::<u32>(), Some(&41));

        let items: Vec<u32> = (0..64).collect();
        for workers in [1, 4] {
            let finished = AtomicUsize::new(0);
            let participants = Mutex::new(HashSet::new());
            let payload = catch_unwind(AssertUnwindSafe(|| {
                eval_batch_parallel(&items, workers, |&item| {
                    participants.lock().unwrap().insert(thread::current().id());
                    if item == 7 {
                        resume_unwind(Box::new(item));
                    }
                    finished.fetch_add(1, Ordering::Relaxed);
                })
            }))
            .unwrap_err();
            assert_eq!(payload.downcast_ref::<u32>(), Some(&7));
            // Any surviving worker drains the batch before the panic is
            // re-raised. The host decides whether there is one.
            let survived = participants.into_inner().unwrap().len() > 1;
            assert_eq!(finished.into_inner(), if survived { 63 } else { 7 });
        }
    }

    #[test]
    fn gen_below_is_the_first_unbiased_draw_at_extreme_bounds() {
        for bound in [1, 1 << 63, (1 << 63) + 1, u64::MAX] {
            // Largest multiple of `bound` that fits in `u64`.
            let zone = u64::MAX / bound * bound;
            for seed in 0..64 {
                let (mut rng, mut raw) = (SplitMix64::new(seed), SplitMix64::new(seed));
                for _ in 0..8 {
                    let expected = loop {
                        let word = raw.next_u64();
                        if word < zone {
                            break word % bound;
                        }
                    };
                    let drawn = rng.gen_below(bound);
                    assert!(drawn < bound);
                    assert_eq!(drawn, expected);
                }
                assert_eq!(rng, raw);
            }
        }
    }
}
