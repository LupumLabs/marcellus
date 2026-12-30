//! The accounting every environment shares: one owner, one closed guard, and
//! one place that records a refusal.

use hce::{
    BudgetExceeded, BuildError, Owner, OwnerCounters, PrepareError, Verdict, WorkBudget,
    WorkCharge, WorkMeter, WorkUsage,
};

use crate::protocol::{Environment, EpisodeStatus, StepOutcome};

/// What an admitted step does to its episode.
pub(crate) enum Turn<S, T, V> {
    /// Commits the state and leaves the episode open.
    Advance(S, V),
    /// Commits the state and closes the episode with the record `T`.
    Settle(S, T, V),
    /// Bills the work and changes nothing.
    Probe(V),
}

#[cfg(feature = "certificates")]
impl<S, V> Turn<S, (), V> {
    pub(crate) fn commit(settles: bool, next: S, verdict: V) -> Self {
        if settles {
            Self::Settle(next, (), verdict)
        } else {
            Self::Advance(next, verdict)
        }
    }
}

/// Committed state `S` under a work meter, the record `T` left by settlement,
/// and the latest refusal `R`.
///
/// The episode is settled exactly when it holds a `T`.
#[derive(Clone, Debug)]
pub(crate) struct Episode<S, T, R> {
    owner: Owner<S>,
    settled: Option<T>,
    last_refusal: Option<R>,
}

impl<S, T, R: Clone + From<BudgetExceeded>> Episode<S, T, R> {
    pub(crate) fn new(initial: S, budget: WorkBudget) -> Self {
        Self {
            owner: Owner::new(initial, budget),
            settled: None,
            last_refusal: None,
        }
    }

    pub(crate) fn state(&self) -> &S {
        self.owner.state()
    }

    pub(crate) fn settled(&self) -> Option<&T> {
        self.settled.as_ref()
    }

    pub(crate) fn meter(&self) -> &WorkMeter {
        self.owner.meter()
    }

    pub(crate) fn counters(&self) -> OwnerCounters {
        self.owner.counters()
    }

    pub(crate) fn last_refusal(&self) -> Option<&R> {
        self.last_refusal.as_ref()
    }

    pub(crate) fn status(&self) -> EpisodeStatus {
        if self.settled.is_some() {
            EpisodeStatus::Settled
        } else if self.meter().remaining().actions == 0 {
            EpisodeStatus::Truncated
        } else {
            EpisodeStatus::Running
        }
    }

    /// Bills one action plus whatever `build` charges, then applies its
    /// [`Turn`]. A done episode refuses with `closed` for free.
    ///
    /// Charges survive a refusal, a probe, and an unwinding `build`.
    pub(crate) fn step<C, W, I>(
        &mut self,
        closed: R,
        build: impl FnOnce(&S, &mut WorkCharge<'_>) -> Result<Turn<S, T, Verdict<C, W, I, R>>, R>,
    ) -> (Verdict<C, W, I, R>, WorkUsage) {
        if self.status().is_done() {
            self.last_refusal = Some(closed.clone());
            return (Verdict::Refused(closed), WorkUsage::ZERO);
        }
        let before = self.meter().used();
        let mut verdict = None;
        // The metadata is the record a settlement leaves behind.
        let prepared = self.owner.prepare(|state, charge| {
            let (reached, turn) = match build(state, charge).map_err(BuildError::Rejected)? {
                Turn::Advance(next, reached) => (reached, Ok((next, None))),
                Turn::Settle(next, end, reached) => (reached, Ok((next, Some(end)))),
                Turn::Probe(reached) => (reached, Err(BuildError::Cancelled)),
            };
            verdict = Some(reached);
            turn
        });
        let refusal = match prepared {
            Ok(prepared) => {
                self.settled = prepared.commit().metadata;
                None
            }
            // Only a probe cancels: its work is billed and its verdict stands.
            Err(PrepareError::Cancelled { .. }) => None,
            Err(PrepareError::Budget(exceeded)) => Some(R::from(exceeded)),
            Err(PrepareError::Rejected(refusal)) => Some(refusal),
            // Every attempt bills an action and the guard above saw one left,
            // so attempts stay below the `u64` action ceiling.
            Err(PrepareError::CounterExhausted) => unreachable!("more attempts than actions"),
        };
        self.last_refusal.clone_from(&refusal);
        let spent = self.meter().used().checked_sub(before);
        (
            refusal.map_or_else(|| verdict.expect("an admitted turn"), Verdict::Refused),
            spent.expect("the meter only grows"),
        )
    }
}

/// Reads the public outcome of a step back from the stepped environment.
pub(crate) fn outcome<E: Environment>(
    env: &E,
    (verdict, step_usage): (E::Verdict, WorkUsage),
) -> StepOutcome<E::Observation, E::Verdict> {
    StepOutcome {
        observation: env.observation(),
        verdict,
        status: env.status(),
        step_usage,
        total_usage: env.usage(),
        remaining: env.remaining(),
        counters: env.counters(),
    }
}

/// The [`Environment`] accessors that read `self.task` and `self.episode`.
macro_rules! episode_accessors {
    () => {
        fn task(&self) -> &Self::Task {
            &self.task
        }

        fn task_id(&self) -> &hce::CanonicalId {
            self.task.task_id()
        }

        fn status(&self) -> $crate::protocol::EpisodeStatus {
            self.episode.status()
        }

        fn budget(&self) -> hce::WorkBudget {
            self.episode.meter().budget()
        }

        fn usage(&self) -> hce::WorkUsage {
            self.episode.meter().used()
        }

        fn remaining(&self) -> hce::WorkUsage {
            self.episode.meter().remaining()
        }

        fn counters(&self) -> hce::OwnerCounters {
            self.episode.counters()
        }
    };
}
pub(crate) use episode_accessors;
