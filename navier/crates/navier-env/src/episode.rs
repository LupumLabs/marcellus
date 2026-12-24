//! The accounting every environment shares: one owner, one closed guard, and
//! one place that records a refusal.

use navier_core::{
    BudgetExceeded, Owner, OwnerCounters, PrepareError, Verdict, WorkBudget, WorkCharge, WorkMeter,
    WorkUsage,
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

impl<S: Clone, T, R: Clone + From<BudgetExceeded>> Episode<S, T, R> {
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
        // The metadata is what to commit: `None` cancels, `Some(end)` installs
        // the state and `end`.
        let prepared = self.owner.prepare(|state, charge| {
            let (next, commit, reached) =
                match build(state, charge).map_err(PrepareError::Rejected)? {
                    Turn::Advance(next, reached) => (next, Some(None), reached),
                    Turn::Settle(next, end, reached) => (next, Some(Some(end)), reached),
                    Turn::Probe(reached) => (state.clone(), None, reached),
                };
            verdict = Some(reached);
            Ok((next, commit))
        });
        let refusal = match prepared {
            Ok(prepared) => {
                if prepared.metadata().is_some() {
                    self.settled = prepared.commit().metadata.flatten();
                } else {
                    prepared.cancel();
                }
                None
            }
            Err(PrepareError::Budget(exceeded)) => Some(R::from(exceeded)),
            Err(PrepareError::Rejected(refusal)) => Some(refusal),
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

        fn task_id(&self) -> &navier_core::CanonicalId {
            self.task.task_id()
        }

        fn status(&self) -> $crate::protocol::EpisodeStatus {
            self.episode.status()
        }

        fn budget(&self) -> navier_core::WorkBudget {
            self.episode.meter().budget()
        }

        fn usage(&self) -> navier_core::WorkUsage {
            self.episode.meter().used()
        }

        fn remaining(&self) -> navier_core::WorkUsage {
            self.episode.meter().remaining()
        }

        fn counters(&self) -> navier_core::OwnerCounters {
            self.episode.counters()
        }
    };
}
pub(crate) use episode_accessors;
