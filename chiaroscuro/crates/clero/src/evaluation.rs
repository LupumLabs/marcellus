use scuro::{KnowledgeTime, NormalizedPanel};
use serde::Serialize;

/// Maximum folds admitted in one walk-forward evaluation schedule.
pub const MAX_WALK_FORWARD_FOLDS: usize = 128;

const NANOS_PER_DAY: i128 = 86_400_000_000_000;

/// One causally separated walk-forward fold enforcing a strict knowledge-time
/// purge gap between training and evaluation cutoffs.
///
/// Prevents cross-sectional leakage through `clero`'s Cross-Section and Regime
/// heads by forbidding same-cutoff train/eval splits.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub struct WalkForwardFold {
    train_cutoff: KnowledgeTime,
    eval_cutoff: KnowledgeTime,
    minimum_purge_days: u32,
}

impl WalkForwardFold {
    /// Construct a validated walk-forward fold requiring at least
    /// `minimum_purge_days >= 1` full days between `train_cutoff` and
    /// `eval_cutoff`.
    ///
    /// # Errors
    /// Returns [`InvalidWalkForwardFold`] when `minimum_purge_days == 0` or
    /// `eval_cutoff` does not clear `train_cutoff` by the required purge gap.
    pub fn try_new(
        train_cutoff: KnowledgeTime,
        eval_cutoff: KnowledgeTime,
        minimum_purge_days: u32,
    ) -> Result<Self, InvalidWalkForwardFold> {
        if minimum_purge_days == 0 {
            return Err(InvalidWalkForwardFold::ZeroPurgeGap);
        }
        let required_nanos = i128::from(minimum_purge_days) * NANOS_PER_DAY;
        let actual_nanos = eval_cutoff.as_unix_nanoseconds() - train_cutoff.as_unix_nanoseconds();
        if actual_nanos < required_nanos {
            return Err(InvalidWalkForwardFold::InsufficientPurgeGap {
                train_cutoff,
                eval_cutoff,
                minimum_purge_days,
            });
        }
        Ok(Self {
            train_cutoff,
            eval_cutoff,
            minimum_purge_days,
        })
    }

    #[must_use]
    pub const fn train_cutoff(self) -> KnowledgeTime {
        self.train_cutoff
    }

    #[must_use]
    pub const fn eval_cutoff(self) -> KnowledgeTime {
        self.eval_cutoff
    }

    #[must_use]
    pub const fn minimum_purge_days(self) -> u32 {
        self.minimum_purge_days
    }

    /// Bind and verify a `(train, eval)` pair of cutoff-selected
    /// [`scuro::NormalizedPanel`]s against this fold's causal purge contract.
    ///
    /// Checks both panel cutoffs and every retained observation provenance
    /// timestamp in `train` as defense in depth against look-ahead leakage.
    ///
    /// # Errors
    /// Returns [`WalkForwardPanelError`] if either panel's cutoff disagrees
    /// with the fold or any training observation carries a provenance timestamp
    /// exceeding `train_cutoff`.
    pub fn bind_panels<'train, 'eval>(
        self,
        train: &'train NormalizedPanel,
        eval: &'eval NormalizedPanel,
    ) -> Result<WalkForwardPanels<'train, 'eval>, WalkForwardPanelError> {
        if train.as_of() != self.train_cutoff {
            return Err(WalkForwardPanelError::TrainCutoffMismatch {
                expected: self.train_cutoff,
                actual: train.as_of(),
            });
        }
        if eval.as_of() != self.eval_cutoff {
            return Err(WalkForwardPanelError::EvalCutoffMismatch {
                expected: self.eval_cutoff,
                actual: eval.as_of(),
            });
        }
        for obs in train.observations() {
            for prov in obs.provenance() {
                if prov.observed_at() > self.train_cutoff {
                    return Err(WalkForwardPanelError::TrainObservationAfterCutoff {
                        observed_at: prov.observed_at(),
                        train_cutoff: self.train_cutoff,
                    });
                }
            }
        }
        Ok(WalkForwardPanels {
            fold: self,
            train,
            eval,
        })
    }
}

/// Verified `(train, eval)` panel pair proven to satisfy a [`WalkForwardFold`].
#[derive(Debug, Clone, Copy)]
pub struct WalkForwardPanels<'train, 'eval> {
    fold: WalkForwardFold,
    train: &'train NormalizedPanel,
    eval: &'eval NormalizedPanel,
}

impl<'train, 'eval> WalkForwardPanels<'train, 'eval> {
    #[must_use]
    pub const fn fold(self) -> WalkForwardFold {
        self.fold
    }

    #[must_use]
    pub const fn train(self) -> &'train NormalizedPanel {
        self.train
    }

    #[must_use]
    pub const fn eval(self) -> &'eval NormalizedPanel {
        self.eval
    }
}

/// Ordered expanding- or rolling-origin sequence of [`WalkForwardFold`]s with
/// strictly advancing training and evaluation cutoffs.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct WalkForwardSchedule {
    folds: Box<[WalkForwardFold]>,
}

impl WalkForwardSchedule {
    /// Validate a non-empty, bounded, strictly advancing sequence of folds.
    ///
    /// # Errors
    /// Returns [`InvalidWalkForwardSchedule`] if empty, over
    /// [`MAX_WALK_FORWARD_FOLDS`], or not strictly advancing in both
    /// `train_cutoff` and `eval_cutoff`.
    pub fn try_new(
        folds: impl IntoIterator<Item = WalkForwardFold>,
    ) -> Result<Self, InvalidWalkForwardSchedule> {
        let mut collected: Vec<WalkForwardFold> = Vec::new();
        for fold in folds {
            if collected.len() >= MAX_WALK_FORWARD_FOLDS {
                return Err(InvalidWalkForwardSchedule::TooManyFolds {
                    limit: MAX_WALK_FORWARD_FOLDS,
                });
            }
            if let Some(&previous) = collected.last()
                && (fold.train_cutoff() <= previous.train_cutoff()
                    || fold.eval_cutoff() <= previous.eval_cutoff())
            {
                return Err(InvalidWalkForwardSchedule::NonAdvancingFolds {
                    previous,
                    next: fold,
                });
            }
            collected.push(fold);
        }
        if collected.is_empty() {
            return Err(InvalidWalkForwardSchedule::Empty);
        }
        Ok(Self {
            folds: collected.into_boxed_slice(),
        })
    }

    #[must_use]
    pub fn folds(&self) -> &[WalkForwardFold] {
        &self.folds
    }
}

/// Why a walk-forward fold was rejected.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InvalidWalkForwardFold {
    #[error("walk-forward purge gap must be at least 1 day")]
    ZeroPurgeGap,
    #[error(
        "eval cutoff {eval_cutoff} does not clear train cutoff {train_cutoff} by {minimum_purge_days} days"
    )]
    InsufficientPurgeGap {
        train_cutoff: KnowledgeTime,
        eval_cutoff: KnowledgeTime,
        minimum_purge_days: u32,
    },
}

/// Why panels failed walk-forward fold binding.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum WalkForwardPanelError {
    #[error("train panel cutoff {actual} does not match fold train cutoff {expected}")]
    TrainCutoffMismatch {
        expected: KnowledgeTime,
        actual: KnowledgeTime,
    },
    #[error("eval panel cutoff {actual} does not match fold eval cutoff {expected}")]
    EvalCutoffMismatch {
        expected: KnowledgeTime,
        actual: KnowledgeTime,
    },
    #[error("train observation timestamp {observed_at} exceeds train cutoff {train_cutoff}")]
    TrainObservationAfterCutoff {
        observed_at: KnowledgeTime,
        train_cutoff: KnowledgeTime,
    },
}

/// Why a walk-forward schedule was rejected.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InvalidWalkForwardSchedule {
    #[error("walk-forward schedule requires at least one fold")]
    Empty,
    #[error("walk-forward schedule exceeds the limit of {limit} folds")]
    TooManyFolds { limit: usize },
    #[error("walk-forward folds must strictly advance in train and eval cutoffs")]
    NonAdvancingFolds {
        previous: WalkForwardFold,
        next: WalkForwardFold,
    },
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::feature_panel::tests::normalized_panel;

    fn kt(value: &str) -> KnowledgeTime {
        value.parse().unwrap()
    }

    #[test]
    fn walk_forward_fold_enforces_positive_purge_gap_and_strict_schedule_order() {
        let t0 = kt("2025-03-01T00:00:00Z");
        let t1 = kt("2025-06-01T00:00:00Z");
        let t2 = kt("2026-03-01T00:00:00Z");
        let t3 = kt("2026-06-01T00:00:00Z");

        assert_eq!(
            WalkForwardFold::try_new(t0, t1, 0),
            Err(InvalidWalkForwardFold::ZeroPurgeGap)
        );
        assert!(matches!(
            WalkForwardFold::try_new(t0, t0, 1),
            Err(InvalidWalkForwardFold::InsufficientPurgeGap { .. })
        ));
        assert!(matches!(
            WalkForwardFold::try_new(t0, t1, 120),
            Err(InvalidWalkForwardFold::InsufficientPurgeGap { .. })
        ));

        let f1 = WalkForwardFold::try_new(t0, t1, 90).unwrap();
        let f2 = WalkForwardFold::try_new(t2, t3, 90).unwrap();
        let schedule = WalkForwardSchedule::try_new([f1, f2]).unwrap();
        assert_eq!(schedule.folds().len(), 2);

        assert!(matches!(
            WalkForwardSchedule::try_new([f2, f1]),
            Err(InvalidWalkForwardSchedule::NonAdvancingFolds { .. })
        ));
    }

    #[test]
    fn walk_forward_fold_enforces_exact_purge_boundaries_and_schedule_cardinality() {
        let train = kt("2025-01-01T00:00:00Z");
        let exact_eval =
            KnowledgeTime::from_unix_nanoseconds(train.as_unix_nanoseconds() + 90 * NANOS_PER_DAY)
                .unwrap();
        let one_ns_short =
            KnowledgeTime::from_unix_nanoseconds(exact_eval.as_unix_nanoseconds() - 1).unwrap();

        assert!(WalkForwardFold::try_new(train, exact_eval, 90).is_ok());
        assert!(matches!(
            WalkForwardFold::try_new(train, one_ns_short, 90),
            Err(InvalidWalkForwardFold::InsufficientPurgeGap { .. })
        ));

        let make_folds = |count: usize| {
            (0..count).map(|i| {
                let offset = i128::try_from(i).unwrap() * 2 * NANOS_PER_DAY;
                let t_cut =
                    KnowledgeTime::from_unix_nanoseconds(train.as_unix_nanoseconds() + offset)
                        .unwrap();
                let e_cut = KnowledgeTime::from_unix_nanoseconds(
                    t_cut.as_unix_nanoseconds() + NANOS_PER_DAY,
                )
                .unwrap();
                WalkForwardFold::try_new(t_cut, e_cut, 1).unwrap()
            })
        };

        assert_eq!(
            WalkForwardSchedule::try_new(make_folds(MAX_WALK_FORWARD_FOLDS))
                .unwrap()
                .folds()
                .len(),
            MAX_WALK_FORWARD_FOLDS
        );
        assert_eq!(
            WalkForwardSchedule::try_new(make_folds(MAX_WALK_FORWARD_FOLDS + 1)),
            Err(InvalidWalkForwardSchedule::TooManyFolds {
                limit: MAX_WALK_FORWARD_FOLDS,
            })
        );
    }

    #[test]
    fn bind_panels_accepts_valid_pair_and_rejects_mismatched_cutoffs() {
        let train_panel = normalized_panel(); // cutoff 2026-02-01T00:00:00Z
        let eval_cutoff = kt("2026-06-01T00:00:00Z");
        let fold = WalkForwardFold::try_new(train_panel.as_of(), eval_cutoff, 90).unwrap();
        assert!(matches!(
            fold.bind_panels(&train_panel, &train_panel),
            Err(WalkForwardPanelError::EvalCutoffMismatch { .. })
        ));

        let eval_panel = crate::feature_panel::tests::normalized_panel_at(eval_cutoff);
        let bound = fold.bind_panels(&train_panel, &eval_panel).unwrap();
        assert_eq!(bound.fold(), fold);
        assert_eq!(bound.train().as_of(), train_panel.as_of());
        assert_eq!(bound.eval().as_of(), eval_cutoff);
    }
}
