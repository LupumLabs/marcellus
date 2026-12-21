use scuro::{
    CivilDate, CleanSurplusCheck, Currency, FiscalPeriod, InvalidCleanSurplusCheck, KnowledgeTime,
    Money, NonNegativeMoney,
};
use serde::Serialize;

use crate::transition::StepOutcome;
use crate::{
    AdmissiblePeriodTransition, FirmFundamentalState, InadmissibleTransition, PeriodFlowProposal,
};

/// Maximum reporting periods admitted in one projected fundamental trajectory.
pub const MAX_TRAJECTORY_PERIODS: usize = 128;

/// Caller-supplied deterministic unit-interval innovation source.
///
/// `claro` performs no ambient randomness. Any sampling decoder consumes
/// caller-supplied draws through this boundary so identical seeds produce
/// identical trajectories.
pub trait DeterministicUnitSampler {
    /// Draw the next deterministic value in `[0.0, 1.0)`.
    fn next_unit(&mut self) -> f64;
}

/// Deterministic, counter-splittable `SplitMix64` [`DeterministicUnitSampler`].
///
/// Used by ensemble rollout entrypoints so each trajectory path `i` draws from
/// an independent deterministic stream keyed on `(base_seed, i)`, making path
/// `i` invariant to total ensemble size.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SplitMixUnitSampler {
    state: u64,
}

impl SplitMixUnitSampler {
    /// Create a deterministic unit sampler seeded directly with `seed`.
    #[must_use]
    pub const fn new(seed: u64) -> Self {
        Self { state: seed }
    }

    /// Derive an independent deterministic stream for `path_index` from
    /// `base_seed`.
    #[must_use]
    pub const fn for_path(base_seed: u64, path_index: usize) -> Self {
        let mixed = Self::mix64(
            base_seed
                ^ (path_index as u64)
                    .wrapping_add(1)
                    .wrapping_mul(0x9e37_79b9_7f4a_7c15),
        );
        Self { state: mixed }
    }

    const fn mix64(mut z: u64) -> u64 {
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9e37_79b9_7f4a_7c15);
        Self::mix64(self.state)
    }
}

impl DeterministicUnitSampler for SplitMixUnitSampler {
    fn next_unit(&mut self) -> f64 {
        let mantissa = self.next_u64() >> 11;
        #[allow(clippy::cast_precision_loss)]
        {
            (mantissa as f64) / ((1_u64 << 53) as f64)
        }
    }
}

/// Extension point for autoregressive fundamental transition models (including
/// Burn decoders).
pub trait FundamentalTransitionModel {
    type Error;

    /// Optional pre-rollout causal and provenance validation against the
    /// requested trajectory `cutoff` and `initial_state`.
    ///
    /// Cutoff-bound models override this hook to fail closed before any
    /// period proposal or first-period insolvency settlement is produced.
    ///
    /// # Errors
    /// Returns `Self::Error` if the model cannot validly roll out from
    /// `(cutoff, initial_state)`.
    fn validate_rollout(
        &self,
        _cutoff: KnowledgeTime,
        _initial_state: &FirmFundamentalState,
    ) -> Result<(), Self::Error> {
        Ok(())
    }

    /// Propose free period flows given the current admissible state, prior
    /// projected transitions, target fiscal period, and caller-supplied
    /// deterministic sampler.
    ///
    /// # Errors
    /// Returns `Self::Error` if the model cannot produce a flow proposal.
    fn propose_period<S: DeterministicUnitSampler>(
        &self,
        current_state: &FirmFundamentalState,
        history: &[AdmissiblePeriodTransition],
        period: FiscalPeriod,
        sampler: &mut S,
    ) -> Result<PeriodFlowProposal, Self::Error>;
}

/// Terminal solvency outcome of a projected [`FundamentalTrajectory`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub enum TrajectoryStatus {
    GoingConcern,
    LiquidityInsolvency {
        failed_period: FiscalPeriod,
        currency: Currency,
        cash_shortfall: NonNegativeMoney,
    },
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub(crate) struct InsolvencySettlement {
    pub(crate) state: FirmFundamentalState,
    pub(crate) net_common_cash_distribution: Money,
}

/// A causally anchored, accounting-admissible projected fundamental history.
///
/// Anchored at one explicit `scuro::KnowledgeTime` cutoff so generated futures
/// retain causal provenance. Every consecutive period articulates exactly, and
/// liquidity insolvency terminates the path explicitly instead of clamping
/// negative cash to zero.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct FundamentalTrajectory {
    cutoff: KnowledgeTime,
    initial_state: FirmFundamentalState,
    transitions: Box<[AdmissiblePeriodTransition]>,
    status: TrajectoryStatus,
    settlement: Option<InsolvencySettlement>,
    clean_surplus: Option<CleanSurplusCheck>,
}

impl FundamentalTrajectory {
    /// Assemble a trajectory from an initial state and a sequence of period
    /// transitions, terminating cleanly upon liquidity insolvency while
    /// retaining the double-entry post-failure settlement balance sheet and
    /// executed failed-period net common cash flow.
    ///
    /// # Errors
    /// Returns [`InvalidTrajectory`] when `cutoff` precedes `initial_state`'s
    /// knowledge time, `initial_state.as_of()` falls after `cutoff`, the
    /// period schedule exceeds [`MAX_TRAJECTORY_PERIODS`], periods overlap or
    /// fail to advance, or a non-insolvency accounting invariant fails.
    pub fn try_from_proposals(
        cutoff: KnowledgeTime,
        initial_state: FirmFundamentalState,
        proposals: impl IntoIterator<Item = (FiscalPeriod, PeriodFlowProposal)>,
    ) -> Result<Self, InvalidTrajectory> {
        validate_initial_causality(cutoff, &initial_state)?;

        let mut transitions: Vec<AdmissiblePeriodTransition> = Vec::new();
        let mut current = initial_state.clone();
        let mut status = TrajectoryStatus::GoingConcern;
        let mut settlement = None;

        for (period, proposal) in proposals {
            if transitions.len() >= MAX_TRAJECTORY_PERIODS {
                return Err(InvalidTrajectory::TooManyPeriods {
                    limit: MAX_TRAJECTORY_PERIODS,
                });
            }
            if let Some(previous) = transitions.last()
                && period.start() <= previous.period().end()
            {
                return Err(InvalidTrajectory::OverlappingPeriods {
                    previous: previous.period(),
                    next: period,
                });
            }
            match AdmissiblePeriodTransition::try_apply_or_settle(
                &current, cutoff, period, &proposal,
            )? {
                StepOutcome::Admissible(transition) => {
                    let transition = *transition;
                    current = transition.ending().clone();
                    transitions.push(transition);
                }
                StepOutcome::LiquidityInsolvency {
                    currency,
                    cash_shortfall,
                    settlement_state: settled,
                    net_common_cash_distribution,
                } => {
                    status = TrajectoryStatus::LiquidityInsolvency {
                        failed_period: period,
                        currency,
                        cash_shortfall,
                    };
                    settlement = Some(InsolvencySettlement {
                        state: *settled,
                        net_common_cash_distribution,
                    });
                    break;
                }
            }
        }

        let clean_surplus = if transitions.is_empty() {
            None
        } else {
            Some(CleanSurplusCheck::try_new(
                transitions
                    .iter()
                    .map(AdmissiblePeriodTransition::equity_bridge),
            )?)
        };

        Ok(Self {
            cutoff,
            initial_state,
            transitions: transitions.into_boxed_slice(),
            status,
            settlement,
            clean_surplus,
        })
    }

    /// Autoregressively roll out one trajectory using a caller-supplied
    /// [`FundamentalTransitionModel`] and deterministic sampler.
    ///
    /// # Errors
    /// Returns [`RolloutError::Model`] if proposal generation fails, or
    /// [`RolloutError::Trajectory`] if causal cutoff bounds or a
    /// non-insolvency trajectory invariant fails.
    pub fn rollout<M, S>(
        cutoff: KnowledgeTime,
        initial_state: FirmFundamentalState,
        periods: impl IntoIterator<Item = FiscalPeriod>,
        model: &M,
        sampler: &mut S,
    ) -> Result<Self, RolloutError<M::Error>>
    where
        M: FundamentalTransitionModel,
        S: DeterministicUnitSampler,
    {
        validate_initial_causality(cutoff, &initial_state).map_err(RolloutError::Trajectory)?;
        model
            .validate_rollout(cutoff, &initial_state)
            .map_err(RolloutError::Model)?;

        let mut transitions: Vec<AdmissiblePeriodTransition> = Vec::new();
        let mut current = initial_state.clone();
        let mut status = TrajectoryStatus::GoingConcern;
        let mut settlement = None;

        for period in periods {
            if transitions.len() >= MAX_TRAJECTORY_PERIODS {
                return Err(RolloutError::Trajectory(
                    InvalidTrajectory::TooManyPeriods {
                        limit: MAX_TRAJECTORY_PERIODS,
                    },
                ));
            }
            if let Some(previous) = transitions.last() {
                if period.start() <= previous.period().end() {
                    return Err(RolloutError::Trajectory(
                        InvalidTrajectory::OverlappingPeriods {
                            previous: previous.period(),
                            next: period,
                        },
                    ));
                }
            } else if period.start() <= current.as_of() {
                return Err(RolloutError::Trajectory(InvalidTrajectory::Transition(
                    InadmissibleTransition::NonAdvancingPeriod {
                        beginning_as_of: current.as_of(),
                        period_start: period.start(),
                    },
                )));
            }
            let proposal = model
                .propose_period(&current, &transitions, period, sampler)
                .map_err(RolloutError::Model)?;
            match AdmissiblePeriodTransition::try_apply_or_settle(
                &current, cutoff, period, &proposal,
            )
            .map_err(|error| RolloutError::Trajectory(InvalidTrajectory::Transition(error)))?
            {
                StepOutcome::Admissible(transition) => {
                    let transition = *transition;
                    current = transition.ending().clone();
                    transitions.push(transition);
                }
                StepOutcome::LiquidityInsolvency {
                    currency,
                    cash_shortfall,
                    settlement_state: settled,
                    net_common_cash_distribution,
                } => {
                    status = TrajectoryStatus::LiquidityInsolvency {
                        failed_period: period,
                        currency,
                        cash_shortfall,
                    };
                    settlement = Some(InsolvencySettlement {
                        state: *settled,
                        net_common_cash_distribution,
                    });
                    break;
                }
            }
        }

        let clean_surplus = if transitions.is_empty() {
            None
        } else {
            Some(
                CleanSurplusCheck::try_new(
                    transitions
                        .iter()
                        .map(AdmissiblePeriodTransition::equity_bridge),
                )
                .map_err(|error| {
                    RolloutError::Trajectory(InvalidTrajectory::CleanSurplus(error))
                })?,
            )
        };

        Ok(Self {
            cutoff,
            initial_state,
            transitions: transitions.into_boxed_slice(),
            status,
            settlement,
            clean_surplus,
        })
    }

    /// Assemble a trajectory from already-validated transitions and optional
    /// insolvency settlement (used by batched ensemble rollout).
    pub(crate) fn from_validated_parts(
        cutoff: KnowledgeTime,
        initial_state: FirmFundamentalState,
        transitions: Vec<AdmissiblePeriodTransition>,
        status: TrajectoryStatus,
        settlement: Option<InsolvencySettlement>,
    ) -> Result<Self, InvalidTrajectory> {
        let clean_surplus = if transitions.is_empty() {
            None
        } else {
            Some(CleanSurplusCheck::try_new(
                transitions
                    .iter()
                    .map(AdmissiblePeriodTransition::equity_bridge),
            )?)
        };
        Ok(Self {
            cutoff,
            initial_state,
            transitions: transitions.into_boxed_slice(),
            status,
            settlement,
            clean_surplus,
        })
    }

    #[must_use]
    pub const fn cutoff(&self) -> KnowledgeTime {
        self.cutoff
    }

    #[must_use]
    pub const fn initial_state(&self) -> &FirmFundamentalState {
        &self.initial_state
    }

    #[must_use]
    pub fn transitions(&self) -> &[AdmissiblePeriodTransition] {
        &self.transitions
    }

    /// Terminal balance sheet of the trajectory: for insolvent paths, the
    /// post-failure settlement state (with cash exhausted and unpaid shortfall
    /// booked as a current obligation); for going-concern paths, the ending
    /// state of the final period (or `initial_state` if no periods ran).
    #[must_use]
    pub fn terminal_state(&self) -> &FirmFundamentalState {
        self.settlement
            .as_ref()
            .map(|s| &s.state)
            .or_else(|| {
                self.transitions
                    .last()
                    .map(AdmissiblePeriodTransition::ending)
            })
            .unwrap_or(&self.initial_state)
    }

    /// Executed net common cash distribution (`common_dividends_paid -
    /// net_common_equity_issuance`) during the failed period of an insolvent
    /// trajectory, if the path terminated in liquidity insolvency.
    #[must_use]
    pub fn settlement_net_common_cash_distribution(&self) -> Option<Money> {
        self.settlement
            .as_ref()
            .map(|s| s.net_common_cash_distribution)
    }

    #[must_use]
    pub const fn status(&self) -> TrajectoryStatus {
        self.status
    }

    #[must_use]
    pub const fn is_going_concern(&self) -> bool {
        matches!(self.status, TrajectoryStatus::GoingConcern)
    }

    #[must_use]
    pub const fn clean_surplus(&self) -> Option<&CleanSurplusCheck> {
        self.clean_surplus.as_ref()
    }
}

/// Why a projected fundamental trajectory could not be assembled.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InvalidTrajectory {
    #[error(
        "trajectory cutoff {trajectory_cutoff} precedes initial state knowledge time {state_known_at}"
    )]
    CutoffPrecedesStateKnowledge {
        state_known_at: KnowledgeTime,
        trajectory_cutoff: KnowledgeTime,
    },
    #[error(
        "initial state economic date {initial_as_of} falls after trajectory cutoff {trajectory_cutoff}"
    )]
    InitialStateAfterCutoff {
        initial_as_of: CivilDate,
        trajectory_cutoff: KnowledgeTime,
    },
    #[error("trajectory exceeds the limit of {limit} periods")]
    TooManyPeriods { limit: usize },
    #[error("fiscal periods overlap or are out of order: {previous:?} followed by {next:?}")]
    OverlappingPeriods {
        previous: FiscalPeriod,
        next: FiscalPeriod,
    },
    #[error(transparent)]
    Transition(#[from] InadmissibleTransition),
    #[error(transparent)]
    CleanSurplus(#[from] InvalidCleanSurplusCheck),
}

pub(crate) fn validate_initial_causality(
    cutoff: KnowledgeTime,
    initial_state: &FirmFundamentalState,
) -> Result<(), InvalidTrajectory> {
    if cutoff < initial_state.known_at() {
        return Err(InvalidTrajectory::CutoffPrecedesStateKnowledge {
            state_known_at: initial_state.known_at(),
            trajectory_cutoff: cutoff,
        });
    }
    if initial_state.as_of() > cutoff.utc_date() {
        return Err(InvalidTrajectory::InitialStateAfterCutoff {
            initial_as_of: initial_state.as_of(),
            trajectory_cutoff: cutoff,
        });
    }
    Ok(())
}

/// Why an autoregressive trajectory rollout failed.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum RolloutError<E> {
    #[error("transition model failed: {0}")]
    Model(E),
    #[error(transparent)]
    Trajectory(#[from] InvalidTrajectory),
}
