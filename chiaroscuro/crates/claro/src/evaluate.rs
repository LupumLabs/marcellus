use std::collections::BTreeSet;
use std::fmt;

use burn_core::prelude::Backend;
use clero::{
    CrossSectionMetadata, ENCODER_HEAD_COUNT, EncodedLatentBatch, FeaturePanel, LatentStateDigest,
    MAX_NEURAL_BATCH_FIRMS, NeuralEncodeError, SixHeadEncoder,
};
use scuro::{
    Basis, CivilDate, DelistingReason, EconomicPeriod, FirmId, FirmLifecycleRegistry, FiscalPeriod,
    KnowledgeTime, NormalizedPanel, OutstandingShares, PanelSurvivorshipAudit,
};
use serde::Serialize;
use sha2::{Digest, Sha256};

use crate::neural::read_tensor_f64;
use crate::{
    BurnTransitionModel, EnsembleRolloutError, FundamentalWorldModel, HydratedFirmAnchor,
    HydrationError, IntrinsicValueDistribution, NeuralTransitionError,
    ReversionHorizonDistribution, ReversionTarget, TrajectoryEnsemble, ValuationError,
    ValuationLens, WalkForwardFoldOutcome, hydrate_firm_from_panel,
    hydrate_firm_from_panel_guarded,
};

const PANEL_SEED_DOMAIN: &[u8] = b"chiaroscuro.claro.panel_eval_seed.v1\0";

/// Maximum aggregate retained firm-paths (`firms.len() * num_paths`) admitted
/// in one [`FundamentalWorldModel::evaluate_panel`] call.
pub const MAX_PANEL_EVALUATION_PATHS: usize = 16_384;

/// Maximum aggregate retained period transitions
/// (`firms.len() * num_paths * periods.len()`) admitted in one
/// [`FundamentalWorldModel::evaluate_panel`] call.
pub const MAX_PANEL_EVALUATION_TRANSITIONS: usize = 262_144;

/// Named-field request for one end-to-end causal evaluation of a single firm
/// inside a cutoff-anchored [`NormalizedPanel`].
#[derive(Debug, Clone, Copy)]
pub struct FirmEvaluationRequest<'a> {
    pub panel: &'a NormalizedPanel,
    pub cross_section_metadata: &'a CrossSectionMetadata,
    pub firm: &'a FirmId,
    pub basis: Basis,
    pub outstanding_shares: OutstandingShares,
    pub periods: &'a [FiscalPeriod],
    pub num_paths: usize,
    pub base_seed: u64,
    pub temperature: f32,
    pub valuation_lens: ValuationLens,
    pub reversion_target: ReversionTarget,
}

/// Per-firm hydration parameters for one issuer inside
/// [`PanelEvaluationRequest`].
#[derive(Debug, Clone, Copy)]
pub struct PanelFirmSpec<'a> {
    pub firm: &'a FirmId,
    pub basis: Basis,
    pub outstanding_shares: OutstandingShares,
}

/// Named-field request for evaluating a cross-section of firms from one
/// cutoff-selected [`NormalizedPanel`] with a single panel encoding pass and
/// optional point-in-time survivorship auditing.
#[derive(Debug, Clone, Copy)]
pub struct PanelEvaluationRequest<'a> {
    pub panel: &'a NormalizedPanel,
    pub cross_section_metadata: &'a CrossSectionMetadata,
    pub lifecycle_registry: Option<&'a FirmLifecycleRegistry>,
    pub firms: &'a [PanelFirmSpec<'a>],
    pub periods: &'a [FiscalPeriod],
    pub num_paths: usize,
    pub base_seed: u64,
    pub temperature: f32,
    pub valuation_lens: ValuationLens,
    pub reversion_target: ReversionTarget,
}

/// Complete end-to-end causal evaluation output pairing provenance, per-head
/// encoder relevance gates, projected trajectories, intrinsic-value range, and
/// operating-margin reversion horizons.
#[derive(Debug, Clone, PartialEq, Serialize)]
pub struct FirmEvaluationReport {
    anchor: HydratedFirmAnchor,
    source_digest: LatentStateDigest,
    head_gates: [f64; ENCODER_HEAD_COUNT],
    valuation_lens: ValuationLens,
    reversion_target: ReversionTarget,
    temperature: f32,
    base_seed: u64,
    ensemble: TrajectoryEnsemble,
    intrinsic_value: IntrinsicValueDistribution,
    reversion_horizon: ReversionHorizonDistribution,
}

impl FirmEvaluationReport {
    #[must_use]
    pub const fn anchor(&self) -> &HydratedFirmAnchor {
        &self.anchor
    }

    #[must_use]
    pub const fn source_digest(&self) -> LatentStateDigest {
        self.source_digest
    }

    /// Interpretable per-head encoder relevance weights ordered
    /// `[structure, flow, near_horizon, cycle, cross_section, regime]`.
    #[must_use]
    pub const fn head_gates(&self) -> [f64; ENCODER_HEAD_COUNT] {
        self.head_gates
    }

    #[must_use]
    pub const fn valuation_lens(&self) -> ValuationLens {
        self.valuation_lens
    }

    #[must_use]
    pub const fn reversion_target(&self) -> ReversionTarget {
        self.reversion_target
    }

    #[must_use]
    pub const fn temperature(&self) -> f32 {
        self.temperature
    }

    #[must_use]
    pub const fn base_seed(&self) -> u64 {
        self.base_seed
    }

    #[must_use]
    pub const fn ensemble(&self) -> &TrajectoryEnsemble {
        &self.ensemble
    }

    #[must_use]
    pub const fn intrinsic_value(&self) -> &IntrinsicValueDistribution {
        &self.intrinsic_value
    }

    #[must_use]
    pub const fn reversion_horizon(&self) -> ReversionHorizonDistribution {
        self.reversion_horizon
    }

    /// Fraction of simulated ensemble paths that terminated in liquidity
    /// insolvency.
    #[must_use]
    pub fn predicted_insolvency_probability(&self) -> f64 {
        let total = self.ensemble.trajectories().len();
        if total == 0 {
            return 0.0;
        }
        #[allow(clippy::cast_precision_loss)]
        {
            (self.intrinsic_value.insolvent_count() as f64) / (total as f64)
        }
    }
}

/// Realized lifecycle outcome observed for one evaluated firm over the
/// projection horizon as known at an out-of-sample `outcome_cutoff`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(tag = "outcome", rename_all = "snake_case")]
pub enum RealizedHorizonLifecycleOutcome {
    /// No realized delisting occurred within the projection horizon.
    Survived,
    /// Realized distress or insolvency exit (`BankruptcyLiquidation`,
    /// `BankruptcyReorganization`, or `DistressedDelisting`).
    DistressExit {
        reason: DelistingReason,
        effective_date: CivilDate,
    },
    /// Realized non-distress corporate exit (for example merger, buyout, or
    /// voluntary delisting), right-censored from distress Brier scoring.
    NonDistressExit {
        reason: DelistingReason,
        effective_date: CivilDate,
    },
}

/// Per-firm pairing of predicted insolvency probability against realized
/// post-cutoff lifecycle outcome.
#[derive(Debug, Clone, PartialEq, Serialize)]
pub struct FirmInsolvencyOutcome {
    firm: FirmId,
    predicted_insolvency_probability: f64,
    realized_outcome: RealizedHorizonLifecycleOutcome,
}

impl FirmInsolvencyOutcome {
    #[must_use]
    pub const fn firm(&self) -> &FirmId {
        &self.firm
    }

    #[must_use]
    pub const fn predicted_insolvency_probability(&self) -> f64 {
        self.predicted_insolvency_probability
    }

    #[must_use]
    pub const fn realized_outcome(&self) -> RealizedHorizonLifecycleOutcome {
        self.realized_outcome
    }
}

/// Out-of-sample insolvency probability calibration diagnostics computed from
/// a [`PanelEvaluationReport`] against realized post-cutoff events in a
/// [`FirmLifecycleRegistry`].
///
/// Non-distress corporate exits (`MergerAcquisition`, `GoingPrivate`,
/// `VoluntaryDelisting`, `RegulatoryDelisting`) are right-censored and
/// excluded from the Brier-score denominator so buyouts are neither miscounted
/// as bankruptcies nor as full-horizon survivals.
#[derive(Debug, Clone, PartialEq, Serialize)]
pub struct InsolvencyCalibrationDiagnostics {
    evaluation_cutoff: KnowledgeTime,
    outcome_cutoff: KnowledgeTime,
    horizon_window: EconomicPeriod,
    scoring_window: EconomicPeriod,
    uncensored_count: usize,
    realized_distress_count: usize,
    survived_count: usize,
    censored_non_distress_exit_count: usize,
    brier_score: f64,
    mean_predicted_insolvency_rate: f64,
    observed_distress_rate: f64,
    calibration_gap: f64,
    per_firm: Box<[FirmInsolvencyOutcome]>,
}

impl InsolvencyCalibrationDiagnostics {
    #[must_use]
    pub const fn evaluation_cutoff(&self) -> KnowledgeTime {
        self.evaluation_cutoff
    }

    #[must_use]
    pub const fn outcome_cutoff(&self) -> KnowledgeTime {
        self.outcome_cutoff
    }

    #[must_use]
    pub const fn horizon_window(&self) -> EconomicPeriod {
        self.horizon_window
    }

    /// Strictly post-evaluation-cutoff portion of [`Self::horizon_window`]
    /// (`max(horizon_window.start(), evaluation_cutoff.utc_date() + 1 day)..=horizon_window.end()`)
    /// over which realized lifecycle exits were scored.
    #[must_use]
    pub const fn scoring_window(&self) -> EconomicPeriod {
        self.scoring_window
    }

    #[must_use]
    pub const fn uncensored_count(&self) -> usize {
        self.uncensored_count
    }

    #[must_use]
    pub const fn realized_distress_count(&self) -> usize {
        self.realized_distress_count
    }

    #[must_use]
    pub const fn survived_count(&self) -> usize {
        self.survived_count
    }

    #[must_use]
    pub const fn censored_non_distress_exit_count(&self) -> usize {
        self.censored_non_distress_exit_count
    }

    /// Mean squared probability error `mean((p_i - y_i)^2)` over uncensored
    /// firms (`0.0` is perfect calibration, bounded in `[0.0, 1.0]`).
    #[must_use]
    pub const fn brier_score(&self) -> f64 {
        self.brier_score
    }

    #[must_use]
    pub const fn mean_predicted_insolvency_rate(&self) -> f64 {
        self.mean_predicted_insolvency_rate
    }

    #[must_use]
    pub const fn observed_distress_rate(&self) -> f64 {
        self.observed_distress_rate
    }

    /// `mean_predicted_insolvency_rate - observed_distress_rate` (positive
    /// means over-predicting distress; negative means under-predicting).
    #[must_use]
    pub const fn calibration_gap(&self) -> f64 {
        self.calibration_gap
    }

    #[must_use]
    pub fn per_firm(&self) -> &[FirmInsolvencyOutcome] {
        &self.per_firm
    }
}

/// Why [`PanelEvaluationReport::calibrate_insolvency_outcomes`] failed.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum InsolvencyCalibrationError {
    #[error(
        "outcome_cutoff {outcome_cutoff} precedes evaluation horizon end {horizon_end} or evaluation cutoff"
    )]
    OutcomeCutoffPrecedesHorizonEnd {
        horizon_end: CivilDate,
        outcome_cutoff: KnowledgeTime,
    },
    #[error("evaluation horizon has no strictly post-cutoff future interval to calibrate")]
    EmptyFutureHorizon,
    #[error(
        "firm {:?} has no lifecycle status knowable at evaluation cutoff; missing coverage cannot be treated as survival",
        firm.as_str()
    )]
    MissingLifecycleCoverage { firm: FirmId },
    #[error(
        "firm {:?} was already delisted ({reason:?}) at evaluation cutoff and cannot be scored for horizon survival",
        firm.as_str()
    )]
    FirmAlreadyDelistedAtEvaluationCutoff {
        firm: FirmId,
        reason: DelistingReason,
    },
    #[error(
        "every evaluated firm experienced a right-censored non-distress exit; no uncensored firms remain for Brier calibration"
    )]
    NoUncensoredFirms,
}

/// Cross-sectional multi-firm evaluation output produced from a single
/// cutoff-selected [`NormalizedPanel`] encoding pass, ordered canonically by
/// [`FirmId`] independent of request slice order.
#[derive(Clone, PartialEq, Serialize)]
pub struct PanelEvaluationReport {
    cutoff: KnowledgeTime,
    horizon_window: EconomicPeriod,
    survivorship_audit: Option<PanelSurvivorshipAudit>,
    firm_reports: Box<[FirmEvaluationReport]>,
}

impl fmt::Debug for PanelEvaluationReport {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("PanelEvaluationReport")
            .field("cutoff", &self.cutoff)
            .field("horizon_window", &self.horizon_window)
            .field("survivorship_audit", &self.survivorship_audit)
            .field("firm_count", &self.firm_reports.len())
            .finish_non_exhaustive()
    }
}

impl PanelEvaluationReport {
    #[must_use]
    pub const fn cutoff(&self) -> KnowledgeTime {
        self.cutoff
    }

    #[must_use]
    pub const fn horizon_window(&self) -> EconomicPeriod {
        self.horizon_window
    }

    #[must_use]
    pub const fn survivorship_audit(&self) -> Option<&PanelSurvivorshipAudit> {
        self.survivorship_audit.as_ref()
    }

    #[must_use]
    pub fn firm_reports(&self) -> &[FirmEvaluationReport] {
        &self.firm_reports
    }

    #[must_use]
    pub fn report_for(&self, firm: &FirmId) -> Option<&FirmEvaluationReport> {
        self.firm_reports
            .binary_search_by(|r| r.anchor().state().firm().cmp(firm))
            .ok()
            .map(|idx| &self.firm_reports[idx])
    }

    /// Mean predicted insolvency probability across all evaluated firms in the
    /// panel.
    #[must_use]
    pub fn mean_insolvency_probability(&self) -> f64 {
        if self.firm_reports.is_empty() {
            return 0.0;
        }
        let sum: f64 = self
            .firm_reports
            .iter()
            .map(FirmEvaluationReport::predicted_insolvency_probability)
            .sum();
        #[allow(clippy::cast_precision_loss)]
        {
            sum / (self.firm_reports.len() as f64)
        }
    }

    /// Score predicted ensemble insolvency probabilities against realized
    /// post-cutoff delisting events in `registry` strictly as known at
    /// `outcome_cutoff`.
    ///
    /// # Errors
    /// Returns [`InsolvencyCalibrationError::OutcomeCutoffPrecedesHorizonEnd`]
    /// if `outcome_cutoff < self.cutoff()` or `outcome_cutoff.utc_date() <
    /// self.horizon_window().end()`,
    /// [`InsolvencyCalibrationError::FirmAlreadyDelistedAtEvaluationCutoff`]
    /// if any evaluated firm was already delisted at `self.cutoff()`, or
    /// [`InsolvencyCalibrationError::NoUncensoredFirms`] if all evaluated
    /// firms had right-censored non-distress exits.
    pub fn calibrate_insolvency_outcomes(
        &self,
        registry: &FirmLifecycleRegistry,
        outcome_cutoff: KnowledgeTime,
    ) -> Result<InsolvencyCalibrationDiagnostics, InsolvencyCalibrationError> {
        if outcome_cutoff < self.cutoff || outcome_cutoff.utc_date() < self.horizon_window.end() {
            return Err(
                InsolvencyCalibrationError::OutcomeCutoffPrecedesHorizonEnd {
                    horizon_end: self.horizon_window.end(),
                    outcome_cutoff,
                },
            );
        }
        let next_day = self
            .cutoff
            .utc_date()
            .next_day()
            .ok_or(InsolvencyCalibrationError::EmptyFutureHorizon)?;
        let scoring_start = self.horizon_window.start().max(next_day);
        let scoring_window = EconomicPeriod::new(scoring_start, self.horizon_window.end())
            .map_err(|_| InsolvencyCalibrationError::EmptyFutureHorizon)?;

        let mut per_firm = Vec::with_capacity(self.firm_reports.len());
        let mut uncensored_count = 0_usize;
        let mut realized_distress_count = 0_usize;
        let mut survived_count = 0_usize;
        let mut censored_non_distress_exit_count = 0_usize;
        let mut brier_sum = 0.0_f64;
        let mut pred_sum = 0.0_f64;

        for report in &self.firm_reports {
            let firm = report.anchor().state().firm();
            let realized_outcome = classify_firm_horizon_outcome(
                registry,
                firm,
                self.cutoff,
                scoring_window,
                outcome_cutoff,
            )?;

            let pred_p = report.predicted_insolvency_probability();
            match realized_outcome {
                RealizedHorizonLifecycleOutcome::DistressExit { .. } => {
                    uncensored_count += 1;
                    realized_distress_count += 1;
                    let err = pred_p - 1.0;
                    brier_sum += err * err;
                    pred_sum += pred_p;
                }
                RealizedHorizonLifecycleOutcome::NonDistressExit { .. } => {
                    censored_non_distress_exit_count += 1;
                }
                RealizedHorizonLifecycleOutcome::Survived => {
                    uncensored_count += 1;
                    survived_count += 1;
                    brier_sum += pred_p * pred_p;
                    pred_sum += pred_p;
                }
            }

            per_firm.push(FirmInsolvencyOutcome {
                firm: firm.clone(),
                predicted_insolvency_probability: pred_p,
                realized_outcome,
            });
        }

        if uncensored_count == 0 {
            return Err(InsolvencyCalibrationError::NoUncensoredFirms);
        }

        #[allow(clippy::cast_precision_loss)]
        let denom = uncensored_count as f64;
        let brier_score = brier_sum / denom;
        let mean_predicted_insolvency_rate = pred_sum / denom;
        #[allow(clippy::cast_precision_loss)]
        let observed_distress_rate = (realized_distress_count as f64) / denom;
        let calibration_gap = mean_predicted_insolvency_rate - observed_distress_rate;

        Ok(InsolvencyCalibrationDiagnostics {
            evaluation_cutoff: self.cutoff,
            outcome_cutoff,
            horizon_window: self.horizon_window,
            scoring_window,
            uncensored_count,
            realized_distress_count,
            survived_count,
            censored_non_distress_exit_count,
            brier_score,
            mean_predicted_insolvency_rate,
            observed_distress_rate,
            calibration_gap,
            per_firm: per_firm.into_boxed_slice(),
        })
    }
}

/// Why [`FundamentalWorldModel::evaluate_firm_panel`] or
/// [`FundamentalWorldModel::evaluate_panel`] failed.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum FirmEvaluationError {
    #[error(
        "world model lacks trained_through cutoff provenance (train with WalkForwardTrainer or restore via WorldModelCheckpoint)"
    )]
    MissingTrainingCutoff,
    #[error(
        "evaluation panel cutoff {panel_cutoff} precedes model training cutoff {trained_through}"
    )]
    PanelPrecedesModelTrainingCutoff {
        trained_through: KnowledgeTime,
        panel_cutoff: KnowledgeTime,
    },
    #[error("evaluation panel cutoff {panel_cutoff} precedes fold eval_cutoff {eval_cutoff}")]
    PanelPrecedesFoldEvalCutoff {
        eval_cutoff: KnowledgeTime,
        panel_cutoff: KnowledgeTime,
    },
    #[error("panel evaluation request must contain at least one firm")]
    EmptyFirmList,
    #[error("panel evaluation request exceeds the limit of {limit} firms")]
    TooManyFirms { limit: usize },
    #[error("panel evaluation request contains duplicate firm {:?}", firm.as_str())]
    DuplicateFirm { firm: FirmId },
    #[error("evaluation request must specify at least one projection period")]
    EmptyHorizon,
    #[error("panel evaluation aggregate retained paths exceed the limit of {limit}")]
    PanelPathBudgetExceeded { limit: usize },
    #[error("panel evaluation aggregate retained transitions exceed the limit of {limit}")]
    PanelTransitionBudgetExceeded { limit: usize },
    #[error(
        "firm {:?} is already delisted ({reason:?}) at evaluation cutoff {cutoff}",
        firm.as_str()
    )]
    FirmAlreadyDelisted {
        firm: FirmId,
        reason: DelistingReason,
        cutoff: KnowledgeTime,
    },
    #[error(transparent)]
    Encode(#[from] NeuralEncodeError),
    #[error(transparent)]
    Hydrate(#[from] HydrationError),
    #[error(transparent)]
    Model(#[from] NeuralTransitionError),
    #[error(transparent)]
    Rollout(#[from] EnsembleRolloutError<NeuralTransitionError>),
    #[error(transparent)]
    Valuation(#[from] ValuationError),
}

fn classify_firm_horizon_outcome(
    registry: &FirmLifecycleRegistry,
    firm: &FirmId,
    eval_cutoff: KnowledgeTime,
    scoring_window: EconomicPeriod,
    outcome_cutoff: KnowledgeTime,
) -> Result<RealizedHorizonLifecycleOutcome, InsolvencyCalibrationError> {
    let Some(status_at_eval) = registry.status_as_of(firm, eval_cutoff) else {
        return Err(InsolvencyCalibrationError::MissingLifecycleCoverage { firm: firm.clone() });
    };
    if let Some(reason) = status_at_eval.state().delisting_reason() {
        return Err(
            InsolvencyCalibrationError::FirmAlreadyDelistedAtEvaluationCutoff {
                firm: firm.clone(),
                reason,
            },
        );
    }
    // Also guard against late-reported exits that had already taken economic
    // effect on or before `eval_cutoff.utc_date()` (without subsequent
    // pre-cutoff reactivation) as revealed by `outcome_cutoff`.
    if let Some(retro_status) =
        reconstructed_status_on_date(registry, firm, eval_cutoff.utc_date(), outcome_cutoff)
        && let Some(reason) = retro_status.state().delisting_reason()
    {
        return Err(
            InsolvencyCalibrationError::FirmAlreadyDelistedAtEvaluationCutoff {
                firm: firm.clone(),
                reason,
            },
        );
    }

    if let Some(delist_rev) =
        registry.first_delisting_in_window(firm, scoring_window, outcome_cutoff)
        && let Some(reason) = delist_rev.state().delisting_reason()
    {
        let effective_date = delist_rev.effective_date();
        if reason.is_distress_exit() {
            Ok(RealizedHorizonLifecycleOutcome::DistressExit {
                reason,
                effective_date,
            })
        } else {
            Ok(RealizedHorizonLifecycleOutcome::NonDistressExit {
                reason,
                effective_date,
            })
        }
    } else {
        Ok(RealizedHorizonLifecycleOutcome::Survived)
    }
}

fn reconstructed_status_on_date<'a>(
    registry: &'a FirmLifecycleRegistry,
    firm: &FirmId,
    as_of_date: CivilDate,
    knowledge_cutoff: KnowledgeTime,
) -> Option<&'a scuro::FirmLifecycleRevision> {
    let revs = registry.revisions();
    let start = revs.partition_point(|r| r.firm() < firm);
    let end = start + revs[start..].partition_point(|r| r.firm() == firm);
    revs[start..end]
        .iter()
        .rev()
        .find(|r| r.observed_at() <= knowledge_cutoff && r.effective_date() <= as_of_date)
}

fn derive_firm_seed(base_seed: u64, firm: &FirmId) -> u64 {
    let mut hasher = Sha256::new();
    hasher.update(PANEL_SEED_DOMAIN);
    hasher.update(base_seed.to_le_bytes());
    let s = firm.as_str().as_bytes();
    hasher.update((s.len() as u64).to_le_bytes());
    hasher.update(s);
    let digest: [u8; 32] = hasher.finalize().into();
    u64::from_le_bytes([
        digest[0], digest[1], digest[2], digest[3], digest[4], digest[5], digest[6], digest[7],
    ])
}

impl<B: Backend> FundamentalWorldModel<B> {
    fn encode_panel_for_evaluation(
        &self,
        panel: &NormalizedPanel,
        cross_section_metadata: &CrossSectionMetadata,
        device: &B::Device,
    ) -> Result<EncodedLatentBatch<B>, FirmEvaluationError> {
        let Some(trained_through) = self.trained_through() else {
            return Err(FirmEvaluationError::MissingTrainingCutoff);
        };
        if panel.as_of() < trained_through {
            return Err(FirmEvaluationError::PanelPrecedesModelTrainingCutoff {
                trained_through,
                panel_cutoff: panel.as_of(),
            });
        }
        self.validate_compatibility()?;

        let feature_panel = FeaturePanel::extract(panel);
        let six_head = SixHeadEncoder::encode(&feature_panel, cross_section_metadata);
        let batch =
            self.encoder()
                .encode_panel_with_peers(&six_head, cross_section_metadata, device)?;
        Ok(batch)
    }

    #[allow(clippy::too_many_arguments)]
    fn evaluate_firm_from_batch(
        &self,
        panel: &NormalizedPanel,
        cross_section_metadata: &CrossSectionMetadata,
        batch: &EncodedLatentBatch<B>,
        firm: &FirmId,
        basis: Basis,
        outstanding_shares: OutstandingShares,
        periods: &[FiscalPeriod],
        num_paths: usize,
        base_seed: u64,
        temperature: f32,
        valuation_lens: ValuationLens,
        reversion_target: ReversionTarget,
    ) -> Result<FirmEvaluationReport, FirmEvaluationError> {
        let firm_idx = batch
            .firm_index(firm)
            .ok_or(NeuralTransitionError::FirmNotFoundInBatch)?;
        let source_digest = batch.source_digests()[firm_idx];
        let gate_tensor = batch
            .firm_head_gates(firm)
            .ok_or(NeuralTransitionError::FirmNotFoundInBatch)?;
        let gate_vec = read_tensor_f64(&gate_tensor)?;
        if gate_vec.len() != ENCODER_HEAD_COUNT || !gate_vec.iter().all(|g| g.is_finite()) {
            return Err(FirmEvaluationError::Model(
                NeuralTransitionError::BackendExecution,
            ));
        }
        let mut head_gates = [0.0_f64; ENCODER_HEAD_COUNT];
        head_gates.copy_from_slice(&gate_vec);

        let anchor =
            if let Some((registry, unknown_policy)) = cross_section_metadata.archetype_guard() {
                hydrate_firm_from_panel_guarded(
                    panel,
                    firm,
                    basis,
                    outstanding_shares,
                    registry,
                    unknown_policy,
                )?
            } else {
                hydrate_firm_from_panel(panel, firm, basis, outstanding_shares)?
            };
        let transition_model = BurnTransitionModel::from_anchor_and_batch(
            self.decoder(),
            batch,
            &anchor,
            temperature,
        )?;
        let ensemble = transition_model.rollout_ensemble(
            anchor.cutoff(),
            anchor.state(),
            periods.iter().copied(),
            num_paths,
            base_seed,
        )?;
        let intrinsic_value = ensemble.intrinsic_value_distribution(valuation_lens)?;
        let reversion_horizon = ensemble.reversion_horizon_distribution(reversion_target);

        Ok(FirmEvaluationReport {
            anchor,
            source_digest,
            head_gates,
            valuation_lens,
            reversion_target,
            temperature,
            base_seed,
            ensemble,
            intrinsic_value,
            reversion_horizon,
        })
    }

    /// Execute the complete causal `scuro -> clero -> claro` inference
    /// pipeline for one firm from a cutoff-selected [`NormalizedPanel`]:
    ///
    /// 1. Extracts deterministic six-head features and encodes the full panel
    ///    using cutoff-evidenced [`CrossSectionMetadata`] (engaging peer
    ///    self-attention automatically when configured).
    /// 2. Hydrates the firm's opening balance sheet and annual operating
    ///    baseline without zero fabrication.
    /// 3. Runs vectorized batched stochastic rollouts under exact double-entry
    ///    articulation and explicit insolvency termination.
    /// 4. Summarizes the ensemble into [`IntrinsicValueDistribution`],
    ///    [`ReversionHorizonDistribution`], and interpretable per-head encoder
    ///    relevance gates.
    ///
    /// # Errors
    /// Returns [`FirmEvaluationError`] if module validation, panel encoding,
    /// hydration, batched rollout, or valuation fails.
    pub fn evaluate_firm_panel(
        &self,
        request: &FirmEvaluationRequest<'_>,
        device: &B::Device,
    ) -> Result<FirmEvaluationReport, FirmEvaluationError> {
        let batch = self.encode_panel_for_evaluation(
            request.panel,
            request.cross_section_metadata,
            device,
        )?;
        self.evaluate_firm_from_batch(
            request.panel,
            request.cross_section_metadata,
            &batch,
            request.firm,
            request.basis,
            request.outstanding_shares,
            request.periods,
            request.num_paths,
            request.base_seed,
            request.temperature,
            request.valuation_lens,
            request.reversion_target,
        )
    }

    /// Execute a single-pass cross-sectional evaluation across all requested
    /// firms in a cutoff-selected [`NormalizedPanel`].
    ///
    /// Encodes the full panel (including optional cutoff-pure group-local peer
    /// self-attention) once, optionally audits survivorship against a
    /// [`FirmLifecycleRegistry`] while rejecting firms already delisted at
    /// `panel.as_of()`, derives an order-independent per-firm seed from
    /// `(base_seed, firm)`, and emits reports sorted canonically by [`FirmId`].
    ///
    /// # Errors
    /// Returns [`FirmEvaluationError`] if training-cutoff provenance fails,
    /// `firms` is empty, oversized, or contains duplicates, `periods` is empty,
    /// any requested firm is already delisted at `panel.as_of()`, or encoding,
    /// hydration, rollout, or valuation fails.
    pub fn evaluate_panel(
        &self,
        request: &PanelEvaluationRequest<'_>,
        device: &B::Device,
    ) -> Result<PanelEvaluationReport, FirmEvaluationError> {
        if request.firms.is_empty() {
            return Err(FirmEvaluationError::EmptyFirmList);
        }
        if request.firms.len() > MAX_NEURAL_BATCH_FIRMS {
            return Err(FirmEvaluationError::TooManyFirms {
                limit: MAX_NEURAL_BATCH_FIRMS,
            });
        }
        if request.periods.is_empty() {
            return Err(FirmEvaluationError::EmptyHorizon);
        }
        let total_paths = request
            .firms
            .len()
            .checked_mul(request.num_paths)
            .filter(|&n| n <= MAX_PANEL_EVALUATION_PATHS)
            .ok_or(FirmEvaluationError::PanelPathBudgetExceeded {
                limit: MAX_PANEL_EVALUATION_PATHS,
            })?;
        let _total_transitions = total_paths
            .checked_mul(request.periods.len())
            .filter(|&n| n <= MAX_PANEL_EVALUATION_TRANSITIONS)
            .ok_or(FirmEvaluationError::PanelTransitionBudgetExceeded {
                limit: MAX_PANEL_EVALUATION_TRANSITIONS,
            })?;

        let mut seen = BTreeSet::new();
        for spec in request.firms {
            if !seen.insert(spec.firm) {
                return Err(FirmEvaluationError::DuplicateFirm {
                    firm: spec.firm.clone(),
                });
            }
        }

        let cutoff = request.panel.as_of();
        let survivorship_audit = if let Some(reg) = request.lifecycle_registry {
            for spec in request.firms {
                if let Some(status) = reg.status_as_of(spec.firm, cutoff)
                    && let Some(reason) = status.state().delisting_reason()
                {
                    return Err(FirmEvaluationError::FirmAlreadyDelisted {
                        firm: spec.firm.clone(),
                        reason,
                        cutoff,
                    });
                }
            }
            Some(reg.audit_panel_survivorship(request.panel))
        } else {
            None
        };

        let batch = self.encode_panel_for_evaluation(
            request.panel,
            request.cross_section_metadata,
            device,
        )?;

        let mut ordered_specs: Vec<PanelFirmSpec<'_>> = request.firms.to_vec();
        ordered_specs.sort_by(|a, b| a.firm.cmp(b.firm));

        let mut firm_reports = Vec::with_capacity(ordered_specs.len());
        for spec in ordered_specs {
            let firm_seed = derive_firm_seed(request.base_seed, spec.firm);
            let report = self.evaluate_firm_from_batch(
                request.panel,
                request.cross_section_metadata,
                &batch,
                spec.firm,
                spec.basis,
                spec.outstanding_shares,
                request.periods,
                request.num_paths,
                firm_seed,
                request.temperature,
                request.valuation_lens,
                request.reversion_target,
            )?;
            firm_reports.push(report);
        }

        let horizon_start = request.periods[0].start();
        let horizon_end = request.periods[request.periods.len() - 1].end();
        let horizon_window = EconomicPeriod::new(horizon_start, horizon_end)
            .map_err(|_| FirmEvaluationError::EmptyHorizon)?;

        Ok(PanelEvaluationReport {
            cutoff,
            horizon_window,
            survivorship_audit,
            firm_reports: firm_reports.into_boxed_slice(),
        })
    }
}

impl<B: Backend> WalkForwardFoldOutcome<B> {
    /// Evaluate one firm's cutoff-selected panel strictly on or after this
    /// fold's purged `eval_cutoff`, preventing historical or purge-gap
    /// look-ahead evaluation with a fold-trained model.
    ///
    /// # Errors
    /// Returns [`FirmEvaluationError::PanelPrecedesFoldEvalCutoff`] when
    /// `request.panel.as_of() < self.fold().eval_cutoff()`, or any other
    /// [`FirmEvaluationError`] from encoding, hydration, rollout, or valuation.
    pub fn evaluate_firm_panel(
        &self,
        request: &FirmEvaluationRequest<'_>,
        device: &B::Device,
    ) -> Result<FirmEvaluationReport, FirmEvaluationError> {
        let eval_cutoff = self.fold().eval_cutoff();
        if request.panel.as_of() < eval_cutoff {
            return Err(FirmEvaluationError::PanelPrecedesFoldEvalCutoff {
                eval_cutoff,
                panel_cutoff: request.panel.as_of(),
            });
        }
        self.trained_model().evaluate_firm_panel(request, device)
    }

    /// Evaluate a cross-section of firms strictly on or after this fold's
    /// purged `eval_cutoff`.
    ///
    /// # Errors
    /// Returns [`FirmEvaluationError::PanelPrecedesFoldEvalCutoff`] when
    /// `request.panel.as_of() < self.fold().eval_cutoff()`, or any other
    /// [`FirmEvaluationError`] from [`FundamentalWorldModel::evaluate_panel`].
    pub fn evaluate_panel(
        &self,
        request: &PanelEvaluationRequest<'_>,
        device: &B::Device,
    ) -> Result<PanelEvaluationReport, FirmEvaluationError> {
        let eval_cutoff = self.fold().eval_cutoff();
        if request.panel.as_of() < eval_cutoff {
            return Err(FirmEvaluationError::PanelPrecedesFoldEvalCutoff {
                eval_cutoff,
                panel_cutoff: request.panel.as_of(),
            });
        }
        self.trained_model().evaluate_panel(request, device)
    }
}
