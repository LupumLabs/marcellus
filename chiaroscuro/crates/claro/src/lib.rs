//! Constrained autoregressive decoder core for firm fundamentals.
//!
//! The decoder projects accounting-admissible reporting-period histories from
//! an initial [`FirmFundamentalState`] under exact double-entry constraints by
//! construction, and summarizes trajectory ensembles into distributional
//! intrinsic-value ranges and reversion horizons. Randomness is always supplied
//! by the caller.

#![warn(clippy::pedantic)]

mod corporate;
mod debt_schedule;
mod distribution;
mod dynamics;
mod evaluate;
mod exact_decimal;
mod flow_builder;
mod gannon;
mod hydrate;
mod hydrate_dynamics;
mod neural;
mod panel_extract;
mod reversion;
mod state;
mod stress;
mod training;
mod trajectory;
mod transition;

pub use corporate::{
    CapitalDisciplineError, CapitalizedLeaseBalanceSheetPlacement, CumulativePreferredCovenant,
    EnsembleCapitalDisciplineDistribution, EnterpriseIntrinsicValueDistribution,
    EnterpriseTrajectoryValuation, EnterpriseValuationError, EnterpriseValuationLens,
    EnterpriseValuationLensSpec, OperatingEarningPowerMetric,
    PensionLiabilityBalanceSheetPlacement, PreferredCovenantError, PreferredCovenantTransition,
    RestrictedCashConvention, TerminalStructureAdjustments, TerminalStructureAdjustmentsSpec,
    TrajectoryDeleveragingSummary,
};
pub use debt_schedule::{
    DebtRolloverSchedule, DebtRolloverScheduleInput, MAX_ROLLOVER_TENOR_YEARS,
};
pub use distribution::{
    EnsembleRolloutError, IntrinsicValueDistribution, InvalidReversionTarget,
    InvalidTrajectoryEnsemble, InvalidValuationLens, MAX_ENSEMBLE_TRAJECTORIES,
    ReversionHorizonDistribution, ReversionTarget, TerminalFloorPolicy, TrajectoryEnsemble,
    TrajectoryValuation, ValuationError, ValuationLens,
};
pub use dynamics::{
    BookMultipleBuybackPolicy, BookMultipleBuybackPolicyInput, CorporateDynamicsEnsemble,
    CorporateDynamicsError, CorporateDynamicsExtensions, CorporateDynamicsExtensionsInput,
    CorporateDynamicsModel, CorporateDynamicsParameters, CorporateDynamicsParametersInput,
    CorporateDynamicsStepDiagnostics, CorporateDynamicsTrajectory, CustomerAcquisitionOpexPolicy,
    CustomerAcquisitionOpexPolicyInput, DeferredRevenueBalanceSheetPlacement,
    DeferredRevenueFloatPolicy, DeferredRevenueFloatPolicyInput,
    InvalidCorporateDynamicsParameters, MacroCreditRegime, MacroRegimeSpec, MacroRegimeSpecInput,
    MarketSaturationPolicy, MarketSaturationPolicyInput,
};
pub use evaluate::{
    FirmEvaluationError, FirmEvaluationReport, FirmEvaluationRequest, FirmInsolvencyOutcome,
    InsolvencyCalibrationDiagnostics, InsolvencyCalibrationError, MAX_PANEL_EVALUATION_PATHS,
    MAX_PANEL_EVALUATION_TRANSITIONS, PanelEvaluationReport, PanelEvaluationRequest, PanelFirmSpec,
    RealizedHorizonLifecycleOutcome,
};
pub use gannon::{
    BankFranchiseValuation, BankFranchiseValuationLens, BankFranchiseValuationLensSpec,
    CapitalAllocationError, EnsembleCapitalAllocationDistribution, EnsembleCompoundingDistribution,
    GannonValuationError, InsurerTwoBucketValuation, InsurerTwoBucketValuationLens,
    InsurerTwoBucketValuationLensSpec, NormalizedMarginEnterpriseLens,
    NormalizedMarginEnterpriseLensSpec, NormalizedMarginSource,
    NormalizedMarginTrajectoryValuation, OwnedRealEstateSeparation, OwnedRealEstateSeparationSpec,
    TrajectoryCapitalAllocationSummary, TrajectoryCompoundingAudit,
};
pub use hydrate::{
    HydratedFirmAnchor, HydrationError, hydrate_firm_from_panel, hydrate_firm_from_panel_guarded,
};
pub use hydrate_dynamics::{
    AnnualRevenueGrowthObservation, CorporateDynamicsCalibrationOverlay, DynamicsHydrationError,
    HydratedCorporateDynamicsBaseline, PanelParameterSource, hydrate_corporate_dynamics_from_panel,
    hydrate_corporate_dynamics_from_panel_guarded,
};
pub use neural::{
    BurnTransitionModel, DriverBounds, DriverDistribution, FREE_DRIVER_BOUNDS, FREE_DRIVER_COUNT,
    FreeDriverIndex, InvalidNeuralDecoderConfig, MAX_DECODER_DEPTH, MAX_DECODER_HIDDEN_DIM,
    MAX_DECODER_LATENT_DIM, MAX_LOGIT_SCALE, MIN_DECODER_DEPTH, MIN_DECODER_HIDDEN_DIM,
    MIN_DECODER_LATENT_DIM, MIN_LOGIT_SCALE, NeuralDecoderSpec, NeuralTransitionDecoder,
    NeuralTransitionDecoderConfig, NeuralTransitionError, STATE_FEATURE_DIM,
    extract_state_features,
};
pub use reversion::{
    InvalidReversionParameters, StructuralReversionError, StructuralReversionModel,
    StructuralReversionParameters, StructuralReversionParametersInput,
};
pub use state::{FirmFundamentalState, FirmFundamentalStateInput, InvalidFirmFundamentalState};
pub use stress::{
    FundamentalStressModelScenario, FundamentalStressOutcome, FundamentalStressScenario,
    FundamentalStressSuite, InvalidStressScenarioLabel, MAX_STRESS_SCENARIO_LABEL_LEN,
    MAX_STRESS_SCENARIOS, StressScenarioLabel, StressSuiteError, StressSuiteTarget,
};
pub use training::{
    CausalTransitionExample, CausalTransitionStep, CheckpointReadError, DriverDiagnostics,
    EvaluationDiagnostics, FundamentalWorldModel, FundamentalWorldModelConfig,
    InvalidTrainingConfig, InvalidWorldModelConfig, MAX_CHECKPOINT_BYTES,
    MAX_FOLD_PEER_COHORT_ROWS, MAX_SEQUENCE_HORIZON, MAX_TRAINING_EPOCHS, MAX_TRAINING_EXAMPLES,
    PeerCohortContext, TrainingExampleError, TrainingObjective, WalkForwardFoldOutcome,
    WalkForwardFoldTrainingSet, WalkForwardTrainer, WalkForwardTrainingConfig,
    WalkForwardTrainingError, WalkForwardTrainingSpec, WorldModelCheckpoint,
};
pub use trajectory::{
    DeterministicUnitSampler, FundamentalTrajectory, FundamentalTransitionModel, InvalidTrajectory,
    MAX_TRAJECTORY_PERIODS, RolloutError, SplitMixUnitSampler, TrajectoryStatus,
};
pub use transition::{
    AdmissiblePeriodTransition, InadmissibleTransition, OwnerEarningsReconciliation,
    PeriodFlowProposal, StockFloorKind,
};

#[cfg(test)]
mod dynamics_tests;
#[cfg(test)]
mod stress_tests;
#[cfg(test)]
mod tests;
