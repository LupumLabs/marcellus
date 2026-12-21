//! Shared firm-fundamentals domain vocabulary for the chiaroscuro encoder
//! (`clero`) and decoder (`claro`).
//!
//! The types here encode the invariants of long-horizon firm fundamentals so
//! that illegal states are hard to construct: monetary amounts carry their
//! currency, reporting bases are reconciled at construction joints, and no
//! value may draw on information unavailable at its reporting lag. Both the
//! encoder (which consumes observed fundamentals) and the decoder (which
//! projects them forward under accounting constraints) build on this one core,
//! so the invariants cannot drift between them.
//!
//! This crate is deterministic and effect-free: no I/O, no clock, no
//! randomness. Everything is a pure function of its inputs.

#![warn(clippy::pedantic)]

mod accounting;
mod basis;
mod canonical_metric;
mod concept;
mod currency;
mod currency_resolution;
mod date;
mod dimension;
mod dts;
mod economic_time;
mod economic_validity;
mod entity_binding;
mod expanded_name;
mod fact;
mod fact_occurrence;
mod fact_time;
mod firm;
mod fiscal;
mod fx;
mod instance;
mod knowledge_time;
mod language;
mod lifecycle;
mod metric_disposition;
mod money;
mod normalization_profile;
mod normalized_panel;
mod reconciliation;
mod relationship;
mod reported_entity;
mod reported_number;
mod shares;
mod source;
mod statement;
mod taxonomy;
mod unit;
mod vendor;
mod vendor_collection;
mod vendor_fundamentals;
mod vendor_history;

pub use accounting::{
    AccumulatedOciRollForward, AdditionalBondsCapacityAudit, AdditionalBondsCapacityInput,
    AdditionalBondsConstraint, AnnualCapitalDisciplineObservation, AnnualCapitalReturnObservation,
    AnnualCashConversionObservation, AnnualRevenueResilienceObservation, ArchetypeEvidence,
    BalanceSheetConversionSnapshot, BalanceSheetEarningsProofAudit, BalanceSheetEarningsProofInput,
    BalanceSheetEquation, BankBalanceSheetEarningBase, BankFundamentalSnapshot,
    BankFundamentalSnapshotInput, BankNormalizedEarningPower, BankRateRegimeSpec,
    BookTaxDivergenceAudit, BookTaxDivergenceInput, BookTaxPeriodSpec, CapitalDisciplineRegime,
    CapitalEraSpec, CapitalizationLeverageAnalysis, CapitalizationLeverageInput, CashBridge,
    CircularDividendArtificeAudit, CircularDividendArtificeInput, CleanSurplusCheck,
    CollateralMarginCovenantAudit, CollateralMarginCovenantInput, ComprehensiveIncomeBridge,
    ContractualEarningsCeilingAudit, ContractualEarningsCeilingInput, ConversionBlockSpec,
    ConvertibleAntiDilutionAdjustment, ConvertibleAntiDilutionClause, ConvertibleAntiDilutionInput,
    ConvertibleCorporateAction, ConvertibleSeniorClaim, CorporateActionEvent,
    CorporateActionShareRollForward, CorporatePyramid, CorporatePyramidInput,
    CorporateStructureError, CorporateStructureLayer, CorporateStructureLayerInput,
    CostOfGrowthProfile, CovenantClauseEvaluation, CovenantRemedy, CoverageOutcome,
    CoveragePeriodSpec, CoverageRatio, CustomerConcentrationInput, CustomerConcentrationProfile,
    CustomerGrowthSpendDisposition, CustomerLabel, CustomerRetentionEconomics,
    CustomerRetentionInput, DebtDiscountAudit, DebtDiscountAuditInput, DebtDiscountTrancheSpec,
    DebtMaturityLadder, DebtMaturityWallAudit, DebtMaturityWallInput, DebtRateType,
    DebtRollForward, DebtSeniority, DebtTranche, DebtTrancheLabel, DeferredChargePeriodSpec,
    DeferredChargesAudit, DeferredChargesInput, DeleveragingTrajectory, DepletionPeriodSpec,
    DepreciationNormalizationAudit, DepreciationNormalizationInput, DepreciationPeriodSpec,
    DilutedEarningPower, DilutiveEquityAward, DividendPolicyAudit, DividendPolicyInput,
    EarningPowerCycle, EarningsCashBacking, EarningsPerShareDerivation, EarningsPerShareInput,
    EarningsRecordAudit, EarningsRecordInput, EarningsRecordPeriodSpec, EffectiveParAudit,
    EffectiveParInput, EquityBridge, FinancingCostAudit, FinancingCostInput,
    FirmAccountingArchetype, FirmArchetypeRegistry, FirmArchetypeRevision, FixedAssetRollForward,
    GrossProfitDecomposition, GrossProfitDecompositionInput, GrowthFundingOutcome,
    GuaranteedObligationAudit, GuaranteedObligationInput, GuarantorSpec, GuarantyRegime,
    IdlePlantAbandonmentAudit, IdlePlantAbandonmentInput, IncomeBondAccrualPolicy,
    IncomeBondPeriodAssessment, IncomeBondPeriodSpec, IncomeBondSchedule, IncomeBondScheduleInput,
    IncomeSourceAudit, IncomeSourceInput, IncrementalCapitalOutcome, IndentureCovenantAudit,
    IndentureCovenantAuditInput, IndentureCovenantClause, IndentureCovenantKind,
    InsurerFundamentalSnapshot, InsurerFundamentalSnapshotInput, InsurerNormalizedEarningPower,
    InsurerTwoBucketSpec, IntangibleRollForward, IntangibleWriteupArtificeAudit,
    IntangibleWriteupArtificeInput, IntangibleWriteupPeriodSpec,
    InvalidAdditionalBondsCapacityAudit, InvalidArchetypeEvidence, InvalidArchetypeRegistry,
    InvalidBalanceSheetEarningsProofAudit, InvalidBankNormalizedEarningPower, InvalidBankSnapshot,
    InvalidBookTaxDivergenceAudit, InvalidCapitalizationAnalysis, InvalidCashBridge,
    InvalidCashConversionCycle, InvalidCircularDividendArtificeAudit, InvalidCleanSurplusCheck,
    InvalidCollateralMarginCovenantAudit, InvalidContractualEarningsCeilingAudit,
    InvalidConvertibleAntiDilution, InvalidCorporatePyramid, InvalidCostOfGrowth,
    InvalidCustomerConcentration, InvalidCustomerLabel, InvalidCustomerRetention,
    InvalidDebtDiscountAudit, InvalidDebtMaturityLadder, InvalidDebtMaturityWallAudit,
    InvalidDebtRollForward, InvalidDebtTranche, InvalidDebtTrancheLabel,
    InvalidDeferredChargesAudit, InvalidDeleveragingTrajectory,
    InvalidDepreciationNormalizationAudit, InvalidDilutedEarningPower, InvalidDividendPolicyAudit,
    InvalidEarningPowerCycle, InvalidEarningsPerShare, InvalidEarningsRecordAudit,
    InvalidEffectiveParAudit, InvalidFinancingCostAudit, InvalidFixedAssetRollForward,
    InvalidGuaranteedObligationAudit, InvalidIdlePlantAbandonmentAudit, InvalidIncomeBondSchedule,
    InvalidIncomeSourceAudit, InvalidIndentureCovenantAudit, InvalidInsurerNormalizedEarningPower,
    InvalidIntangibleRollForward, InvalidIntangibleWriteupArtificeAudit,
    InvalidInventoryValuationAudit, InvalidLeaseholdAppreciationArtificeAudit,
    InvalidLeaseholdCoverageAudit, InvalidLongRangeCapitalProductivityAudit,
    InvalidMaintenanceAdequacyAudit, InvalidMonetaryStockRollForward,
    InvalidMultiYearCoverageAudit, InvalidNetNetAssessment, InvalidNonrecurrentEarningsAudit,
    InvalidOperatingRatioSafetyAudit, InvalidParticipatingAllocation,
    InvalidPropertyLienCoverageAudit, InvalidPtronca, InvalidPyramidTierLabel,
    InvalidRealizationFactor, InvalidRedundantCashDistributionAudit, InvalidRefinancingAssessment,
    InvalidRentalCapitalizationRate, InvalidRentalInclusionFraction,
    InvalidRepurchaseAllocationAudit, InvalidReserveSmoothingAudit,
    InvalidRestrictedSharesDilutionAudit, InvalidRevenueDrawdownProfile,
    InvalidSegmentDurabilityAudit, InvalidSeniorClaimWaterfall, InvalidSeniorMaxValAudit,
    InvalidShareClassId, InvalidShareRollForward, InvalidSinkingFundAudit,
    InvalidSlidingScaleConversionAudit, InvalidSplitRatio, InvalidStatutoryTaxRate,
    InvalidStockDividendArtificeAudit, InvalidSubsidiaryLabel, InvalidSubsidiaryReconciliation,
    InvalidThreeStatementArticulation, InvalidTrailingTwelveMonthFlow, InvalidTtmAlignmentAudit,
    InvalidWarrantDilutionAudit, InvalidWarrantTrancheLabel, InvalidWastingAssetDepletionAudit,
    InvalidWastingAssetSinkingFundAudit, InvalidWorkingCapitalAudit,
    InvalidWorkingCapitalConversionAudit, InvalidWorkingCapitalCycle, InvalidZombieStreakThreshold,
    InventoryPeriodSpec, InventoryValuationAudit, InventoryValuationInput, ItemBooking, ItemNature,
    LeaseAccountingRegime, LeaseholdAppreciationArtificeAudit, LeaseholdAppreciationArtificeInput,
    LeaseholdCoverageAudit, LeaseholdCoverageInput, LeverageRegime, LeverageSensitivityAnalysis,
    LeverageSensitivityInput, LiquidationRealizationSchedule, LiquidationValuationError,
    LongRangeCapitalProductivityAudit, LongRangeCapitalProductivityInput, MAX_ANNUAL_PERIOD_DAYS,
    MAX_ARCHETYPE_EVIDENCE_LEN, MAX_ARCHETYPE_FIRMS, MAX_ARCHETYPE_REVISIONS_PER_FIRM,
    MAX_ARCHETYPE_TOTAL_REVISIONS, MAX_BOOK_TAX_PERIODS, MAX_CAPITAL_ERAS,
    MAX_CASH_CONVERSION_YEARS, MAX_CLEAN_SURPLUS_PERIODS, MAX_CONVERSION_BLOCKS,
    MAX_CONVERTIBLE_CLAIMS, MAX_COVENANT_CLAUSES, MAX_COVERAGE_PERIODS, MAX_CUSTOMER_LABEL_LEN,
    MAX_CYCLE_YEARS, MAX_DEBT_DISCOUNT_TRANCHES, MAX_DEBT_TRANCHE_LABEL_LEN, MAX_DEBT_TRANCHES,
    MAX_DEFERRED_CHARGE_PERIODS, MAX_DEPLETION_PERIODS, MAX_DEPRECIATION_PERIODS,
    MAX_DURABILITY_SEGMENTS, MAX_EARNINGS_RECORD_PERIODS, MAX_EQUITY_AWARD_TRANCHES,
    MAX_GUARANTORS, MAX_INCOME_BOND_PERIODS, MAX_INTANGIBLE_WRITEUP_PERIODS, MAX_INVENTORY_PERIODS,
    MAX_LEVERAGE_TRAJECTORY_YEARS, MAX_MAJOR_CUSTOMERS, MAX_MATURITY_HORIZONS,
    MAX_NONRECURRENT_ITEMS, MAX_PREFERRED_TIERS, MAX_PYRAMID_TIER_LABEL_LEN, MAX_PYRAMID_TIERS,
    MAX_REFINANCING_HORIZON_DAYS, MAX_RELEASE_TRANCHES, MAX_RESERVE_PERIODS, MAX_RESILIENCE_YEARS,
    MAX_SAME_CUSTOMER_EXPANSION_RATE, MAX_SENIOR_CLAIM_TIERS, MAX_SHARE_CLASS_ID_LEN,
    MAX_SHARE_ROLL_FORWARD_EVENTS, MAX_SINKING_FUND_PERIODS, MAX_SUBSIDIARY_LABEL_LEN,
    MAX_UNCONSOLIDATED_SUBSIDIARIES, MAX_WARRANT_LABEL_LEN, MAX_WARRANT_TRANCHES,
    MAX_WASTING_SF_PERIODS, MAX_WORKING_CAPITAL_CYCLE_DAYS, MAX_ZOMBIE_STREAK_YEARS,
    MIN_ANNUAL_PERIOD_DAYS, MIN_RESILIENCE_YEARS, MaintenanceAdequacyAudit,
    MaintenanceAdequacyInput, MajorCustomerShare, MarginOfSafetyOutcome, MaturityHorizonSpec,
    MonetaryStockRollForward, MultiYearCashConversionCycle, MultiYearCoverageAudit,
    MultiYearCoverageInput, NetMonetaryStockMovement, NetNetBurnRunway, NetNetCashConvention,
    NetNetClaimAdjustments, NetNetSurvivalAssessment, NonNegativeMonetaryStock,
    NonrecurrentEarningsAudit, NonrecurrentEarningsInput, OperatingBreakevenAnalysis,
    OperatingBreakevenInput, OperatingBreakevenStatus, OperatingCapitalEfficiency,
    OperatingCapitalInput, OperatingCapitalRegime, OperatingCashFlowArticulation,
    OperatingCashFlowArticulationInput, OperatingLeverageOutcome, OperatingRatioSafetyAudit,
    OperatingRatioSafetyInput, OperatingSegmentSpec, ParticipatingCap,
    ParticipatingSeniorAllocation, ParticipatingSeniorInput, PensionBalanceSheetRecognition,
    PerShareComparisonError, PerShareEarningPower, PeriodAcquisitionActivity,
    PreferredArrearsRecognition, PreferredTierSpec, PreferredTierValuation,
    PropertyLienCoverageAudit, PropertyLienCoverageInput, PtroncaInput, PtroncaSnapshot,
    PyramidCoverageStatus, PyramidTierAssessment, PyramidTierLabel, PyramidTierSpec,
    RealizationFactor, RedundantCashDistributionAudit, RedundantCashDistributionInput,
    RefinancingRateRegime, RefinancingWallAssessment, RentalCapitalizationRate,
    RentalInclusionFraction, RepurchaseAllocationAudit, RepurchaseAllocationInput,
    ReservePeriodEvaluation, ReservePeriodSpec, ReserveSmoothingAudit, ReserveSmoothingInput,
    RestrictedReleaseTrancheSpec, RestrictedSharesDilutionAudit, RestrictedSharesDilutionInput,
    RevenueDrawdownProfile, SegmentDurabilityAudit, SegmentDurabilityInput, SegmentDurabilityKind,
    SelfFundedGrowthCheck, SeniorClaimKind, SeniorClaimTier, SeniorClaimTierEvaluation,
    SeniorClaimWaterfall, SeniorMaxValAudit, SeniorMaxValInput, ShareClassId, ShareCoordinate,
    SinkingFundAudit, SinkingFundInput, SinkingFundPeriodSpec, SlidingScaleConversionAudit,
    SlidingScaleConversionInput, SpecialItemSpec, SplitRatio, StatutoryTaxRate,
    StockDividendArtificeAudit, StockDividendArtificeInput, SubsidiaryAdjustmentAssessment,
    SubsidiaryEarningsDisposition, SubsidiaryHoldingSpec, SubsidiaryLabel, TangibleAssetFloors,
    TangibleAssetFloorsInput, TaxReconciliation, TaxReconciliationInput,
    ThreeStatementArticulation, ThreeStatementArticulationInput, TrailingTwelveMonthFlow,
    TtmAlignmentAudit, TtmAlignmentInput, UnconsolidatedSubsidiaryInput,
    UnconsolidatedSubsidiaryReconciliation, UnderwritingOutcome, UnknownArchetypePolicy,
    WarrantDilutionAudit, WarrantDilutionInput, WarrantTrancheLabel, WarrantTrancheSpec,
    WastingAssetDepletionAudit, WastingAssetDepletionInput, WastingAssetSinkingFundAudit,
    WastingAssetSinkingFundInput, WastingAssetSinkingFundPeriodSpec, WorkingCapitalConversionAudit,
    WorkingCapitalConversionInput, WorkingCapitalCycle, WorkingCapitalCycleInput,
    WorkingCapitalLiquidityAudit, WorkingCapitalLiquidityInput, ZombieStreakThreshold,
};
pub use basis::{Basis, BasisMismatch, InvalidBasis};
pub use canonical_metric::CanonicalFundamentalMetric;
pub use concept::ConceptId;
pub use currency::{Currency, InvalidCurrency};
pub use currency_resolution::{
    CurrencyResolutionAt, CurrencyResolutionCoordinate, CurrencyResolutionCoordinateError,
    CurrencyResolutionError, CurrencyResolutionEvidence, CurrencyResolutionPayload,
    CurrencyResolutionRevision, CurrencyResolutionSelection, CurrencyResolutionStream,
    CurrencyResolutions, CurrencyScaleError, InvalidCurrencyResolutionEvidence,
    InvalidCurrencyResolutionStream, InvalidCurrencyResolutions, ResolvedCurrency,
    ResolvedMonetaryAmount,
};
pub use date::{CivilDate, InvalidCivilDate, InvalidMonth, Month};
pub use dimension::{
    DimensionAspect, DimensionId, DimensionValue, InvalidReportedDimensions,
    InvalidTypedDimensionValue, ReportedDimensions, TypedDimensionValue,
};
pub use dts::{DtsLocation, DtsResolver, DtsResolverError, DtsResolverProfile};
pub use economic_time::{
    EconomicPeriod, EconomicTime, EconomicTimeAt, EconomicTimeCoordinate, EconomicTimeEvidence,
    EconomicTimePayload, EconomicTimeResolutionError, EconomicTimeRevision, EconomicTimeSelection,
    EconomicTimeStream, EconomicTimes, InvalidEconomicPeriod, InvalidEconomicTimeEvidence,
    InvalidEconomicTimeStream, InvalidEconomicTimes, ResolvedEconomicTime,
    TimedMonetaryObservation,
};
pub use economic_validity::{
    EconomicValidity, EconomicValidityEnd, EconomicValidityStart, InvalidEconomicValidity,
};
pub use entity_binding::{
    EntityBindingAt, EntityBindingEvidence, EntityBindingId, EntityBindingPayload,
    EntityBindingResolutionError, EntityBindingRevision, EntityBindingSelection,
    EntityBindingStream, EntityBindings, InvalidEntityBindingEvidence, InvalidEntityBindingId,
    InvalidEntityBindingStream, InvalidEntityBindings, ResolvedEntityBinding,
};
pub use expanded_name::InvalidExpandedName;
pub use fact::{
    FactAspects, FactCandidate, FactKnowledgeTimes, FactValidationFailure,
    InvalidNonNumericFactValue, InvalidSemanticFact, InvalidSemanticFactCollection,
    KnowledgeTimeBasis, NonNumericFactValue, ParsedFactCandidate, ReportedFact, ReportedFactValue,
    SemanticFactCollection, ValidatedFact,
};
pub use fact_occurrence::{FactOccurrenceId, FilingFactId, InvalidFactOccurrenceId};
pub use fact_time::{
    FactDuration, FactPeriod, FactTime, FactTimeBasis, InvalidFactDuration, InvalidFactTime,
};
pub use firm::{FirmId, InvalidFirmId};
pub use fiscal::{
    FiscalCalendar, FiscalCalendarAdvance, FiscalCalendarError, FiscalPeriod, InvalidFiscalPeriod,
};
pub use fx::{
    AppliedFxConversion, CurrencyConversion, FxConversionError, FxRate, FxRateAt, FxRateBasis,
    FxRateCoordinate, FxRateError, FxRateEvidence, FxRatePayload, FxRatePeriod, FxRateRevision,
    FxRateSelection, FxRateStream, FxRates, FxSeriesId, InvalidFxRate, InvalidFxRateBasis,
    InvalidFxRateCoordinate, InvalidFxRateEvidence, InvalidFxRateStream, InvalidFxRates,
    InvalidFxSeriesId, RequiredFxConversion, SelectedFxRate, UsdMonetaryAmount,
    UsdOnlyCurrencyError, UsdOnlyCurrencyPolicy,
};
pub use instance::{
    InstanceIngestionError, InstanceLocation, InstanceParseError, InstanceParser, InstanceResource,
    InstanceValidationError, ParsedFactSet, UnsupportedInstanceFeature,
};
pub use knowledge_time::{InvalidKnowledgeTime, KnowledgeTime};
pub use language::{InvalidLanguageTag, LanguageTag};
pub use lifecycle::{
    DelistingReason, FirmLifecycleRegistry, FirmLifecycleRevision, FirmLifecycleState,
    InvalidLifecycleEvidence, InvalidLifecycleRegistry, LifecycleEvidence,
    MAX_LIFECYCLE_EVIDENCE_LEN, MAX_LIFECYCLE_FIRMS, MAX_LIFECYCLE_REVISIONS_PER_FIRM,
    MAX_LIFECYCLE_TOTAL_REVISIONS, PanelSurvivorshipAudit,
};
pub use metric_disposition::{
    AnalyticalMetricId, AnalyticalPolarity, CanonicalUnitFamily, ExcludedObservation,
    InvalidAnalyticalMetricId, InvalidMetricDispositions, InvalidMetricMapping,
    InvalidPeriodRatePolicyId, MappedMonetaryObservation, MappedMonetaryObservationError,
    MappedObservation, MetricDisposition, MetricDispositionEntry, MetricDispositionError,
    MetricDispositionKey, MetricDispositions, MetricExclusionReason, MetricMapping,
    MetricMeasurement, MetricSourceMismatch, MetricTemporalShape, MonetaryTranslation,
    MonetaryUnitFamily, NonMonetaryUnitFamily, ObservationDisposition, PeriodRatePolicyId,
};
pub use money::{
    CurrencyMismatch, InvalidNonNegativeMoney, Money, MoneyError, MoneyProductError,
    NonNegativeMoney,
};
pub use normalization_profile::{
    CanonicalMonetaryAmount, FxNormalizationProfile, FxNormalizationProfileAt,
    FxNormalizationProfileSpec, FxNormalizedObservation, FxNormalizedObservationError,
    FxProfileExcludedObservation, FxProfileMappedObservation, FxProfileObservationDisposition,
    InitialUsdNormalizationProfile, InitialUsdNormalizationProfileAt, InitialUsdObservation,
    InitialUsdObservationError, InvalidFxNormalizationProfile, InvalidNormalizationProfileVersion,
    InvalidUsdNormalizationProfile, NormalizationProfileDispositionError, NormalizationProfileId,
    NormalizationProfileSelectionError, NormalizationProfileVersion, ProfileExcludedObservation,
    ProfileMappedObservation, ProfileObservationDisposition,
};
pub use normalized_panel::{
    AppliedPanelCollision, InvalidPanelCollisionPolicies, InvalidPanelCollisionPolicy,
    NormalizedFxProvenance, NormalizedObservation, NormalizedObservationCoordinate,
    NormalizedObservationProvenance, NormalizedPanel, NormalizedPanelError, PanelCollisionKind,
    PanelCollisionPolicies, PanelCollisionPolicy, PanelObservationError,
};
pub use reconciliation::{
    IndeterminateReconciliation, InvalidReconciliationEvaluation, InvalidReconciliationProfile,
    ReconciliationEvaluation, ReconciliationOutcome, ReconciliationProfile, ReconciliationReport,
    SummationAssertion, SummationTerm,
};
pub use relationship::{
    ArcAttributeName, ArcElementName, ArcEquivalenceAttribute, ArcEquivalenceAttributes, ArcUse,
    ArcroleUri, CalculationNetwork, CalculationRelationship, CalculationWeight, DefinitionNetwork,
    DefinitionRelationship, DimensionalContextElement, DimensionalNetwork, DimensionalRelationship,
    FootnoteNetwork, FootnoteRelationship, FootnoteResource, FootnoteResourceId, FootnoteTarget,
    HasHypercubeKind, InvalidArcAttributeName, InvalidArcEquivalenceAttributes,
    InvalidCalculationWeight, InvalidReferenceResource, InvalidRelationshipNetwork,
    InvalidRelationshipPriority, InvalidRelationshipSource, InvalidRelationshipText,
    InvalidRelationshipUri, LabelNetwork, LabelRelationship, LabelResource, LabelResourceId,
    LinkElementName, LinkRoleUri, PresentationNetwork, PresentationRelationship, ReferenceNetwork,
    ReferencePart, ReferencePartName, ReferenceRelationship, ReferenceResource,
    ReferenceResourceId, RelationshipCandidate, RelationshipDisposition, RelationshipFamily,
    RelationshipKind, RelationshipNetwork, RelationshipNetworkId, RelationshipOccurrence,
    RelationshipOrder, RelationshipPriority, RelationshipSource, ResourceRelationshipKind,
    ResourceRelationshipNetwork, ResourceRoleUri, StandaloneRelationshipKind,
};
pub use reported_entity::{InvalidReportedEntityId, ReportedEntityId};
pub use reported_number::{
    ExactAccuracySource, InferredDecimalAccuracy, InvalidReportedAccuracy, ReportedAccuracy,
    ReportedNumber,
};
pub use shares::{
    BasicWeightedAverageShares, DilutedWeightedAverageShares, InvalidShareQuantity,
    OutstandingShares, ShareQuantity, ShareQuantityArithmeticError,
};
pub use source::{
    DigestAlgorithm, ExternalResourceUri, ExternalRetrievalUri, InvalidExternalResourceUri,
    InvalidSourceDocument, InvalidSourcePackage, InvalidSourcePackagePath, InvalidSourceSpan,
    RawRecord, SourceDocument, SourceDocumentDigest, SourceDocumentId, SourceDocumentLocator,
    SourcePackage, SourcePackageId, SourcePackagePath, SourceSpan, ValidatedRecord,
    ValidationFailure,
};
pub use statement::{
    InvalidStatementSelectionRequest, InvalidStatementView, StatementSelectionRequest,
    StatementTemporalPolicy, StatementView,
};
pub use taxonomy::{
    ConceptDeclaration, ConceptPeriodType, DatatypeId, DimensionDeclaration, FactDatatype,
    FactValueType, InvalidDimensionDeclaration, InvalidTaxonomySet, LanguageUsage, NonTextDatatype,
    NumericDatatype, TaxonomySet, TypedDimensionDatatype, TypedValueType, UnsupportedFactValueType,
};
pub use unit::{InvalidUnitExpr, MeasureId, UnitExpr};
pub use vendor::{
    BalanceSheetSection, CashFlowStatementSection, IncomeStatementSection, InvalidVendorDecimal,
    InvalidVendorStatement, InvalidVendorText, RatiosSection, SegmentsSection,
    VendorCurrencyMarker, VendorCurrencyScale, VendorDatasetId, VendorDecimal,
    VendorDerivedStatistic, VendorDisplayedUnit, VendorEntityKey, VendorId, VendorMetric,
    VendorMetricId, VendorMetricRole, VendorMetricSchemaId, VendorNumericContext,
    VendorNumericGrammar, VendorObservation, VendorPeriod, VendorPeriodId, VendorPeriodKind,
    VendorPeriodicity, VendorRawValue, VendorSource, VendorStatement, VendorStatementKind,
    VendorStatementObservation, VendorStatementSection, VendorValueKind,
};
pub use vendor_fundamentals::{InvalidVendorFundamentals, VendorFundamentals};
pub use vendor_history::{
    InvalidVendorFundamentalsHistory, VendorFundamentalsAt, VendorFundamentalsHistory,
    VendorFundamentalsSelection,
};

pub use rust_decimal::Decimal;
