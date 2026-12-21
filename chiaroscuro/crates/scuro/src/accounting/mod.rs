mod additional_bonds_capacity;
mod archetypes;
mod articulation;
mod asset_floors;
mod balance_sheet_earnings_proof;
mod bond_coverage;
mod book_tax_divergence;
mod capitalization;
mod circular_dividend_artifice;
mod clean_surplus;
mod collateral_margin_covenant;
mod comprehensive_income;
mod contractual_earnings_ceiling;
mod convertible_antidilution;
mod corporate_pyramid;
mod corporate_structure;
mod cost_structure;
mod covenants;
mod credit_and_cycle;
mod debt_discount;
mod debt_maturity;
mod deferred_charges;
mod depletion;
mod depreciation;
mod dilution;
mod dividend_policy;
mod earning_power;
mod earnings_record;
mod effective_par;
mod eps;
mod equations;
mod financing_cost;
mod fixed_assets;
mod gannon_franchise;
mod gannon_quality;
mod guaranteed_obligations;
mod idle_plant_abandonment;
mod income_bond;
mod income_source;
mod intangible_writeup_artifice;
mod inventory_valuation;
mod kernel_bridge;
mod lease_coverage;
mod leasehold_appreciation_artifice;
mod long_range_capital_productivity;
mod maintenance_adequacy;
mod monetary_roll_forward;
mod nonrecurrent;
mod operating_capital;
mod operating_ratio_safety;
mod participating;
mod property_lien_coverage;
mod redundant_cash_distribution;
mod repurchase_allocation;
mod reserve_smoothing;
mod restricted_shares_dilution;
mod segment_durability;
mod senior_maximum_valuation;
mod senior_waterfall;
mod share_roll_forward;
mod sinking_fund_retirement;
mod sliding_scale_conversion;
mod stock_dividend_artifice;
mod subsidiary_earnings;
mod ttm;
mod ttm_alignment;
mod warrant_dilution;
mod wasting_asset_sinking_fund;
mod wc_conversion;
mod working_capital;

pub use additional_bonds_capacity::{
    AdditionalBondsCapacityAudit, AdditionalBondsCapacityInput, AdditionalBondsConstraint,
    InvalidAdditionalBondsCapacityAudit,
};
pub use archetypes::{
    ArchetypeEvidence, BankBalanceSheetEarningBase, BankFundamentalSnapshot,
    BankFundamentalSnapshotInput, BankNormalizedEarningPower, BankRateRegimeSpec,
    FirmAccountingArchetype, FirmArchetypeRegistry, FirmArchetypeRevision,
    InsurerFundamentalSnapshot, InsurerFundamentalSnapshotInput, InsurerNormalizedEarningPower,
    InsurerTwoBucketSpec, InvalidArchetypeEvidence, InvalidArchetypeRegistry,
    InvalidBankNormalizedEarningPower, InvalidBankSnapshot, InvalidInsurerNormalizedEarningPower,
    MAX_ARCHETYPE_EVIDENCE_LEN, MAX_ARCHETYPE_FIRMS, MAX_ARCHETYPE_REVISIONS_PER_FIRM,
    MAX_ARCHETYPE_TOTAL_REVISIONS, UnderwritingOutcome, UnknownArchetypePolicy,
};
pub use articulation::{
    DebtRollForward, EarningsCashBacking, IntangibleRollForward, InvalidDebtRollForward,
    InvalidIntangibleRollForward, InvalidThreeStatementArticulation, OperatingCashFlowArticulation,
    OperatingCashFlowArticulationInput, ThreeStatementArticulation,
    ThreeStatementArticulationInput,
};
pub use asset_floors::{
    InvalidRealizationFactor, LiquidationRealizationSchedule, LiquidationValuationError,
    RealizationFactor, TangibleAssetFloors, TangibleAssetFloorsInput,
};
pub use balance_sheet_earnings_proof::{
    BalanceSheetEarningsProofAudit, BalanceSheetEarningsProofInput,
    InvalidBalanceSheetEarningsProofAudit,
};
pub use bond_coverage::{
    CoveragePeriodSpec, InvalidMultiYearCoverageAudit, MAX_COVERAGE_PERIODS, MarginOfSafetyOutcome,
    MultiYearCoverageAudit, MultiYearCoverageInput,
};
pub use book_tax_divergence::{
    BookTaxDivergenceAudit, BookTaxDivergenceInput, BookTaxPeriodSpec,
    InvalidBookTaxDivergenceAudit, MAX_BOOK_TAX_PERIODS,
};
pub use capitalization::{
    CapitalizationLeverageAnalysis, CapitalizationLeverageInput, InvalidCapitalizationAnalysis,
    LeverageSensitivityAnalysis, LeverageSensitivityInput,
};
pub use circular_dividend_artifice::{
    CircularDividendArtificeAudit, CircularDividendArtificeInput,
    InvalidCircularDividendArtificeAudit,
};
pub use clean_surplus::{CleanSurplusCheck, InvalidCleanSurplusCheck, MAX_CLEAN_SURPLUS_PERIODS};
pub use collateral_margin_covenant::{
    CollateralMarginCovenantAudit, CollateralMarginCovenantInput,
    InvalidCollateralMarginCovenantAudit,
};
pub use comprehensive_income::{AccumulatedOciRollForward, ComprehensiveIncomeBridge};
pub use contractual_earnings_ceiling::{
    ContractualEarningsCeilingAudit, ContractualEarningsCeilingInput,
    InvalidContractualEarningsCeilingAudit,
};
pub use convertible_antidilution::{
    ConvertibleAntiDilutionAdjustment, ConvertibleAntiDilutionClause, ConvertibleAntiDilutionInput,
    ConvertibleCorporateAction, InvalidConvertibleAntiDilution,
};
pub use corporate_pyramid::{
    CorporatePyramid, CorporatePyramidInput, InvalidCorporatePyramid, InvalidPyramidTierLabel,
    MAX_PYRAMID_TIER_LABEL_LEN, MAX_PYRAMID_TIERS, PyramidCoverageStatus, PyramidTierAssessment,
    PyramidTierLabel, PyramidTierSpec,
};
pub use corporate_structure::{
    AnnualCapitalDisciplineObservation, CapitalDisciplineRegime, CorporateStructureError,
    CorporateStructureLayer, CorporateStructureLayerInput, DeleveragingTrajectory,
    InvalidDeleveragingTrajectory, InvalidZombieStreakThreshold, LeaseAccountingRegime,
    LeverageRegime, MAX_LEVERAGE_TRAJECTORY_YEARS, MAX_ZOMBIE_STREAK_YEARS, ZombieStreakThreshold,
};
pub use cost_structure::{
    GrossProfitDecomposition, GrossProfitDecompositionInput, InvalidStatutoryTaxRate,
    OperatingLeverageOutcome, StatutoryTaxRate, TaxReconciliation, TaxReconciliationInput,
};
pub use covenants::{
    CovenantClauseEvaluation, CovenantRemedy, IndentureCovenantAudit, IndentureCovenantAuditInput,
    IndentureCovenantClause, IndentureCovenantKind, InvalidIndentureCovenantAudit,
    MAX_COVENANT_CLAUSES,
};
pub use credit_and_cycle::{
    DebtMaturityLadder, DebtRateType, DebtSeniority, DebtTranche, DebtTrancheLabel,
    InvalidDebtMaturityLadder, InvalidDebtTranche, InvalidDebtTrancheLabel,
    InvalidRefinancingAssessment, InvalidWorkingCapitalCycle, MAX_DEBT_TRANCHE_LABEL_LEN,
    MAX_DEBT_TRANCHES, MAX_REFINANCING_HORIZON_DAYS, MAX_WORKING_CAPITAL_CYCLE_DAYS,
    OperatingBreakevenAnalysis, OperatingBreakevenInput, OperatingBreakevenStatus,
    RefinancingRateRegime, RefinancingWallAssessment, WorkingCapitalCycle,
    WorkingCapitalCycleInput,
};
pub use debt_discount::{
    DebtDiscountAudit, DebtDiscountAuditInput, DebtDiscountTrancheSpec, InvalidDebtDiscountAudit,
    MAX_DEBT_DISCOUNT_TRANCHES,
};
pub use debt_maturity::{
    DebtMaturityWallAudit, DebtMaturityWallInput, InvalidDebtMaturityWallAudit,
    MAX_MATURITY_HORIZONS, MaturityHorizonSpec,
};
pub use deferred_charges::{
    DeferredChargePeriodSpec, DeferredChargesAudit, DeferredChargesInput,
    InvalidDeferredChargesAudit, MAX_DEFERRED_CHARGE_PERIODS,
};
pub use depletion::{
    DepletionPeriodSpec, InvalidWastingAssetDepletionAudit, MAX_DEPLETION_PERIODS,
    WastingAssetDepletionAudit, WastingAssetDepletionInput,
};
pub use depreciation::{
    DepreciationNormalizationAudit, DepreciationNormalizationInput, DepreciationPeriodSpec,
    InvalidDepreciationNormalizationAudit, MAX_DEPRECIATION_PERIODS,
};
pub use dilution::{
    ConvertibleSeniorClaim, DilutedEarningPower, InvalidDilutedEarningPower,
    MAX_CONVERTIBLE_CLAIMS, PerShareComparisonError, PerShareEarningPower,
};
pub use dividend_policy::{DividendPolicyAudit, DividendPolicyInput, InvalidDividendPolicyAudit};
pub use earning_power::{
    AnnualCapitalReturnObservation, EarningPowerCycle, InvalidEarningPowerCycle, MAX_CYCLE_YEARS,
};
pub use earnings_record::{
    EarningsRecordAudit, EarningsRecordInput, EarningsRecordPeriodSpec, InvalidEarningsRecordAudit,
    MAX_EARNINGS_RECORD_PERIODS,
};
pub use effective_par::{
    EffectiveParAudit, EffectiveParInput, InvalidEffectiveParAudit, MAX_PREFERRED_TIERS,
    PreferredTierSpec, PreferredTierValuation,
};
pub use eps::{
    DilutiveEquityAward, EarningsPerShareDerivation, EarningsPerShareInput,
    InvalidEarningsPerShare, MAX_EQUITY_AWARD_TRANCHES,
};
pub use equations::{BalanceSheetEquation, CashBridge, EquityBridge, InvalidCashBridge};
pub use financing_cost::{FinancingCostAudit, FinancingCostInput, InvalidFinancingCostAudit};
pub use fixed_assets::{FixedAssetRollForward, InvalidFixedAssetRollForward};
pub use gannon_franchise::{
    AnnualRevenueResilienceObservation, CustomerConcentrationInput, CustomerConcentrationProfile,
    CustomerGrowthSpendDisposition, CustomerLabel, CustomerRetentionEconomics,
    CustomerRetentionInput, InvalidCustomerConcentration, InvalidCustomerLabel,
    InvalidCustomerRetention, InvalidRevenueDrawdownProfile, MAX_CUSTOMER_LABEL_LEN,
    MAX_MAJOR_CUSTOMERS, MAX_RESILIENCE_YEARS, MAX_SAME_CUSTOMER_EXPANSION_RATE,
    MIN_RESILIENCE_YEARS, MajorCustomerShare, RevenueDrawdownProfile,
};
pub use gannon_quality::{
    AnnualCashConversionObservation, CostOfGrowthProfile, GrowthFundingOutcome,
    IncrementalCapitalOutcome, InvalidCashConversionCycle, InvalidCostOfGrowth,
    InvalidNetNetAssessment, InvalidPtronca, MAX_CASH_CONVERSION_YEARS,
    MultiYearCashConversionCycle, NetNetBurnRunway, NetNetCashConvention, NetNetClaimAdjustments,
    NetNetSurvivalAssessment, PensionBalanceSheetRecognition, PeriodAcquisitionActivity,
    PreferredArrearsRecognition, PtroncaInput, PtroncaSnapshot,
};
pub use guaranteed_obligations::{
    GuaranteedObligationAudit, GuaranteedObligationInput, GuarantorSpec, GuarantyRegime,
    InvalidGuaranteedObligationAudit, MAX_GUARANTORS,
};
pub use idle_plant_abandonment::{
    IdlePlantAbandonmentAudit, IdlePlantAbandonmentInput, InvalidIdlePlantAbandonmentAudit,
};
pub use income_bond::{
    IncomeBondAccrualPolicy, IncomeBondPeriodAssessment, IncomeBondPeriodSpec, IncomeBondSchedule,
    IncomeBondScheduleInput, InvalidIncomeBondSchedule, MAX_INCOME_BOND_PERIODS,
};
pub use income_source::{IncomeSourceAudit, IncomeSourceInput, InvalidIncomeSourceAudit};
pub use intangible_writeup_artifice::{
    IntangibleWriteupArtificeAudit, IntangibleWriteupArtificeInput, IntangibleWriteupPeriodSpec,
    InvalidIntangibleWriteupArtificeAudit, MAX_INTANGIBLE_WRITEUP_PERIODS,
};
pub use inventory_valuation::{
    InvalidInventoryValuationAudit, InventoryPeriodSpec, InventoryValuationAudit,
    InventoryValuationInput, MAX_INVENTORY_PERIODS,
};
pub use lease_coverage::{
    InvalidLeaseholdCoverageAudit, InvalidRentalCapitalizationRate, InvalidRentalInclusionFraction,
    LeaseholdCoverageAudit, LeaseholdCoverageInput, RentalCapitalizationRate,
    RentalInclusionFraction,
};
pub use leasehold_appreciation_artifice::{
    InvalidLeaseholdAppreciationArtificeAudit, LeaseholdAppreciationArtificeAudit,
    LeaseholdAppreciationArtificeInput,
};
pub use long_range_capital_productivity::{
    CapitalEraSpec, InvalidLongRangeCapitalProductivityAudit, LongRangeCapitalProductivityAudit,
    LongRangeCapitalProductivityInput, MAX_CAPITAL_ERAS,
};
pub use maintenance_adequacy::{
    InvalidMaintenanceAdequacyAudit, MaintenanceAdequacyAudit, MaintenanceAdequacyInput,
};
pub use monetary_roll_forward::{
    InvalidMonetaryStockRollForward, MonetaryStockRollForward, NetMonetaryStockMovement,
    NonNegativeMonetaryStock,
};
pub use nonrecurrent::{
    InvalidNonrecurrentEarningsAudit, ItemBooking, ItemNature, MAX_NONRECURRENT_ITEMS,
    NonrecurrentEarningsAudit, NonrecurrentEarningsInput, SpecialItemSpec,
};
pub use operating_capital::{
    OperatingCapitalEfficiency, OperatingCapitalInput, OperatingCapitalRegime,
    SelfFundedGrowthCheck,
};
pub use operating_ratio_safety::{
    InvalidOperatingRatioSafetyAudit, OperatingRatioSafetyAudit, OperatingRatioSafetyInput,
};
pub use participating::{
    InvalidParticipatingAllocation, ParticipatingCap, ParticipatingSeniorAllocation,
    ParticipatingSeniorInput,
};
pub use property_lien_coverage::{
    InvalidPropertyLienCoverageAudit, PropertyLienCoverageAudit, PropertyLienCoverageInput,
};
pub use redundant_cash_distribution::{
    InvalidRedundantCashDistributionAudit, RedundantCashDistributionAudit,
    RedundantCashDistributionInput,
};
pub use repurchase_allocation::{
    InvalidRepurchaseAllocationAudit, RepurchaseAllocationAudit, RepurchaseAllocationInput,
};
pub use reserve_smoothing::{
    InvalidReserveSmoothingAudit, MAX_RESERVE_PERIODS, ReservePeriodEvaluation, ReservePeriodSpec,
    ReserveSmoothingAudit, ReserveSmoothingInput,
};
pub use restricted_shares_dilution::{
    InvalidRestrictedSharesDilutionAudit, MAX_RELEASE_TRANCHES, RestrictedReleaseTrancheSpec,
    RestrictedSharesDilutionAudit, RestrictedSharesDilutionInput,
};
pub use segment_durability::{
    InvalidSegmentDurabilityAudit, MAX_DURABILITY_SEGMENTS, OperatingSegmentSpec,
    SegmentDurabilityAudit, SegmentDurabilityInput, SegmentDurabilityKind,
};
pub use senior_maximum_valuation::{
    InvalidSeniorMaxValAudit, SeniorMaxValAudit, SeniorMaxValInput,
};
pub use senior_waterfall::{
    CoverageOutcome, CoverageRatio, InvalidSeniorClaimWaterfall, MAX_SENIOR_CLAIM_TIERS,
    SeniorClaimKind, SeniorClaimTier, SeniorClaimTierEvaluation, SeniorClaimWaterfall,
};
pub use share_roll_forward::{
    CorporateActionEvent, CorporateActionShareRollForward, InvalidShareClassId,
    InvalidShareRollForward, InvalidSplitRatio, MAX_SHARE_CLASS_ID_LEN,
    MAX_SHARE_ROLL_FORWARD_EVENTS, ShareClassId, ShareCoordinate, SplitRatio,
};
pub use sinking_fund_retirement::{
    InvalidSinkingFundAudit, MAX_SINKING_FUND_PERIODS, SinkingFundAudit, SinkingFundInput,
    SinkingFundPeriodSpec,
};
pub use sliding_scale_conversion::{
    ConversionBlockSpec, InvalidSlidingScaleConversionAudit, MAX_CONVERSION_BLOCKS,
    SlidingScaleConversionAudit, SlidingScaleConversionInput,
};
pub use stock_dividend_artifice::{
    InvalidStockDividendArtificeAudit, StockDividendArtificeAudit, StockDividendArtificeInput,
};
pub use subsidiary_earnings::{
    InvalidSubsidiaryLabel, InvalidSubsidiaryReconciliation, MAX_SUBSIDIARY_LABEL_LEN,
    MAX_UNCONSOLIDATED_SUBSIDIARIES, SubsidiaryAdjustmentAssessment, SubsidiaryEarningsDisposition,
    SubsidiaryHoldingSpec, SubsidiaryLabel, UnconsolidatedSubsidiaryInput,
    UnconsolidatedSubsidiaryReconciliation,
};
pub use ttm::{InvalidTrailingTwelveMonthFlow, TrailingTwelveMonthFlow};
pub use ttm_alignment::{InvalidTtmAlignmentAudit, TtmAlignmentAudit, TtmAlignmentInput};
pub use warrant_dilution::{
    InvalidWarrantDilutionAudit, InvalidWarrantTrancheLabel, MAX_WARRANT_LABEL_LEN,
    MAX_WARRANT_TRANCHES, WarrantDilutionAudit, WarrantDilutionInput, WarrantTrancheLabel,
    WarrantTrancheSpec,
};
pub use wasting_asset_sinking_fund::{
    InvalidWastingAssetSinkingFundAudit, MAX_WASTING_SF_PERIODS, WastingAssetSinkingFundAudit,
    WastingAssetSinkingFundInput, WastingAssetSinkingFundPeriodSpec,
};
pub use wc_conversion::{
    BalanceSheetConversionSnapshot, InvalidWorkingCapitalConversionAudit,
    WorkingCapitalConversionAudit, WorkingCapitalConversionInput,
};
pub use working_capital::{
    InvalidWorkingCapitalAudit, WorkingCapitalLiquidityAudit, WorkingCapitalLiquidityInput,
};

/// Minimum inclusive calendar days admitted for an annual reporting period
/// (52-week fiscal year).
pub const MIN_ANNUAL_PERIOD_DAYS: i64 = 364;

/// Maximum inclusive calendar days admitted for an annual reporting period
/// (53-week fiscal year).
pub const MAX_ANNUAL_PERIOD_DAYS: i64 = 371;

pub(crate) fn inclusive_period_days(period: crate::EconomicPeriod) -> i64 {
    period.end().days_since(period.start()) + 1
}

pub(crate) const fn is_annual_period_duration(days: i64) -> bool {
    days >= MIN_ANNUAL_PERIOD_DAYS && days <= MAX_ANNUAL_PERIOD_DAYS
}

#[cfg(test)]
mod tests;
#[cfg(test)]
mod tests_articulation;
#[cfg(test)]
mod tests_corporate;
#[cfg(test)]
mod tests_credit_and_cycle;
#[cfg(test)]
mod tests_gannon;
#[cfg(test)]
mod tests_gannon_franchise;
#[cfg(test)]
mod tests_security_analysis;
