use serde::{Deserialize, Serialize};

use crate::{
    AnalyticalMetricId, CanonicalUnitFamily, MetricTemporalShape, MonetaryUnitFamily,
    NonMonetaryUnitFamily,
};

/// Closed canonical fundamental metric vocabulary across version-one (`V1_ALL`,
/// 35 metrics) and version-two (`ALL`, 59 metrics) schemas.
///
/// Maps bijectively onto [`AnalyticalMetricId`] values used in
/// [`crate::NormalizedPanel`], giving `clero`'s six-head encoder and `claro`'s
/// state hydration a single type-checked semantic contract grounded in double-
/// entry accounting, Graham and Dodd's comparative schedules (Ch. 49), Geoff
/// Gannon's operating-capital framework, and Verdad Capital's corporate-
/// structure analytics. Version-one consumers restrict selection and coverage
/// to [`Self::V1_ALL`] so existing checkpoints remain bit-for-bit compatible.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum CanonicalFundamentalMetric {
    // Balance-sheet instants (stocks).
    CashAssets,
    Receivables,
    Inventories,
    OtherCurrentAssets,
    NetFixedAssets,
    IntangibleAssets,
    TradeAndAccruedCurrentLiabilities,
    ShortTermDebt,
    LongTermDebt,
    OtherNonCurrentLiabilities,
    PriorEquityClaims,
    CommonBookEquity,
    OutstandingShares,

    // Income and cash-flow durations (flows).
    Revenue,
    CashOperatingExpenses,
    DepreciationAndAmortizationPpe,
    IntangibleAmortization,
    OperatingIncome,
    FixedInterestExpense,
    LeaseEquivalentCharges,
    IncomeTaxExpense,
    NonOperatingCashItems,
    NetIncome,
    OperatingCashFlow,
    CapitalExpenditures,
    PpeDisposalsBookValue,
    IntangibleAdditions,
    PpeRevaluationsAndImpairments,
    IntangibleImpairments,
    PreferredDividendsPaid,
    CommonDividendsPaid,
    NetCommonEquityIssuance,
    FxCashTranslation,
    BasicWeightedAverageShares,
    DilutedWeightedAverageShares,

    // Extended v2 corporate-structure, float, hidden-claim, and tax stocks.
    RestrictedCash,
    CrossShareholdingsAndInvestments,
    EquityMethodInvestments,
    NonDepreciableLand,
    LifoReserve,
    RightOfUseAssets,
    DeferredRevenue,
    LeaseLiabilities,
    SubsidiaryDebt,
    ParentDebt,
    UnderfundedPensionLiability,
    NonControllingInterest,
    CumulativePreferredArrears,
    DeferredTaxAssets,
    DeferredTaxLiabilities,
    NolCarryforward,

    // Extended v2 cost-structure, SBC, tax, affiliate, and cash-interest flows.
    CostOfGoodsSold,
    OperatingOverheadExpenses,
    StockBasedCompensation,
    CurrentIncomeTaxExpense,
    DeferredIncomeTaxExpense,
    NonControllingInterestIncome,
    EquityMethodIncome,
    CashInterestPaid,
}

impl CanonicalFundamentalMetric {
    /// Original version-one 35-metric canonical vocabulary consumed by v1
    /// `clero` encoders and v1 `WorldModelCheckpoint` weights.
    pub const V1_ALL: &'static [Self] = &[
        Self::CashAssets,
        Self::Receivables,
        Self::Inventories,
        Self::OtherCurrentAssets,
        Self::NetFixedAssets,
        Self::IntangibleAssets,
        Self::TradeAndAccruedCurrentLiabilities,
        Self::ShortTermDebt,
        Self::LongTermDebt,
        Self::OtherNonCurrentLiabilities,
        Self::PriorEquityClaims,
        Self::CommonBookEquity,
        Self::OutstandingShares,
        Self::Revenue,
        Self::CashOperatingExpenses,
        Self::DepreciationAndAmortizationPpe,
        Self::IntangibleAmortization,
        Self::OperatingIncome,
        Self::FixedInterestExpense,
        Self::LeaseEquivalentCharges,
        Self::IncomeTaxExpense,
        Self::NonOperatingCashItems,
        Self::NetIncome,
        Self::OperatingCashFlow,
        Self::CapitalExpenditures,
        Self::PpeDisposalsBookValue,
        Self::IntangibleAdditions,
        Self::PpeRevaluationsAndImpairments,
        Self::IntangibleImpairments,
        Self::PreferredDividendsPaid,
        Self::CommonDividendsPaid,
        Self::NetCommonEquityIssuance,
        Self::FxCashTranslation,
        Self::BasicWeightedAverageShares,
        Self::DilutedWeightedAverageShares,
    ];

    /// Complete canonical metric list (v1 + v2) in declaration order.
    pub const ALL: &'static [Self] = &[
        Self::CashAssets,
        Self::Receivables,
        Self::Inventories,
        Self::OtherCurrentAssets,
        Self::NetFixedAssets,
        Self::IntangibleAssets,
        Self::TradeAndAccruedCurrentLiabilities,
        Self::ShortTermDebt,
        Self::LongTermDebt,
        Self::OtherNonCurrentLiabilities,
        Self::PriorEquityClaims,
        Self::CommonBookEquity,
        Self::OutstandingShares,
        Self::Revenue,
        Self::CashOperatingExpenses,
        Self::DepreciationAndAmortizationPpe,
        Self::IntangibleAmortization,
        Self::OperatingIncome,
        Self::FixedInterestExpense,
        Self::LeaseEquivalentCharges,
        Self::IncomeTaxExpense,
        Self::NonOperatingCashItems,
        Self::NetIncome,
        Self::OperatingCashFlow,
        Self::CapitalExpenditures,
        Self::PpeDisposalsBookValue,
        Self::IntangibleAdditions,
        Self::PpeRevaluationsAndImpairments,
        Self::IntangibleImpairments,
        Self::PreferredDividendsPaid,
        Self::CommonDividendsPaid,
        Self::NetCommonEquityIssuance,
        Self::FxCashTranslation,
        Self::BasicWeightedAverageShares,
        Self::DilutedWeightedAverageShares,
        Self::RestrictedCash,
        Self::CrossShareholdingsAndInvestments,
        Self::EquityMethodInvestments,
        Self::NonDepreciableLand,
        Self::LifoReserve,
        Self::RightOfUseAssets,
        Self::DeferredRevenue,
        Self::LeaseLiabilities,
        Self::SubsidiaryDebt,
        Self::ParentDebt,
        Self::UnderfundedPensionLiability,
        Self::NonControllingInterest,
        Self::CumulativePreferredArrears,
        Self::DeferredTaxAssets,
        Self::DeferredTaxLiabilities,
        Self::NolCarryforward,
        Self::CostOfGoodsSold,
        Self::OperatingOverheadExpenses,
        Self::StockBasedCompensation,
        Self::CurrentIncomeTaxExpense,
        Self::DeferredIncomeTaxExpense,
        Self::NonControllingInterestIncome,
        Self::EquityMethodIncome,
        Self::CashInterestPaid,
    ];

    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::CashAssets => "cash_assets",
            Self::Receivables => "receivables",
            Self::Inventories => "inventories",
            Self::OtherCurrentAssets => "other_current_assets",
            Self::NetFixedAssets => "net_fixed_assets",
            Self::IntangibleAssets => "intangible_assets",
            Self::TradeAndAccruedCurrentLiabilities => "trade_and_accrued_current_liabilities",
            Self::ShortTermDebt => "short_term_debt",
            Self::LongTermDebt => "long_term_debt",
            Self::OtherNonCurrentLiabilities => "other_non_current_liabilities",
            Self::PriorEquityClaims => "prior_equity_claims",
            Self::CommonBookEquity => "common_book_equity",
            Self::OutstandingShares => "outstanding_shares",
            Self::Revenue => "revenue",
            Self::CashOperatingExpenses => "cash_operating_expenses",
            Self::DepreciationAndAmortizationPpe => "depreciation_and_amortization_ppe",
            Self::IntangibleAmortization => "intangible_amortization",
            Self::OperatingIncome => "operating_income",
            Self::FixedInterestExpense => "fixed_interest_expense",
            Self::LeaseEquivalentCharges => "lease_equivalent_charges",
            Self::IncomeTaxExpense => "income_tax_expense",
            Self::NonOperatingCashItems => "non_operating_cash_items",
            Self::NetIncome => "net_income",
            Self::OperatingCashFlow => "operating_cash_flow",
            Self::CapitalExpenditures => "capital_expenditures",
            Self::PpeDisposalsBookValue => "ppe_disposals_book_value",
            Self::IntangibleAdditions => "intangible_additions",
            Self::PpeRevaluationsAndImpairments => "ppe_revaluations_and_impairments",
            Self::IntangibleImpairments => "intangible_impairments",
            Self::PreferredDividendsPaid => "preferred_dividends_paid",
            Self::CommonDividendsPaid => "common_dividends_paid",
            Self::NetCommonEquityIssuance => "net_common_equity_issuance",
            Self::FxCashTranslation => "fx_cash_translation",
            Self::BasicWeightedAverageShares => "basic_weighted_average_shares",
            Self::DilutedWeightedAverageShares => "diluted_weighted_average_shares",
            Self::RestrictedCash => "restricted_cash",
            Self::CrossShareholdingsAndInvestments => "cross_shareholdings_and_investments",
            Self::EquityMethodInvestments => "equity_method_investments",
            Self::NonDepreciableLand => "non_depreciable_land",
            Self::LifoReserve => "lifo_reserve",
            Self::RightOfUseAssets => "right_of_use_assets",
            Self::DeferredRevenue => "deferred_revenue",
            Self::LeaseLiabilities => "lease_liabilities",
            Self::SubsidiaryDebt => "subsidiary_debt",
            Self::ParentDebt => "parent_debt",
            Self::UnderfundedPensionLiability => "underfunded_pension_liability",
            Self::NonControllingInterest => "non_controlling_interest",
            Self::CumulativePreferredArrears => "cumulative_preferred_arrears",
            Self::DeferredTaxAssets => "deferred_tax_assets",
            Self::DeferredTaxLiabilities => "deferred_tax_liabilities",
            Self::NolCarryforward => "nol_carryforward",
            Self::CostOfGoodsSold => "cost_of_goods_sold",
            Self::OperatingOverheadExpenses => "operating_overhead_expenses",
            Self::StockBasedCompensation => "stock_based_compensation",
            Self::CurrentIncomeTaxExpense => "current_income_tax_expense",
            Self::DeferredIncomeTaxExpense => "deferred_income_tax_expense",
            Self::NonControllingInterestIncome => "non_controlling_interest_income",
            Self::EquityMethodIncome => "equity_method_income",
            Self::CashInterestPaid => "cash_interest_paid",
        }
    }

    #[must_use]
    pub fn from_canonical_str(value: &str) -> Option<Self> {
        match value {
            "cash_assets" => Some(Self::CashAssets),
            "receivables" => Some(Self::Receivables),
            "inventories" => Some(Self::Inventories),
            "other_current_assets" => Some(Self::OtherCurrentAssets),
            "net_fixed_assets" => Some(Self::NetFixedAssets),
            "intangible_assets" => Some(Self::IntangibleAssets),
            "trade_and_accrued_current_liabilities" => {
                Some(Self::TradeAndAccruedCurrentLiabilities)
            }
            "short_term_debt" => Some(Self::ShortTermDebt),
            "long_term_debt" => Some(Self::LongTermDebt),
            "other_non_current_liabilities" => Some(Self::OtherNonCurrentLiabilities),
            "prior_equity_claims" => Some(Self::PriorEquityClaims),
            "common_book_equity" => Some(Self::CommonBookEquity),
            "outstanding_shares" => Some(Self::OutstandingShares),
            "revenue" => Some(Self::Revenue),
            "cash_operating_expenses" => Some(Self::CashOperatingExpenses),
            "depreciation_and_amortization_ppe" => Some(Self::DepreciationAndAmortizationPpe),
            "intangible_amortization" => Some(Self::IntangibleAmortization),
            "operating_income" => Some(Self::OperatingIncome),
            "fixed_interest_expense" => Some(Self::FixedInterestExpense),
            "lease_equivalent_charges" => Some(Self::LeaseEquivalentCharges),
            "income_tax_expense" => Some(Self::IncomeTaxExpense),
            "non_operating_cash_items" => Some(Self::NonOperatingCashItems),
            "net_income" => Some(Self::NetIncome),
            "operating_cash_flow" => Some(Self::OperatingCashFlow),
            "capital_expenditures" => Some(Self::CapitalExpenditures),
            "ppe_disposals_book_value" => Some(Self::PpeDisposalsBookValue),
            "intangible_additions" => Some(Self::IntangibleAdditions),
            "ppe_revaluations_and_impairments" => Some(Self::PpeRevaluationsAndImpairments),
            "intangible_impairments" => Some(Self::IntangibleImpairments),
            "preferred_dividends_paid" => Some(Self::PreferredDividendsPaid),
            "common_dividends_paid" => Some(Self::CommonDividendsPaid),
            "net_common_equity_issuance" => Some(Self::NetCommonEquityIssuance),
            "fx_cash_translation" => Some(Self::FxCashTranslation),
            "basic_weighted_average_shares" => Some(Self::BasicWeightedAverageShares),
            "diluted_weighted_average_shares" => Some(Self::DilutedWeightedAverageShares),
            "restricted_cash" => Some(Self::RestrictedCash),
            "cross_shareholdings_and_investments" => Some(Self::CrossShareholdingsAndInvestments),
            "equity_method_investments" => Some(Self::EquityMethodInvestments),
            "non_depreciable_land" => Some(Self::NonDepreciableLand),
            "lifo_reserve" => Some(Self::LifoReserve),
            "right_of_use_assets" => Some(Self::RightOfUseAssets),
            "deferred_revenue" => Some(Self::DeferredRevenue),
            "lease_liabilities" => Some(Self::LeaseLiabilities),
            "subsidiary_debt" => Some(Self::SubsidiaryDebt),
            "parent_debt" => Some(Self::ParentDebt),
            "underfunded_pension_liability" => Some(Self::UnderfundedPensionLiability),
            "non_controlling_interest" => Some(Self::NonControllingInterest),
            "cumulative_preferred_arrears" => Some(Self::CumulativePreferredArrears),
            "deferred_tax_assets" => Some(Self::DeferredTaxAssets),
            "deferred_tax_liabilities" => Some(Self::DeferredTaxLiabilities),
            "nol_carryforward" => Some(Self::NolCarryforward),
            "cost_of_goods_sold" => Some(Self::CostOfGoodsSold),
            "operating_overhead_expenses" => Some(Self::OperatingOverheadExpenses),
            "stock_based_compensation" => Some(Self::StockBasedCompensation),
            "current_income_tax_expense" => Some(Self::CurrentIncomeTaxExpense),
            "deferred_income_tax_expense" => Some(Self::DeferredIncomeTaxExpense),
            "non_controlling_interest_income" => Some(Self::NonControllingInterestIncome),
            "equity_method_income" => Some(Self::EquityMethodIncome),
            "cash_interest_paid" => Some(Self::CashInterestPaid),
            _ => None,
        }
    }

    #[must_use]
    pub fn from_analytical_metric_id(id: &AnalyticalMetricId) -> Option<Self> {
        Self::from_canonical_str(id.as_str())
    }

    /// Construct the validated [`AnalyticalMetricId`] for this canonical metric.
    ///
    /// # Panics
    /// Never panics: every static canonical identifier satisfies
    /// [`AnalyticalMetricId::new`] (verified by unit test).
    #[must_use]
    pub fn analytical_metric_id(self) -> AnalyticalMetricId {
        AnalyticalMetricId::new(self.as_str()).expect("canonical metric identifier is valid")
    }

    /// Whether this metric belongs to the version-one 35-metric baseline
    /// ([`Self::V1_ALL`]).
    #[must_use]
    pub const fn is_v1(self) -> bool {
        matches!(
            self,
            Self::CashAssets
                | Self::Receivables
                | Self::Inventories
                | Self::OtherCurrentAssets
                | Self::NetFixedAssets
                | Self::IntangibleAssets
                | Self::TradeAndAccruedCurrentLiabilities
                | Self::ShortTermDebt
                | Self::LongTermDebt
                | Self::OtherNonCurrentLiabilities
                | Self::PriorEquityClaims
                | Self::CommonBookEquity
                | Self::OutstandingShares
                | Self::Revenue
                | Self::CashOperatingExpenses
                | Self::DepreciationAndAmortizationPpe
                | Self::IntangibleAmortization
                | Self::OperatingIncome
                | Self::FixedInterestExpense
                | Self::LeaseEquivalentCharges
                | Self::IncomeTaxExpense
                | Self::NonOperatingCashItems
                | Self::NetIncome
                | Self::OperatingCashFlow
                | Self::CapitalExpenditures
                | Self::PpeDisposalsBookValue
                | Self::IntangibleAdditions
                | Self::PpeRevaluationsAndImpairments
                | Self::IntangibleImpairments
                | Self::PreferredDividendsPaid
                | Self::CommonDividendsPaid
                | Self::NetCommonEquityIssuance
                | Self::FxCashTranslation
                | Self::BasicWeightedAverageShares
                | Self::DilutedWeightedAverageShares
        )
    }

    #[must_use]
    pub const fn temporal_shape(self) -> MetricTemporalShape {
        match self {
            Self::CashAssets
            | Self::Receivables
            | Self::Inventories
            | Self::OtherCurrentAssets
            | Self::NetFixedAssets
            | Self::IntangibleAssets
            | Self::TradeAndAccruedCurrentLiabilities
            | Self::ShortTermDebt
            | Self::LongTermDebt
            | Self::OtherNonCurrentLiabilities
            | Self::PriorEquityClaims
            | Self::CommonBookEquity
            | Self::OutstandingShares
            | Self::RestrictedCash
            | Self::CrossShareholdingsAndInvestments
            | Self::EquityMethodInvestments
            | Self::NonDepreciableLand
            | Self::LifoReserve
            | Self::RightOfUseAssets
            | Self::DeferredRevenue
            | Self::LeaseLiabilities
            | Self::SubsidiaryDebt
            | Self::ParentDebt
            | Self::UnderfundedPensionLiability
            | Self::NonControllingInterest
            | Self::CumulativePreferredArrears
            | Self::DeferredTaxAssets
            | Self::DeferredTaxLiabilities
            | Self::NolCarryforward => MetricTemporalShape::Instant,
            Self::Revenue
            | Self::CashOperatingExpenses
            | Self::DepreciationAndAmortizationPpe
            | Self::IntangibleAmortization
            | Self::OperatingIncome
            | Self::FixedInterestExpense
            | Self::LeaseEquivalentCharges
            | Self::IncomeTaxExpense
            | Self::NonOperatingCashItems
            | Self::NetIncome
            | Self::OperatingCashFlow
            | Self::CapitalExpenditures
            | Self::PpeDisposalsBookValue
            | Self::IntangibleAdditions
            | Self::PpeRevaluationsAndImpairments
            | Self::IntangibleImpairments
            | Self::PreferredDividendsPaid
            | Self::CommonDividendsPaid
            | Self::NetCommonEquityIssuance
            | Self::FxCashTranslation
            | Self::BasicWeightedAverageShares
            | Self::DilutedWeightedAverageShares
            | Self::CostOfGoodsSold
            | Self::OperatingOverheadExpenses
            | Self::StockBasedCompensation
            | Self::CurrentIncomeTaxExpense
            | Self::DeferredIncomeTaxExpense
            | Self::NonControllingInterestIncome
            | Self::EquityMethodIncome
            | Self::CashInterestPaid => MetricTemporalShape::Duration,
        }
    }

    #[must_use]
    pub const fn unit_family(self) -> CanonicalUnitFamily {
        match self {
            Self::OutstandingShares
            | Self::BasicWeightedAverageShares
            | Self::DilutedWeightedAverageShares => {
                CanonicalUnitFamily::NonMonetary(NonMonetaryUnitFamily::Shares)
            }
            _ => CanonicalUnitFamily::Monetary(MonetaryUnitFamily::Amount),
        }
    }

    #[must_use]
    pub const fn requires_non_negative(self) -> bool {
        !matches!(
            self,
            Self::CommonBookEquity
                | Self::OperatingIncome
                | Self::IncomeTaxExpense
                | Self::NonOperatingCashItems
                | Self::NetIncome
                | Self::OperatingCashFlow
                | Self::PpeRevaluationsAndImpairments
                | Self::NetCommonEquityIssuance
                | Self::FxCashTranslation
                | Self::CurrentIncomeTaxExpense
                | Self::DeferredIncomeTaxExpense
                | Self::NonControllingInterestIncome
                | Self::EquityMethodIncome
        )
    }
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeSet;

    use super::*;

    #[test]
    fn canonical_metrics_round_trip_and_produce_unique_valid_ids() {
        let mut seen = BTreeSet::new();
        for &metric in CanonicalFundamentalMetric::ALL {
            let id = metric.analytical_metric_id();
            assert_eq!(id.as_str(), metric.as_str());
            assert_eq!(
                CanonicalFundamentalMetric::from_analytical_metric_id(&id),
                Some(metric)
            );
            assert!(seen.insert(metric.as_str()));
        }
        assert_eq!(seen.len(), CanonicalFundamentalMetric::ALL.len());
    }

    #[test]
    fn canonical_metric_wire_names_are_pinned() {
        const EXPECTED_WIRE_NAMES: &[&str] = &[
            "cash_assets",
            "receivables",
            "inventories",
            "other_current_assets",
            "net_fixed_assets",
            "intangible_assets",
            "trade_and_accrued_current_liabilities",
            "short_term_debt",
            "long_term_debt",
            "other_non_current_liabilities",
            "prior_equity_claims",
            "common_book_equity",
            "outstanding_shares",
            "revenue",
            "cash_operating_expenses",
            "depreciation_and_amortization_ppe",
            "intangible_amortization",
            "operating_income",
            "fixed_interest_expense",
            "lease_equivalent_charges",
            "income_tax_expense",
            "non_operating_cash_items",
            "net_income",
            "operating_cash_flow",
            "capital_expenditures",
            "ppe_disposals_book_value",
            "intangible_additions",
            "ppe_revaluations_and_impairments",
            "intangible_impairments",
            "preferred_dividends_paid",
            "common_dividends_paid",
            "net_common_equity_issuance",
            "fx_cash_translation",
            "basic_weighted_average_shares",
            "diluted_weighted_average_shares",
            "restricted_cash",
            "cross_shareholdings_and_investments",
            "equity_method_investments",
            "non_depreciable_land",
            "lifo_reserve",
            "right_of_use_assets",
            "deferred_revenue",
            "lease_liabilities",
            "subsidiary_debt",
            "parent_debt",
            "underfunded_pension_liability",
            "non_controlling_interest",
            "cumulative_preferred_arrears",
            "deferred_tax_assets",
            "deferred_tax_liabilities",
            "nol_carryforward",
            "cost_of_goods_sold",
            "operating_overhead_expenses",
            "stock_based_compensation",
            "current_income_tax_expense",
            "deferred_income_tax_expense",
            "non_controlling_interest_income",
            "equity_method_income",
            "cash_interest_paid",
        ];
        let actual_wire_names: Vec<&str> = CanonicalFundamentalMetric::ALL
            .iter()
            .map(|metric| metric.as_str())
            .collect();
        assert_eq!(actual_wire_names.as_slice(), EXPECTED_WIRE_NAMES);
    }

    #[test]
    fn canonical_metric_metadata_and_serde_round_trip() {
        let instants = [
            CanonicalFundamentalMetric::CashAssets,
            CanonicalFundamentalMetric::Receivables,
            CanonicalFundamentalMetric::Inventories,
            CanonicalFundamentalMetric::OtherCurrentAssets,
            CanonicalFundamentalMetric::NetFixedAssets,
            CanonicalFundamentalMetric::IntangibleAssets,
            CanonicalFundamentalMetric::TradeAndAccruedCurrentLiabilities,
            CanonicalFundamentalMetric::ShortTermDebt,
            CanonicalFundamentalMetric::LongTermDebt,
            CanonicalFundamentalMetric::OtherNonCurrentLiabilities,
            CanonicalFundamentalMetric::PriorEquityClaims,
            CanonicalFundamentalMetric::CommonBookEquity,
            CanonicalFundamentalMetric::OutstandingShares,
            CanonicalFundamentalMetric::RestrictedCash,
            CanonicalFundamentalMetric::CrossShareholdingsAndInvestments,
            CanonicalFundamentalMetric::EquityMethodInvestments,
            CanonicalFundamentalMetric::NonDepreciableLand,
            CanonicalFundamentalMetric::LifoReserve,
            CanonicalFundamentalMetric::RightOfUseAssets,
            CanonicalFundamentalMetric::DeferredRevenue,
            CanonicalFundamentalMetric::LeaseLiabilities,
            CanonicalFundamentalMetric::SubsidiaryDebt,
            CanonicalFundamentalMetric::ParentDebt,
            CanonicalFundamentalMetric::UnderfundedPensionLiability,
            CanonicalFundamentalMetric::NonControllingInterest,
            CanonicalFundamentalMetric::CumulativePreferredArrears,
            CanonicalFundamentalMetric::DeferredTaxAssets,
            CanonicalFundamentalMetric::DeferredTaxLiabilities,
            CanonicalFundamentalMetric::NolCarryforward,
        ];
        let signed = [
            CanonicalFundamentalMetric::CommonBookEquity,
            CanonicalFundamentalMetric::OperatingIncome,
            CanonicalFundamentalMetric::IncomeTaxExpense,
            CanonicalFundamentalMetric::NonOperatingCashItems,
            CanonicalFundamentalMetric::NetIncome,
            CanonicalFundamentalMetric::OperatingCashFlow,
            CanonicalFundamentalMetric::PpeRevaluationsAndImpairments,
            CanonicalFundamentalMetric::NetCommonEquityIssuance,
            CanonicalFundamentalMetric::FxCashTranslation,
            CanonicalFundamentalMetric::CurrentIncomeTaxExpense,
            CanonicalFundamentalMetric::DeferredIncomeTaxExpense,
            CanonicalFundamentalMetric::NonControllingInterestIncome,
            CanonicalFundamentalMetric::EquityMethodIncome,
        ];
        let share_metrics = [
            CanonicalFundamentalMetric::OutstandingShares,
            CanonicalFundamentalMetric::BasicWeightedAverageShares,
            CanonicalFundamentalMetric::DilutedWeightedAverageShares,
        ];

        for &metric in CanonicalFundamentalMetric::ALL {
            let expected_shape = if instants.contains(&metric) {
                MetricTemporalShape::Instant
            } else {
                MetricTemporalShape::Duration
            };
            assert_eq!(metric.temporal_shape(), expected_shape, "{metric:?}");

            let expected_unit = if share_metrics.contains(&metric) {
                CanonicalUnitFamily::NonMonetary(NonMonetaryUnitFamily::Shares)
            } else {
                CanonicalUnitFamily::Monetary(MonetaryUnitFamily::Amount)
            };
            assert_eq!(metric.unit_family(), expected_unit, "{metric:?}");
            assert_eq!(
                metric.requires_non_negative(),
                !signed.contains(&metric),
                "{metric:?}"
            );

            let serialized = serde_json::to_string(&metric).unwrap();
            assert_eq!(serialized, format!("\"{}\"", metric.as_str()));
            let round_tripped: CanonicalFundamentalMetric =
                serde_json::from_str(&serialized).unwrap();
            assert_eq!(round_tripped, metric);
        }
    }
}
