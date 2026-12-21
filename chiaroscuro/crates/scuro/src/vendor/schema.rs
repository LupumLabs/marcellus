use serde::{Deserialize, Deserializer, Serialize};

use super::{
    InvalidVendorText, MAX_TEXT_BYTES, NonEmptyText, VendorDatasetId, VendorEntityKey, VendorId,
    VendorMetricId, VendorPeriodId, deserialize_metric_label, deserialize_source_section,
};
use crate::{CivilDate, KnowledgeTime};

/// Source-scoped identity and observation time for one vendor dataset.
///
/// The entity key is meaningful only inside `vendor`; it is not a cross-vendor
/// firm identity. `observed_at` is when the service observed the dataset, not a
/// claim about filing acceptance or first public availability.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct VendorSource {
    vendor: VendorId,
    entity: VendorEntityKey,
    dataset: VendorDatasetId,
    observed_at: KnowledgeTime,
}

impl VendorSource {
    #[must_use]
    pub const fn new(
        vendor: VendorId,
        entity: VendorEntityKey,
        dataset: VendorDatasetId,
        observed_at: KnowledgeTime,
    ) -> Self {
        Self {
            vendor,
            entity,
            dataset,
            observed_at,
        }
    }

    #[must_use]
    pub const fn vendor(&self) -> &VendorId {
        &self.vendor
    }

    #[must_use]
    pub const fn entity(&self) -> &VendorEntityKey {
        &self.entity
    }

    #[must_use]
    pub const fn dataset(&self) -> &VendorDatasetId {
        &self.dataset
    }

    #[must_use]
    pub const fn observed_at(&self) -> KnowledgeTime {
        self.observed_at
    }
}

/// A supported vendor statement family.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum VendorStatementKind {
    IncomeStatement,
    CashFlowStatement,
    BalanceSheet,
    Ratios,
    Segments,
}

/// The cadence of dated periods in one vendor statement.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum VendorPeriodicity {
    Annual,
    Quarterly,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum IncomeStatementSection {
    Primary,
    SupplementaryData,
    PriceFactors,
    AdditionalMetrics,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum CashFlowStatementSection {
    OperatingActivities,
    InvestingActivities,
    FinancingActivities,
    CashReconciliation,
    SupplementaryData,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum BalanceSheetSection {
    CurrentAssets,
    NonCurrentAssets,
    CurrentLiabilities,
    NonCurrentLiabilities,
    Equity,
    BalanceTotal,
    SupplementaryData,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum RatiosSection {
    ReturnRatios,
    MarginAnalysis,
    AssetTurnover,
    ShortTermLiquidity,
    LongTermSolvency,
    ValuationMetrics,
    PerShareMetrics,
    TrailingValuationMetrics,
    ForwardValuationMetrics,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum SegmentsSection {
    BusinessRevenue,
    BusinessOperatingIncome,
    GeographicRevenue,
    GeographicNonCurrentAssets,
}

/// A statement-family-scoped analytical section.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(tag = "statement", content = "section", rename_all = "snake_case")]
pub enum VendorStatementSection {
    IncomeStatement(IncomeStatementSection),
    CashFlowStatement(CashFlowStatementSection),
    BalanceSheet(BalanceSheetSection),
    Ratios(RatiosSection),
    Segments(SegmentsSection),
}

impl VendorStatementSection {
    #[must_use]
    pub const fn statement_kind(self) -> VendorStatementKind {
        match self {
            Self::IncomeStatement(_) => VendorStatementKind::IncomeStatement,
            Self::CashFlowStatement(_) => VendorStatementKind::CashFlowStatement,
            Self::BalanceSheet(_) => VendorStatementKind::BalanceSheet,
            Self::Ratios(_) => VendorStatementKind::Ratios,
            Self::Segments(_) => VendorStatementKind::Segments,
        }
    }
}

/// The semantic value family assigned by the vendor adapter.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum VendorValueKind {
    Amount,
    Count,
    DurationDays,
    Multiple,
    Percentage,
    PerShare,
    ShareCount,
    Price,
}

/// A derived metric's relationship to its primary owner.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum VendorDerivedStatistic {
    YearOverYearChange,
    Margin,
    DerivedPercentage,
}

/// Whether a metric is primary or derived from an earlier primary metric.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum VendorMetricRole {
    Primary {
        value_kind: VendorValueKind,
    },
    Derived {
        statistic: VendorDerivedStatistic,
        owner_metric: VendorMetricId,
    },
}

impl VendorMetricRole {
    #[must_use]
    pub const fn value_kind(&self) -> VendorValueKind {
        match self {
            Self::Primary { value_kind } => *value_kind,
            Self::Derived { .. } => VendorValueKind::Percentage,
        }
    }
}

/// One vendor-classified statement metric.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize)]
pub struct VendorMetric {
    id: VendorMetricId,
    label: NonEmptyText<MAX_TEXT_BYTES>,
    source_section: NonEmptyText<MAX_TEXT_BYTES>,
    statement_section: VendorStatementSection,
    role: VendorMetricRole,
}

impl VendorMetric {
    /// Construct a primary metric.
    ///
    /// # Errors
    /// Returns [`InvalidVendorText`] when display text is empty or oversized.
    pub fn primary(
        id: VendorMetricId,
        label: &str,
        source_section: &str,
        statement_section: VendorStatementSection,
        value_kind: VendorValueKind,
    ) -> Result<Self, InvalidVendorText> {
        Self::new(
            id,
            label,
            source_section,
            statement_section,
            VendorMetricRole::Primary { value_kind },
        )
    }

    /// Construct a metric derived from an earlier primary metric.
    ///
    /// # Errors
    /// Returns [`InvalidVendorText`] when display text is empty or oversized.
    pub fn derived(
        id: VendorMetricId,
        label: &str,
        source_section: &str,
        statement_section: VendorStatementSection,
        statistic: VendorDerivedStatistic,
        owner_metric: VendorMetricId,
    ) -> Result<Self, InvalidVendorText> {
        Self::new(
            id,
            label,
            source_section,
            statement_section,
            VendorMetricRole::Derived {
                statistic,
                owner_metric,
            },
        )
    }

    fn new(
        id: VendorMetricId,
        label: &str,
        source_section: &str,
        statement_section: VendorStatementSection,
        role: VendorMetricRole,
    ) -> Result<Self, InvalidVendorText> {
        Ok(Self {
            id,
            label: NonEmptyText::new("metric label", label)?,
            source_section: NonEmptyText::new("source section", source_section)?,
            statement_section,
            role,
        })
    }

    #[must_use]
    pub const fn id(&self) -> &VendorMetricId {
        &self.id
    }

    #[must_use]
    pub fn label(&self) -> &str {
        self.label.as_str()
    }

    #[must_use]
    pub fn source_section(&self) -> &str {
        self.source_section.as_str()
    }

    #[must_use]
    pub const fn statement_section(&self) -> VendorStatementSection {
        self.statement_section
    }

    #[must_use]
    pub const fn role(&self) -> &VendorMetricRole {
        &self.role
    }

    #[must_use]
    pub const fn value_kind(&self) -> VendorValueKind {
        self.role.value_kind()
    }
}

impl<'de> Deserialize<'de> for VendorMetric {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        let repr = VendorMetricRepr::deserialize(deserializer)?;
        Ok(Self {
            id: repr.id,
            label: repr.label,
            source_section: repr.source_section,
            statement_section: repr.statement_section,
            role: repr.role,
        })
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct VendorMetricRepr {
    id: VendorMetricId,
    #[serde(deserialize_with = "deserialize_metric_label")]
    label: NonEmptyText<MAX_TEXT_BYTES>,
    #[serde(deserialize_with = "deserialize_source_section")]
    source_section: NonEmptyText<MAX_TEXT_BYTES>,
    statement_section: VendorStatementSection,
    role: VendorMetricRole,
}

/// The economic shape of one statement period.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum VendorPeriodKind {
    Annual { period_end: CivilDate },
    Quarterly { period_end: CivilDate },
    Ltm,
}

/// One bounded statement period with validated calendar shape.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize)]
pub struct VendorPeriod {
    id: VendorPeriodId,
    #[serde(flatten)]
    kind: VendorPeriodKind,
}

impl VendorPeriod {
    #[must_use]
    pub const fn annual(id: VendorPeriodId, period_end: CivilDate) -> Self {
        Self {
            id,
            kind: VendorPeriodKind::Annual { period_end },
        }
    }

    #[must_use]
    pub const fn quarterly(id: VendorPeriodId, period_end: CivilDate) -> Self {
        Self {
            id,
            kind: VendorPeriodKind::Quarterly { period_end },
        }
    }

    #[must_use]
    pub const fn ltm(id: VendorPeriodId) -> Self {
        Self {
            id,
            kind: VendorPeriodKind::Ltm,
        }
    }

    #[must_use]
    pub const fn id(&self) -> &VendorPeriodId {
        &self.id
    }

    #[must_use]
    pub const fn kind(&self) -> VendorPeriodKind {
        self.kind
    }

    #[must_use]
    pub const fn period_end(&self) -> Option<CivilDate> {
        match self.kind {
            VendorPeriodKind::Annual { period_end }
            | VendorPeriodKind::Quarterly { period_end } => Some(period_end),
            VendorPeriodKind::Ltm => None,
        }
    }
}

impl<'de> Deserialize<'de> for VendorPeriod {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        let repr = VendorPeriodRepr::deserialize(deserializer)?;
        match repr {
            VendorPeriodRepr::Annual { id, period_end } => Ok(Self::annual(id, period_end)),
            VendorPeriodRepr::Quarterly { id, period_end } => Ok(Self::quarterly(id, period_end)),
            VendorPeriodRepr::Ltm { id } => Ok(Self::ltm(id)),
        }
    }
}

#[derive(Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
enum VendorPeriodRepr {
    Annual {
        id: VendorPeriodId,
        period_end: CivilDate,
    },
    Quarterly {
        id: VendorPeriodId,
        period_end: CivilDate,
    },
    Ltm {
        id: VendorPeriodId,
    },
}
