use std::collections::HashSet;
use std::fmt;
use std::mem;

use serde::{Deserialize, Deserializer, Serialize};

use crate::vendor_collection::BoundedVendorStatements;
use crate::{
    VendorDatasetId, VendorEntityKey, VendorId, VendorPeriodicity, VendorStatement,
    VendorStatementKind,
};

/// A deterministic set of source-faithful statements for one vendor entity.
///
/// Each statement retains its own dataset identity and observation time. This
/// aggregate establishes multi-view ownership before any cross-vendor entity,
/// metric, sign, or currency normalization.
#[derive(Clone, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct VendorFundamentals {
    statements: Box<[VendorStatement]>,
    #[serde(skip)]
    retained_bytes: usize,
}

impl fmt::Debug for VendorFundamentals {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_struct("VendorFundamentals")
            .field("vendor", self.vendor())
            .field("entity", self.entity())
            .field("statements", &self.statements.len())
            .field("retained_bytes", &self.retained_bytes)
            .finish_non_exhaustive()
    }
}

impl VendorFundamentals {
    pub const MAX_STATEMENTS: usize = 10;
    pub const MAX_RETAINED_BYTES: usize = 256 * 1_024 * 1_024;

    /// Validate and canonicalize statements for one vendor-scoped entity.
    ///
    /// At most one statement may occupy each statement-family and periodicity
    /// view. Statements are stored by family and then periodicity regardless of
    /// input order.
    ///
    /// # Errors
    /// Returns [`InvalidVendorFundamentals`] for empty, oversized, mixed-source,
    /// duplicate-dataset, or duplicate-view inputs.
    pub fn try_new(
        statements: impl IntoIterator<Item = VendorStatement>,
    ) -> Result<Self, InvalidVendorFundamentals> {
        Self::try_new_with_retained_limit(statements, Self::MAX_RETAINED_BYTES)
    }

    fn try_new_with_retained_limit(
        statements: impl IntoIterator<Item = VendorStatement>,
        maximum_retained_bytes: usize,
    ) -> Result<Self, InvalidVendorFundamentals> {
        let statements = statements.into_iter();
        let mut retained_bytes = mem::size_of::<Self>();
        let mut collected = Vec::with_capacity(statements.size_hint().0.min(Self::MAX_STATEMENTS));
        for statement in statements {
            if collected.len() == Self::MAX_STATEMENTS {
                return Err(InvalidVendorFundamentals::TooManyStatements {
                    maximum: Self::MAX_STATEMENTS,
                });
            }
            retained_bytes = retained_bytes
                .checked_add(statement.retained_bytes())
                .filter(|bytes| *bytes <= maximum_retained_bytes)
                .ok_or(InvalidVendorFundamentals::TooManyBytes {
                    maximum: maximum_retained_bytes,
                })?;
            collected.push(statement);
        }
        let Some(first) = collected.first() else {
            return Err(InvalidVendorFundamentals::Empty);
        };
        let vendor = first.source().vendor();
        let entity = first.source().entity();
        let mut datasets = HashSet::with_capacity(collected.len());
        let mut views = HashSet::with_capacity(collected.len());
        for statement in &collected {
            let dataset = statement.source().dataset();
            if statement.source().vendor() != vendor {
                return Err(InvalidVendorFundamentals::MixedVendor {
                    dataset: dataset.clone(),
                });
            }
            if statement.source().entity() != entity {
                return Err(InvalidVendorFundamentals::MixedEntity {
                    dataset: dataset.clone(),
                });
            }
            if !datasets.insert(dataset.clone()) {
                return Err(InvalidVendorFundamentals::DuplicateDataset {
                    dataset: dataset.clone(),
                });
            }
            if !views.insert((statement.kind(), statement.periodicity())) {
                return Err(InvalidVendorFundamentals::DuplicateView {
                    kind: statement.kind(),
                    periodicity: statement.periodicity(),
                });
            }
        }
        collected.sort_unstable_by_key(|statement| {
            vendor_view_order(statement.kind(), statement.periodicity())
        });

        Ok(Self {
            statements: collected.into_boxed_slice(),
            retained_bytes,
        })
    }

    #[must_use]
    pub fn vendor(&self) -> &VendorId {
        self.statements[0].source().vendor()
    }

    #[must_use]
    pub fn entity(&self) -> &VendorEntityKey {
        self.statements[0].source().entity()
    }

    pub fn statements(&self) -> std::slice::Iter<'_, VendorStatement> {
        self.statements.iter()
    }

    #[must_use]
    pub fn statement(
        &self,
        kind: VendorStatementKind,
        periodicity: VendorPeriodicity,
    ) -> Option<&VendorStatement> {
        let key = vendor_view_order(kind, periodicity);
        self.statements
            .binary_search_by_key(&key, |statement| {
                vendor_view_order(statement.kind(), statement.periodicity())
            })
            .ok()
            .map(|index| &self.statements[index])
    }

    #[must_use]
    pub const fn retained_bytes(&self) -> usize {
        self.retained_bytes
    }
}

impl<'de> Deserialize<'de> for VendorFundamentals {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        let repr = VendorFundamentalsRepr::deserialize(deserializer)?;
        Self::try_new(repr.statements.0).map_err(serde::de::Error::custom)
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct VendorFundamentalsRepr {
    statements: BoundedVendorStatements<
        { VendorFundamentals::MAX_STATEMENTS },
        { VendorFundamentals::MAX_RETAINED_BYTES },
    >,
}

pub(crate) const fn vendor_view_order(
    kind: VendorStatementKind,
    periodicity: VendorPeriodicity,
) -> (u8, u8) {
    let kind = match kind {
        VendorStatementKind::IncomeStatement => 0,
        VendorStatementKind::CashFlowStatement => 1,
        VendorStatementKind::BalanceSheet => 2,
        VendorStatementKind::Ratios => 3,
        VendorStatementKind::Segments => 4,
    };
    let periodicity = match periodicity {
        VendorPeriodicity::Annual => 0,
        VendorPeriodicity::Quarterly => 1,
    };
    (kind, periodicity)
}

/// Why statements could not form one vendor-scoped fundamentals aggregate.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum InvalidVendorFundamentals {
    #[error("vendor fundamentals requires at least one statement")]
    Empty,
    #[error("vendor fundamentals exceeds its {maximum}-statement capacity")]
    TooManyStatements { maximum: usize },
    #[error("vendor fundamentals exceeds its {maximum}-byte retained payload capacity")]
    TooManyBytes { maximum: usize },
    #[error("vendor dataset {dataset:?} belongs to another vendor")]
    MixedVendor { dataset: VendorDatasetId },
    #[error("vendor dataset {dataset:?} belongs to another vendor-scoped entity")]
    MixedEntity { dataset: VendorDatasetId },
    #[error("vendor fundamentals repeats dataset {dataset:?}")]
    DuplicateDataset { dataset: VendorDatasetId },
    #[error("vendor fundamentals repeats the {kind:?}/{periodicity:?} view")]
    DuplicateView {
        kind: VendorStatementKind,
        periodicity: VendorPeriodicity,
    },
}

#[cfg(test)]
mod tests;
