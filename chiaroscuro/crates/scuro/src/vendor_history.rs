use std::collections::{HashMap, HashSet};
use std::fmt;
use std::mem;

use serde::{Deserialize, Deserializer, Serialize};

use crate::vendor_collection::BoundedVendorStatements;
use crate::vendor_fundamentals::vendor_view_order;
use crate::{
    KnowledgeTime, VendorDatasetId, VendorEntityKey, VendorFundamentals, VendorId,
    VendorPeriodicity, VendorStatement, VendorStatementKind,
};

mod selection;

pub use selection::{VendorFundamentalsAt, VendorFundamentalsSelection};

/// Bounded source captures for one vendor-scoped entity across observation time.
///
/// Captures are canonicalized by statement view and `KnowledgeTime`. A history
/// retains revisions without choosing a synthetic shared clock or resolving
/// cross-vendor identity, metric, sign, or currency policy.
#[derive(Clone, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct VendorFundamentalsHistory {
    captures: Box<[VendorStatement]>,
    #[serde(skip)]
    retained_bytes: usize,
}

impl fmt::Debug for VendorFundamentalsHistory {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_struct("VendorFundamentalsHistory")
            .field("vendor", self.vendor())
            .field("entity", self.entity())
            .field("captures", &self.captures.len())
            .field("retained_bytes", &self.retained_bytes)
            .finish_non_exhaustive()
    }
}

impl VendorFundamentalsHistory {
    pub const MAX_CAPTURES: usize = 256;
    pub const MAX_RETAINED_BYTES: usize = 512 * 1_024 * 1_024;

    /// Validate and canonicalize a vendor-scoped capture history.
    ///
    /// Dataset identities are unique. A statement view may have many captures,
    /// but no two captures may claim the same observation instant because a
    /// latest-known selection could not resolve that tie without caller order.
    ///
    /// # Errors
    /// Returns [`InvalidVendorFundamentalsHistory`] for empty, oversized,
    /// mixed-source, duplicate, tied, or unselectable inputs.
    pub fn try_new(
        captures: impl IntoIterator<Item = VendorStatement>,
    ) -> Result<Self, InvalidVendorFundamentalsHistory> {
        Self::try_new_with_limits(
            captures,
            Self::MAX_RETAINED_BYTES,
            VendorFundamentals::MAX_RETAINED_BYTES,
        )
    }

    fn try_new_with_limits(
        captures: impl IntoIterator<Item = VendorStatement>,
        maximum_retained_bytes: usize,
        maximum_selection_bytes: usize,
    ) -> Result<Self, InvalidVendorFundamentalsHistory> {
        let captures = captures.into_iter();
        let mut retained_bytes = mem::size_of::<Self>();
        let mut collected = Vec::with_capacity(captures.size_hint().0.min(Self::MAX_CAPTURES));
        for capture in captures {
            if collected.len() == Self::MAX_CAPTURES {
                return Err(InvalidVendorFundamentalsHistory::TooManyCaptures {
                    maximum: Self::MAX_CAPTURES,
                });
            }
            retained_bytes = retained_bytes
                .checked_add(capture.retained_bytes())
                .filter(|bytes| *bytes <= maximum_retained_bytes)
                .ok_or(InvalidVendorFundamentalsHistory::TooManyBytes {
                    maximum: maximum_retained_bytes,
                })?;
            collected.push(capture);
        }
        let Some(first) = collected.first() else {
            return Err(InvalidVendorFundamentalsHistory::Empty);
        };
        let vendor = first.source().vendor();
        let entity = first.source().entity();
        let mut datasets = HashSet::with_capacity(collected.len());
        let mut coordinates = HashSet::with_capacity(collected.len());
        let mut maximum_view_bytes = HashMap::with_capacity(VendorFundamentals::MAX_STATEMENTS);
        for capture in &collected {
            let dataset = capture.source().dataset();
            if capture.source().vendor() != vendor {
                return Err(InvalidVendorFundamentalsHistory::MixedVendor {
                    dataset: dataset.clone(),
                });
            }
            if capture.source().entity() != entity {
                return Err(InvalidVendorFundamentalsHistory::MixedEntity {
                    dataset: dataset.clone(),
                });
            }
            if !datasets.insert(dataset.clone()) {
                return Err(InvalidVendorFundamentalsHistory::DuplicateDataset {
                    dataset: dataset.clone(),
                });
            }
            let coordinate = (
                capture.kind(),
                capture.periodicity(),
                capture.source().observed_at(),
            );
            if !coordinates.insert(coordinate) {
                return Err(InvalidVendorFundamentalsHistory::AmbiguousCapture {
                    kind: capture.kind(),
                    periodicity: capture.periodicity(),
                    observed_at: capture.source().observed_at(),
                });
            }
            maximum_view_bytes
                .entry((capture.kind(), capture.periodicity()))
                .and_modify(|maximum: &mut usize| {
                    *maximum = (*maximum).max(capture.retained_bytes());
                })
                .or_insert(capture.retained_bytes());
        }
        let maximum_selected_bytes = maximum_view_bytes
            .values()
            .try_fold(mem::size_of::<VendorFundamentals>(), |total, retained| {
                total.checked_add(*retained)
            });
        if maximum_selected_bytes.is_none_or(|bytes| bytes > maximum_selection_bytes) {
            return Err(InvalidVendorFundamentalsHistory::SelectionTooLarge {
                maximum: maximum_selection_bytes,
            });
        }
        collected.sort_unstable_by_key(capture_order);

        Ok(Self {
            captures: collected.into_boxed_slice(),
            retained_bytes,
        })
    }

    #[must_use]
    pub fn vendor(&self) -> &VendorId {
        self.captures[0].source().vendor()
    }

    #[must_use]
    pub fn entity(&self) -> &VendorEntityKey {
        self.captures[0].source().entity()
    }

    pub fn captures(&self) -> std::slice::Iter<'_, VendorStatement> {
        self.captures.iter()
    }

    #[must_use]
    pub const fn retained_bytes(&self) -> usize {
        self.retained_bytes
    }
}

impl<'de> Deserialize<'de> for VendorFundamentalsHistory {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        let repr = VendorFundamentalsHistoryRepr::deserialize(deserializer)?;
        Self::try_new(repr.captures.0).map_err(serde::de::Error::custom)
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct VendorFundamentalsHistoryRepr {
    captures: BoundedVendorStatements<
        { VendorFundamentalsHistory::MAX_CAPTURES },
        { VendorFundamentalsHistory::MAX_RETAINED_BYTES },
    >,
}

fn capture_order(capture: &VendorStatement) -> (u8, u8, KnowledgeTime) {
    let (kind, periodicity) = vendor_view_order(capture.kind(), capture.periodicity());
    (kind, periodicity, capture.source().observed_at())
}

/// Why source captures could not form a causally selectable vendor history.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum InvalidVendorFundamentalsHistory {
    #[error("vendor fundamentals history requires at least one capture")]
    Empty,
    #[error("vendor fundamentals history exceeds its {maximum}-capture capacity")]
    TooManyCaptures { maximum: usize },
    #[error("vendor fundamentals history exceeds its {maximum}-byte retained payload capacity")]
    TooManyBytes { maximum: usize },
    #[error("vendor dataset {dataset:?} belongs to another vendor")]
    MixedVendor { dataset: VendorDatasetId },
    #[error("vendor dataset {dataset:?} belongs to another vendor-scoped entity")]
    MixedEntity { dataset: VendorDatasetId },
    #[error("vendor fundamentals history repeats dataset {dataset:?}")]
    DuplicateDataset { dataset: VendorDatasetId },
    #[error(
        "vendor fundamentals history has tied {kind:?}/{periodicity:?} captures at {observed_at}"
    )]
    AmbiguousCapture {
        kind: VendorStatementKind,
        periodicity: VendorPeriodicity,
        observed_at: KnowledgeTime,
    },
    #[error("a vendor fundamentals selection exceeds its {maximum}-byte capacity")]
    SelectionTooLarge { maximum: usize },
}

#[cfg(test)]
mod tests;
