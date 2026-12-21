use std::fmt;

use serde::de::{Error as _, SeqAccess, Visitor};
use serde::{Deserialize, Deserializer, Serialize, Serializer};

use super::{DimensionAspect, DimensionId, DimensionValue};

/// The bounded set of taxonomy-defined dimensions actually reported on a fact.
///
/// Aspects are stored in dimension-name order, making equality and
/// serialization independent of source order. Each axis appears at most once.
/// Omitted axes stay omitted: taxonomy defaults are inferred only by a future
/// DTS-backed dimensional view and are never inserted into this reported set.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Default)]
pub struct ReportedDimensions(Box<[DimensionAspect]>);

impl ReportedDimensions {
    /// Maximum taxonomy-defined dimensions on one fact.
    pub const MAX_DIMENSIONS: usize = 128;

    /// Construct and canonicalize a reported dimension set.
    ///
    /// # Errors
    /// Returns [`InvalidReportedDimensions`] when more than
    /// [`Self::MAX_DIMENSIONS`] aspects are supplied or an axis appears more
    /// than once.
    pub fn try_from_aspects(
        aspects: impl IntoIterator<Item = DimensionAspect>,
    ) -> Result<Self, InvalidReportedDimensions> {
        let aspects = aspects.into_iter();
        let capacity = aspects.size_hint().0.min(Self::MAX_DIMENSIONS);
        let mut canonical = Vec::with_capacity(capacity);
        for aspect in aspects {
            if canonical.len() == Self::MAX_DIMENSIONS {
                return Err(InvalidReportedDimensions::TooManyDimensions {
                    maximum: Self::MAX_DIMENSIONS,
                });
            }
            canonical.push(aspect);
        }
        canonical.sort_unstable_by(|left, right| left.dimension().cmp(right.dimension()));
        if let Some(pair) = canonical
            .windows(2)
            .find(|pair| pair[0].dimension() == pair[1].dimension())
        {
            return Err(InvalidReportedDimensions::DuplicateDimension {
                dimension: pair[0].dimension().clone(),
            });
        }
        Ok(Self(canonical.into_boxed_slice()))
    }

    #[must_use]
    pub fn len(&self) -> usize {
        self.0.len()
    }

    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    pub fn iter(&self) -> std::slice::Iter<'_, DimensionAspect> {
        self.0.iter()
    }

    #[must_use]
    pub fn get(&self, dimension: &DimensionId) -> Option<&DimensionValue> {
        self.0
            .binary_search_by(|aspect| aspect.dimension().cmp(dimension))
            .ok()
            .map(|index| self.0[index].value())
    }
}

impl<'a> IntoIterator for &'a ReportedDimensions {
    type Item = &'a DimensionAspect;
    type IntoIter = std::slice::Iter<'a, DimensionAspect>;

    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

/// Why a reported dimension set could not be represented.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum InvalidReportedDimensions {
    #[error("reported dimension set exceeds its {maximum}-axis capacity")]
    TooManyDimensions { maximum: usize },
    #[error("reported dimension {dimension} appears more than once")]
    DuplicateDimension { dimension: DimensionId },
}

impl Serialize for ReportedDimensions {
    fn serialize<S>(&self, serializer: S) -> Result<S::Ok, S::Error>
    where
        S: Serializer,
    {
        self.0.serialize(serializer)
    }
}

impl<'de> Deserialize<'de> for ReportedDimensions {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        let aspects = deserializer.deserialize_seq(BoundedAspectsVisitor)?;
        Self::try_from_aspects(aspects).map_err(serde::de::Error::custom)
    }
}

struct BoundedAspectsVisitor;

impl<'de> Visitor<'de> for BoundedAspectsVisitor {
    type Value = Vec<DimensionAspect>;

    fn expecting(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            formatter,
            "at most {} taxonomy-defined dimensions",
            ReportedDimensions::MAX_DIMENSIONS
        )
    }

    fn visit_seq<A>(self, mut sequence: A) -> Result<Self::Value, A::Error>
    where
        A: SeqAccess<'de>,
    {
        let maximum = ReportedDimensions::MAX_DIMENSIONS;
        let capacity = sequence.size_hint().unwrap_or(0).min(maximum);
        let mut aspects = Vec::with_capacity(capacity);
        while let Some(aspect) = sequence.next_element()? {
            if aspects.len() == maximum {
                return Err(A::Error::custom(format_args!(
                    "reported dimension set exceeds {maximum} axes"
                )));
            }
            aspects.push(aspect);
        }
        Ok(aspects)
    }
}
