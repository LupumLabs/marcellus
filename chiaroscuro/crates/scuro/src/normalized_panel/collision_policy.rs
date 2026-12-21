use std::collections::HashSet;
use std::fmt;
use std::mem;

use serde::de::{IgnoredAny, SeqAccess, Visitor};
use serde::{Deserialize, Deserializer, Serialize};

use crate::EconomicTimeCoordinate;

use super::NormalizedObservationCoordinate;

/// Deterministic operation authorized for one normalized-coordinate collision.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum PanelCollisionKind {
    /// Choose the first available source in the policy's ordered source list.
    Precedence,
    /// Sum the exact canonical-currency values of the complete source set.
    Sum,
}

/// One exact-source rule for a normalized-coordinate collision.
#[derive(Clone, PartialEq, Eq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct PanelCollisionPolicy {
    coordinate: NormalizedObservationCoordinate,
    kind: PanelCollisionKind,
    sources: Box<[EconomicTimeCoordinate]>,
    #[serde(skip)]
    retained_bytes: usize,
}

impl fmt::Debug for PanelCollisionPolicy {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_struct("PanelCollisionPolicy")
            .field("coordinate", &self.coordinate)
            .field("kind", &self.kind)
            .field("sources", &self.sources.len())
            .field("retained_bytes", &self.retained_bytes)
            .finish_non_exhaustive()
    }
}

impl PanelCollisionPolicy {
    pub const MAX_SOURCES: usize = 64;
    pub const MAX_RETAINED_BYTES: usize = 2 * 1_024 * 1_024;

    /// Construct an ordered source-precedence rule.
    ///
    /// # Errors
    /// Returns [`InvalidPanelCollisionPolicy`] unless at least two unique exact
    /// source coordinates fit within the rule bounds.
    pub fn precedence(
        coordinate: NormalizedObservationCoordinate,
        sources: impl IntoIterator<Item = EconomicTimeCoordinate>,
    ) -> Result<Self, InvalidPanelCollisionPolicy> {
        Self::try_new(coordinate, PanelCollisionKind::Precedence, sources)
    }

    /// Construct an exact-source sum rule.
    ///
    /// Source order is non-semantic and is canonicalized.
    ///
    /// # Errors
    /// Returns [`InvalidPanelCollisionPolicy`] unless at least two unique exact
    /// source coordinates fit within the rule bounds.
    pub fn sum(
        coordinate: NormalizedObservationCoordinate,
        sources: impl IntoIterator<Item = EconomicTimeCoordinate>,
    ) -> Result<Self, InvalidPanelCollisionPolicy> {
        Self::try_new(coordinate, PanelCollisionKind::Sum, sources)
    }

    fn try_new(
        coordinate: NormalizedObservationCoordinate,
        kind: PanelCollisionKind,
        sources: impl IntoIterator<Item = EconomicTimeCoordinate>,
    ) -> Result<Self, InvalidPanelCollisionPolicy> {
        let sources = sources.into_iter();
        let mut retained_bytes = mem::size_of::<Self>()
            .checked_add(coordinate.retained_bytes())
            .ok_or(InvalidPanelCollisionPolicy::TooManyBytes {
                maximum: Self::MAX_RETAINED_BYTES,
            })?;
        let mut collected = Vec::with_capacity(sources.size_hint().0.min(Self::MAX_SOURCES));
        let mut unique = HashSet::with_capacity(collected.capacity());
        for source in sources {
            if collected.len() == Self::MAX_SOURCES {
                return Err(InvalidPanelCollisionPolicy::TooManySources {
                    maximum: Self::MAX_SOURCES,
                });
            }
            retained_bytes = retained_bytes
                .checked_add(source.retained_bytes())
                .filter(|bytes| *bytes <= Self::MAX_RETAINED_BYTES)
                .ok_or(InvalidPanelCollisionPolicy::TooManyBytes {
                    maximum: Self::MAX_RETAINED_BYTES,
                })?;
            if !unique.insert(source.clone()) {
                return Err(InvalidPanelCollisionPolicy::DuplicateSource {
                    exact_source: source,
                });
            }
            collected.push(source);
        }
        if collected.len() < 2 {
            return Err(InvalidPanelCollisionPolicy::TooFewSources);
        }
        if kind == PanelCollisionKind::Sum {
            collected.sort_unstable();
        }
        Ok(Self {
            coordinate,
            kind,
            sources: collected.into_boxed_slice(),
            retained_bytes,
        })
    }

    #[must_use]
    pub const fn coordinate(&self) -> &NormalizedObservationCoordinate {
        &self.coordinate
    }

    #[must_use]
    pub const fn kind(&self) -> PanelCollisionKind {
        self.kind
    }

    pub fn sources(&self) -> std::slice::Iter<'_, EconomicTimeCoordinate> {
        self.sources.iter()
    }

    #[must_use]
    pub const fn retained_bytes(&self) -> usize {
        self.retained_bytes
    }
}

impl<'de> Deserialize<'de> for PanelCollisionPolicy {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        let repr = PanelCollisionPolicyRepr::deserialize(deserializer)?;
        Self::try_new(repr.coordinate, repr.kind, repr.sources.0).map_err(serde::de::Error::custom)
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct PanelCollisionPolicyRepr {
    coordinate: NormalizedObservationCoordinate,
    kind: PanelCollisionKind,
    sources: BoundedCollisionSources,
}

struct BoundedCollisionSources(Vec<EconomicTimeCoordinate>);

impl<'de> Deserialize<'de> for BoundedCollisionSources {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        deserializer.deserialize_seq(BoundedCollisionSourcesVisitor)
    }
}

struct BoundedCollisionSourcesVisitor;

impl<'de> Visitor<'de> for BoundedCollisionSourcesVisitor {
    type Value = BoundedCollisionSources;

    fn expecting(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            formatter,
            "at most {} exact source coordinates",
            PanelCollisionPolicy::MAX_SOURCES
        )
    }

    fn visit_seq<A>(self, mut sequence: A) -> Result<Self::Value, A::Error>
    where
        A: SeqAccess<'de>,
    {
        let mut sources = Vec::with_capacity(
            sequence
                .size_hint()
                .unwrap_or_default()
                .min(PanelCollisionPolicy::MAX_SOURCES),
        );
        while sources.len() < PanelCollisionPolicy::MAX_SOURCES {
            let Some(source) = sequence.next_element()? else {
                return Ok(BoundedCollisionSources(sources));
            };
            sources.push(source);
        }
        if sequence.next_element::<IgnoredAny>()?.is_some() {
            return Err(serde::de::Error::custom(format_args!(
                "collision source sequence exceeds its {}-source capacity",
                PanelCollisionPolicy::MAX_SOURCES
            )));
        }
        Ok(BoundedCollisionSources(sources))
    }
}

/// Why one exact-source collision rule could not be represented.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum InvalidPanelCollisionPolicy {
    #[error("panel collision policy requires at least two exact source coordinates")]
    TooFewSources,
    #[error("panel collision policy exceeds its {maximum}-source capacity")]
    TooManySources { maximum: usize },
    #[error("panel collision policy repeats exact source coordinate {exact_source:?}")]
    DuplicateSource {
        exact_source: EconomicTimeCoordinate,
    },
    #[error("panel collision policy exceeds its {maximum}-byte retained payload capacity")]
    TooManyBytes { maximum: usize },
}

/// Canonical bounded collision rules for one normalization profile.
#[derive(Clone, PartialEq, Eq, Serialize)]
#[serde(transparent)]
pub struct PanelCollisionPolicies {
    entries: Box<[PanelCollisionPolicy]>,
    #[serde(skip)]
    retained_bytes: usize,
}

impl fmt::Debug for PanelCollisionPolicies {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_struct("PanelCollisionPolicies")
            .field("entries", &self.entries.len())
            .field("retained_bytes", &self.retained_bytes)
            .finish_non_exhaustive()
    }
}

impl PanelCollisionPolicies {
    pub const MAX_ENTRIES: usize = 65_536;
    pub const MAX_RETAINED_BYTES: usize = 128 * 1_024 * 1_024;

    /// Validate and canonicalize collision rules by normalized coordinate.
    ///
    /// An empty registry is valid and means every collision fails closed.
    ///
    /// # Errors
    /// Returns [`InvalidPanelCollisionPolicies`] for count, byte, or duplicate
    /// coordinate violations.
    pub fn try_new(
        entries: impl IntoIterator<Item = PanelCollisionPolicy>,
    ) -> Result<Self, InvalidPanelCollisionPolicies> {
        let entries = entries.into_iter();
        let mut retained_bytes = mem::size_of::<Self>();
        let mut collected = Vec::with_capacity(entries.size_hint().0.min(Self::MAX_ENTRIES));
        for entry in entries {
            if collected.len() == Self::MAX_ENTRIES {
                return Err(InvalidPanelCollisionPolicies::TooManyEntries {
                    maximum: Self::MAX_ENTRIES,
                });
            }
            retained_bytes = retained_bytes
                .checked_add(entry.retained_bytes())
                .filter(|bytes| *bytes <= Self::MAX_RETAINED_BYTES)
                .ok_or(InvalidPanelCollisionPolicies::TooManyBytes {
                    maximum: Self::MAX_RETAINED_BYTES,
                })?;
            collected.push(entry);
        }
        collected.sort_unstable_by(|left, right| left.coordinate.cmp(&right.coordinate));
        if let Some(duplicate) = collected
            .windows(2)
            .find(|pair| pair[0].coordinate == pair[1].coordinate)
        {
            return Err(InvalidPanelCollisionPolicies::DuplicateCoordinate {
                coordinate: duplicate[0].coordinate.clone(),
            });
        }
        Ok(Self {
            entries: collected.into_boxed_slice(),
            retained_bytes,
        })
    }

    pub fn entries(&self) -> std::slice::Iter<'_, PanelCollisionPolicy> {
        self.entries.iter()
    }

    pub(crate) fn policy_for(
        &self,
        coordinate: &NormalizedObservationCoordinate,
    ) -> Option<&PanelCollisionPolicy> {
        self.entries
            .binary_search_by(|entry| entry.coordinate.cmp(coordinate))
            .ok()
            .map(|index| &self.entries[index])
    }

    #[must_use]
    pub const fn retained_bytes(&self) -> usize {
        self.retained_bytes
    }
}

impl Default for PanelCollisionPolicies {
    fn default() -> Self {
        Self {
            entries: Box::new([]),
            retained_bytes: mem::size_of::<Self>(),
        }
    }
}

impl<'de> Deserialize<'de> for PanelCollisionPolicies {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        let entries = BoundedCollisionPolicies::deserialize(deserializer)?;
        Self::try_new(entries.0).map_err(serde::de::Error::custom)
    }
}

pub(super) struct BoundedCollisionPolicies(Vec<PanelCollisionPolicy>);

impl<'de> Deserialize<'de> for BoundedCollisionPolicies {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        deserializer.deserialize_seq(BoundedCollisionPoliciesVisitor {
            maximum_retained_bytes: PanelCollisionPolicies::MAX_RETAINED_BYTES,
        })
    }
}

pub(super) struct BoundedCollisionPoliciesVisitor {
    pub(super) maximum_retained_bytes: usize,
}

impl<'de> Visitor<'de> for BoundedCollisionPoliciesVisitor {
    type Value = BoundedCollisionPolicies;

    fn expecting(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            formatter,
            "at most {} panel collision policies",
            PanelCollisionPolicies::MAX_ENTRIES
        )
    }

    fn visit_seq<A>(self, mut sequence: A) -> Result<Self::Value, A::Error>
    where
        A: SeqAccess<'de>,
    {
        let mut entries = Vec::with_capacity(
            sequence
                .size_hint()
                .unwrap_or_default()
                .min(PanelCollisionPolicies::MAX_ENTRIES),
        );
        let mut retained_bytes = mem::size_of::<PanelCollisionPolicies>();
        while entries.len() < PanelCollisionPolicies::MAX_ENTRIES {
            let Some(entry) = sequence.next_element::<PanelCollisionPolicy>()? else {
                return Ok(BoundedCollisionPolicies(entries));
            };
            retained_bytes = retained_bytes
                .checked_add(entry.retained_bytes())
                .filter(|bytes| *bytes <= self.maximum_retained_bytes)
                .ok_or_else(|| {
                    serde::de::Error::custom(format_args!(
                        "collision policy sequence exceeds its {}-byte retained payload capacity",
                        self.maximum_retained_bytes
                    ))
                })?;
            entries.push(entry);
        }
        if sequence.next_element::<IgnoredAny>()?.is_some() {
            return Err(serde::de::Error::custom(format_args!(
                "collision policy sequence exceeds its {}-entry capacity",
                PanelCollisionPolicies::MAX_ENTRIES
            )));
        }
        Ok(BoundedCollisionPolicies(entries))
    }
}

/// Why collision rules could not form one canonical bounded registry.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum InvalidPanelCollisionPolicies {
    #[error("panel collision policies exceed their {maximum}-entry capacity")]
    TooManyEntries { maximum: usize },
    #[error("panel collision policies exceed their {maximum}-byte retained payload capacity")]
    TooManyBytes { maximum: usize },
    #[error("panel collision policies repeat normalized coordinate {coordinate:?}")]
    DuplicateCoordinate {
        coordinate: NormalizedObservationCoordinate,
    },
}
