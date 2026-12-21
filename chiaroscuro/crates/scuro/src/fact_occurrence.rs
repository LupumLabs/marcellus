use std::borrow::Cow;
use std::fmt;
use std::str::FromStr;

use serde::{Deserialize, Deserializer, Serialize, Serializer};

use crate::expanded_name::{NcNameViolation, validate_ncname};
use crate::source::SourcePackageId;

/// The identity of one fact occurrence within an immutable filing.
///
/// OIM fact IDs are report-unique XML `NCName` values but are not semantic fact
/// dimensions. Duplicate facts therefore retain different occurrence IDs even
/// when every semantic coordinate and value agrees. This value is not globally
/// unique; durable identity will pair it with filing provenance.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct FactOccurrenceId(Box<str>);

impl FactOccurrenceId {
    /// Maximum semantic occurrence-ID length retained from a filing.
    pub const MAX_BYTES: usize = 256;

    /// Construct a bounded per-filing occurrence ID.
    ///
    /// Uniqueness is enforced by the future filing-fact collection, where all
    /// sibling occurrences are available. Parsers generate an OIM-compatible
    /// ID when the source syntax does not supply one.
    ///
    /// # Errors
    /// Returns [`InvalidFactOccurrenceId`] unless `value` is a non-empty,
    /// bounded XML `NCName`.
    pub fn new(value: &str) -> Result<Self, InvalidFactOccurrenceId> {
        if value.len() > Self::MAX_BYTES {
            return Err(InvalidFactOccurrenceId::TooLong {
                length: value.len(),
                maximum: Self::MAX_BYTES,
            });
        }
        match validate_ncname(value) {
            Ok(()) => Ok(Self(value.into())),
            Err(NcNameViolation::Empty) => Err(InvalidFactOccurrenceId::Empty),
            Err(NcNameViolation::InvalidStart) => Err(InvalidFactOccurrenceId::InvalidStart),
            Err(NcNameViolation::InvalidCharacter { index }) => {
                Err(InvalidFactOccurrenceId::InvalidCharacter { index })
            }
        }
    }

    #[must_use]
    pub fn as_str(&self) -> &str {
        &self.0
    }
}

impl fmt::Display for FactOccurrenceId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// The durable identity of one report-local fact occurrence.
///
/// Occurrence text is unique only within one immutable filing package. This
/// pair remains unambiguous when temporal views select facts across original,
/// amended, and later comparative filings.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
pub struct FilingFactId {
    package: SourcePackageId,
    occurrence: FactOccurrenceId,
}

impl FilingFactId {
    #[must_use]
    pub const fn new(package: SourcePackageId, occurrence: FactOccurrenceId) -> Self {
        Self {
            package,
            occurrence,
        }
    }

    #[must_use]
    pub const fn package(&self) -> SourcePackageId {
        self.package
    }

    #[must_use]
    pub const fn occurrence(&self) -> &FactOccurrenceId {
        &self.occurrence
    }
}

impl FromStr for FactOccurrenceId {
    type Err = InvalidFactOccurrenceId;

    fn from_str(value: &str) -> Result<Self, Self::Err> {
        Self::new(value)
    }
}

impl Serialize for FactOccurrenceId {
    fn serialize<S>(&self, serializer: S) -> Result<S::Ok, S::Error>
    where
        S: Serializer,
    {
        serializer.serialize_str(self.as_str())
    }
}

impl<'de> Deserialize<'de> for FactOccurrenceId {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        let value = Cow::<'de, str>::deserialize(deserializer)?;
        Self::new(&value).map_err(serde::de::Error::custom)
    }
}

/// Why a per-filing fact occurrence ID could not be represented.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InvalidFactOccurrenceId {
    #[error("fact occurrence ID must not be empty")]
    Empty,
    #[error("fact occurrence ID is {length} bytes; maximum is {maximum}")]
    TooLong { length: usize, maximum: usize },
    #[error("fact occurrence ID does not start with an XML NCName character")]
    InvalidStart,
    #[error("fact occurrence ID has an invalid XML NCName character at byte {index}")]
    InvalidCharacter { index: usize },
}

#[cfg(test)]
mod tests {
    use super::*;
    use proptest::prelude::*;

    #[test]
    fn accepts_source_and_generated_oim_ids() {
        for value in ["fact-1", "_generated.42", "Δείγμα", "名称"] {
            let id = FactOccurrenceId::new(value).unwrap();
            assert_eq!(id.as_str(), value);
            assert_eq!(id.to_string(), value);
        }
    }

    #[test]
    fn rejects_invalid_or_oversized_ids() {
        assert_eq!(
            FactOccurrenceId::new(""),
            Err(InvalidFactOccurrenceId::Empty)
        );
        assert_eq!(
            FactOccurrenceId::new("1-fact"),
            Err(InvalidFactOccurrenceId::InvalidStart)
        );
        assert_eq!(
            FactOccurrenceId::new("fact:1"),
            Err(InvalidFactOccurrenceId::InvalidCharacter { index: 4 })
        );

        let maximum = format!("f{}", "x".repeat(FactOccurrenceId::MAX_BYTES - 1));
        assert!(FactOccurrenceId::new(&maximum).is_ok());
        assert_eq!(
            FactOccurrenceId::new(&format!("{maximum}x")),
            Err(InvalidFactOccurrenceId::TooLong {
                length: FactOccurrenceId::MAX_BYTES + 1,
                maximum: FactOccurrenceId::MAX_BYTES,
            })
        );
    }

    #[test]
    fn json_is_a_bare_validated_string() {
        let id = FactOccurrenceId::new("fact-1").unwrap();
        let json = serde_json::to_string(&id).unwrap();
        assert_eq!(json, r#""fact-1""#);
        assert_eq!(serde_json::from_str::<FactOccurrenceId>(&json).unwrap(), id);
        assert!(serde_json::from_str::<FactOccurrenceId>(r#""1-fact""#).is_err());
    }

    proptest! {
        #[test]
        fn valid_ascii_ids_round_trip(value in "[A-Za-z_][A-Za-z0-9_.-]{0,63}") {
            let id = FactOccurrenceId::new(&value).unwrap();
            let json = serde_json::to_string(&id).unwrap();
            prop_assert_eq!(serde_json::from_str::<FactOccurrenceId>(&json).unwrap(), id);
        }
    }
}
