use std::borrow::Cow;

use serde::ser::SerializeStruct;
use serde::{Deserialize, Deserializer, Serialize, Serializer};

use crate::expanded_name::is_xml_character;

/// A reporting-entity identifier within the naming scheme used by a report.
///
/// This is source identity, not the cross-vendor issuer identity eventually
/// represented by `FirmId`. The same identifier text under two schemes names
/// different entities. Scheme-specific syntax, such as CIK or LEI rules, is
/// validated by the ingestion adapter that owns that scheme.
///
/// An empty identifier is representable because the XBRL and OIM base models
/// do not impose a common non-empty constraint across naming schemes. The OIM
/// sentinel for an absent entity is rejected so absence can later be modeled
/// with `Option<ReportedEntityId>` instead of a magic value.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ReportedEntityId {
    scheme: Box<str>,
    identifier: Box<str>,
}

impl ReportedEntityId {
    /// Maximum retained scheme URI length in bytes.
    pub const MAX_SCHEME_BYTES: usize = 4_096;

    /// Maximum retained entity identifier length in bytes.
    pub const MAX_IDENTIFIER_BYTES: usize = 1_024;

    const ABSENT_SCHEME: &'static str = "https://xbrl.org/2021/entities";
    const ABSENT_IDENTIFIER: &'static str = "NA";

    /// Construct a bounded scheme-scoped reporting-entity identifier.
    ///
    /// # Errors
    /// Returns [`InvalidReportedEntityId`] when the scheme is empty, either
    /// component exceeds its bound, the scheme contains whitespace or an XML
    /// control character, the identifier contains an XML-forbidden character,
    /// or the pair is OIM's reserved absent-entity sentinel.
    pub fn new(scheme: &str, identifier: &str) -> Result<Self, InvalidReportedEntityId> {
        validate_scheme(scheme)?;
        validate_identifier(identifier)?;
        if scheme == Self::ABSENT_SCHEME && identifier == Self::ABSENT_IDENTIFIER {
            return Err(InvalidReportedEntityId::ReservedAbsentEntity);
        }
        Ok(Self {
            scheme: scheme.into(),
            identifier: identifier.into(),
        })
    }

    /// The URI naming the identifier scheme.
    #[must_use]
    pub fn scheme(&self) -> &str {
        &self.scheme
    }

    /// The identifier within [`Self::scheme`].
    #[must_use]
    pub fn identifier(&self) -> &str {
        &self.identifier
    }
}

fn validate_scheme(scheme: &str) -> Result<(), InvalidReportedEntityId> {
    if scheme.is_empty() {
        return Err(InvalidReportedEntityId::EmptyScheme);
    }
    if scheme.len() > ReportedEntityId::MAX_SCHEME_BYTES {
        return Err(InvalidReportedEntityId::SchemeTooLong {
            length: scheme.len(),
            maximum: ReportedEntityId::MAX_SCHEME_BYTES,
        });
    }
    if let Some((index, _)) = scheme
        .char_indices()
        .find(|(_, character)| character.is_whitespace() || !is_xml_character(*character))
    {
        return Err(InvalidReportedEntityId::InvalidSchemeCharacter { index });
    }
    Ok(())
}

fn validate_identifier(identifier: &str) -> Result<(), InvalidReportedEntityId> {
    if identifier.len() > ReportedEntityId::MAX_IDENTIFIER_BYTES {
        return Err(InvalidReportedEntityId::IdentifierTooLong {
            length: identifier.len(),
            maximum: ReportedEntityId::MAX_IDENTIFIER_BYTES,
        });
    }
    if let Some((index, _)) = identifier
        .char_indices()
        .find(|(_, character)| !is_xml_character(*character))
    {
        return Err(InvalidReportedEntityId::InvalidIdentifierCharacter { index });
    }
    Ok(())
}

/// Why a reporting-entity identifier could not be represented.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InvalidReportedEntityId {
    #[error("reporting-entity scheme must not be empty")]
    EmptyScheme,
    #[error("reporting-entity scheme is {length} bytes; maximum is {maximum}")]
    SchemeTooLong { length: usize, maximum: usize },
    #[error("reporting-entity scheme has whitespace or an XML-forbidden character at byte {index}")]
    InvalidSchemeCharacter { index: usize },
    #[error("reporting-entity identifier is {length} bytes; maximum is {maximum}")]
    IdentifierTooLong { length: usize, maximum: usize },
    #[error("reporting-entity identifier has an XML-forbidden character at byte {index}")]
    InvalidIdentifierCharacter { index: usize },
    #[error("the reserved OIM absent-entity sentinel is not a reporting-entity identity")]
    ReservedAbsentEntity,
}

impl Serialize for ReportedEntityId {
    fn serialize<S>(&self, serializer: S) -> Result<S::Ok, S::Error>
    where
        S: Serializer,
    {
        let mut state = serializer.serialize_struct("ReportedEntityId", 2)?;
        state.serialize_field("scheme", self.scheme())?;
        state.serialize_field("identifier", self.identifier())?;
        state.end()
    }
}

impl<'de> Deserialize<'de> for ReportedEntityId {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        let repr = ReportedEntityIdRepr::deserialize(deserializer)?;
        Self::new(&repr.scheme, &repr.identifier).map_err(serde::de::Error::custom)
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct ReportedEntityIdRepr<'a> {
    #[serde(borrow)]
    scheme: Cow<'a, str>,
    #[serde(borrow)]
    identifier: Cow<'a, str>,
}

#[cfg(test)]
mod tests {
    use super::*;
    use proptest::prelude::*;

    #[test]
    fn scheme_is_part_of_entity_identity() {
        let sec = ReportedEntityId::new("http://www.sec.gov/CIK", "0000320193").unwrap();
        let lei =
            ReportedEntityId::new("https://standards.iso.org/iso/17442", "0000320193").unwrap();

        assert_ne!(sec, lei);
        assert_eq!(sec.scheme(), "http://www.sec.gov/CIK");
        assert_eq!(sec.identifier(), "0000320193");
    }

    #[test]
    fn common_invariants_are_enforced_without_scheme_specific_assumptions() {
        assert_eq!(
            ReportedEntityId::new("", "entity"),
            Err(InvalidReportedEntityId::EmptyScheme)
        );
        assert_eq!(
            ReportedEntityId::new("https://example.com/bad scheme", "entity"),
            Err(InvalidReportedEntityId::InvalidSchemeCharacter { index: 23 })
        );
        assert_eq!(
            ReportedEntityId::new("https://example.com/entities", "bad\0identifier"),
            Err(InvalidReportedEntityId::InvalidIdentifierCharacter { index: 3 })
        );
        assert_eq!(
            ReportedEntityId::new("https://xbrl.org/2021/entities", "NA"),
            Err(InvalidReportedEntityId::ReservedAbsentEntity)
        );

        let empty = ReportedEntityId::new("https://example.com/entities", "").unwrap();
        assert_eq!(empty.identifier(), "");

        let xml_whitespace =
            ReportedEntityId::new("https://example.com/entities", "entity\tpart\n2\r").unwrap();
        let json = serde_json::to_string(&xml_whitespace).unwrap();
        assert_eq!(
            serde_json::from_str::<ReportedEntityId>(&json).unwrap(),
            xml_whitespace
        );
    }

    #[test]
    fn entity_bounds_are_exact() {
        let scheme = "s".repeat(ReportedEntityId::MAX_SCHEME_BYTES);
        let identifier = "i".repeat(ReportedEntityId::MAX_IDENTIFIER_BYTES);
        assert!(ReportedEntityId::new(&scheme, &identifier).is_ok());
        assert_eq!(
            ReportedEntityId::new(&format!("{scheme}s"), "entity"),
            Err(InvalidReportedEntityId::SchemeTooLong {
                length: ReportedEntityId::MAX_SCHEME_BYTES + 1,
                maximum: ReportedEntityId::MAX_SCHEME_BYTES,
            })
        );
        assert_eq!(
            ReportedEntityId::new("https://example.com/entities", &format!("{identifier}i")),
            Err(InvalidReportedEntityId::IdentifierTooLong {
                length: ReportedEntityId::MAX_IDENTIFIER_BYTES + 1,
                maximum: ReportedEntityId::MAX_IDENTIFIER_BYTES,
            })
        );
    }

    #[test]
    fn json_deserialization_revalidates_entity_identity() {
        let entity = ReportedEntityId::new("http://www.sec.gov/CIK", "0000320193").unwrap();
        let json = serde_json::to_string(&entity).unwrap();
        assert_eq!(
            serde_json::from_str::<ReportedEntityId>(&json).unwrap(),
            entity
        );
        assert!(
            serde_json::from_str::<ReportedEntityId>(
                r#"{"scheme":"https://xbrl.org/2021/entities","identifier":"NA"}"#
            )
            .is_err()
        );
    }

    proptest! {
        #[test]
        fn json_round_trip_preserves_scheme_and_identifier(
            scheme_suffix in "[a-z]{1,24}",
            identifier in "[A-Za-z0-9 ]{0,32}",
        ) {
            let scheme = format!("https://example.com/{scheme_suffix}");
            let entity = ReportedEntityId::new(&scheme, &identifier).unwrap();
            let json = serde_json::to_string(&entity).unwrap();
            prop_assert_eq!(serde_json::from_str::<ReportedEntityId>(&json).unwrap(), entity);
        }
    }
}
