use std::borrow::Cow;
use std::fmt;

use serde::ser::SerializeStruct;
use serde::{Deserialize, Deserializer, Serialize, Serializer};

/// Shared representation beneath nominal expanded-name identifiers.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) struct ExpandedName {
    namespace_uri: Box<str>,
    local_name: Box<str>,
}

impl ExpandedName {
    pub(crate) const MAX_NAMESPACE_BYTES: usize = 4_096;
    pub(crate) const MAX_LOCAL_NAME_BYTES: usize = 256;

    pub(crate) fn new(namespace_uri: &str, local_name: &str) -> Result<Self, InvalidExpandedName> {
        validate_namespace(namespace_uri)?;
        validate_local_name(local_name)?;
        Ok(Self::from_valid_parts(namespace_uri, local_name))
    }

    pub(crate) fn from_valid_parts(namespace_uri: &str, local_name: &str) -> Self {
        Self {
            namespace_uri: namespace_uri.into(),
            local_name: local_name.into(),
        }
    }

    pub(crate) fn namespace_uri(&self) -> &str {
        &self.namespace_uri
    }

    pub(crate) fn local_name(&self) -> &str {
        &self.local_name
    }
}

impl fmt::Display for ExpandedName {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{{{}}}{}", self.namespace_uri, self.local_name)
    }
}

impl Serialize for ExpandedName {
    fn serialize<S>(&self, serializer: S) -> Result<S::Ok, S::Error>
    where
        S: Serializer,
    {
        let mut state = serializer.serialize_struct("ExpandedName", 2)?;
        state.serialize_field("namespace_uri", self.namespace_uri())?;
        state.serialize_field("local_name", self.local_name())?;
        state.end()
    }
}

impl<'de> Deserialize<'de> for ExpandedName {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        let repr = ExpandedNameRepr::deserialize(deserializer)?;
        Self::new(&repr.namespace_uri, &repr.local_name).map_err(serde::de::Error::custom)
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct ExpandedNameRepr<'a> {
    #[serde(borrow)]
    namespace_uri: Cow<'a, str>,
    #[serde(borrow)]
    local_name: Cow<'a, str>,
}

fn validate_namespace(namespace_uri: &str) -> Result<(), InvalidExpandedName> {
    if namespace_uri.is_empty() {
        return Err(InvalidExpandedName::EmptyNamespace);
    }
    if namespace_uri.len() > ExpandedName::MAX_NAMESPACE_BYTES {
        return Err(InvalidExpandedName::NamespaceTooLong {
            length: namespace_uri.len(),
            maximum: ExpandedName::MAX_NAMESPACE_BYTES,
        });
    }
    if let Some((index, _)) = namespace_uri
        .char_indices()
        .find(|(_, character)| character.is_control() || character.is_whitespace())
    {
        return Err(InvalidExpandedName::InvalidNamespaceCharacter { index });
    }
    Ok(())
}

fn validate_local_name(local_name: &str) -> Result<(), InvalidExpandedName> {
    if local_name.len() > ExpandedName::MAX_LOCAL_NAME_BYTES {
        return Err(InvalidExpandedName::LocalNameTooLong {
            length: local_name.len(),
            maximum: ExpandedName::MAX_LOCAL_NAME_BYTES,
        });
    }
    match validate_ncname(local_name) {
        Ok(()) => Ok(()),
        Err(NcNameViolation::Empty) => Err(InvalidExpandedName::EmptyLocalName),
        Err(NcNameViolation::InvalidStart) => Err(InvalidExpandedName::InvalidLocalNameStart),
        Err(NcNameViolation::InvalidCharacter { index }) => {
            Err(InvalidExpandedName::InvalidLocalNameCharacter { index })
        }
    }
}

/// Why an expanded XML name could not be represented.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InvalidExpandedName {
    #[error("expanded-name namespace URI must not be empty")]
    EmptyNamespace,
    #[error("expanded-name namespace URI is {length} bytes; maximum is {maximum}")]
    NamespaceTooLong { length: usize, maximum: usize },
    #[error("expanded-name namespace URI has whitespace or a control character at byte {index}")]
    InvalidNamespaceCharacter { index: usize },
    #[error("expanded-name local name must not be empty")]
    EmptyLocalName,
    #[error("expanded-name local name is {length} bytes; maximum is {maximum}")]
    LocalNameTooLong { length: usize, maximum: usize },
    #[error("expanded-name local name does not start with an XML NCName character")]
    InvalidLocalNameStart,
    #[error("expanded-name local name has an invalid XML NCName character at byte {index}")]
    InvalidLocalNameCharacter { index: usize },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum NcNameViolation {
    Empty,
    InvalidStart,
    InvalidCharacter { index: usize },
}

pub(crate) fn validate_ncname(value: &str) -> Result<(), NcNameViolation> {
    let mut characters = value.char_indices();
    let Some((_, first)) = characters.next() else {
        return Err(NcNameViolation::Empty);
    };
    if !is_ncname_start(first) {
        return Err(NcNameViolation::InvalidStart);
    }
    if let Some((index, _)) = characters.find(|(_, character)| !is_ncname_character(*character)) {
        return Err(NcNameViolation::InvalidCharacter { index });
    }
    Ok(())
}

pub(crate) fn validate_nmtoken(value: &str) -> Result<(), NcNameViolation> {
    if value.is_empty() {
        return Err(NcNameViolation::Empty);
    }
    if let Some((index, _)) = value
        .char_indices()
        .find(|(_, character)| *character != ':' && !is_ncname_character(*character))
    {
        return Err(NcNameViolation::InvalidCharacter { index });
    }
    Ok(())
}

pub(crate) fn is_xml_character(character: char) -> bool {
    matches!(
        character,
        '\u{9}' | '\u{A}' | '\u{D}' | '\u{20}'..='\u{D7FF}' | '\u{E000}'..='\u{FFFD}' | '\u{10000}'..='\u{10FFFF}'
    )
}

fn is_ncname_start(character: char) -> bool {
    character == '_'
        || character.is_ascii_alphabetic()
        || matches!(
            character,
            '\u{C0}'..='\u{D6}'
                | '\u{D8}'..='\u{F6}'
                | '\u{F8}'..='\u{2FF}'
                | '\u{370}'..='\u{37D}'
                | '\u{37F}'..='\u{1FFF}'
                | '\u{200C}'..='\u{200D}'
                | '\u{2070}'..='\u{218F}'
                | '\u{2C00}'..='\u{2FEF}'
                | '\u{3001}'..='\u{D7FF}'
                | '\u{F900}'..='\u{FDCF}'
                | '\u{FDF0}'..='\u{FFFD}'
                | '\u{10000}'..='\u{EFFFF}'
        )
}

fn is_ncname_character(character: char) -> bool {
    is_ncname_start(character)
        || character.is_ascii_digit()
        || matches!(
            character,
            '-' | '.' | '\u{B7}' | '\u{300}'..='\u{36F}' | '\u{203F}'..='\u{2040}'
        )
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn ncname_validation_supports_xml_unicode_ranges() {
        for valid in ["Assets", "_generated.42", "Δείγμα", "名称", "a\u{300}"] {
            assert_eq!(validate_ncname(valid), Ok(()), "rejected {valid:?}");
        }
        assert_eq!(validate_ncname(""), Err(NcNameViolation::Empty));
        assert_eq!(
            validate_ncname("1Asset"),
            Err(NcNameViolation::InvalidStart)
        );
        assert_eq!(
            validate_ncname("bad:name"),
            Err(NcNameViolation::InvalidCharacter { index: 3 })
        );
        assert_eq!(
            validate_ncname("a b"),
            Err(NcNameViolation::InvalidCharacter { index: 1 })
        );
        assert_eq!(
            validate_ncname("a\u{F0000}"),
            Err(NcNameViolation::InvalidCharacter { index: 1 })
        );
    }

    #[test]
    fn nmtoken_validation_accepts_name_characters_in_every_position() {
        for valid in ["axis:geography", "1-member", ".generated", "Δ:名称"] {
            assert_eq!(validate_nmtoken(valid), Ok(()), "rejected {valid:?}");
        }
        assert_eq!(validate_nmtoken(""), Err(NcNameViolation::Empty));
        assert_eq!(
            validate_nmtoken("bad token"),
            Err(NcNameViolation::InvalidCharacter { index: 3 })
        );
    }
}
