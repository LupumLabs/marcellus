use std::borrow::Cow;
use std::fmt;
use std::str::FromStr;

use serde::{Deserialize, Deserializer, Serialize, Serializer};

use self::parser::canonicalize_language_tag;

mod parser;

/// A bounded canonical BCP 47 language coordinate.
///
/// Construction first applies the whitespace collapsing required by
/// `xs:language`, validates the stable RFC 5646 grammar, and lowercases ASCII
/// letters. The latter is OIM's canonical language representation, so case
/// variants have identical equality and serialization. Applicability to a fact
/// and registry membership remain DTS and validation-profile concerns.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct LanguageTag(Box<str>);

impl LanguageTag {
    /// Maximum retained canonical language tag length in bytes.
    pub const MAX_BYTES: usize = 255;

    /// Maximum accepted pre-normalization lexical length in bytes.
    pub const MAX_LEXICAL_BYTES: usize = 1_024;

    /// Construct a canonical BCP 47 language coordinate.
    ///
    /// # Errors
    /// Returns [`InvalidLanguageTag`] when the source or canonical form exceeds
    /// its bound, whitespace normalization produces an empty value, or the
    /// normalized value is not a well-formed BCP 47 tag.
    pub fn new(value: &str) -> Result<Self, InvalidLanguageTag> {
        canonicalize_language_tag(value).map(Self)
    }

    /// The lowercase OIM canonical language value.
    #[must_use]
    pub fn as_str(&self) -> &str {
        &self.0
    }
}

impl fmt::Display for LanguageTag {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

impl AsRef<str> for LanguageTag {
    fn as_ref(&self) -> &str {
        self.as_str()
    }
}

impl FromStr for LanguageTag {
    type Err = InvalidLanguageTag;

    fn from_str(value: &str) -> Result<Self, Self::Err> {
        Self::new(value)
    }
}

impl Serialize for LanguageTag {
    fn serialize<S>(&self, serializer: S) -> Result<S::Ok, S::Error>
    where
        S: Serializer,
    {
        serializer.serialize_str(self.as_str())
    }
}

impl<'de> Deserialize<'de> for LanguageTag {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        let value = Cow::<str>::deserialize(deserializer)?;
        Self::new(&value).map_err(serde::de::Error::custom)
    }
}

/// Why a language coordinate could not be represented.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InvalidLanguageTag {
    #[error("language tag lexical form is {length} bytes; maximum is {maximum}")]
    LexicalTooLong { length: usize, maximum: usize },
    #[error("language tag must not be empty after XML Schema whitespace normalization")]
    Empty,
    #[error("canonical language tag is {length} bytes; maximum is {maximum}")]
    CanonicalTooLong { length: usize, maximum: usize },
    #[error("language tag is not well-formed BCP 47")]
    NotWellFormed,
    #[error("language tag repeats a variant subtag")]
    DuplicateVariant,
    #[error("language tag repeats an extension singleton")]
    DuplicateExtension,
}

#[cfg(test)]
mod tests;
