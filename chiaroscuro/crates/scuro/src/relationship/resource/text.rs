use std::borrow::Cow;

use serde::{Deserialize, Deserializer, Serialize, Serializer};

use crate::expanded_name::is_xml_character;

#[derive(Clone, PartialEq, Eq)]
pub(in crate::relationship) struct RelationshipText(Box<str>);

impl RelationshipText {
    pub(in crate::relationship) const MAX_BYTES: usize = 64 * 1_024;

    pub(in crate::relationship) fn new(value: &str) -> Result<Self, InvalidRelationshipText> {
        if value.len() > Self::MAX_BYTES {
            return Err(InvalidRelationshipText::TooLong {
                length: value.len(),
                maximum: Self::MAX_BYTES,
            });
        }
        if let Some((index, _)) = value
            .char_indices()
            .find(|(_, character)| !is_xml_character(*character))
        {
            return Err(InvalidRelationshipText::InvalidXmlCharacter { index });
        }
        Ok(Self(value.into()))
    }

    pub(in crate::relationship) fn as_str(&self) -> &str {
        &self.0
    }
}

impl Serialize for RelationshipText {
    fn serialize<S>(&self, serializer: S) -> Result<S::Ok, S::Error>
    where
        S: Serializer,
    {
        serializer.serialize_str(self.as_str())
    }
}

impl<'de> Deserialize<'de> for RelationshipText {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        let value = Cow::<'de, str>::deserialize(deserializer)?;
        Self::new(&value).map_err(serde::de::Error::custom)
    }
}

/// Why relationship resource text could not be retained.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InvalidRelationshipText {
    #[error("relationship text is {length} bytes; maximum is {maximum}")]
    TooLong { length: usize, maximum: usize },
    #[error("relationship text has an invalid XML character at byte {index}")]
    InvalidXmlCharacter { index: usize },
}
