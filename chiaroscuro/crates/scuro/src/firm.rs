use std::borrow::Cow;

use serde::{Deserialize, Deserializer, Serialize};

/// Opaque analytical issuer identity.
///
/// A `FirmId` is minted by an entity registry. It contains no ticker, listing,
/// security, jurisdiction, or vendor-key semantics.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
#[serde(transparent)]
pub struct FirmId(Box<str>);

impl FirmId {
    /// Maximum retained identity length in bytes.
    pub const MAX_BYTES: usize = 256;

    /// Construct a bounded, non-empty analytical issuer identity.
    ///
    /// # Errors
    /// Returns [`InvalidFirmId`] when `value` is empty or exceeds the bound.
    pub fn new(value: &str) -> Result<Self, InvalidFirmId> {
        if value.is_empty() {
            return Err(InvalidFirmId::Empty);
        }
        if value.len() > Self::MAX_BYTES {
            return Err(InvalidFirmId::TooLong {
                length: value.len(),
                maximum: Self::MAX_BYTES,
            });
        }
        Ok(Self(value.into()))
    }

    #[must_use]
    pub fn as_str(&self) -> &str {
        &self.0
    }
}

impl<'de> Deserialize<'de> for FirmId {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        let value = Cow::<'de, str>::deserialize(deserializer)?;
        Self::new(&value).map_err(serde::de::Error::custom)
    }
}

/// Why an analytical issuer identity could not be represented.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InvalidFirmId {
    #[error("firm identity must not be empty")]
    Empty,
    #[error("firm identity is {length} bytes; maximum is {maximum}")]
    TooLong { length: usize, maximum: usize },
}

#[cfg(test)]
mod tests {
    use super::*;
    use proptest::prelude::*;

    #[test]
    fn identity_is_opaque_and_bounded() {
        let firm = FirmId::new("issuer-01J2F7Y7K9Z5S6A1HPEJ0Q08F8").unwrap();
        assert_eq!(firm.as_str(), "issuer-01J2F7Y7K9Z5S6A1HPEJ0Q08F8");
        assert_eq!(FirmId::new(""), Err(InvalidFirmId::Empty));

        let maximum = "f".repeat(FirmId::MAX_BYTES);
        assert!(FirmId::new(&maximum).is_ok());
        assert_eq!(
            FirmId::new(&format!("{maximum}f")),
            Err(InvalidFirmId::TooLong {
                length: FirmId::MAX_BYTES + 1,
                maximum: FirmId::MAX_BYTES,
            })
        );
    }

    #[test]
    fn deserialization_revalidates_identity() {
        let firm = FirmId::new("firm-a").unwrap();
        let json = serde_json::to_string(&firm).unwrap();
        assert_eq!(serde_json::from_str::<FirmId>(&json).unwrap(), firm);
        assert!(serde_json::from_str::<FirmId>(r#"""#).is_err());
    }

    proptest! {
        #[test]
        fn bounded_ids_round_trip(value in "[A-Za-z0-9._:-]{1,256}") {
            let firm = FirmId::new(&value).unwrap();
            let json = serde_json::to_string(&firm).unwrap();
            prop_assert_eq!(serde_json::from_str::<FirmId>(&json).unwrap(), firm);
        }
    }
}
