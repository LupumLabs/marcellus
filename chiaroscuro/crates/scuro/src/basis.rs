use std::borrow::Cow;
use std::fmt;
use std::str::FromStr;

use serde::{Deserialize, Deserializer, Serialize, Serializer};

/// The accounting standard under which a statement was prepared.
///
/// A basis is a canonical, bounded identifier such as `IFRS`, `US-GAAP`, or
/// `JP-GAAP`. It is a runtime tag because a cross-jurisdiction panel is
/// heterogeneous. Statements from different bases must meet at
/// [`Basis::reconcile`] rather than being combined by convention.
///
/// Validation establishes identifier shape, not recognition by a standards
/// registry. Registry membership and mappings from vendor taxonomies belong at
/// the ingestion boundary.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Basis {
    bytes: [u8; Self::MAX_CODE_LEN],
    length: u8,
}

impl Basis {
    /// Longest accepted basis identifier.
    pub const MAX_CODE_LEN: usize = 32;

    /// International Financial Reporting Standards.
    pub const IFRS: Self = Self::from_valid_bytes(b"IFRS");

    /// United States Generally Accepted Accounting Principles.
    pub const US_GAAP: Self = Self::from_valid_bytes(b"US-GAAP");

    /// Parse and validate a reporting-basis identifier.
    ///
    /// Codes contain one or more non-empty segments of uppercase ASCII letters
    /// or digits separated by single hyphens, and are at most
    /// [`Basis::MAX_CODE_LEN`] bytes. Case is significant.
    ///
    /// # Errors
    /// Returns [`InvalidBasis`] when `code` is empty, oversized, or not in the
    /// canonical form.
    pub fn new(code: &str) -> Result<Self, InvalidBasis> {
        let bytes = code.as_bytes();
        if !is_valid_code(bytes) {
            return Err(InvalidBasis::new(code));
        }

        let mut storage = [0; Self::MAX_CODE_LEN];
        storage[..bytes.len()].copy_from_slice(bytes);
        // Validation caps the length well inside u8.
        #[allow(clippy::cast_possible_truncation)]
        let length = bytes.len() as u8;
        Ok(Self {
            bytes: storage,
            length,
        })
    }

    /// View the canonical identifier.
    ///
    /// # Panics
    /// This cannot panic: construction admits only ASCII bytes and the private
    /// length never exceeds the backing array.
    #[must_use]
    pub fn as_str(&self) -> &str {
        std::str::from_utf8(&self.bytes[..usize::from(self.length)])
            .expect("basis code is ASCII by construction")
    }

    /// Reconcile two reporting bases at a statement-construction joint.
    ///
    /// # Errors
    /// Returns [`BasisMismatch`] if the bases differ. No implicit equivalence
    /// or conversion exists in the domain core.
    pub fn reconcile(self, other: Self) -> Result<Self, BasisMismatch> {
        if self == other {
            Ok(self)
        } else {
            Err(BasisMismatch {
                left: self,
                right: other,
            })
        }
    }

    const fn from_valid_bytes(code: &[u8]) -> Self {
        assert!(!code.is_empty() && code.len() <= Self::MAX_CODE_LEN);
        let mut bytes = [0; Self::MAX_CODE_LEN];
        let mut index = 0;
        while index < code.len() {
            bytes[index] = code[index];
            index += 1;
        }
        Self {
            bytes,
            #[allow(clippy::cast_possible_truncation)]
            length: code.len() as u8,
        }
    }
}

fn is_valid_code(code: &[u8]) -> bool {
    !code.is_empty()
        && code.len() <= Basis::MAX_CODE_LEN
        && code.split(|byte| *byte == b'-').all(|segment| {
            !segment.is_empty()
                && segment
                    .iter()
                    .all(|byte| byte.is_ascii_uppercase() || byte.is_ascii_digit())
        })
}

impl fmt::Display for Basis {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

impl FromStr for Basis {
    type Err = InvalidBasis;

    fn from_str(code: &str) -> Result<Self, Self::Err> {
        Self::new(code)
    }
}

impl Serialize for Basis {
    fn serialize<S>(&self, serializer: S) -> Result<S::Ok, S::Error>
    where
        S: Serializer,
    {
        serializer.serialize_str(self.as_str())
    }
}

impl<'de> Deserialize<'de> for Basis {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        let code = Cow::<'de, str>::deserialize(deserializer)?;
        Self::new(&code).map_err(serde::de::Error::custom)
    }
}

/// A reporting-basis identifier that failed validation.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
#[error(
    "invalid reporting basis {code:?}: expected at most 32 uppercase ASCII letters or digits in hyphen-separated segments"
)]
pub struct InvalidBasis {
    code: String,
}

impl InvalidBasis {
    const MAX_DIAGNOSTIC_CHARS: usize = 48;

    fn new(code: &str) -> Self {
        let mut kept: String = code.chars().take(Self::MAX_DIAGNOSTIC_CHARS).collect();
        if code.chars().nth(Self::MAX_DIAGNOSTIC_CHARS).is_some() {
            kept.push('…');
        }
        Self { code: kept }
    }

    /// The rejected code, truncated with `…` if it was overlong.
    #[must_use]
    pub fn code(&self) -> &str {
        &self.code
    }
}

/// Two statements that had to share a reporting basis did not.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
#[error("reporting basis mismatch: {left} and {right}")]
pub struct BasisMismatch {
    left: Basis,
    right: Basis,
}

impl BasisMismatch {
    #[must_use]
    pub const fn left(self) -> Basis {
        self.left
    }

    #[must_use]
    pub const fn right(self) -> Basis {
        self.right
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use proptest::prelude::*;

    fn validity_predicate(code: &str) -> bool {
        let bytes = code.as_bytes();
        !bytes.is_empty()
            && bytes.len() <= Basis::MAX_CODE_LEN
            && bytes.split(|byte| *byte == b'-').all(|segment| {
                !segment.is_empty()
                    && segment
                        .iter()
                        .all(|byte| byte.is_ascii_uppercase() || byte.is_ascii_digit())
            })
    }

    #[test]
    fn known_bases_have_canonical_codes() {
        assert_eq!(Basis::IFRS.as_str(), "IFRS");
        assert_eq!(Basis::US_GAAP.as_str(), "US-GAAP");
        assert_eq!(Basis::new("IFRS"), Ok(Basis::IFRS));
        assert_eq!(Basis::new("US-GAAP"), Ok(Basis::US_GAAP));
    }

    #[test]
    fn rejects_noncanonical_codes() {
        for code in [
            "",
            "ifrs",
            "Us-GAAP",
            "-IFRS",
            "IFRS-",
            "US--GAAP",
            "US_GAAP",
            "US GAAP",
            "日本基準",
        ] {
            assert!(Basis::new(code).is_err(), "accepted {code:?}");
        }
        let maximum = "X".repeat(Basis::MAX_CODE_LEN);
        assert_eq!(Basis::new(&maximum).unwrap().as_str(), maximum);
        assert!(Basis::new(&"X".repeat(Basis::MAX_CODE_LEN + 1)).is_err());
    }

    #[test]
    fn reconciliation_is_explicit_and_symmetric() {
        assert_eq!(Basis::IFRS.reconcile(Basis::IFRS), Ok(Basis::IFRS));

        let error = Basis::IFRS.reconcile(Basis::US_GAAP).unwrap_err();
        assert_eq!(error.left(), Basis::IFRS);
        assert_eq!(error.right(), Basis::US_GAAP);
        assert!(Basis::US_GAAP.reconcile(Basis::IFRS).is_err());
    }

    #[test]
    fn rejected_diagnostics_are_bounded() {
        let oversized = "x".repeat(10_000);
        let error = Basis::new(&oversized).unwrap_err();
        assert!(error.code().chars().count() <= InvalidBasis::MAX_DIAGNOSTIC_CHARS + 1);
        assert!(error.to_string().len() <= 256);
    }

    proptest! {
        #[test]
        fn new_agrees_with_the_validity_predicate(code in "[A-Za-z0-9_ -]{0,40}") {
            prop_assert_eq!(Basis::new(&code).is_ok(), validity_predicate(&code));
        }

        #[test]
        fn valid_codes_round_trip_through_text_and_json(
            segments in prop::collection::vec("[A-Z0-9]{1,6}", 1..=4),
        ) {
            let code = segments.join("-");
            let basis = Basis::new(&code).unwrap();
            prop_assert_eq!(basis.as_str(), code.as_str());
            prop_assert_eq!(basis.to_string(), code.clone());
            prop_assert_eq!(code.parse::<Basis>().unwrap(), basis);

            let json = serde_json::to_string(&basis).unwrap();
            prop_assert_eq!(serde_json::from_str::<Basis>(&json).unwrap(), basis);
            prop_assert_eq!(json, format!("\"{code}\""));
        }

        #[test]
        fn deserialization_cannot_bypass_validation(code in "[A-Za-z0-9_ -]{0,40}") {
            prop_assume!(!validity_predicate(&code));
            let json = serde_json::to_string(&code).unwrap();
            prop_assert!(serde_json::from_str::<Basis>(&json).is_err());
        }
    }
}
