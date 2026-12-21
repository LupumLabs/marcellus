use std::borrow::Cow;
use std::fmt;
use std::str::FromStr;

use serde::{Deserialize, Deserializer, Serialize, Serializer};

/// An ISO 4217 alphabetic currency code: exactly three ASCII letters, `A`–`Z`.
///
/// Reported fundamentals arrive in many currencies, so a monetary amount is
/// meaningless without one. Carrying the currency as a validated value means a
/// code is either well-formed or does not exist: [`Currency::new`] is the only
/// way to admit one from untrusted text, and it rejects anything that is not
/// three letters.
///
/// Well-formedness is structural (three letters), not membership in the live
/// ISO register; validating against the register is a data concern for the
/// ingestion edge, not this core.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Currency([u8; 3]);

impl Currency {
    /// United States dollar.
    pub const USD: Self = Self(*b"USD");
    /// Euro.
    pub const EUR: Self = Self(*b"EUR");
    /// Pound sterling.
    pub const GBP: Self = Self(*b"GBP");
    /// Japanese yen.
    pub const JPY: Self = Self(*b"JPY");

    /// Parse and validate an alphabetic currency code.
    ///
    /// # Errors
    /// Returns [`InvalidCurrency`] unless `code` is exactly three ASCII
    /// letters. Case is significant: ISO 4217 codes are upper case.
    pub fn new(code: &str) -> Result<Self, InvalidCurrency> {
        match code.as_bytes() {
            [a, b, c]
                if a.is_ascii_uppercase() && b.is_ascii_uppercase() && c.is_ascii_uppercase() =>
            {
                Ok(Self([*a, *b, *c]))
            }
            _ => Err(InvalidCurrency::new(code)),
        }
    }

    /// View this code as its three-letter ASCII representation.
    ///
    /// # Panics
    /// This cannot panic: construction admits only ASCII bytes.
    #[must_use]
    pub fn as_str(&self) -> &str {
        std::str::from_utf8(&self.0).expect("currency code is ASCII by construction")
    }
}

impl fmt::Display for Currency {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

impl FromStr for Currency {
    type Err = InvalidCurrency;

    fn from_str(code: &str) -> Result<Self, Self::Err> {
        Self::new(code)
    }
}

impl Serialize for Currency {
    fn serialize<S>(&self, serializer: S) -> Result<S::Ok, S::Error>
    where
        S: Serializer,
    {
        serializer.serialize_str(self.as_str())
    }
}

impl<'de> Deserialize<'de> for Currency {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        // Borrow when the format allows it, own only when it must (escapes).
        let code = Cow::<'de, str>::deserialize(deserializer)?;
        Self::new(&code).map_err(serde::de::Error::custom)
    }
}

/// A currency code that failed validation. Carries the rejected text, bounded
/// for diagnostics, so an oversized input at an ingestion boundary cannot bloat
/// the error or any log that renders it.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
#[error("invalid currency code {code:?}: expected three ASCII letters (ISO 4217 alphabetic)")]
pub struct InvalidCurrency {
    code: String,
}

impl InvalidCurrency {
    /// Cap on retained rejected text. A well-formed code is three characters,
    /// so this keeps every genuine near-miss intact while refusing to hold an
    /// unbounded blob handed in by an untrusted feed.
    const MAX_DIAGNOSTIC_CHARS: usize = 16;

    fn new(code: &str) -> Self {
        let mut kept: String = code.chars().take(Self::MAX_DIAGNOSTIC_CHARS).collect();
        if code.chars().nth(Self::MAX_DIAGNOSTIC_CHARS).is_some() {
            kept.push('…');
        }
        Self { code: kept }
    }

    /// The rejected code, truncated with a trailing `…` if it was overlong.
    #[must_use]
    pub fn code(&self) -> &str {
        &self.code
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use proptest::prelude::*;

    fn is_valid(code: &str) -> bool {
        code.len() == 3 && code.bytes().all(|b| b.is_ascii_uppercase())
    }

    #[test]
    fn known_currencies_round_trip_through_their_text() {
        for currency in [Currency::USD, Currency::EUR, Currency::GBP, Currency::JPY] {
            assert_eq!(Currency::new(currency.as_str()), Ok(currency));
        }
        assert_eq!(Currency::USD.as_str(), "USD");
    }

    #[test]
    fn rejects_wrong_length_case_and_non_letters() {
        for bad in ["", "US", "USDX", "usd", "Usd", "US1", "U$D", " US"] {
            assert!(
                Currency::new(bad).is_err(),
                "expected {bad:?} to be rejected"
            );
        }
    }

    #[test]
    fn error_diagnostics_stay_bounded() {
        let oversized = "x".repeat(10_000);
        let err = Currency::new(&oversized).unwrap_err();
        assert!(err.code().chars().count() <= InvalidCurrency::MAX_DIAGNOSTIC_CHARS + 1);
        assert!(err.to_string().len() <= 128);
    }

    proptest! {
        #[test]
        fn new_agrees_with_the_validity_predicate(code in "[A-Za-z0-9$ ]{0,5}") {
            prop_assert_eq!(Currency::new(&code).is_ok(), is_valid(&code));
        }

        #[test]
        fn valid_codes_preserve_their_text(code in "[A-Z]{3}") {
            let currency = Currency::new(&code).unwrap();
            prop_assert_eq!(currency.as_str(), code.as_str());
            prop_assert_eq!(currency.to_string(), code.clone());
            prop_assert_eq!(code.parse::<Currency>().unwrap(), currency);
        }

        #[test]
        fn json_round_trips_as_a_bare_string(code in "[A-Z]{3}") {
            let currency = Currency::new(&code).unwrap();
            let json = serde_json::to_string(&currency).unwrap();
            let parsed: Currency = serde_json::from_str(&json).unwrap();
            prop_assert_eq!(parsed, currency);
            prop_assert_eq!(json, format!("\"{code}\""));
        }

        #[test]
        fn malformed_json_strings_are_rejected(code in "[A-Za-z0-9$ ]{0,5}") {
            prop_assume!(!is_valid(&code));
            let json = format!("\"{code}\"");
            prop_assert!(serde_json::from_str::<Currency>(&json).is_err());
        }
    }
}
