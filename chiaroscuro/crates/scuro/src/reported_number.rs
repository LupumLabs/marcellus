use rust_decimal::Decimal;
use serde::{Deserialize, Serialize};

/// Which XBRL attribute established that a decimal fact is exact.
///
/// The arithmetic meaning is the same, but retaining the source mechanism
/// keeps the semantic projection auditable. Fraction facts require a rational
/// value type and are intentionally outside [`ReportedNumber`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum ExactAccuracySource {
    Decimals,
    Precision,
}

/// The reported accuracy attached to an XBRL numeric fact.
///
/// `DecimalPlaces` corresponds to a finite `decimals` attribute and may be
/// negative. `SignificantFigures(0)` is valid XBRL and means no accuracy is
/// known. Exact values retain whether exactness came from `decimals="INF"` or
/// `precision="INF"`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(
    tag = "kind",
    content = "value",
    rename_all = "snake_case",
    deny_unknown_fields
)]
pub enum ReportedAccuracy {
    Exact(ExactAccuracySource),
    DecimalPlaces(i32),
    SignificantFigures(u32),
}

impl ReportedAccuracy {
    /// Parse an XBRL `decimals` attribute after XML whitespace normalization.
    ///
    /// # Errors
    /// Returns [`InvalidReportedAccuracy`] unless `value` is `INF` or an
    /// integer supported by the semantic representation.
    pub fn from_xbrl_decimals(value: &str) -> Result<Self, InvalidReportedAccuracy> {
        if value == "INF" {
            return Ok(Self::Exact(ExactAccuracySource::Decimals));
        }
        value
            .parse::<i32>()
            .map(Self::DecimalPlaces)
            .map_err(|_| InvalidReportedAccuracy::invalid_decimals(value))
    }

    /// Parse an XBRL `precision` attribute after XML whitespace normalization.
    ///
    /// # Errors
    /// Returns [`InvalidReportedAccuracy`] unless `value` is `INF` or a
    /// non-negative integer supported by the semantic representation.
    pub fn from_xbrl_precision(value: &str) -> Result<Self, InvalidReportedAccuracy> {
        if value == "INF" {
            return Ok(Self::Exact(ExactAccuracySource::Precision));
        }
        value
            .parse::<u32>()
            .map(Self::SignificantFigures)
            .map_err(|_| InvalidReportedAccuracy::invalid_precision(value))
    }

    #[must_use]
    pub const fn is_exact(self) -> bool {
        matches!(self, Self::Exact(_))
    }

    /// Convert this accuracy to the decimals form used by XBRL calculations.
    ///
    /// Precision conversion is total over [`Decimal`] and uses integer
    /// magnitude arithmetic. A zero value with positive precision has exact
    /// inferred decimals under XBRL 2.1; precision zero remains unknown.
    #[must_use]
    pub fn inferred_decimals(self, value: Decimal) -> InferredDecimalAccuracy {
        match self {
            Self::Exact(_) => InferredDecimalAccuracy::Exact,
            Self::DecimalPlaces(places) => {
                InferredDecimalAccuracy::DecimalPlaces(i64::from(places))
            }
            Self::SignificantFigures(0) => InferredDecimalAccuracy::Unknown,
            Self::SignificantFigures(_) if value.is_zero() => InferredDecimalAccuracy::Exact,
            Self::SignificantFigures(figures) => {
                let magnitude = decimal_magnitude(value);
                InferredDecimalAccuracy::DecimalPlaces(i64::from(figures) - magnitude - 1)
            }
        }
    }
}

/// Accuracy normalized to the decimals form consumed by calculation rules.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum InferredDecimalAccuracy {
    Exact,
    Unknown,
    DecimalPlaces(i64),
}

/// The base-ten order of a non-zero decimal's most significant digit.
fn decimal_magnitude(value: Decimal) -> i64 {
    let mantissa = value.mantissa().unsigned_abs();
    debug_assert!(mantissa != 0);
    let digits = i64::from(mantissa.ilog10() + 1);
    digits - i64::from(value.scale()) - 1
}

/// A normalized decimal fact value paired with its reported accuracy.
///
/// The source lexeme, Inline XBRL `scale` and `sign`, and original attribute
/// text belong to raw provenance. This value is the validated semantic result
/// after those transformations, without discarding the accuracy contract.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ReportedNumber {
    #[serde(with = "rust_decimal::serde::str")]
    value: Decimal,
    accuracy: ReportedAccuracy,
}

impl ReportedNumber {
    #[must_use]
    pub const fn new(value: Decimal, accuracy: ReportedAccuracy) -> Self {
        Self { value, accuracy }
    }

    #[must_use]
    pub const fn value(self) -> Decimal {
        self.value
    }

    #[must_use]
    pub const fn accuracy(self) -> ReportedAccuracy {
        self.accuracy
    }

    #[must_use]
    pub fn inferred_decimals(self) -> InferredDecimalAccuracy {
        self.accuracy.inferred_decimals(self.value)
    }
}

/// An XBRL accuracy attribute outside the supported semantic representation.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum InvalidReportedAccuracy {
    #[error("invalid XBRL decimals value {value:?}: expected INF or a 32-bit integer")]
    InvalidDecimals { value: String },
    #[error("invalid XBRL precision value {value:?}: expected INF or a 32-bit unsigned integer")]
    InvalidPrecision { value: String },
}

impl InvalidReportedAccuracy {
    const MAX_DIAGNOSTIC_CHARS: usize = 32;

    fn invalid_decimals(value: &str) -> Self {
        Self::InvalidDecimals {
            value: Self::bounded_text(value),
        }
    }

    fn invalid_precision(value: &str) -> Self {
        Self::InvalidPrecision {
            value: Self::bounded_text(value),
        }
    }

    fn bounded_text(value: &str) -> String {
        let mut kept: String = value.chars().take(Self::MAX_DIAGNOSTIC_CHARS).collect();
        if value.chars().nth(Self::MAX_DIAGNOSTIC_CHARS).is_some() {
            kept.push('…');
        }
        kept
    }

    #[must_use]
    pub fn rejected_value(&self) -> &str {
        match self {
            Self::InvalidDecimals { value } | Self::InvalidPrecision { value } => value,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use proptest::prelude::*;

    fn decimal(value: &str) -> Decimal {
        Decimal::from_str_exact(value).unwrap()
    }

    #[test]
    fn xbrl_accuracy_parsing_preserves_source_semantics() {
        assert_eq!(
            ReportedAccuracy::from_xbrl_decimals("INF"),
            Ok(ReportedAccuracy::Exact(ExactAccuracySource::Decimals))
        );
        assert_eq!(
            ReportedAccuracy::from_xbrl_decimals("-3"),
            Ok(ReportedAccuracy::DecimalPlaces(-3))
        );
        assert_eq!(
            ReportedAccuracy::from_xbrl_precision("INF"),
            Ok(ReportedAccuracy::Exact(ExactAccuracySource::Precision))
        );
        assert_eq!(
            ReportedAccuracy::from_xbrl_precision("0"),
            Ok(ReportedAccuracy::SignificantFigures(0))
        );
    }

    #[test]
    fn malformed_and_oversized_accuracy_is_rejected_with_bounded_diagnostics() {
        for value in ["", "inf", "1.5", "2147483648"] {
            assert!(ReportedAccuracy::from_xbrl_decimals(value).is_err());
        }
        for value in ["", "-1", "1.5", "4294967296"] {
            assert!(ReportedAccuracy::from_xbrl_precision(value).is_err());
        }

        let oversized = "x".repeat(10_000);
        let error = ReportedAccuracy::from_xbrl_decimals(&oversized).unwrap_err();
        assert!(
            error.rejected_value().chars().count()
                <= InvalidReportedAccuracy::MAX_DIAGNOSTIC_CHARS + 1
        );
        assert!(error.to_string().len() <= 256);
    }

    #[test]
    fn precision_inference_matches_xbrl_magnitude_rules() {
        assert_eq!(
            ReportedAccuracy::SignificantFigures(5).inferred_decimals(decimal("123.4567")),
            InferredDecimalAccuracy::DecimalPlaces(2)
        );
        assert_eq!(
            ReportedAccuracy::SignificantFigures(5).inferred_decimals(decimal("12300000")),
            InferredDecimalAccuracy::DecimalPlaces(-3)
        );
        assert_eq!(
            ReportedAccuracy::SignificantFigures(3).inferred_decimals(decimal("-0.0123")),
            InferredDecimalAccuracy::DecimalPlaces(4)
        );
        assert_eq!(
            ReportedAccuracy::SignificantFigures(0).inferred_decimals(decimal("123")),
            InferredDecimalAccuracy::Unknown
        );
        assert_eq!(
            ReportedAccuracy::SignificantFigures(3).inferred_decimals(Decimal::ZERO),
            InferredDecimalAccuracy::Exact
        );
        assert_eq!(
            ReportedAccuracy::DecimalPlaces(-6).inferred_decimals(decimal("1000000")),
            InferredDecimalAccuracy::DecimalPlaces(-6)
        );
    }

    #[test]
    fn reported_number_serializes_decimal_as_a_string() {
        let number = ReportedNumber::new(decimal("100200.00"), ReportedAccuracy::DecimalPlaces(-2));
        let json = serde_json::to_string(&number).unwrap();
        assert!(json.contains(r#""value":"100200.00""#));
        assert_eq!(
            serde_json::from_str::<ReportedNumber>(&json).unwrap(),
            number
        );
        assert_eq!(
            number.inferred_decimals(),
            InferredDecimalAccuracy::DecimalPlaces(-2)
        );
    }

    #[test]
    fn every_accuracy_state_round_trips_without_collapsing() {
        for accuracy in [
            ReportedAccuracy::Exact(ExactAccuracySource::Decimals),
            ReportedAccuracy::Exact(ExactAccuracySource::Precision),
            ReportedAccuracy::DecimalPlaces(-3),
            ReportedAccuracy::SignificantFigures(0),
            ReportedAccuracy::SignificantFigures(7),
        ] {
            let json = serde_json::to_string(&accuracy).unwrap();
            assert_eq!(
                serde_json::from_str::<ReportedAccuracy>(&json).unwrap(),
                accuracy
            );
        }
    }

    proptest! {
        #[test]
        fn reported_numbers_round_trip(
            mantissa in any::<i64>(),
            scale in 0u32..=12,
            decimal_places in -32i32..=32,
        ) {
            let number = ReportedNumber::new(
                Decimal::new(mantissa, scale),
                ReportedAccuracy::DecimalPlaces(decimal_places),
            );
            let json = serde_json::to_string(&number).unwrap();
            prop_assert_eq!(serde_json::from_str::<ReportedNumber>(&json).unwrap(), number);
        }

        #[test]
        fn precision_inference_is_sign_symmetric(
            mantissa in 1i64..=i64::MAX,
            scale in 0u32..=12,
            figures in 1u32..=64,
        ) {
            let positive = Decimal::new(mantissa, scale);
            let negative = -positive;
            let accuracy = ReportedAccuracy::SignificantFigures(figures);
            prop_assert_eq!(
                accuracy.inferred_decimals(positive),
                accuracy.inferred_decimals(negative),
            );
        }
    }
}
