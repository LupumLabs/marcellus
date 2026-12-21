use std::fmt;

use serde::de::Visitor;
use serde::{Deserialize, Deserializer, Serialize};

mod observation;
mod schema;
mod statement;
mod value;

pub use observation::VendorObservation;
pub use schema::{
    BalanceSheetSection, CashFlowStatementSection, IncomeStatementSection, RatiosSection,
    SegmentsSection, VendorDerivedStatistic, VendorMetric, VendorMetricRole, VendorPeriod,
    VendorPeriodKind, VendorPeriodicity, VendorSource, VendorStatementKind, VendorStatementSection,
    VendorValueKind,
};
pub use statement::{InvalidVendorStatement, VendorStatement, VendorStatementObservation};
#[cfg(test)]
use value::MAX_RAW_VALUE_BYTES;
pub use value::{
    InvalidVendorDecimal, VendorCurrencyMarker, VendorCurrencyScale, VendorDecimal,
    VendorDisplayedUnit, VendorNumericContext, VendorNumericGrammar, VendorRawValue,
};

const MAX_ID_BYTES: usize = 256;
const MAX_ENTITY_KEY_BYTES: usize = 1_024;
const MAX_TEXT_BYTES: usize = 1_024;

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
#[serde(transparent)]
struct NonEmptyText<const MAX: usize>(Box<str>);

impl<const MAX: usize> NonEmptyText<MAX> {
    fn new(field: &'static str, value: &str) -> Result<Self, InvalidVendorText> {
        if value.trim().is_empty() {
            return Err(InvalidVendorText::Empty { field });
        }
        if value.len() > MAX {
            return Err(InvalidVendorText::TooLong {
                field,
                length: value.len(),
                maximum: MAX,
            });
        }
        Ok(Self(value.into()))
    }

    fn as_str(&self) -> &str {
        &self.0
    }
}

struct NonEmptyTextVisitor<const MAX: usize> {
    field: &'static str,
}

impl<const MAX: usize> NonEmptyTextVisitor<MAX> {
    const fn new(field: &'static str) -> Self {
        Self { field }
    }
}

impl<const MAX: usize> Visitor<'_> for NonEmptyTextVisitor<MAX> {
    type Value = NonEmptyText<MAX>;

    fn expecting(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            formatter,
            "a non-empty vendor {} of at most {MAX} bytes",
            self.field
        )
    }

    fn visit_str<E>(self, value: &str) -> Result<Self::Value, E>
    where
        E: serde::de::Error,
    {
        NonEmptyText::new(self.field, value).map_err(E::custom)
    }

    fn visit_string<E>(self, value: String) -> Result<Self::Value, E>
    where
        E: serde::de::Error,
    {
        if value.trim().is_empty() {
            return Err(E::custom(InvalidVendorText::Empty { field: self.field }));
        }
        if value.len() > MAX {
            return Err(E::custom(InvalidVendorText::TooLong {
                field: self.field,
                length: value.len(),
                maximum: MAX,
            }));
        }
        Ok(NonEmptyText(value.into_boxed_str()))
    }
}

fn deserialize_non_empty_text<'de, D, const MAX: usize>(
    deserializer: D,
    field: &'static str,
) -> Result<NonEmptyText<MAX>, D::Error>
where
    D: Deserializer<'de>,
{
    deserializer.deserialize_str(NonEmptyTextVisitor::new(field))
}

fn deserialize_metric_label<'de, D>(
    deserializer: D,
) -> Result<NonEmptyText<MAX_TEXT_BYTES>, D::Error>
where
    D: Deserializer<'de>,
{
    deserialize_non_empty_text(deserializer, "metric label")
}

fn deserialize_source_section<'de, D>(
    deserializer: D,
) -> Result<NonEmptyText<MAX_TEXT_BYTES>, D::Error>
where
    D: Deserializer<'de>,
{
    deserialize_non_empty_text(deserializer, "source section")
}

fn deserialize_statement_title<'de, D>(
    deserializer: D,
) -> Result<NonEmptyText<MAX_TEXT_BYTES>, D::Error>
where
    D: Deserializer<'de>,
{
    deserialize_non_empty_text(deserializer, "statement title")
}

/// Why vendor-provided identity or display text could not be retained.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InvalidVendorText {
    #[error("vendor {field} must not be empty")]
    Empty { field: &'static str },
    #[error("vendor {field} is {length} bytes; maximum is {maximum}")]
    TooLong {
        field: &'static str,
        length: usize,
        maximum: usize,
    },
}

macro_rules! vendor_id {
    ($name:ident, $field:literal, $maximum:expr) => {
        #[doc = concat!("A bounded vendor ", $field, ".")]
        #[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
        #[serde(transparent)]
        pub struct $name(NonEmptyText<$maximum>);

        impl $name {
            /// Construct a bounded, non-empty identifier.
            ///
            /// # Errors
            /// Returns [`InvalidVendorText`] when the identifier is empty or oversized.
            pub fn new(value: &str) -> Result<Self, InvalidVendorText> {
                NonEmptyText::new($field, value).map(Self)
            }

            #[must_use]
            pub fn as_str(&self) -> &str {
                self.0.as_str()
            }
        }

        impl<'de> Deserialize<'de> for $name {
            fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
            where
                D: Deserializer<'de>,
            {
                deserialize_non_empty_text(deserializer, $field).map(Self)
            }
        }
    };
}

vendor_id!(VendorId, "source ID", MAX_ID_BYTES);
vendor_id!(VendorEntityKey, "entity key", MAX_ENTITY_KEY_BYTES);
vendor_id!(VendorDatasetId, "dataset ID", MAX_ID_BYTES);
vendor_id!(VendorMetricSchemaId, "metric schema ID", MAX_ID_BYTES);
vendor_id!(VendorMetricId, "metric ID", MAX_ID_BYTES);
vendor_id!(VendorPeriodId, "period ID", MAX_ID_BYTES);

#[cfg(test)]
mod tests;
