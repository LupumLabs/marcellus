use std::fmt;

use serde::{Deserialize, Deserializer, Serialize, Serializer};

use crate::{KnowledgeTime, LanguageTag, ReportedNumber, UnitExpr};

/// Which observed timestamp governs point-in-time eligibility.
///
/// The choice is part of a temporal policy. No default can silently substitute
/// local ingestion time for regulator or vendor availability.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum KnowledgeTimeBasis {
    FilingAcceptance,
    FirstPublicAvailability,
    VendorObservation,
    LocalIngestion,
}

impl fmt::Display for KnowledgeTimeBasis {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::FilingAcceptance => f.write_str("filing acceptance"),
            Self::FirstPublicAvailability => f.write_str("first public availability"),
            Self::VendorObservation => f.write_str("vendor observation"),
            Self::LocalIngestion => f.write_str("local ingestion"),
        }
    }
}

/// The independently retained publication and observation clocks for a fact.
///
/// Local ingestion is mandatory because every semantic fact crosses a local
/// ingestion boundary. Other clocks remain optional source observations and
/// are never inferred from one another.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize)]
pub struct FactKnowledgeTimes {
    filing_acceptance: Option<KnowledgeTime>,
    first_public_availability: Option<KnowledgeTime>,
    vendor_observation: Option<KnowledgeTime>,
    local_ingestion: KnowledgeTime,
}

impl FactKnowledgeTimes {
    #[must_use]
    pub const fn new(local_ingestion: KnowledgeTime) -> Self {
        Self {
            filing_acceptance: None,
            first_public_availability: None,
            vendor_observation: None,
            local_ingestion,
        }
    }

    #[must_use]
    pub const fn with_filing_acceptance(mut self, time: KnowledgeTime) -> Self {
        self.filing_acceptance = Some(time);
        self
    }

    #[must_use]
    pub const fn with_first_public_availability(mut self, time: KnowledgeTime) -> Self {
        self.first_public_availability = Some(time);
        self
    }

    #[must_use]
    pub const fn with_vendor_observation(mut self, time: KnowledgeTime) -> Self {
        self.vendor_observation = Some(time);
        self
    }

    #[must_use]
    pub const fn get(self, basis: KnowledgeTimeBasis) -> Option<KnowledgeTime> {
        match basis {
            KnowledgeTimeBasis::FilingAcceptance => self.filing_acceptance,
            KnowledgeTimeBasis::FirstPublicAvailability => self.first_public_availability,
            KnowledgeTimeBasis::VendorObservation => self.vendor_observation,
            KnowledgeTimeBasis::LocalIngestion => Some(self.local_ingestion),
        }
    }

    #[must_use]
    pub const fn filing_acceptance(self) -> Option<KnowledgeTime> {
        self.filing_acceptance
    }

    #[must_use]
    pub const fn first_public_availability(self) -> Option<KnowledgeTime> {
        self.first_public_availability
    }

    #[must_use]
    pub const fn vendor_observation(self) -> Option<KnowledgeTime> {
        self.vendor_observation
    }

    #[must_use]
    pub const fn local_ingestion(self) -> KnowledgeTime {
        self.local_ingestion
    }
}

/// A bounded canonical non-numeric fact value.
///
/// This is the post-transformation value, not source markup. Datatype and
/// language applicability are established by the DTS-backed ingestion joint;
/// this type enforces the representation's resource bound.
#[derive(Clone, PartialEq, Eq, Hash)]
pub struct NonNumericFactValue(Box<str>);

impl fmt::Debug for NonNumericFactValue {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("NonNumericFactValue")
            .field("bytes", &self.0.len())
            .finish_non_exhaustive()
    }
}

impl NonNumericFactValue {
    /// Maximum retained value length for one non-numeric fact.
    pub const MAX_BYTES: usize = 64 * 1_024;

    /// Construct a bounded non-numeric semantic value.
    ///
    /// # Errors
    /// Returns [`InvalidNonNumericFactValue`] when `value` exceeds the byte
    /// bound.
    pub fn new(value: &str) -> Result<Self, InvalidNonNumericFactValue> {
        if value.len() > Self::MAX_BYTES {
            return Err(InvalidNonNumericFactValue::TooLong {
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

impl Serialize for NonNumericFactValue {
    fn serialize<S>(&self, serializer: S) -> Result<S::Ok, S::Error>
    where
        S: Serializer,
    {
        serializer.serialize_str(self.as_str())
    }
}

impl<'de> Deserialize<'de> for NonNumericFactValue {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        let value = Box::<str>::deserialize(deserializer)?;
        Self::new(&value).map_err(serde::de::Error::custom)
    }
}

/// Why a canonical non-numeric value could not be retained.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InvalidNonNumericFactValue {
    #[error("non-numeric fact value is {length} bytes; maximum is {maximum}")]
    TooLong { length: usize, maximum: usize },
}

/// A semantic fact value with numeric and non-numeric applicability encoded.
///
/// Numeric facts always carry a unit. Non-numeric facts may carry a language.
/// `None` represents explicit nil without discarding either semantic aspect.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum ReportedFactValue {
    Numeric {
        unit: UnitExpr,
        value: Option<ReportedNumber>,
    },
    NonNumeric {
        language: Option<LanguageTag>,
        value: Option<NonNumericFactValue>,
    },
}

impl ReportedFactValue {
    #[must_use]
    pub const fn numeric(unit: UnitExpr, value: Option<ReportedNumber>) -> Self {
        Self::Numeric { unit, value }
    }

    #[must_use]
    pub const fn non_numeric(
        language: Option<LanguageTag>,
        value: Option<NonNumericFactValue>,
    ) -> Self {
        Self::NonNumeric { language, value }
    }

    #[must_use]
    pub const fn is_nil(&self) -> bool {
        match self {
            Self::Numeric { value, .. } => value.is_none(),
            Self::NonNumeric { value, .. } => value.is_none(),
        }
    }

    #[must_use]
    pub const fn unit(&self) -> Option<&UnitExpr> {
        match self {
            Self::Numeric { unit, .. } => Some(unit),
            Self::NonNumeric { .. } => None,
        }
    }

    #[must_use]
    pub const fn language(&self) -> Option<&LanguageTag> {
        match self {
            Self::Numeric { .. } => None,
            Self::NonNumeric { language, .. } => language.as_ref(),
        }
    }
}
