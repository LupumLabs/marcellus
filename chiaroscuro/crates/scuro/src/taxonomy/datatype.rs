use std::fmt;

use serde::{Deserialize, Serialize};

use crate::expanded_name::{ExpandedName, InvalidExpandedName};

/// The expanded name of an XML Schema datatype resolved in a filing DTS.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(transparent)]
pub struct DatatypeId(ExpandedName);

impl DatatypeId {
    /// Construct a bounded datatype expanded name.
    ///
    /// # Errors
    /// Returns [`InvalidExpandedName`] unless the namespace and local name form
    /// a valid bounded expanded name.
    pub fn new(namespace_uri: &str, local_name: &str) -> Result<Self, InvalidExpandedName> {
        ExpandedName::new(namespace_uri, local_name).map(Self)
    }

    #[must_use]
    pub fn namespace_uri(&self) -> &str {
        self.0.namespace_uri()
    }

    #[must_use]
    pub fn local_name(&self) -> &str {
        self.0.local_name()
    }
}

impl fmt::Display for DatatypeId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(&self.0, f)
    }
}

/// The period shape required by an XBRL item declaration.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum ConceptPeriodType {
    Instant,
    Duration,
}

impl fmt::Display for ConceptPeriodType {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Instant => f.write_str("instant"),
            Self::Duration => f.write_str("duration"),
        }
    }
}

/// Unit and value restrictions retained from a numeric item datatype.
///
/// Floating-point and fraction item types are deliberately absent because
/// [`crate::ReportedNumber`] is an exact base-ten decimal. A DTS adapter must
/// classify those types as unsupported rather than narrow their value space.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum NumericDatatype {
    Decimal,
    Integer,
    NonNegativeInteger,
    Monetary,
    Shares,
    Pure,
}

/// Language applicability for a string-derived text item.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum LanguageUsage {
    Forbidden,
    Optional,
    Required,
}

/// Supported non-text value spaces.
///
/// The semantic layer currently supports XML Schema booleans. Other
/// non-numeric, non-text types remain explicit unsupported declarations until
/// their canonical value representation is modeled without loss.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum NonTextDatatype {
    Boolean,
}

/// Aspect family retained for a datatype without a lossless value model.
///
/// This is enough to validate unit and language applicability for nil facts
/// while non-nil values remain rejected.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(tag = "kind", content = "value", rename_all = "snake_case")]
pub enum UnsupportedFactValueType {
    Numeric(NumericDatatype),
    Text(LanguageUsage),
    NonText,
}

/// The fact-relevant classification of a resolved item datatype.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(tag = "kind", content = "value", rename_all = "snake_case")]
pub enum FactValueType {
    Numeric(NumericDatatype),
    Text(LanguageUsage),
    NonText(NonTextDatatype),
    Unsupported(UnsupportedFactValueType),
}

/// A resolved XML Schema datatype and its fact-relevant value-space class.
///
/// This is resolver output. Callers cannot pair an arbitrary datatype name
/// with a contradictory value class.
///
/// ```compile_fail
/// use scuro::{DatatypeId, FactDatatype, FactValueType, NumericDatatype};
///
/// let string = DatatypeId::new("http://www.w3.org/2001/XMLSchema", "string")?;
/// let _forged = FactDatatype::new(
///     string,
///     FactValueType::Numeric(NumericDatatype::Monetary),
/// );
/// # Ok::<(), scuro::InvalidExpandedName>(())
/// ```
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize)]
#[serde(deny_unknown_fields)]
pub struct FactDatatype {
    id: DatatypeId,
    value_type: FactValueType,
}

impl FactDatatype {
    #[must_use]
    pub(crate) const fn new(id: DatatypeId, value_type: FactValueType) -> Self {
        Self { id, value_type }
    }

    #[must_use]
    pub const fn id(&self) -> &DatatypeId {
        &self.id
    }

    #[must_use]
    pub const fn value_type(&self) -> FactValueType {
        self.value_type
    }
}
