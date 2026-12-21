use std::borrow::Cow;
use std::cmp::Ordering;
use std::fmt;
use std::mem::size_of;

use rust_decimal::Decimal;
use serde::{Deserialize, Deserializer, Serialize, Serializer};

use super::{ALLOCATION_OVERHEAD_BYTES, boxed_str_bytes, is_xml_whitespace};
use crate::expanded_name::{is_xml_character, validate_ncname};

/// The XBRL `use` value retained from a source arc.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum ArcUse {
    /// The relationship is eligible for the effective network.
    Optional,
    /// The relationship participates only in prohibition processing.
    Prohibited,
}

/// A bounded canonical XML Schema integer used for XBRL arc priority.
///
/// XBRL does not impose a machine-integer range. Canonical decimal text keeps
/// that semantic range independent of the host architecture while the digit
/// and lexical bounds make untrusted attributes safe to retain.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct RelationshipPriority(Box<str>);

impl RelationshipPriority {
    /// Maximum digits retained from one priority value.
    pub const MAX_DIGITS: usize = 256;
    /// Maximum source lexical length accepted before whitespace normalization.
    pub const MAX_LEXICAL_BYTES: usize = 1_024;

    /// Parse and canonicalize an XML Schema integer priority.
    ///
    /// XML whitespace surrounding the value is removed, a leading plus and
    /// zero padding are discarded, and negative zero becomes zero.
    ///
    /// # Errors
    /// Returns [`InvalidRelationshipPriority`] when the lexical value is
    /// malformed or exceeds a resource bound.
    pub fn new(value: &str) -> Result<Self, InvalidRelationshipPriority> {
        if value.len() > Self::MAX_LEXICAL_BYTES {
            return Err(InvalidRelationshipPriority::TooLong {
                length: value.len(),
                maximum: Self::MAX_LEXICAL_BYTES,
            });
        }
        let trimmed = value.trim_matches(is_xml_whitespace);
        if trimmed.is_empty() {
            return Err(InvalidRelationshipPriority::Empty);
        }
        let leading_whitespace = value.len() - value.trim_start_matches(is_xml_whitespace).len();
        let (negative, digits, digit_offset) = match trimmed.as_bytes()[0] {
            b'-' => (true, &trimmed[1..], 1),
            b'+' => (false, &trimmed[1..], 1),
            _ => (false, trimmed, 0),
        };
        if digits.is_empty() {
            return Err(InvalidRelationshipPriority::MissingDigits);
        }
        if let Some((index, _)) = digits
            .bytes()
            .enumerate()
            .find(|(_, byte)| !byte.is_ascii_digit())
        {
            return Err(InvalidRelationshipPriority::InvalidCharacter {
                index: leading_whitespace + digit_offset + index,
            });
        }
        if digits.len() > Self::MAX_DIGITS {
            return Err(InvalidRelationshipPriority::TooManyDigits {
                digits: digits.len(),
                maximum: Self::MAX_DIGITS,
            });
        }
        let magnitude = digits.trim_start_matches('0');
        if magnitude.is_empty() {
            return Ok(Self("0".into()));
        }
        let mut canonical = String::with_capacity(magnitude.len() + usize::from(negative));
        if negative {
            canonical.push('-');
        }
        canonical.push_str(magnitude);
        Ok(Self(canonical.into_boxed_str()))
    }

    #[must_use]
    pub fn as_str(&self) -> &str {
        &self.0
    }

    fn magnitude(&self) -> &str {
        self.as_str().strip_prefix('-').unwrap_or(self.as_str())
    }

    fn is_negative(&self) -> bool {
        self.as_str().starts_with('-')
    }

    pub(super) fn retained_bytes(&self) -> usize {
        boxed_str_bytes(self.as_str())
    }
}

impl Default for RelationshipPriority {
    fn default() -> Self {
        Self("0".into())
    }
}

impl fmt::Display for RelationshipPriority {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

impl PartialOrd for RelationshipPriority {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for RelationshipPriority {
    fn cmp(&self, other: &Self) -> Ordering {
        match (self.is_negative(), other.is_negative()) {
            (true, false) => Ordering::Less,
            (false, true) => Ordering::Greater,
            (false, false) => self
                .magnitude()
                .len()
                .cmp(&other.magnitude().len())
                .then_with(|| self.magnitude().cmp(other.magnitude())),
            (true, true) => other
                .magnitude()
                .len()
                .cmp(&self.magnitude().len())
                .then_with(|| other.magnitude().cmp(self.magnitude())),
        }
    }
}

impl Serialize for RelationshipPriority {
    fn serialize<S>(&self, serializer: S) -> Result<S::Ok, S::Error>
    where
        S: Serializer,
    {
        serializer.serialize_str(self.as_str())
    }
}

impl<'de> Deserialize<'de> for RelationshipPriority {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        let value = Cow::<'de, str>::deserialize(deserializer)?;
        Self::new(&value).map_err(serde::de::Error::custom)
    }
}

/// Why an XBRL arc priority could not be represented.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InvalidRelationshipPriority {
    #[error("relationship priority must not be empty")]
    Empty,
    #[error("relationship priority is {length} bytes; lexical maximum is {maximum}")]
    TooLong { length: usize, maximum: usize },
    #[error("relationship priority must contain at least one digit")]
    MissingDigits,
    #[error("relationship priority has {digits} digits; maximum is {maximum}")]
    TooManyDigits { digits: usize, maximum: usize },
    #[error("relationship priority has an invalid character at byte {index}")]
    InvalidCharacter { index: usize },
}

/// The result of XBRL prohibition and overriding for one resolved relationship.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum RelationshipDisposition {
    /// This relationship participates in the effective network.
    Effective,
    /// The selected highest-priority equivalent superseded this relationship.
    Overridden,
    /// A highest-priority prohibiting relationship excluded this relationship.
    Prohibited,
    /// This source relationship is itself prohibiting and is never effective.
    Prohibiting,
}

impl RelationshipDisposition {
    #[must_use]
    pub const fn is_effective(self) -> bool {
        matches!(self, Self::Effective)
    }
}

/// The numeric order attached to an XBRL arc.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(transparent)]
pub struct RelationshipOrder(Decimal);

impl RelationshipOrder {
    #[must_use]
    pub const fn new(value: Decimal) -> Self {
        Self(value)
    }

    #[must_use]
    pub const fn value(self) -> Decimal {
        self.0
    }
}

impl Default for RelationshipOrder {
    fn default() -> Self {
        Self(Decimal::ONE)
    }
}

/// The expanded name of an additional non-exempt XBRL arc attribute.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
pub struct ArcAttributeName {
    namespace_uri: Box<str>,
    local_name: Box<str>,
}

impl ArcAttributeName {
    /// Maximum retained namespace URI length in bytes.
    pub const MAX_NAMESPACE_BYTES: usize = 4_096;
    /// Maximum retained local name length in bytes.
    pub const MAX_LOCAL_NAME_BYTES: usize = 256;

    /// Construct an attribute expanded name. Unqualified attributes use an
    /// empty namespace URI.
    ///
    /// # Errors
    /// Returns [`InvalidArcAttributeName`] when either component is malformed
    /// or exceeds its bound.
    pub fn new(namespace_uri: &str, local_name: &str) -> Result<Self, InvalidArcAttributeName> {
        if namespace_uri.len() > Self::MAX_NAMESPACE_BYTES {
            return Err(InvalidArcAttributeName::NamespaceTooLong {
                length: namespace_uri.len(),
                maximum: Self::MAX_NAMESPACE_BYTES,
            });
        }
        if namespace_uri
            .chars()
            .any(|character| character.is_control() || character.is_whitespace())
        {
            return Err(InvalidArcAttributeName::InvalidNamespace);
        }
        if local_name.len() > Self::MAX_LOCAL_NAME_BYTES {
            return Err(InvalidArcAttributeName::LocalNameTooLong {
                length: local_name.len(),
                maximum: Self::MAX_LOCAL_NAME_BYTES,
            });
        }
        validate_ncname(local_name).map_err(|_| InvalidArcAttributeName::InvalidLocalName)?;
        Ok(Self {
            namespace_uri: namespace_uri.into(),
            local_name: local_name.into(),
        })
    }

    #[must_use]
    pub fn namespace_uri(&self) -> &str {
        &self.namespace_uri
    }

    #[must_use]
    pub fn local_name(&self) -> &str {
        &self.local_name
    }

    fn is_exempt(&self) -> bool {
        matches!(
            self.namespace_uri(),
            "http://www.w3.org/2000/xmlns/" | "http://www.w3.org/1999/xlink"
        ) || (self.namespace_uri().is_empty() && matches!(self.local_name(), "use" | "priority"))
    }

    fn is_lifted(&self) -> bool {
        self.namespace_uri().is_empty() && self.local_name() == "order"
    }
}

/// Why an arc-attribute expanded name could not be represented.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InvalidArcAttributeName {
    #[error("arc attribute namespace URI is {length} bytes; maximum is {maximum}")]
    NamespaceTooLong { length: usize, maximum: usize },
    #[error("arc attribute namespace URI contains whitespace or a control character")]
    InvalidNamespace,
    #[error("arc attribute local name is {length} bytes; maximum is {maximum}")]
    LocalNameTooLong { length: usize, maximum: usize },
    #[error("arc attribute local name is not an XML NCName")]
    InvalidLocalName,
}

/// One additional non-exempt arc attribute in its schema-normalized form.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Serialize)]
pub struct ArcEquivalenceAttribute {
    name: ArcAttributeName,
    value: Box<str>,
}

impl ArcEquivalenceAttribute {
    /// Maximum retained schema-normalized value length in bytes.
    pub const MAX_VALUE_BYTES: usize = 4_096;

    /// Construct one attribute participating in relationship equivalence.
    ///
    /// # Errors
    /// Returns [`InvalidArcEquivalenceAttributes`] when `value` is oversized
    /// or is not XML-compatible.
    pub fn new(
        name: ArcAttributeName,
        value: &str,
    ) -> Result<Self, InvalidArcEquivalenceAttributes> {
        if value.len() > Self::MAX_VALUE_BYTES {
            return Err(InvalidArcEquivalenceAttributes::ValueTooLong {
                length: value.len(),
                maximum: Self::MAX_VALUE_BYTES,
            });
        }
        if let Some((index, _)) = value
            .char_indices()
            .find(|(_, character)| !is_xml_character(*character))
        {
            return Err(InvalidArcEquivalenceAttributes::InvalidXmlCharacter { index });
        }
        Ok(Self {
            name,
            value: value.into(),
        })
    }

    #[must_use]
    pub const fn name(&self) -> &ArcAttributeName {
        &self.name
    }

    #[must_use]
    pub fn value(&self) -> &str {
        &self.value
    }
}

impl fmt::Debug for ArcEquivalenceAttribute {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ArcEquivalenceAttribute")
            .field("name", &self.name)
            .field("value_bytes", &self.value.len())
            .finish_non_exhaustive()
    }
}

/// Canonical additional attributes participating in XBRL arc equivalence.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Serialize, Default)]
#[serde(transparent)]
pub struct ArcEquivalenceAttributes(Box<[ArcEquivalenceAttribute]>);

impl ArcEquivalenceAttributes {
    /// Maximum additional non-exempt attributes retained for one arc.
    pub const MAX_ATTRIBUTES: usize = 64;
    /// Maximum aggregate attribute value bytes retained for one arc.
    pub const MAX_VALUE_BYTES: usize = 64 * 1_024;

    /// Construct a canonical non-exempt attribute set.
    ///
    /// `use`, `priority`, `xlink:*`, and namespace declarations are exempt
    /// under XBRL 2.1 and rejected here rather than accidentally influencing
    /// equivalence.
    ///
    /// # Errors
    /// Returns [`InvalidArcEquivalenceAttributes`] for an exempt or duplicate
    /// name or when a collection bound is exceeded.
    pub fn try_from_attributes(
        attributes: impl IntoIterator<Item = ArcEquivalenceAttribute>,
    ) -> Result<Self, InvalidArcEquivalenceAttributes> {
        let attributes = attributes.into_iter();
        let capacity = attributes.size_hint().0.min(Self::MAX_ATTRIBUTES);
        let mut canonical = Vec::with_capacity(capacity);
        let mut value_bytes = 0_usize;
        for attribute in attributes {
            if canonical.len() == Self::MAX_ATTRIBUTES {
                return Err(InvalidArcEquivalenceAttributes::TooManyAttributes {
                    maximum: Self::MAX_ATTRIBUTES,
                });
            }
            if attribute.name.is_exempt() {
                return Err(InvalidArcEquivalenceAttributes::ExemptAttribute);
            }
            if attribute.name.is_lifted() {
                return Err(InvalidArcEquivalenceAttributes::LiftedAttribute);
            }
            value_bytes = value_bytes.checked_add(attribute.value.len()).ok_or(
                InvalidArcEquivalenceAttributes::TooManyValueBytes {
                    maximum: Self::MAX_VALUE_BYTES,
                },
            )?;
            if value_bytes > Self::MAX_VALUE_BYTES {
                return Err(InvalidArcEquivalenceAttributes::TooManyValueBytes {
                    maximum: Self::MAX_VALUE_BYTES,
                });
            }
            canonical.push(attribute);
        }
        canonical.sort_unstable_by(|left, right| left.name.cmp(&right.name));
        if canonical
            .windows(2)
            .any(|pair| pair[0].name == pair[1].name)
        {
            return Err(InvalidArcEquivalenceAttributes::DuplicateAttribute);
        }
        Ok(Self(canonical.into_boxed_slice()))
    }

    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    pub(super) fn len(&self) -> usize {
        self.0.len()
    }

    pub fn iter(&self) -> std::slice::Iter<'_, ArcEquivalenceAttribute> {
        self.0.iter()
    }

    pub(super) fn retained_bytes(&self) -> usize {
        let attributes = self
            .0
            .iter()
            .map(|attribute| {
                size_of::<ArcEquivalenceAttribute>()
                    + 3 * ALLOCATION_OVERHEAD_BYTES
                    + attribute.name.namespace_uri.len()
                    + attribute.name.local_name.len()
                    + attribute.value.len()
            })
            .sum::<usize>();
        attributes
            + if self.is_empty() {
                0
            } else {
                ALLOCATION_OVERHEAD_BYTES
            }
    }
}

impl<'a> IntoIterator for &'a ArcEquivalenceAttributes {
    type Item = &'a ArcEquivalenceAttribute;
    type IntoIter = std::slice::Iter<'a, ArcEquivalenceAttribute>;

    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

/// Why additional arc-equivalence attributes could not be represented.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InvalidArcEquivalenceAttributes {
    #[error("arc equivalence set exceeds its {maximum}-attribute capacity")]
    TooManyAttributes { maximum: usize },
    #[error("arc equivalence attributes exceed their {maximum}-byte value capacity")]
    TooManyValueBytes { maximum: usize },
    #[error("arc equivalence attribute value is {length} bytes; maximum is {maximum}")]
    ValueTooLong { length: usize, maximum: usize },
    #[error("arc equivalence attribute value has an invalid XML character at byte {index}")]
    InvalidXmlCharacter { index: usize },
    #[error("arc equivalence attributes must not include use, priority, xlink, or xmlns data")]
    ExemptAttribute,
    #[error("arc equivalence attributes must not repeat attributes represented by typed fields")]
    LiftedAttribute,
    #[error("arc equivalence set repeats an attribute name")]
    DuplicateAttribute,
}
