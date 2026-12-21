use std::fmt;

use serde::{Deserialize, Serialize};

use crate::Currency;
use crate::expanded_name::{ExpandedName, InvalidExpandedName};

mod expression;

pub use expression::{InvalidUnitExpr, UnitExpr};

/// An expanded-name measure used as a factor in a [`UnitExpr`].
///
/// Namespace prefixes are document-local aliases and are therefore not part of
/// the identity. The namespace URI and local name remain separate so extension
/// measures round-trip without being confused with display syntax.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(transparent)]
pub struct MeasureId(ExpandedName);

impl MeasureId {
    /// XBRL namespace for ISO 4217 currency measures.
    pub const ISO_4217_NAMESPACE: &'static str = "http://www.xbrl.org/2003/iso4217";

    /// Namespace for XBRL instance measures such as `shares` and `pure`.
    pub const XBRL_INSTANCE_NAMESPACE: &'static str = "http://www.xbrl.org/2003/instance";

    /// Maximum retained namespace URI length in bytes.
    pub const MAX_NAMESPACE_BYTES: usize = ExpandedName::MAX_NAMESPACE_BYTES;

    /// Maximum retained local-name length in bytes.
    pub const MAX_LOCAL_NAME_BYTES: usize = ExpandedName::MAX_LOCAL_NAME_BYTES;

    /// Construct a bounded expanded-name measure.
    ///
    /// This validates the stable expanded identity, not taxonomy membership.
    /// The XBRL parsing edge remains responsible for `QName` resolution and
    /// schema validation.
    ///
    /// # Errors
    /// Returns [`InvalidExpandedName`] unless the namespace is bounded and
    /// non-empty and the local name is a bounded XML `NCName`.
    pub fn new(namespace_uri: &str, local_name: &str) -> Result<Self, InvalidExpandedName> {
        ExpandedName::new(namespace_uri, local_name).map(Self)
    }

    /// The ISO 4217 measure for `currency`.
    #[must_use]
    pub fn currency(currency: Currency) -> Self {
        Self::from_valid_parts(Self::ISO_4217_NAMESPACE, currency.as_str())
    }

    /// The XBRL shares measure.
    #[must_use]
    pub fn shares() -> Self {
        Self::from_valid_parts(Self::XBRL_INSTANCE_NAMESPACE, "shares")
    }

    /// The XBRL pure-number measure.
    #[must_use]
    pub fn pure() -> Self {
        Self::from_valid_parts(Self::XBRL_INSTANCE_NAMESPACE, "pure")
    }

    #[must_use]
    pub fn namespace_uri(&self) -> &str {
        self.0.namespace_uri()
    }

    #[must_use]
    pub fn local_name(&self) -> &str {
        self.0.local_name()
    }

    /// Return the currency when this is a structurally valid ISO 4217 measure.
    #[must_use]
    pub fn as_currency(&self) -> Option<Currency> {
        (self.namespace_uri() == Self::ISO_4217_NAMESPACE)
            .then(|| Currency::new(self.local_name()).ok())
            .flatten()
    }

    #[must_use]
    pub fn is_shares(&self) -> bool {
        self.is_xbrl_measure("shares")
    }

    #[must_use]
    pub fn is_pure(&self) -> bool {
        self.is_xbrl_measure("pure")
    }

    fn from_valid_parts(namespace_uri: &str, local_name: &str) -> Self {
        Self(ExpandedName::from_valid_parts(namespace_uri, local_name))
    }

    fn is_xbrl_measure(&self, local_name: &str) -> bool {
        self.namespace_uri() == Self::XBRL_INSTANCE_NAMESPACE && self.local_name() == local_name
    }
}

impl fmt::Display for MeasureId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(&self.0, f)
    }
}

#[cfg(test)]
mod tests;
