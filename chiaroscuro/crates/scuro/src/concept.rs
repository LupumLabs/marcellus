use std::fmt;

use serde::{Deserialize, Serialize};

use crate::expanded_name::{ExpandedName, InvalidExpandedName};

/// The expanded name of an XBRL taxonomy concept.
///
/// Prefixes and labels are not identities. The namespace URI distinguishes
/// taxonomy releases and extension namespaces, allowing US GAAP, IFRS, and
/// filer-defined concepts to coexist without a closed concept enum. Complete
/// interpretation also requires the filing's taxonomy-set provenance.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(transparent)]
pub struct ConceptId(ExpandedName);

impl ConceptId {
    pub const MAX_NAMESPACE_BYTES: usize = ExpandedName::MAX_NAMESPACE_BYTES;
    pub const MAX_LOCAL_NAME_BYTES: usize = ExpandedName::MAX_LOCAL_NAME_BYTES;

    /// Construct a bounded concept expanded name.
    ///
    /// # Errors
    /// Returns [`InvalidExpandedName`] unless the namespace is bounded and
    /// non-empty and the local name is a bounded XML `NCName`.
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

impl fmt::Display for ConceptId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(&self.0, f)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use proptest::prelude::*;

    const US_GAAP_NAMESPACE: &str = "http://fasb.org/us-gaap/2026";
    const IFRS_NAMESPACE: &str = "https://xbrl.ifrs.org/taxonomy/2025-03-27/ifrs-full";

    #[test]
    fn gaap_ifrs_and_extension_concepts_share_no_implicit_identity() {
        let gaap = ConceptId::new(US_GAAP_NAMESPACE, "Assets").unwrap();
        let ifrs = ConceptId::new(IFRS_NAMESPACE, "Assets").unwrap();
        let extension = ConceptId::new("https://example.com/taxonomy/2026", "Assets").unwrap();

        assert_ne!(gaap, ifrs);
        assert_ne!(gaap, extension);
        assert_ne!(ifrs, extension);
        assert_eq!(gaap.local_name(), "Assets");
        assert_eq!(ifrs.namespace_uri(), IFRS_NAMESPACE);
    }

    #[test]
    fn json_round_trip_preserves_expanded_identity() {
        let concept = ConceptId::new(IFRS_NAMESPACE, "Revenue").unwrap();
        let json = serde_json::to_string(&concept).unwrap();
        assert_eq!(serde_json::from_str::<ConceptId>(&json).unwrap(), concept);
    }

    proptest! {
        #[test]
        fn valid_ascii_concepts_round_trip(
            namespace_suffix in "[a-z]{1,24}",
            local_name in "[A-Za-z_][A-Za-z0-9_.-]{0,31}",
        ) {
            let namespace = format!("https://example.com/{namespace_suffix}");
            let concept = ConceptId::new(&namespace, &local_name).unwrap();
            let json = serde_json::to_string(&concept).unwrap();
            prop_assert_eq!(serde_json::from_str::<ConceptId>(&json).unwrap(), concept);
        }
    }
}
