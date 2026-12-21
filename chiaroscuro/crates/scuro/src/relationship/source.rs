use std::fmt;

use serde::Serialize;

use super::{
    ArcEquivalenceAttributes, ArcUse, ArcroleUri, InvalidRelationshipNetwork,
    RelationshipDisposition, RelationshipKind, RelationshipOrder, RelationshipPriority, network,
};
use crate::{SourcePackageId, SourceSpan};

/// Exact source coordinates for one relationship produced by an `XLink` arc.
///
/// One arc can resolve to several relationships when labels identify multiple
/// endpoints. `expansion_index` distinguishes those relationships without
/// inventing a semantic identity. Supporting spans retain resource evidence
/// such as label, reference, or footnote content.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct RelationshipSource {
    arc: SourceSpan,
    expansion_index: u32,
    supporting: Box<[SourceSpan]>,
}

impl RelationshipSource {
    /// Maximum supporting source ranges retained for one relationship.
    pub const MAX_SUPPORTING_SPANS: usize = 8;

    /// Construct source evidence for one resolved relationship.
    ///
    /// # Errors
    /// Returns [`InvalidRelationshipSource`] when supporting spans exceed the
    /// bound, repeat, or belong to a different source package than the arc.
    pub fn new(
        arc: SourceSpan,
        expansion_index: u32,
        supporting: impl IntoIterator<Item = SourceSpan>,
    ) -> Result<Self, InvalidRelationshipSource> {
        let supporting = supporting.into_iter();
        let capacity = supporting.size_hint().0.min(Self::MAX_SUPPORTING_SPANS);
        let mut canonical = Vec::with_capacity(capacity);
        for span in supporting {
            if canonical.len() == Self::MAX_SUPPORTING_SPANS {
                return Err(InvalidRelationshipSource::TooManySupportingSpans {
                    maximum: Self::MAX_SUPPORTING_SPANS,
                });
            }
            if span.document().package() != arc.document().package() {
                return Err(InvalidRelationshipSource::MixedPackages);
            }
            canonical.push(span);
        }
        canonical.sort_unstable();
        if canonical.windows(2).any(|pair| pair[0] == pair[1]) {
            return Err(InvalidRelationshipSource::DuplicateSupportingSpan);
        }
        Ok(Self {
            arc,
            expansion_index,
            supporting: canonical.into_boxed_slice(),
        })
    }

    #[must_use]
    pub const fn arc(&self) -> SourceSpan {
        self.arc
    }

    #[must_use]
    pub const fn expansion_index(&self) -> u32 {
        self.expansion_index
    }

    pub fn supporting_spans(&self) -> std::slice::Iter<'_, SourceSpan> {
        self.supporting.iter()
    }
}

/// Why resolved relationship source evidence could not be represented.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InvalidRelationshipSource {
    #[error("relationship source exceeds its {maximum}-supporting-span capacity")]
    TooManySupportingSpans { maximum: usize },
    #[error("relationship source repeats a supporting span")]
    DuplicateSupportingSpan,
    #[error("relationship arc and supporting spans belong to different source packages")]
    MixedPackages,
}

/// One source relationship awaiting base-set classification.
#[derive(Clone, PartialEq, Eq, Serialize)]
pub struct RelationshipCandidate<R> {
    source: RelationshipSource,
    arc_use: ArcUse,
    priority: RelationshipPriority,
    order: RelationshipOrder,
    equivalence_attributes: ArcEquivalenceAttributes,
    relationship: R,
}

impl<R> fmt::Debug for RelationshipCandidate<R> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("RelationshipCandidate")
            .field("source", &self.source)
            .field("arc_use", &self.arc_use)
            .field("priority", &self.priority)
            .field("order", &self.order)
            .field("equivalence_attributes", &self.equivalence_attributes)
            .field("relationship_type", &std::any::type_name::<R>())
            .finish_non_exhaustive()
    }
}

impl<R> RelationshipCandidate<R> {
    #[must_use]
    pub const fn new(
        source: RelationshipSource,
        arc_use: ArcUse,
        priority: RelationshipPriority,
        order: RelationshipOrder,
        equivalence_attributes: ArcEquivalenceAttributes,
        relationship: R,
    ) -> Self {
        Self {
            source,
            arc_use,
            priority,
            order,
            equivalence_attributes,
            relationship,
        }
    }

    #[must_use]
    pub const fn source(&self) -> &RelationshipSource {
        &self.source
    }

    #[must_use]
    pub const fn arc_use(&self) -> ArcUse {
        self.arc_use
    }

    #[must_use]
    pub const fn priority(&self) -> &RelationshipPriority {
        &self.priority
    }

    #[must_use]
    pub const fn order(&self) -> RelationshipOrder {
        self.order
    }

    pub(crate) fn charge_network_budget(
        &self,
        package: SourcePackageId,
        arcrole: &ArcroleUri,
        retained_bytes: &mut usize,
        attribute_count: &mut usize,
    ) -> Result<(), InvalidRelationshipNetwork>
    where
        R: RelationshipKind,
    {
        network::validate_relationship_candidate(
            package,
            arcrole,
            self,
            retained_bytes,
            attribute_count,
        )
    }

    #[must_use]
    pub const fn equivalence_attributes(&self) -> &ArcEquivalenceAttributes {
        &self.equivalence_attributes
    }

    #[must_use]
    pub const fn relationship(&self) -> &R {
        &self.relationship
    }

    pub(super) fn classify(
        self,
        disposition: RelationshipDisposition,
    ) -> RelationshipOccurrence<R> {
        RelationshipOccurrence {
            source: self.source,
            arc_use: self.arc_use,
            priority: self.priority,
            order: self.order,
            equivalence_attributes: self.equivalence_attributes,
            disposition,
            relationship: self.relationship,
        }
    }
}

/// One source relationship plus its derived effective-network classification.
#[derive(Clone, PartialEq, Eq, Serialize)]
pub struct RelationshipOccurrence<R> {
    source: RelationshipSource,
    arc_use: ArcUse,
    priority: RelationshipPriority,
    order: RelationshipOrder,
    equivalence_attributes: ArcEquivalenceAttributes,
    disposition: RelationshipDisposition,
    relationship: R,
}

impl<R> fmt::Debug for RelationshipOccurrence<R> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("RelationshipOccurrence")
            .field("source", &self.source)
            .field("arc_use", &self.arc_use)
            .field("priority", &self.priority)
            .field("order", &self.order)
            .field("equivalence_attributes", &self.equivalence_attributes)
            .field("disposition", &self.disposition)
            .field("relationship_type", &std::any::type_name::<R>())
            .finish_non_exhaustive()
    }
}

impl<R> RelationshipOccurrence<R> {
    #[must_use]
    pub const fn source(&self) -> &RelationshipSource {
        &self.source
    }

    #[must_use]
    pub const fn arc_use(&self) -> ArcUse {
        self.arc_use
    }

    #[must_use]
    pub const fn priority(&self) -> &RelationshipPriority {
        &self.priority
    }

    #[must_use]
    pub const fn order(&self) -> RelationshipOrder {
        self.order
    }

    #[must_use]
    pub const fn equivalence_attributes(&self) -> &ArcEquivalenceAttributes {
        &self.equivalence_attributes
    }

    #[must_use]
    pub const fn disposition(&self) -> RelationshipDisposition {
        self.disposition
    }

    pub(super) const fn set_disposition(&mut self, disposition: RelationshipDisposition) {
        self.disposition = disposition;
    }

    #[must_use]
    pub const fn relationship(&self) -> &R {
        &self.relationship
    }
}
