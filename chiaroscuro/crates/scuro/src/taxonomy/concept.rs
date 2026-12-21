use serde::Serialize;

use super::{ConceptPeriodType, FactDatatype, expanded_name_bytes};
use crate::{ConceptId, SourceSpan};

/// One item declaration resolved from the filing's discoverable taxonomy set.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize)]
pub struct ConceptDeclaration {
    source: SourceSpan,
    concept: ConceptId,
    datatype: FactDatatype,
    period_type: ConceptPeriodType,
    abstract_item: bool,
    nillable: bool,
}

impl ConceptDeclaration {
    #[must_use]
    pub(crate) const fn new(
        source: SourceSpan,
        concept: ConceptId,
        datatype: FactDatatype,
        period_type: ConceptPeriodType,
        abstract_item: bool,
        nillable: bool,
    ) -> Self {
        Self {
            source,
            concept,
            datatype,
            period_type,
            abstract_item,
            nillable,
        }
    }

    #[must_use]
    pub const fn source(&self) -> SourceSpan {
        self.source
    }

    #[must_use]
    pub const fn concept(&self) -> &ConceptId {
        &self.concept
    }

    #[must_use]
    pub const fn datatype(&self) -> &FactDatatype {
        &self.datatype
    }

    #[must_use]
    pub const fn period_type(&self) -> ConceptPeriodType {
        self.period_type
    }

    #[must_use]
    pub const fn is_abstract(&self) -> bool {
        self.abstract_item
    }

    #[must_use]
    pub const fn is_nillable(&self) -> bool {
        self.nillable
    }

    pub(crate) fn retained_bytes(&self) -> usize {
        expanded_name_bytes(self.concept.namespace_uri(), self.concept.local_name())
            + expanded_name_bytes(
                self.datatype.id().namespace_uri(),
                self.datatype.id().local_name(),
            )
    }
}
