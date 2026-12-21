use std::fmt;

use crate::{RawRecord, SourceSpan, TaxonomySet, ValidationFailure};

mod collection;
mod record;
mod validation;
mod value;

pub(crate) use collection::SemanticFactCollectionId;
pub use collection::{InvalidSemanticFactCollection, SemanticFactCollection};
pub use record::{FactAspects, FactCandidate, ReportedFact, ValidatedFact};
pub use validation::InvalidSemanticFact;
pub use value::{
    FactKnowledgeTimes, InvalidNonNumericFactValue, KnowledgeTimeBasis, NonNumericFactValue,
    ReportedFactValue,
};

/// A failed fact-validation transition retaining its source-faithful candidate.
///
/// The evidence-bearing failure is boxed so `Result<ValidatedFact, _>` remains
/// cheap to move despite preserving the complete candidate on the error path.
#[derive(Clone, PartialEq, Eq)]
pub struct FactValidationFailure(Box<ValidationFailure<FactCandidate, InvalidSemanticFact>>);

impl fmt::Debug for FactValidationFailure {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("FactValidationFailure")
            .field("source", &self.source())
            .field("error", self.error())
            .finish_non_exhaustive()
    }
}

impl fmt::Display for FactValidationFailure {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self.error(), f)
    }
}

impl std::error::Error for FactValidationFailure {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        Some(self.error())
    }
}

impl FactValidationFailure {
    #[must_use]
    pub const fn source(&self) -> SourceSpan {
        self.0.source()
    }

    #[must_use]
    pub const fn raw(&self) -> &FactCandidate {
        self.0.raw()
    }

    #[must_use]
    pub const fn error(&self) -> &InvalidSemanticFact {
        self.0.error()
    }

    #[must_use]
    pub fn into_parts(self) -> (RawRecord<FactCandidate>, InvalidSemanticFact) {
        self.0.into_parts()
    }
}

/// Fact candidate bound to source bytes by a trusted parser.
///
/// The private representation prevents generic raw records from acquiring this
/// capability through caller-supplied source spans.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ParsedFactCandidate(RawRecord<FactCandidate>);

impl ParsedFactCandidate {
    pub(crate) const fn from_raw(raw: RawRecord<FactCandidate>) -> Self {
        Self(raw)
    }

    /// Validate this parsed candidate against its source package's DTS projection.
    ///
    /// Success retains the raw candidate beside the semantic fact. Failure
    /// retains the same evidence with a decision-oriented typed diagnostic.
    ///
    /// # Errors
    /// Returns [`FactValidationFailure`] when the taxonomy belongs to another
    /// package or any concept, period, value, unit, language, nil, or reported
    /// dimension claim is incompatible with the resolved DTS declarations.
    pub fn validate_fact(
        self,
        taxonomy: &TaxonomySet,
    ) -> Result<ValidatedFact, FactValidationFailure> {
        self.0
            .validate(|candidate, source| {
                validation::validate_candidate(candidate, source, taxonomy)
            })
            .map_err(|failure| FactValidationFailure(Box::new(failure)))
    }
}

#[cfg(test)]
impl RawRecord<FactCandidate> {
    pub(crate) fn validate_fact(
        self,
        taxonomy: &TaxonomySet,
    ) -> Result<ValidatedFact, FactValidationFailure> {
        ParsedFactCandidate(self).validate_fact(taxonomy)
    }
}

#[cfg(test)]
mod tests;
