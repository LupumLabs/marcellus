use std::collections::btree_map::Entry;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::mem;

use serde::Serialize;

use crate::{
    ArcroleUri, CalculationNetwork, CalculationWeight, ConceptId, RelationshipNetworkId,
    RelationshipSource, SemanticFactCollection, SourcePackageId, StatementSelectionRequest,
};

mod arithmetic;
mod evaluation;

pub use evaluation::{
    IndeterminateReconciliation, InvalidReconciliationEvaluation, ReconciliationEvaluation,
    ReconciliationOutcome, ReconciliationReport,
};

#[cfg(test)]
use arithmetic::{ExactDecimal, accuracy_radius};
#[cfg(test)]
use evaluation::ComparisonBudget;

const ALLOCATION_OVERHEAD_BYTES: usize = 16;

/// One provenance-bearing contribution to a summation assertion.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct SummationTerm {
    contributor: ConceptId,
    weight: CalculationWeight,
    source: RelationshipSource,
}

impl SummationTerm {
    #[must_use]
    pub const fn contributor(&self) -> &ConceptId {
        &self.contributor
    }

    #[must_use]
    pub const fn weight(&self) -> CalculationWeight {
        self.weight
    }

    #[must_use]
    pub const fn source(&self) -> &RelationshipSource {
        &self.source
    }
}

/// One filer- or taxonomy-provided weighted total from an effective calculation network.
///
/// Terms are non-empty, unique by contributor, and sorted by concept identity.
/// The network identity and each effective arc's source coordinate retain the
/// assertion's filing-package provenance.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct SummationAssertion {
    network: RelationshipNetworkId,
    total: ConceptId,
    terms: Box<[SummationTerm]>,
}

impl SummationAssertion {
    /// Maximum contributors retained by one assertion.
    pub const MAX_TERMS: usize = 16_384;

    #[must_use]
    pub const fn network(&self) -> &RelationshipNetworkId {
        &self.network
    }

    #[must_use]
    pub const fn total(&self) -> &ConceptId {
        &self.total
    }

    pub fn terms(&self) -> std::slice::Iter<'_, SummationTerm> {
        self.terms.iter()
    }
}

/// A bounded package-specific set of reconciliation laws.
///
/// Inclusion is the completeness policy: every assertion in the profile is
/// required, and an absent total therefore evaluates as indeterminate rather
/// than silently becoming inapplicable.
#[derive(Clone, PartialEq, Eq, Serialize)]
pub struct ReconciliationProfile {
    package: SourcePackageId,
    assertions: Box<[SummationAssertion]>,
    retained_bytes: usize,
}

impl fmt::Debug for ReconciliationProfile {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ReconciliationProfile")
            .field("package", &self.package)
            .field("assertions", &self.assertions.len())
            .field("retained_bytes", &self.retained_bytes)
            .finish_non_exhaustive()
    }
}

impl ReconciliationProfile {
    /// Maximum calculation networks consumed by one profile.
    pub const MAX_NETWORKS: usize = StatementSelectionRequest::MAX_NETWORKS;
    /// Maximum assertions retained by one profile.
    pub const MAX_ASSERTIONS: usize = 16_384;
    /// Maximum terms retained across one profile.
    pub const MAX_TERMS: usize = 131_072;
    /// Maximum aggregate assertion payload retained by one profile.
    pub const MAX_RETAINED_BYTES: usize = 64 * 1_024 * 1_024;
    /// Maximum fact comparisons performed by one profile application.
    pub const MAX_EVALUATION_COMPARISONS: usize = 4 * SemanticFactCollection::MAX_FACTS;

    /// Derive required summation assertions from effective calculation arcs.
    ///
    /// # Errors
    /// Returns [`InvalidReconciliationProfile`] when no effective assertion is
    /// present, networks repeat or span packages, or assertion bounds or
    /// contributor uniqueness would be violated.
    pub fn from_calculation_networks<'a>(
        networks: impl IntoIterator<Item = &'a CalculationNetwork>,
    ) -> Result<Self, InvalidReconciliationProfile> {
        let mut package = None;
        let mut network_ids = BTreeSet::new();
        let mut grouped = BTreeMap::<(RelationshipNetworkId, ConceptId), Vec<SummationTerm>>::new();
        let mut term_count = 0usize;
        let mut assertion_count = 0usize;
        let mut retained_bytes = mem::size_of::<Self>() + ALLOCATION_OVERHEAD_BYTES;

        for network in networks {
            let arcrole = network.id().arcrole();
            if !matches!(
                arcrole.as_str(),
                ArcroleUri::SUMMATION_ITEM | ArcroleUri::SUMMATION_ITEM_1_1
            ) {
                return Err(InvalidReconciliationProfile::UnsupportedArcrole {
                    arcrole: arcrole.clone(),
                });
            }
            let network_package = network.id().package();
            if package.is_some_and(|package| package != network_package) {
                return Err(InvalidReconciliationProfile::MixedPackages);
            }
            package = Some(network_package);
            if network_ids.contains(network.id()) {
                return Err(InvalidReconciliationProfile::DuplicateNetwork);
            }
            if network_ids.len() == Self::MAX_NETWORKS {
                return Err(InvalidReconciliationProfile::TooManyNetworks {
                    maximum: Self::MAX_NETWORKS,
                });
            }
            let inserted = network_ids.insert(network.id());
            debug_assert!(inserted);

            for occurrence in network.effective_relationships() {
                if term_count == Self::MAX_TERMS {
                    return Err(InvalidReconciliationProfile::TooManyTerms {
                        maximum: Self::MAX_TERMS,
                    });
                }
                term_count += 1;
                let relationship = occurrence.relationship();
                let key = (network.id().clone(), relationship.total().clone());
                let terms = match grouped.entry(key) {
                    Entry::Occupied(entry) => entry.into_mut(),
                    Entry::Vacant(entry) => {
                        reserve_assertion(&mut assertion_count)?;
                        charge_profile_bytes(
                            &mut retained_bytes,
                            assertion_retained_bytes(network.id(), relationship.total()),
                        )?;
                        entry.insert(Vec::new())
                    }
                };
                charge_profile_bytes(
                    &mut retained_bytes,
                    term_retained_bytes(occurrence.source(), relationship.contributor()),
                )?;
                terms.push(SummationTerm {
                    contributor: relationship.contributor().clone(),
                    weight: relationship.weight(),
                    source: occurrence.source().clone(),
                });
            }
        }

        let package = package.ok_or(InvalidReconciliationProfile::Empty)?;
        if grouped.is_empty() {
            return Err(InvalidReconciliationProfile::Empty);
        }
        let mut assertions = Vec::with_capacity(grouped.len());
        for ((network, total), mut terms) in grouped {
            if terms.len() > SummationAssertion::MAX_TERMS {
                return Err(InvalidReconciliationProfile::TooManyAssertionTerms {
                    total,
                    maximum: SummationAssertion::MAX_TERMS,
                });
            }
            if terms.iter().any(|term| term.contributor() == &total) {
                return Err(InvalidReconciliationProfile::SelfContributor { total });
            }
            terms.sort_unstable_by(|left, right| left.contributor.cmp(&right.contributor));
            if let Some(duplicate) = terms
                .windows(2)
                .find(|pair| pair[0].contributor == pair[1].contributor)
            {
                return Err(InvalidReconciliationProfile::DuplicateContributor {
                    total,
                    contributor: duplicate[0].contributor.clone(),
                });
            }
            assertions.push(SummationAssertion {
                network,
                total,
                terms: terms.into_boxed_slice(),
            });
        }

        Ok(Self {
            package,
            assertions: assertions.into_boxed_slice(),
            retained_bytes,
        })
    }

    #[must_use]
    pub const fn package(&self) -> SourcePackageId {
        self.package
    }

    pub fn assertions(&self) -> std::slice::Iter<'_, SummationAssertion> {
        self.assertions.iter()
    }

    #[must_use]
    pub const fn retained_bytes(&self) -> usize {
        self.retained_bytes
    }
}

fn reserve_assertion(count: &mut usize) -> Result<(), InvalidReconciliationProfile> {
    if *count == ReconciliationProfile::MAX_ASSERTIONS {
        return Err(InvalidReconciliationProfile::TooManyAssertions {
            maximum: ReconciliationProfile::MAX_ASSERTIONS,
        });
    }
    *count += 1;
    Ok(())
}

fn charge_profile_bytes(
    retained_bytes: &mut usize,
    additional: usize,
) -> Result<(), InvalidReconciliationProfile> {
    *retained_bytes = retained_bytes
        .checked_add(additional)
        .filter(|bytes| *bytes <= ReconciliationProfile::MAX_RETAINED_BYTES)
        .ok_or(InvalidReconciliationProfile::TooManyBytes {
            maximum: ReconciliationProfile::MAX_RETAINED_BYTES,
        })?;
    Ok(())
}

fn assertion_retained_bytes(network: &RelationshipNetworkId, total: &ConceptId) -> usize {
    mem::size_of::<SummationAssertion>()
        + relationship_network_id_bytes(network)
        + concept_bytes(total)
        + ALLOCATION_OVERHEAD_BYTES
}

fn term_retained_bytes(source: &RelationshipSource, contributor: &ConceptId) -> usize {
    let supporting_spans = source.supporting_spans().len();
    mem::size_of::<SummationTerm>()
        + concept_bytes(contributor)
        + supporting_spans * mem::size_of::<crate::SourceSpan>()
        + usize::from(supporting_spans > 0) * ALLOCATION_OVERHEAD_BYTES
        + ALLOCATION_OVERHEAD_BYTES
}

fn relationship_network_id_bytes(network: &RelationshipNetworkId) -> usize {
    expanded_name_bytes(
        network.link_element().namespace_uri(),
        network.link_element().local_name(),
    ) + expanded_name_bytes(
        network.arc_element().namespace_uri(),
        network.arc_element().local_name(),
    ) + network.link_role().as_str().len()
        + network.arcrole().as_str().len()
        + 6 * ALLOCATION_OVERHEAD_BYTES
}

fn concept_bytes(concept: &ConceptId) -> usize {
    expanded_name_bytes(concept.namespace_uri(), concept.local_name())
        + 2 * ALLOCATION_OVERHEAD_BYTES
}

fn expanded_name_bytes(namespace_uri: &str, local_name: &str) -> usize {
    namespace_uri.len() + local_name.len()
}

/// Why effective calculation networks could not define one bounded profile.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum InvalidReconciliationProfile {
    #[error("reconciliation profile must contain an effective assertion")]
    Empty,
    #[error("reconciliation profile contains calculation networks from different packages")]
    MixedPackages,
    #[error("reconciliation profile repeats a calculation network")]
    DuplicateNetwork,
    #[error("reconciliation profile exceeds its {maximum}-network capacity")]
    TooManyNetworks { maximum: usize },
    #[error("calculation arcrole does not define a supported summation law")]
    UnsupportedArcrole { arcrole: ArcroleUri },
    #[error("reconciliation profile exceeds its {maximum}-assertion capacity")]
    TooManyAssertions { maximum: usize },
    #[error("reconciliation profile exceeds its {maximum}-term capacity")]
    TooManyTerms { maximum: usize },
    #[error("reconciliation profile exceeds its {maximum}-byte payload capacity")]
    TooManyBytes { maximum: usize },
    #[error("one summation assertion exceeds its {maximum}-term capacity")]
    TooManyAssertionTerms { total: ConceptId, maximum: usize },
    #[error("one summation assertion repeats a contributor")]
    DuplicateContributor {
        total: ConceptId,
        contributor: ConceptId,
    },
    #[error("one summation assertion uses its total as a contributor")]
    SelfContributor { total: ConceptId },
}

#[cfg(test)]
mod tests;
