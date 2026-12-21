use std::collections::BTreeSet;
use std::fmt;

use serde::Serialize;

use super::arithmetic::DecimalInterval;
use super::{ReconciliationProfile, SummationAssertion};
use crate::{
    ConceptId, FilingFactId, RelationshipNetworkId, ReportedFact, ReportedFactValue,
    SemanticFactCollection, StatementView,
};

impl ReconciliationProfile {
    /// Evaluate every required assertion over facts selected by `statement`.
    ///
    /// # Errors
    /// Returns [`InvalidReconciliationEvaluation`] when the profile and view
    /// belong to different packages, the view no longer resolves against the
    /// supplied collection, or the bounded result capacity would be exceeded.
    pub fn evaluate(
        &self,
        statement: &StatementView,
        collection: &SemanticFactCollection,
    ) -> Result<ReconciliationReport, InvalidReconciliationEvaluation> {
        if statement.package() != self.package() {
            return Err(InvalidReconciliationEvaluation::PackageMismatch);
        }
        if statement.collection_identity() != collection.identity() {
            return Err(InvalidReconciliationEvaluation::CollectionMismatch);
        }

        let mut facts = Vec::with_capacity(statement.facts().len());
        for id in statement.facts() {
            facts.push(collection.get(id).ok_or_else(|| {
                InvalidReconciliationEvaluation::UnknownStatementFact { fact: id.clone() }
            })?);
        }

        let selected_networks = statement.networks().collect::<BTreeSet<_>>();
        let mut evaluations = Vec::new();
        let mut comparison_budget = ComparisonBudget(Self::MAX_EVALUATION_COMPARISONS);
        let selected_assertions = self
            .assertions()
            .filter(|assertion| selected_networks.contains(assertion.network()))
            .count();
        comparison_budget.charge_product(selected_assertions, facts.len())?;
        for assertion in self.assertions() {
            if !selected_networks.contains(assertion.network()) {
                push_evaluation(
                    &mut evaluations,
                    ReconciliationEvaluation {
                        network: assertion.network().clone(),
                        total_concept: assertion.total().clone(),
                        total_fact: None,
                        outcome: ReconciliationOutcome::Indeterminate(
                            IndeterminateReconciliation::NetworkNotSelected,
                        ),
                    },
                )?;
                continue;
            }

            let totals = facts
                .iter()
                .copied()
                .filter(|fact| fact.aspects().concept() == assertion.total())
                .collect::<Vec<_>>();
            if totals.is_empty() {
                push_evaluation(
                    &mut evaluations,
                    ReconciliationEvaluation {
                        network: assertion.network().clone(),
                        total_concept: assertion.total().clone(),
                        total_fact: None,
                        outcome: ReconciliationOutcome::Indeterminate(
                            IndeterminateReconciliation::MissingTotal,
                        ),
                    },
                )?;
                continue;
            }

            let mut consumed = vec![false; totals.len()];
            for (index, total) in totals.iter().copied().enumerate() {
                if consumed[index] {
                    continue;
                }
                let mut aligned = Vec::new();
                for (candidate_index, candidate) in totals.iter().enumerate() {
                    comparison_budget.charge(1)?;
                    if reconciliation_aspects_match(total, candidate) {
                        aligned.push(candidate_index);
                    }
                }
                for candidate_index in &aligned {
                    consumed[*candidate_index] = true;
                }

                let outcome = if aligned.len() > 1 {
                    ReconciliationOutcome::Indeterminate(
                        IndeterminateReconciliation::AmbiguousFact {
                            concept: assertion.total().clone(),
                        },
                    )
                } else {
                    evaluate_summation(assertion, total, &facts, &mut comparison_budget)?
                };
                push_evaluation(
                    &mut evaluations,
                    ReconciliationEvaluation {
                        network: assertion.network().clone(),
                        total_concept: assertion.total().clone(),
                        total_fact: Some(total.id().clone()),
                        outcome,
                    },
                )?;
            }
        }

        Ok(ReconciliationReport {
            evaluations: evaluations.into_boxed_slice(),
        })
    }
}

fn push_evaluation(
    evaluations: &mut Vec<ReconciliationEvaluation>,
    evaluation: ReconciliationEvaluation,
) -> Result<(), InvalidReconciliationEvaluation> {
    if evaluations.len() == ReconciliationReport::MAX_EVALUATIONS {
        return Err(InvalidReconciliationEvaluation::TooManyEvaluations {
            maximum: ReconciliationReport::MAX_EVALUATIONS,
        });
    }
    evaluations.push(evaluation);
    Ok(())
}

/// The result of one assertion at one reported aspect coordinate.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct ReconciliationEvaluation {
    network: RelationshipNetworkId,
    total_concept: ConceptId,
    total_fact: Option<FilingFactId>,
    outcome: ReconciliationOutcome,
}

impl ReconciliationEvaluation {
    #[must_use]
    pub const fn network(&self) -> &RelationshipNetworkId {
        &self.network
    }

    #[must_use]
    pub const fn total_concept(&self) -> &ConceptId {
        &self.total_concept
    }

    #[must_use]
    pub const fn total_fact(&self) -> Option<&FilingFactId> {
        self.total_fact.as_ref()
    }

    #[must_use]
    pub const fn outcome(&self) -> &ReconciliationOutcome {
        &self.outcome
    }
}

/// A bounded deterministic reconciliation report.
#[derive(Clone, PartialEq, Eq, Serialize)]
pub struct ReconciliationReport {
    evaluations: Box<[ReconciliationEvaluation]>,
}

impl ReconciliationReport {
    /// Maximum evaluations emitted by one profile application.
    pub const MAX_EVALUATIONS: usize = SemanticFactCollection::MAX_FACTS;

    #[must_use]
    pub fn len(&self) -> usize {
        self.evaluations.len()
    }

    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.evaluations.is_empty()
    }

    pub fn iter(&self) -> std::slice::Iter<'_, ReconciliationEvaluation> {
        self.evaluations.iter()
    }
}

impl<'a> IntoIterator for &'a ReconciliationReport {
    type Item = &'a ReconciliationEvaluation;
    type IntoIter = std::slice::Iter<'a, ReconciliationEvaluation>;

    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

impl fmt::Debug for ReconciliationReport {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut satisfied = 0usize;
        let mut violated = 0usize;
        let mut indeterminate = 0usize;
        for evaluation in &self.evaluations {
            match evaluation.outcome {
                ReconciliationOutcome::Satisfied => satisfied += 1,
                ReconciliationOutcome::Violated => violated += 1,
                ReconciliationOutcome::Indeterminate(_) => indeterminate += 1,
            }
        }
        formatter
            .debug_struct("ReconciliationReport")
            .field("evaluations", &self.evaluations.len())
            .field("satisfied", &satisfied)
            .field("violated", &violated)
            .field("indeterminate", &indeterminate)
            .finish_non_exhaustive()
    }
}

/// The three-valued result required for observed accounting data.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
#[serde(tag = "kind", content = "reason", rename_all = "snake_case")]
pub enum ReconciliationOutcome {
    Satisfied,
    Violated,
    Indeterminate(IndeterminateReconciliation),
}

/// Why observed evidence could not decide a reconciliation law.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum IndeterminateReconciliation {
    NetworkNotSelected,
    MissingTotal,
    MissingContributor { concept: ConceptId },
    IncompatibleAspects { concept: ConceptId },
    AmbiguousFact { concept: ConceptId },
    NilFact { fact: FilingFactId },
    NonNumericFact { fact: FilingFactId },
    UnknownAccuracy { fact: FilingFactId },
    UnrepresentableArithmetic,
}

/// Why a reconciliation profile could not be applied to a statement view.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum InvalidReconciliationEvaluation {
    #[error("reconciliation profile and statement view belong to different packages")]
    PackageMismatch,
    #[error("statement view was resolved against a different semantic fact collection")]
    CollectionMismatch,
    #[error("statement view names a fact absent from the supplied semantic collection")]
    UnknownStatementFact { fact: FilingFactId },
    #[error("reconciliation report exceeds its {maximum}-evaluation capacity")]
    TooManyEvaluations { maximum: usize },
    #[error("reconciliation evaluation exceeds its {maximum}-comparison work budget")]
    TooManyComparisons { maximum: usize },
}

pub(super) struct ComparisonBudget(pub(super) usize);

impl ComparisonBudget {
    fn charge(&mut self, comparisons: usize) -> Result<(), InvalidReconciliationEvaluation> {
        self.0 = self.0.checked_sub(comparisons).ok_or(
            InvalidReconciliationEvaluation::TooManyComparisons {
                maximum: ReconciliationProfile::MAX_EVALUATION_COMPARISONS,
            },
        )?;
        Ok(())
    }

    pub(super) fn charge_product(
        &mut self,
        left: usize,
        right: usize,
    ) -> Result<(), InvalidReconciliationEvaluation> {
        let comparisons =
            left.checked_mul(right)
                .ok_or(InvalidReconciliationEvaluation::TooManyComparisons {
                    maximum: ReconciliationProfile::MAX_EVALUATION_COMPARISONS,
                })?;
        self.charge(comparisons)
    }
}

fn evaluate_summation(
    assertion: &SummationAssertion,
    total: &ReportedFact,
    facts: &[&ReportedFact],
    comparison_budget: &mut ComparisonBudget,
) -> Result<ReconciliationOutcome, InvalidReconciliationEvaluation> {
    let total_interval = match DecimalInterval::from_fact(total) {
        Ok(interval) => interval,
        Err(reason) => return Ok(ReconciliationOutcome::Indeterminate(reason)),
    };
    let mut sum = DecimalInterval::zero();

    for term in assertion.terms() {
        comparison_budget.charge(facts.len())?;
        let same_concept = facts
            .iter()
            .copied()
            .filter(|fact| fact.aspects().concept() == term.contributor())
            .collect::<Vec<_>>();
        comparison_budget.charge(same_concept.len())?;
        let aligned = same_concept
            .iter()
            .copied()
            .filter(|fact| reconciliation_aspects_match(total, fact))
            .collect::<Vec<_>>();
        let contributor = match aligned.as_slice() {
            [] if same_concept.is_empty() => {
                return Ok(ReconciliationOutcome::Indeterminate(
                    IndeterminateReconciliation::MissingContributor {
                        concept: term.contributor().clone(),
                    },
                ));
            }
            [] => {
                return Ok(ReconciliationOutcome::Indeterminate(
                    IndeterminateReconciliation::IncompatibleAspects {
                        concept: term.contributor().clone(),
                    },
                ));
            }
            [fact] => *fact,
            _ => {
                return Ok(ReconciliationOutcome::Indeterminate(
                    IndeterminateReconciliation::AmbiguousFact {
                        concept: term.contributor().clone(),
                    },
                ));
            }
        };
        let interval = match DecimalInterval::from_fact(contributor) {
            Ok(interval) => interval,
            Err(reason) => return Ok(ReconciliationOutcome::Indeterminate(reason)),
        };
        let weighted = interval.weighted(term.weight().value());
        sum = sum.add(&weighted);
    }

    if total_interval.overlaps(&sum) {
        Ok(ReconciliationOutcome::Satisfied)
    } else {
        Ok(ReconciliationOutcome::Violated)
    }
}

fn reconciliation_aspects_match(left: &ReportedFact, right: &ReportedFact) -> bool {
    left.aspects().entity() == right.aspects().entity()
        && left.aspects().basis() == right.aspects().basis()
        && left.aspects().period() == right.aspects().period()
        && left.aspects().dimensions() == right.aspects().dimensions()
        && match (left.value(), right.value()) {
            (
                ReportedFactValue::Numeric {
                    unit: left_unit, ..
                },
                ReportedFactValue::Numeric {
                    unit: right_unit, ..
                },
            ) => left_unit == right_unit,
            _ => false,
        }
}
