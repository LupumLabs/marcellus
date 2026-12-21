use std::fmt;

use serde::{Deserialize, Serialize};

use crate::fact::{
    KnowledgeTimeBasis, ReportedFact, SemanticFactCollection, SemanticFactCollectionId,
};
use crate::{
    FilingFactId, KnowledgeTime, LinkRoleUri, RelationshipNetworkId, ReportedEntityId,
    SourcePackageId,
};

use super::StatementSelectionRequest;

/// How a statement resolves multiple occurrences of the same reported aspects.
///
/// Time-bearing policies name the exact observation clock. Tied occurrences
/// remain tied and visible so duplicate conflicts are never resolved by source
/// order or durable ID.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum StatementTemporalPolicy {
    OriginallyReported {
        knowledge_time: KnowledgeTimeBasis,
    },
    LatestKnown {
        knowledge_time: KnowledgeTimeBasis,
        as_of: KnowledgeTime,
    },
    /// Latest under the selected clock among occurrences in the collection.
    LatestCurrentlyKnown {
        knowledge_time: KnowledgeTimeBasis,
    },
    AllOccurrences,
}

impl StatementTemporalPolicy {
    #[must_use]
    pub const fn knowledge_time(self) -> Option<KnowledgeTimeBasis> {
        match self {
            Self::OriginallyReported { knowledge_time }
            | Self::LatestKnown { knowledge_time, .. }
            | Self::LatestCurrentlyKnown { knowledge_time } => Some(knowledge_time),
            Self::AllOccurrences => None,
        }
    }
}

/// A resolved immutable statement membership view over independently owned facts.
///
/// Resolution proves every seed fact exists, belongs to the requested entity,
/// and expands its reported aspects under one explicit temporal policy across
/// the complete supplied collection. The collection admits only DTS-validated
/// facts. Relationship IDs retain their independently minted package identity.
#[derive(Clone, PartialEq, Eq, Serialize)]
pub struct StatementView {
    package: SourcePackageId,
    role: LinkRoleUri,
    entity: ReportedEntityId,
    temporal_policy: StatementTemporalPolicy,
    facts: Box<[FilingFactId]>,
    networks: Box<[RelationshipNetworkId]>,
    #[serde(skip)]
    collection: SemanticFactCollectionId,
}

impl fmt::Debug for StatementView {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("StatementView")
            .field("package", &self.package)
            .field("role", &self.role)
            .field("entity", &self.entity)
            .field("temporal_policy", &self.temporal_policy)
            .field("facts", &self.facts.len())
            .field("networks", &self.networks.len())
            .finish_non_exhaustive()
    }
}

impl StatementView {
    /// Resolve a preselection against validated semantic facts.
    ///
    /// Requested fact IDs seed reported-aspect histories; they do not dictate
    /// final membership. The selector searches the complete collection for all
    /// same-entity occurrences with matching concept, basis, period,
    /// dimensions, and unit or language aspects, then applies `policy`.
    ///
    /// # Errors
    /// Returns [`InvalidStatementView`] if a seed fact is absent, names another
    /// entity, or any relevant history lacks the clock required by `policy`.
    pub fn resolve(
        request: &StatementSelectionRequest,
        collection: &SemanticFactCollection,
        policy: StatementTemporalPolicy,
    ) -> Result<Self, InvalidStatementView> {
        let mut seeds = Vec::with_capacity(request.facts.len());
        for id in request.facts() {
            let fact = collection
                .get(id)
                .ok_or_else(|| InvalidStatementView::UnknownFact { fact: id.clone() })?;
            if fact.aspects().entity() != request.requested_entity() {
                return Err(InvalidStatementView::EntityMismatch { fact: id.clone() });
            }
            seeds.push(fact);
        }
        seeds.sort_unstable_by(|left, right| left.restatement_cmp(right));
        seeds.dedup_by(|left, right| left.restatement_cmp(right).is_eq());

        let mut histories = collection
            .iter()
            .filter(|fact| fact.aspects().entity() == request.requested_entity())
            .filter(|fact| {
                seeds
                    .binary_search_by(|seed| seed.restatement_cmp(fact))
                    .is_ok()
            })
            .collect::<Vec<_>>();
        histories.sort_unstable_by(|left, right| {
            left.restatement_cmp(right)
                .then_with(|| left.id().cmp(right.id()))
        });

        let mut selected = Vec::with_capacity(histories.len());
        let mut start = 0;
        while start < histories.len() {
            let mut end = start + 1;
            while end < histories.len() && histories[start].restatement_cmp(histories[end]).is_eq()
            {
                end += 1;
            }
            select_history(&histories[start..end], policy, &mut selected)?;
            start = end;
        }
        selected.sort_unstable();

        Ok(Self {
            package: request.package,
            role: request.role.clone(),
            entity: request.requested_entity.clone(),
            temporal_policy: policy,
            facts: selected.into_boxed_slice(),
            networks: request.networks.to_vec().into_boxed_slice(),
            collection: collection.identity(),
        })
    }

    #[must_use]
    pub const fn package(&self) -> SourcePackageId {
        self.package
    }

    #[must_use]
    pub const fn role(&self) -> &LinkRoleUri {
        &self.role
    }

    #[must_use]
    pub const fn entity(&self) -> &ReportedEntityId {
        &self.entity
    }

    #[must_use]
    pub const fn temporal_policy(&self) -> StatementTemporalPolicy {
        self.temporal_policy
    }

    pub fn facts(&self) -> std::slice::Iter<'_, FilingFactId> {
        self.facts.iter()
    }

    pub fn networks(&self) -> std::slice::Iter<'_, RelationshipNetworkId> {
        self.networks.iter()
    }

    #[must_use]
    pub(crate) const fn collection_identity(&self) -> SemanticFactCollectionId {
        self.collection
    }
}

/// Why a statement request could not be resolved into validated membership.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum InvalidStatementView {
    #[error("statement selection names an unknown fact")]
    UnknownFact { fact: FilingFactId },
    #[error("statement selection contains a fact from another reported entity")]
    EntityMismatch { fact: FilingFactId },
    #[error("a selected fact has no {knowledge_time} timestamp required by the temporal policy")]
    MissingKnowledgeTime {
        fact: FilingFactId,
        knowledge_time: KnowledgeTimeBasis,
    },
}

fn select_history(
    history: &[&ReportedFact],
    policy: StatementTemporalPolicy,
    selected: &mut Vec<FilingFactId>,
) -> Result<(), InvalidStatementView> {
    let Some(knowledge_time) = policy.knowledge_time() else {
        selected.extend(history.iter().map(|fact| fact.id().clone()));
        return Ok(());
    };

    let mut timed = Vec::with_capacity(history.len());
    for fact in history {
        let time = fact.knowledge_times().get(knowledge_time).ok_or_else(|| {
            InvalidStatementView::MissingKnowledgeTime {
                fact: fact.id().clone(),
                knowledge_time,
            }
        })?;
        timed.push((*fact, time));
    }

    let selected_time = match policy {
        StatementTemporalPolicy::OriginallyReported { .. } => {
            timed.iter().map(|(_, time)| *time).min()
        }
        StatementTemporalPolicy::LatestKnown { as_of, .. } => timed
            .iter()
            .map(|(_, time)| *time)
            .filter(|time| *time <= as_of)
            .max(),
        StatementTemporalPolicy::LatestCurrentlyKnown { .. } => {
            timed.iter().map(|(_, time)| *time).max()
        }
        StatementTemporalPolicy::AllOccurrences => unreachable!("handled before clock lookup"),
    };

    if let Some(selected_time) = selected_time {
        selected.extend(
            timed
                .into_iter()
                .filter(|(_, time)| *time == selected_time)
                .map(|(fact, _)| fact.id().clone()),
        );
    }
    Ok(())
}
