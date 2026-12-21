use std::fmt;

use serde::Serialize;

use crate::{FilingFactId, LinkRoleUri, RelationshipNetworkId, ReportedEntityId, SourcePackageId};

mod view;

pub use view::{InvalidStatementView, StatementTemporalPolicy, StatementView};

/// An unvalidated package-bound request over preselected fact occurrences and
/// relationship networks.
///
/// The request does not own or rewrite facts. Every fact ID carries its own filing
/// package, so preselected membership may include original and restated
/// occurrences together. This type does not claim that a temporal selection
/// policy was applied or that IDs exist and match the requested entity; those
/// claims require validated fact metadata. Relationship network IDs remain
/// scoped to the request's focal package and may name label or reference base
/// sets whose link roles differ from the requested statement role.
#[derive(Clone, PartialEq, Eq, Serialize)]
pub struct StatementSelectionRequest {
    package: SourcePackageId,
    role: LinkRoleUri,
    requested_entity: ReportedEntityId,
    facts: Box<[FilingFactId]>,
    networks: Box<[RelationshipNetworkId]>,
}

impl fmt::Debug for StatementSelectionRequest {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("StatementSelectionRequest")
            .field("package", &self.package)
            .field("role", &self.role)
            .field("requested_entity", &self.requested_entity)
            .field("facts", &self.facts.len())
            .field("networks", &self.networks.len())
            .finish_non_exhaustive()
    }
}

impl StatementSelectionRequest {
    /// Maximum fact occurrences selected by one request.
    pub const MAX_FACTS: usize = 131_072;
    /// Maximum relationship base sets selected by one request.
    pub const MAX_NETWORKS: usize = 256;

    /// Construct a deterministic request from caller-preselected fact IDs.
    ///
    /// Fact existence, entity membership, and temporal policy are not inferred
    /// or validated at this boundary.
    ///
    /// # Errors
    /// Returns [`InvalidStatementSelectionRequest`] when a resource bound is exceeded, a
    /// fact or network repeats, or a selected network belongs to another
    /// filing package.
    pub fn from_preselected(
        package: SourcePackageId,
        role: LinkRoleUri,
        requested_entity: ReportedEntityId,
        facts: impl IntoIterator<Item = FilingFactId>,
        networks: impl IntoIterator<Item = RelationshipNetworkId>,
    ) -> Result<Self, InvalidStatementSelectionRequest> {
        let facts = bounded_canonical_facts(facts)?;
        let networks = bounded_canonical_networks(package, networks)?;
        Ok(Self {
            package,
            role,
            requested_entity,
            facts,
            networks,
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
    pub const fn requested_entity(&self) -> &ReportedEntityId {
        &self.requested_entity
    }

    pub fn facts(&self) -> std::slice::Iter<'_, FilingFactId> {
        self.facts.iter()
    }

    pub fn networks(&self) -> std::slice::Iter<'_, RelationshipNetworkId> {
        self.networks.iter()
    }
}

/// Why a preselected statement request could not be represented.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InvalidStatementSelectionRequest {
    #[error("statement selection request exceeds its {maximum}-fact capacity")]
    TooManyFacts { maximum: usize },
    #[error("statement selection request repeats a fact occurrence")]
    DuplicateFact,
    #[error("statement selection request exceeds its {maximum}-network capacity")]
    TooManyNetworks { maximum: usize },
    #[error("statement selection request repeats a relationship network")]
    DuplicateNetwork,
    #[error("statement selection request names a network from another source package")]
    MixedPackages,
}

fn bounded_canonical_facts(
    facts: impl IntoIterator<Item = FilingFactId>,
) -> Result<Box<[FilingFactId]>, InvalidStatementSelectionRequest> {
    let facts = facts.into_iter();
    let mut canonical = Vec::with_capacity(
        facts
            .size_hint()
            .0
            .min(StatementSelectionRequest::MAX_FACTS),
    );
    for fact in facts {
        if canonical.len() == StatementSelectionRequest::MAX_FACTS {
            return Err(InvalidStatementSelectionRequest::TooManyFacts {
                maximum: StatementSelectionRequest::MAX_FACTS,
            });
        }
        canonical.push(fact);
    }
    canonical.sort_unstable();
    if canonical.windows(2).any(|pair| pair[0] == pair[1]) {
        return Err(InvalidStatementSelectionRequest::DuplicateFact);
    }
    Ok(canonical.into_boxed_slice())
}

fn bounded_canonical_networks(
    package: SourcePackageId,
    networks: impl IntoIterator<Item = RelationshipNetworkId>,
) -> Result<Box<[RelationshipNetworkId]>, InvalidStatementSelectionRequest> {
    let networks = networks.into_iter();
    let mut canonical = Vec::with_capacity(
        networks
            .size_hint()
            .0
            .min(StatementSelectionRequest::MAX_NETWORKS),
    );
    for network in networks {
        if canonical.len() == StatementSelectionRequest::MAX_NETWORKS {
            return Err(InvalidStatementSelectionRequest::TooManyNetworks {
                maximum: StatementSelectionRequest::MAX_NETWORKS,
            });
        }
        if network.package() != package {
            return Err(InvalidStatementSelectionRequest::MixedPackages);
        }
        canonical.push(network);
    }
    canonical.sort_unstable();
    if canonical.windows(2).any(|pair| pair[0] == pair[1]) {
        return Err(InvalidStatementSelectionRequest::DuplicateNetwork);
    }
    Ok(canonical.into_boxed_slice())
}

#[cfg(test)]
mod tests;
