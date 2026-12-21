use std::mem::size_of;

use rust_decimal::Decimal;
use serde::{Deserialize, Serialize};

use super::{
    ArcAttributeName, ArcroleUri, InvalidRelationshipNetwork, LinkRoleUri, RelationshipFamily,
    RelationshipKind, RelationshipNetwork, ResourceRoleUri, StandaloneRelationshipKind,
    boxed_str_bytes, concept_bytes, dimension_bytes, family_accepts_arcrole, sealed,
};
use crate::{ConceptId, DimensionId};

/// One directed presentation relationship between taxonomy concepts.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub struct PresentationRelationship {
    source: ConceptId,
    target: ConceptId,
    preferred_label: Option<ResourceRoleUri>,
}

impl PresentationRelationship {
    #[must_use]
    pub const fn new(
        source: ConceptId,
        target: ConceptId,
        preferred_label: Option<ResourceRoleUri>,
    ) -> Self {
        Self {
            source,
            target,
            preferred_label,
        }
    }

    #[must_use]
    pub const fn source(&self) -> &ConceptId {
        &self.source
    }

    #[must_use]
    pub const fn target(&self) -> &ConceptId {
        &self.target
    }

    #[must_use]
    pub const fn preferred_label(&self) -> Option<&ResourceRoleUri> {
        self.preferred_label.as_ref()
    }
}

impl sealed::Sealed for PresentationRelationship {}
impl RelationshipKind for PresentationRelationship {
    const FAMILY: RelationshipFamily = RelationshipFamily::Presentation;

    fn accepts_network_arcrole(arcrole: &ArcroleUri) -> bool {
        family_accepts_arcrole(Self::FAMILY, arcrole)
    }

    fn retained_relationship_bytes(&self) -> usize {
        concept_bytes(&self.source)
            + concept_bytes(&self.target)
            + self
                .preferred_label
                .as_ref()
                .map_or(0, |role| boxed_str_bytes(role.as_str()))
    }

    fn represents_attribute(&self, name: &ArcAttributeName) -> bool {
        name.namespace_uri().is_empty() && name.local_name() == "preferredLabel"
    }
}
impl StandaloneRelationshipKind for PresentationRelationship {}

/// A presentation base set, including source and effective relationships.
pub type PresentationNetwork = RelationshipNetwork<PresentationRelationship>;

/// A non-zero decimal contribution weight from a calculation arc.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(try_from = "Decimal", into = "Decimal")]
pub struct CalculationWeight(Decimal);

impl CalculationWeight {
    /// Construct a calculation contribution weight.
    ///
    /// # Errors
    /// Returns [`InvalidCalculationWeight`] when `value` is zero.
    pub fn new(value: Decimal) -> Result<Self, InvalidCalculationWeight> {
        if value.is_zero() {
            return Err(InvalidCalculationWeight);
        }
        Ok(Self(value))
    }

    #[must_use]
    pub const fn value(self) -> Decimal {
        self.0
    }
}

impl TryFrom<Decimal> for CalculationWeight {
    type Error = InvalidCalculationWeight;

    fn try_from(value: Decimal) -> Result<Self, Self::Error> {
        Self::new(value)
    }
}

impl From<CalculationWeight> for Decimal {
    fn from(value: CalculationWeight) -> Self {
        value.0
    }
}

/// A zero calculation weight is invalid under XBRL 2.1.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
#[error("calculation weight must be non-zero")]
pub struct InvalidCalculationWeight;

/// One directed weighted relationship from a total to a contributor.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub struct CalculationRelationship {
    total: ConceptId,
    contributor: ConceptId,
    weight: CalculationWeight,
}

impl CalculationRelationship {
    #[must_use]
    pub const fn new(total: ConceptId, contributor: ConceptId, weight: CalculationWeight) -> Self {
        Self {
            total,
            contributor,
            weight,
        }
    }

    #[must_use]
    pub const fn total(&self) -> &ConceptId {
        &self.total
    }

    #[must_use]
    pub const fn contributor(&self) -> &ConceptId {
        &self.contributor
    }

    #[must_use]
    pub const fn weight(&self) -> CalculationWeight {
        self.weight
    }
}

impl sealed::Sealed for CalculationRelationship {}
impl RelationshipKind for CalculationRelationship {
    const FAMILY: RelationshipFamily = RelationshipFamily::Calculation;

    fn accepts_network_arcrole(arcrole: &ArcroleUri) -> bool {
        family_accepts_arcrole(Self::FAMILY, arcrole)
    }

    fn validate_arcrole(&self, arcrole: &ArcroleUri) -> Result<(), InvalidRelationshipNetwork> {
        if !self.accepts_arcrole(arcrole) {
            return Err(InvalidRelationshipNetwork::ArcroleMismatch {
                family: Self::FAMILY,
            });
        }
        let weight = self.weight.value();
        if arcrole.as_str() == ArcroleUri::SUMMATION_ITEM_1_1
            && weight != Decimal::ONE
            && weight != Decimal::NEGATIVE_ONE
        {
            return Err(InvalidRelationshipNetwork::InvalidCalculationWeightForArcrole { weight });
        }
        Ok(())
    }

    fn retained_relationship_bytes(&self) -> usize {
        concept_bytes(&self.total) + concept_bytes(&self.contributor) + size_of::<Decimal>()
    }

    fn represents_attribute(&self, name: &ArcAttributeName) -> bool {
        name.namespace_uri().is_empty() && name.local_name() == "weight"
    }
}
impl StandaloneRelationshipKind for CalculationRelationship {}

/// A calculation base set, including source and effective relationships.
pub type CalculationNetwork = RelationshipNetwork<CalculationRelationship>;

/// One directed non-dimensional definition relationship.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub struct DefinitionRelationship {
    source: ConceptId,
    target: ConceptId,
}

impl DefinitionRelationship {
    #[must_use]
    pub const fn new(source: ConceptId, target: ConceptId) -> Self {
        Self { source, target }
    }

    #[must_use]
    pub const fn source(&self) -> &ConceptId {
        &self.source
    }

    #[must_use]
    pub const fn target(&self) -> &ConceptId {
        &self.target
    }
}

impl sealed::Sealed for DefinitionRelationship {}
impl RelationshipKind for DefinitionRelationship {
    const FAMILY: RelationshipFamily = RelationshipFamily::Definition;

    fn accepts_network_arcrole(arcrole: &ArcroleUri) -> bool {
        family_accepts_arcrole(Self::FAMILY, arcrole)
    }

    fn retained_relationship_bytes(&self) -> usize {
        concept_bytes(&self.source) + concept_bytes(&self.target)
    }
}
impl StandaloneRelationshipKind for DefinitionRelationship {}

/// A definition base set, including custom and standard non-dimensional arcs.
pub type DefinitionNetwork = RelationshipNetwork<DefinitionRelationship>;

/// Whether a primary item requires or excludes a dimensional hypercube.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum HasHypercubeKind {
    All,
    NotAll,
}

/// The context container to which a dimensional hypercube applies.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum DimensionalContextElement {
    Segment,
    Scenario,
}

/// One typed XBRL Dimensions relationship.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum DimensionalRelationship {
    HasHypercube {
        primary_item: ConceptId,
        hypercube: ConceptId,
        operator: HasHypercubeKind,
        context_element: DimensionalContextElement,
        closed: bool,
        target_role: Option<LinkRoleUri>,
    },
    HypercubeDimension {
        hypercube: ConceptId,
        dimension: DimensionId,
        target_role: Option<LinkRoleUri>,
    },
    DimensionDomain {
        dimension: DimensionId,
        domain: ConceptId,
        usable: bool,
        target_role: Option<LinkRoleUri>,
    },
    DomainMember {
        domain: ConceptId,
        member: ConceptId,
        usable: bool,
        target_role: Option<LinkRoleUri>,
    },
    DimensionDefault {
        dimension: DimensionId,
        member: ConceptId,
    },
}

impl DimensionalRelationship {
    /// Construct an `all` or `notAll` relationship.
    #[must_use]
    pub const fn has_hypercube(
        primary_item: ConceptId,
        hypercube: ConceptId,
        operator: HasHypercubeKind,
        context_element: DimensionalContextElement,
        closed: bool,
        target_role: Option<LinkRoleUri>,
    ) -> Self {
        Self::HasHypercube {
            primary_item,
            hypercube,
            operator,
            context_element,
            closed,
            target_role,
        }
    }

    #[must_use]
    pub const fn hypercube_dimension(
        hypercube: ConceptId,
        dimension: DimensionId,
        target_role: Option<LinkRoleUri>,
    ) -> Self {
        Self::HypercubeDimension {
            hypercube,
            dimension,
            target_role,
        }
    }

    #[must_use]
    pub const fn dimension_domain(
        dimension: DimensionId,
        domain: ConceptId,
        usable: bool,
        target_role: Option<LinkRoleUri>,
    ) -> Self {
        Self::DimensionDomain {
            dimension,
            domain,
            usable,
            target_role,
        }
    }

    #[must_use]
    pub const fn domain_member(
        domain: ConceptId,
        member: ConceptId,
        usable: bool,
        target_role: Option<LinkRoleUri>,
    ) -> Self {
        Self::DomainMember {
            domain,
            member,
            usable,
            target_role,
        }
    }

    #[must_use]
    pub const fn dimension_default(dimension: DimensionId, member: ConceptId) -> Self {
        Self::DimensionDefault { dimension, member }
    }

    fn standard_arcrole(&self) -> &'static str {
        match self {
            Self::HasHypercube {
                operator: HasHypercubeKind::All,
                ..
            } => ArcroleUri::DIMENSION_ALL,
            Self::HasHypercube {
                operator: HasHypercubeKind::NotAll,
                ..
            } => ArcroleUri::DIMENSION_NOT_ALL,
            Self::HypercubeDimension { .. } => ArcroleUri::HYPERCUBE_DIMENSION,
            Self::DimensionDomain { .. } => ArcroleUri::DIMENSION_DOMAIN,
            Self::DomainMember { .. } => ArcroleUri::DOMAIN_MEMBER,
            Self::DimensionDefault { .. } => ArcroleUri::DIMENSION_DEFAULT,
        }
    }
}

impl sealed::Sealed for DimensionalRelationship {}
impl RelationshipKind for DimensionalRelationship {
    const FAMILY: RelationshipFamily = RelationshipFamily::Dimensional;

    fn accepts_network_arcrole(arcrole: &ArcroleUri) -> bool {
        family_accepts_arcrole(Self::FAMILY, arcrole)
    }

    fn accepts_arcrole(&self, arcrole: &ArcroleUri) -> bool {
        arcrole.as_str() == self.standard_arcrole()
    }

    fn retained_relationship_bytes(&self) -> usize {
        match self {
            Self::HasHypercube {
                primary_item,
                hypercube,
                target_role,
                ..
            } => {
                concept_bytes(primary_item)
                    + concept_bytes(hypercube)
                    + target_role
                        .as_ref()
                        .map_or(0, |role| boxed_str_bytes(role.as_str()))
            }
            Self::HypercubeDimension {
                hypercube,
                dimension,
                target_role,
            } => {
                concept_bytes(hypercube)
                    + dimension_bytes(dimension)
                    + target_role
                        .as_ref()
                        .map_or(0, |role| boxed_str_bytes(role.as_str()))
            }
            Self::DimensionDomain {
                dimension,
                domain,
                target_role,
                ..
            } => {
                dimension_bytes(dimension)
                    + concept_bytes(domain)
                    + target_role
                        .as_ref()
                        .map_or(0, |role| boxed_str_bytes(role.as_str()))
            }
            Self::DomainMember {
                domain,
                member,
                target_role,
                ..
            } => {
                concept_bytes(domain)
                    + concept_bytes(member)
                    + target_role
                        .as_ref()
                        .map_or(0, |role| boxed_str_bytes(role.as_str()))
            }
            Self::DimensionDefault { dimension, member } => {
                dimension_bytes(dimension) + concept_bytes(member)
            }
        }
    }

    fn represents_attribute(&self, name: &ArcAttributeName) -> bool {
        if name.namespace_uri() != "http://xbrl.org/2005/xbrldt" {
            return false;
        }
        match self {
            Self::HasHypercube { .. } => {
                matches!(
                    name.local_name(),
                    "targetRole" | "contextElement" | "closed"
                )
            }
            Self::HypercubeDimension { .. } => name.local_name() == "targetRole",
            Self::DimensionDomain { .. } => {
                matches!(name.local_name(), "targetRole" | "usable")
            }
            Self::DomainMember { .. } => matches!(name.local_name(), "targetRole" | "usable"),
            Self::DimensionDefault { .. } => false,
        }
    }
}
impl StandaloneRelationshipKind for DimensionalRelationship {}

/// A dimensional base set. Its constructor rejects mixed dimensional arcroles.
pub type DimensionalNetwork = RelationshipNetwork<DimensionalRelationship>;
