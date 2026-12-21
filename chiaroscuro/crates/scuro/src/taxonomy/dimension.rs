use std::mem;

use serde::{Deserialize, Serialize};

use super::{DatatypeId, expanded_name_bytes};
use crate::{ConceptId, DimensionId, SourceSpan};

/// A supported primitive value space for a simple typed dimension.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum TypedValueType {
    String,
    Boolean,
    Decimal,
    Integer,
    Unsupported,
}

/// A resolved typed-domain datatype.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize)]
#[serde(deny_unknown_fields)]
pub struct TypedDimensionDatatype {
    id: DatatypeId,
    value_type: TypedValueType,
}

impl TypedDimensionDatatype {
    #[must_use]
    pub(crate) const fn new(id: DatatypeId, value_type: TypedValueType) -> Self {
        Self { id, value_type }
    }

    #[must_use]
    pub const fn id(&self) -> &DatatypeId {
        &self.id
    }

    #[must_use]
    pub const fn value_type(&self) -> TypedValueType {
        self.value_type
    }
}

/// The effective declaration of one taxonomy-defined dimension.
///
/// The representation is private so callers cannot bypass canonical member
/// and resource-bound validation.
///
/// ```compile_fail
/// use scuro::DimensionDeclaration;
///
/// let _forged = DimensionDeclaration::Explicit;
/// ```
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize)]
pub struct DimensionDeclaration {
    source: SourceSpan,
    dimension: DimensionId,
    #[serde(flatten)]
    kind: DimensionDeclarationKind,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
enum DimensionDeclarationKind {
    Explicit {
        members: Box<[ConceptId]>,
        default_member: Option<ConceptId>,
    },
    Typed {
        domain_source: SourceSpan,
        domain: ConceptId,
        datatype: TypedDimensionDatatype,
        nillable: bool,
    },
}

impl DimensionDeclaration {
    /// Maximum effective members retained for one explicit dimension.
    pub const MAX_EXPLICIT_MEMBERS: usize = 65_536;
    /// Maximum retained payload for one explicit dimension.
    pub const MAX_RETAINED_BYTES: usize = 16 * 1_024 * 1_024;

    /// Construct an explicit dimension from its effective usable members.
    ///
    /// The member set is canonical and may be empty. If present, the default
    /// must be a member of the same effective domain.
    ///
    /// # Errors
    /// Returns [`InvalidDimensionDeclaration`] when a resource bound is
    /// exceeded, a member is repeated, or the default is outside the domain.
    pub(crate) fn try_explicit(
        source: SourceSpan,
        dimension: DimensionId,
        members: impl IntoIterator<Item = ConceptId>,
        default_member: Option<ConceptId>,
    ) -> Result<Self, InvalidDimensionDeclaration> {
        let mut retained_bytes = mem::size_of::<Self>()
            + expanded_name_bytes(dimension.namespace_uri(), dimension.local_name())
            + default_member.as_ref().map_or(0, |member| {
                expanded_name_bytes(member.namespace_uri(), member.local_name())
            });
        if retained_bytes > Self::MAX_RETAINED_BYTES {
            return Err(InvalidDimensionDeclaration::TooManyBytes {
                maximum: Self::MAX_RETAINED_BYTES,
            });
        }
        let mut canonical = Vec::new();
        for member in members {
            if canonical.len() == Self::MAX_EXPLICIT_MEMBERS {
                return Err(InvalidDimensionDeclaration::TooManyExplicitMembers {
                    maximum: Self::MAX_EXPLICIT_MEMBERS,
                });
            }
            retained_bytes = retained_bytes
                .checked_add(
                    mem::size_of::<ConceptId>()
                        + expanded_name_bytes(member.namespace_uri(), member.local_name()),
                )
                .filter(|bytes| *bytes <= Self::MAX_RETAINED_BYTES)
                .ok_or(InvalidDimensionDeclaration::TooManyBytes {
                    maximum: Self::MAX_RETAINED_BYTES,
                })?;
            canonical.push(member);
        }
        canonical.sort_unstable();
        if canonical.windows(2).any(|pair| pair[0] == pair[1]) {
            return Err(InvalidDimensionDeclaration::DuplicateExplicitMember);
        }
        if default_member
            .as_ref()
            .is_some_and(|default| canonical.binary_search(default).is_err())
        {
            return Err(InvalidDimensionDeclaration::DefaultOutsideDomain);
        }
        Ok(Self {
            source,
            dimension,
            kind: DimensionDeclarationKind::Explicit {
                members: canonical.into_boxed_slice(),
                default_member,
            },
        })
    }

    #[must_use]
    pub(crate) const fn typed(
        source: SourceSpan,
        domain_source: SourceSpan,
        dimension: DimensionId,
        domain: ConceptId,
        datatype: TypedDimensionDatatype,
        nillable: bool,
    ) -> Self {
        Self {
            source,
            dimension,
            kind: DimensionDeclarationKind::Typed {
                domain_source,
                domain,
                datatype,
                nillable,
            },
        }
    }

    #[must_use]
    pub const fn source(&self) -> SourceSpan {
        self.source
    }

    #[must_use]
    pub const fn domain_source(&self) -> Option<SourceSpan> {
        match &self.kind {
            DimensionDeclarationKind::Explicit { .. } => None,
            DimensionDeclarationKind::Typed { domain_source, .. } => Some(*domain_source),
        }
    }

    #[must_use]
    pub const fn dimension(&self) -> &DimensionId {
        &self.dimension
    }

    #[must_use]
    pub fn explicit_members(&self) -> Option<std::slice::Iter<'_, ConceptId>> {
        match &self.kind {
            DimensionDeclarationKind::Explicit { members, .. } => Some(members.iter()),
            DimensionDeclarationKind::Typed { .. } => None,
        }
    }

    #[must_use]
    pub const fn default_member(&self) -> Option<&ConceptId> {
        match &self.kind {
            DimensionDeclarationKind::Explicit { default_member, .. } => default_member.as_ref(),
            DimensionDeclarationKind::Typed { .. } => None,
        }
    }

    #[must_use]
    pub const fn typed_datatype(&self) -> Option<&TypedDimensionDatatype> {
        match &self.kind {
            DimensionDeclarationKind::Explicit { .. } => None,
            DimensionDeclarationKind::Typed { datatype, .. } => Some(datatype),
        }
    }

    #[must_use]
    pub const fn typed_domain(&self) -> Option<&ConceptId> {
        match &self.kind {
            DimensionDeclarationKind::Explicit { .. } => None,
            DimensionDeclarationKind::Typed { domain, .. } => Some(domain),
        }
    }

    #[must_use]
    pub const fn is_nillable(&self) -> bool {
        match &self.kind {
            DimensionDeclarationKind::Explicit { .. } => false,
            DimensionDeclarationKind::Typed { nillable, .. } => *nillable,
        }
    }

    pub(crate) fn contains_explicit_member(&self, member: &ConceptId) -> bool {
        matches!(
            &self.kind,
            DimensionDeclarationKind::Explicit { members, .. }
                if members.binary_search(member).is_ok()
        )
    }

    pub(crate) fn explicit_member_slice(&self) -> Option<&[ConceptId]> {
        match &self.kind {
            DimensionDeclarationKind::Explicit { members, .. } => Some(members),
            DimensionDeclarationKind::Typed { .. } => None,
        }
    }

    pub(crate) fn retained_bytes(&self) -> usize {
        let dimension = self.dimension();
        let mut bytes = expanded_name_bytes(dimension.namespace_uri(), dimension.local_name());
        match &self.kind {
            DimensionDeclarationKind::Explicit {
                members,
                default_member,
            } => {
                bytes += members
                    .iter()
                    .map(|member| {
                        mem::size_of::<ConceptId>()
                            + expanded_name_bytes(member.namespace_uri(), member.local_name())
                    })
                    .sum::<usize>();
                bytes += default_member.as_ref().map_or(0, |member| {
                    expanded_name_bytes(member.namespace_uri(), member.local_name())
                });
            }
            DimensionDeclarationKind::Typed {
                domain, datatype, ..
            } => {
                bytes += expanded_name_bytes(domain.namespace_uri(), domain.local_name());
                bytes += expanded_name_bytes(datatype.id.namespace_uri(), datatype.id.local_name());
            }
        }
        bytes
    }
}

/// Why a dimension declaration could not be represented.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InvalidDimensionDeclaration {
    #[error("explicit dimension exceeds its {maximum}-member capacity")]
    TooManyExplicitMembers { maximum: usize },
    #[error("explicit dimension exceeds its {maximum}-byte retention capacity")]
    TooManyBytes { maximum: usize },
    #[error("explicit dimension repeats an effective member")]
    DuplicateExplicitMember,
    #[error("explicit dimension default is outside its effective member domain")]
    DefaultOutsideDomain,
}
