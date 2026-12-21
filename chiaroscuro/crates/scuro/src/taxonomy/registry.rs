use std::fmt;
use std::mem;

use serde::Serialize;

use super::{ConceptDeclaration, DimensionDeclaration};
use crate::{Basis, ConceptId, DimensionId, SourcePackage, SourcePackageId};

/// Package-bound taxonomy declarations needed to validate semantic facts.
///
/// This is a resolved DTS projection, not a parser. Every declaration retains
/// exact source evidence in the same immutable package. Unsupported datatypes
/// remain representable but cannot mint non-nil semantic values.
#[derive(Clone, PartialEq, Eq, Serialize)]
pub struct TaxonomySet {
    package: SourcePackageId,
    basis: Basis,
    concepts: Box<[ConceptDeclaration]>,
    dimensions: Box<[DimensionDeclaration]>,
    retained_bytes: usize,
}

impl fmt::Debug for TaxonomySet {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("TaxonomySet")
            .field("package", &self.package)
            .field("basis", &self.basis)
            .field("concepts", &self.concepts.len())
            .field("dimensions", &self.dimensions.len())
            .field("retained_bytes", &self.retained_bytes)
            .finish_non_exhaustive()
    }
}

impl TaxonomySet {
    pub const MAX_CONCEPTS: usize = 262_144;
    pub const MAX_DIMENSIONS: usize = 32_768;
    pub const MAX_RETAINED_BYTES: usize = 128 * 1_024 * 1_024;

    /// Bind resolved declarations to one immutable filing package.
    ///
    /// # Errors
    /// Returns [`InvalidTaxonomySet`] when declaration provenance crosses a
    /// package boundary, identities repeat, an explicit member is undeclared,
    /// or a collection resource limit is exceeded.
    pub(crate) fn try_new(
        package: &SourcePackage,
        basis: Basis,
        concepts: impl IntoIterator<Item = ConceptDeclaration>,
        dimensions: impl IntoIterator<Item = DimensionDeclaration>,
    ) -> Result<Self, InvalidTaxonomySet> {
        let package_id = package.id();
        let mut retained_bytes = 0usize;
        let mut bounded_concepts = Vec::new();
        for declaration in concepts {
            if bounded_concepts.len() == Self::MAX_CONCEPTS {
                return Err(InvalidTaxonomySet::TooManyConcepts {
                    maximum: Self::MAX_CONCEPTS,
                });
            }
            if declaration.source().document().package() != package_id {
                return Err(InvalidTaxonomySet::MixedPackages);
            }
            charge_taxonomy_bytes(
                &mut retained_bytes,
                mem::size_of_val(&declaration) + declaration.retained_bytes(),
            )?;
            bounded_concepts.push(declaration);
        }
        let mut bounded_dimensions = Vec::new();
        for declaration in dimensions {
            if bounded_dimensions.len() == Self::MAX_DIMENSIONS {
                return Err(InvalidTaxonomySet::TooManyDimensions {
                    maximum: Self::MAX_DIMENSIONS,
                });
            }
            if declaration.source().document().package() != package_id
                || declaration
                    .domain_source()
                    .is_some_and(|source| source.document().package() != package_id)
            {
                return Err(InvalidTaxonomySet::MixedPackages);
            }
            charge_taxonomy_bytes(
                &mut retained_bytes,
                mem::size_of_val(&declaration) + declaration.retained_bytes(),
            )?;
            bounded_dimensions.push(declaration);
        }

        let mut concepts = bounded_concepts;
        let mut dimensions = bounded_dimensions;

        concepts.sort_unstable_by(|left, right| left.concept().cmp(right.concept()));
        if concepts
            .windows(2)
            .any(|pair| pair[0].concept() == pair[1].concept())
        {
            return Err(InvalidTaxonomySet::DuplicateConcept);
        }
        dimensions.sort_unstable_by(|left, right| left.dimension().cmp(right.dimension()));
        if dimensions
            .windows(2)
            .any(|pair| pair[0].dimension() == pair[1].dimension())
        {
            return Err(InvalidTaxonomySet::DuplicateDimension);
        }

        for declaration in &dimensions {
            if let Some(members) = declaration.explicit_member_slice()
                && members.iter().any(|member| {
                    concepts
                        .binary_search_by(|candidate| candidate.concept().cmp(member))
                        .is_err()
                })
            {
                return Err(InvalidTaxonomySet::UnknownExplicitMember);
            }
        }

        Ok(Self {
            package: package_id,
            basis,
            concepts: concepts.into_boxed_slice(),
            dimensions: dimensions.into_boxed_slice(),
            retained_bytes,
        })
    }

    #[must_use]
    pub const fn package(&self) -> SourcePackageId {
        self.package
    }

    #[must_use]
    pub const fn basis(&self) -> Basis {
        self.basis
    }

    pub fn concepts(&self) -> std::slice::Iter<'_, ConceptDeclaration> {
        self.concepts.iter()
    }

    pub fn dimensions(&self) -> std::slice::Iter<'_, DimensionDeclaration> {
        self.dimensions.iter()
    }

    #[must_use]
    pub fn concept(&self, concept: &ConceptId) -> Option<&ConceptDeclaration> {
        self.concepts
            .binary_search_by(|declaration| declaration.concept().cmp(concept))
            .ok()
            .map(|index| &self.concepts[index])
    }

    #[must_use]
    pub fn dimension(&self, dimension: &DimensionId) -> Option<&DimensionDeclaration> {
        self.dimensions
            .binary_search_by(|declaration| declaration.dimension().cmp(dimension))
            .ok()
            .map(|index| &self.dimensions[index])
    }

    #[must_use]
    pub const fn retained_bytes(&self) -> usize {
        self.retained_bytes
    }
}

/// Why a package-bound taxonomy projection could not be represented.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InvalidTaxonomySet {
    #[error("taxonomy set exceeds its {maximum}-concept capacity")]
    TooManyConcepts { maximum: usize },
    #[error("taxonomy set exceeds its {maximum}-dimension capacity")]
    TooManyDimensions { maximum: usize },
    #[error("taxonomy set exceeds its {maximum}-byte retention capacity")]
    TooManyBytes { maximum: usize },
    #[error("taxonomy declarations do not all belong to the filing package")]
    MixedPackages,
    #[error("taxonomy set repeats a concept declaration")]
    DuplicateConcept,
    #[error("taxonomy set repeats a dimension declaration")]
    DuplicateDimension,
    #[error("explicit dimension contains a member without a concept declaration")]
    UnknownExplicitMember,
}

pub(super) fn charge_taxonomy_bytes(
    retained_bytes: &mut usize,
    additional: usize,
) -> Result<(), InvalidTaxonomySet> {
    *retained_bytes = retained_bytes
        .checked_add(additional)
        .filter(|bytes| *bytes <= TaxonomySet::MAX_RETAINED_BYTES)
        .ok_or(InvalidTaxonomySet::TooManyBytes {
            maximum: TaxonomySet::MAX_RETAINED_BYTES,
        })?;
    Ok(())
}
