use std::mem;

use super::*;
use crate::{Basis, SourcePackage};
use crate::{ConceptId, DimensionId, SourceSpan};
use crate::{SourceDocument, SourcePackagePath};
use proptest::prelude::*;

const TAXONOMY_NAMESPACE: &str = "https://example.com/taxonomy/2026";
const XBRL_INSTANCE_NAMESPACE: &str = "http://www.xbrl.org/2003/instance";

fn package(bytes: &[u8]) -> SourcePackage {
    SourcePackage::new(
        SourceDocument::package(
            SourcePackagePath::new("taxonomy.xsd").unwrap(),
            bytes.into(),
        )
        .unwrap(),
        [],
    )
    .unwrap()
}

fn source(package: &SourcePackage) -> SourceSpan {
    package.span(package.entry_point(), 0..1).unwrap()
}

fn concept(local_name: &str) -> ConceptId {
    ConceptId::new(TAXONOMY_NAMESPACE, local_name).unwrap()
}

fn dimension(local_name: &str) -> DimensionId {
    DimensionId::new(TAXONOMY_NAMESPACE, local_name).unwrap()
}

fn datatype(local_name: &str, value_type: FactValueType) -> FactDatatype {
    FactDatatype::new(
        DatatypeId::new(XBRL_INSTANCE_NAMESPACE, local_name).unwrap(),
        value_type,
    )
}

fn declaration(package: &SourcePackage, concept: ConceptId) -> ConceptDeclaration {
    ConceptDeclaration::new(
        source(package),
        concept,
        datatype(
            "monetaryItemType",
            FactValueType::Numeric(NumericDatatype::Monetary),
        ),
        ConceptPeriodType::Instant,
        false,
        true,
    )
}

#[test]
fn taxonomy_sets_are_package_bound_canonical_registries() {
    let package = package(b"taxonomy declarations");
    let assets = concept("Assets");
    let domestic = concept("DomesticMember");
    let international = concept("InternationalMember");
    let geography = dimension("GeographyAxis");
    let dimension = DimensionDeclaration::try_explicit(
        source(&package),
        geography.clone(),
        [international.clone(), domestic.clone()],
        Some(domestic.clone()),
    )
    .unwrap();

    let taxonomy = TaxonomySet::try_new(
        &package,
        Basis::US_GAAP,
        [
            declaration(&package, international.clone()),
            declaration(&package, assets.clone()),
            declaration(&package, domestic.clone()),
        ],
        [dimension],
    )
    .unwrap();

    assert_eq!(taxonomy.package(), package.id());
    assert_eq!(taxonomy.basis(), Basis::US_GAAP);
    assert_eq!(taxonomy.concept(&assets).unwrap().concept(), &assets);
    let geography = taxonomy.dimension(&geography).unwrap();
    assert_eq!(
        geography.explicit_members().unwrap().collect::<Vec<_>>(),
        vec![&domestic, &international]
    );
    assert_eq!(geography.default_member(), Some(&domestic));
    assert!(taxonomy.retained_bytes() >= mem::size_of::<ConceptDeclaration>() * 3);
}

#[test]
fn explicit_dimensions_reject_ambiguous_or_unresolved_domains() {
    let package = package(b"explicit dimension");
    let member = concept("Member");
    let axis = dimension("Axis");
    assert_eq!(
        DimensionDeclaration::try_explicit(
            source(&package),
            axis.clone(),
            [member.clone(), member.clone()],
            None,
        ),
        Err(InvalidDimensionDeclaration::DuplicateExplicitMember)
    );
    assert_eq!(
        DimensionDeclaration::try_explicit(
            source(&package),
            axis.clone(),
            [],
            Some(member.clone()),
        ),
        Err(InvalidDimensionDeclaration::DefaultOutsideDomain)
    );

    let unresolved =
        DimensionDeclaration::try_explicit(source(&package), axis, [member], None).unwrap();
    assert_eq!(
        TaxonomySet::try_new(&package, Basis::IFRS, [], [unresolved]),
        Err(InvalidTaxonomySet::UnknownExplicitMember)
    );
}

#[test]
fn taxonomy_and_dimension_byte_limits_fail_at_the_incremental_boundary() {
    let mut retained = TaxonomySet::MAX_RETAINED_BYTES - 1;
    assert_eq!(charge_taxonomy_bytes(&mut retained, 1), Ok(()));
    assert_eq!(
        charge_taxonomy_bytes(&mut retained, 1),
        Err(InvalidTaxonomySet::TooManyBytes {
            maximum: TaxonomySet::MAX_RETAINED_BYTES,
        })
    );

    let package = package(b"bounded explicit dimension");
    let namespace = "n".repeat(ConceptId::MAX_NAMESPACE_BYTES);
    let members =
        (0u64..).map(|index| ConceptId::new(&namespace, &format!("Member{index}")).unwrap());
    assert_eq!(
        DimensionDeclaration::try_explicit(source(&package), dimension("LargeAxis"), members, None,),
        Err(InvalidDimensionDeclaration::TooManyBytes {
            maximum: DimensionDeclaration::MAX_RETAINED_BYTES,
        })
    );
}

#[test]
fn taxonomy_sets_reject_cross_package_and_duplicate_declarations() {
    let first = package(b"first taxonomy");
    let second = package(b"second taxonomy");
    let assets = concept("Assets");
    assert_eq!(
        TaxonomySet::try_new(
            &first,
            Basis::IFRS,
            [declaration(&second, assets.clone())],
            [],
        ),
        Err(InvalidTaxonomySet::MixedPackages)
    );
    assert_eq!(
        TaxonomySet::try_new(
            &first,
            Basis::IFRS,
            [
                declaration(&first, assets.clone()),
                declaration(&first, assets),
            ],
            [],
        ),
        Err(InvalidTaxonomySet::DuplicateConcept)
    );

    let typed = DimensionDeclaration::typed(
        source(&first),
        source(&second),
        dimension("CustomerAxis"),
        concept("CustomerDomain"),
        TypedDimensionDatatype::new(
            DatatypeId::new("http://www.w3.org/2001/XMLSchema", "integer").unwrap(),
            TypedValueType::Integer,
        ),
        false,
    );
    assert_eq!(
        TaxonomySet::try_new(&first, Basis::IFRS, [], [typed]),
        Err(InvalidTaxonomySet::MixedPackages)
    );
}

proptest! {
    #[test]
    fn concept_order_does_not_change_taxonomy_identity(
        local_names in proptest::collection::btree_set("[A-Z][A-Za-z0-9]{0,15}", 1..32),
    ) {
        let package = package(b"property taxonomy");
        let forward = local_names
            .iter()
            .map(|name| declaration(&package, concept(name)))
            .collect::<Vec<_>>();
        let reverse = forward.iter().cloned().rev().collect::<Vec<_>>();
        let forward = TaxonomySet::try_new(&package, Basis::IFRS, forward, []).unwrap();
        let reverse = TaxonomySet::try_new(&package, Basis::IFRS, reverse, []).unwrap();
        prop_assert_eq!(forward, reverse);
    }
}
