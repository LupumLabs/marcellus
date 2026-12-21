mod concept;
mod datatype;
mod dimension;
mod registry;

pub use concept::ConceptDeclaration;
pub use datatype::{
    ConceptPeriodType, DatatypeId, FactDatatype, FactValueType, LanguageUsage, NonTextDatatype,
    NumericDatatype, UnsupportedFactValueType,
};
pub use dimension::{
    DimensionDeclaration, InvalidDimensionDeclaration, TypedDimensionDatatype, TypedValueType,
};
pub use registry::{InvalidTaxonomySet, TaxonomySet};

#[cfg(test)]
use registry::charge_taxonomy_bytes;

const fn expanded_name_bytes(namespace: &str, local_name: &str) -> usize {
    namespace.len() + local_name.len()
}

#[cfg(test)]
mod tests;
