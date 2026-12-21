use crate::{
    ConceptId, ConceptPeriodType, DimensionAspect, DimensionDeclaration, DimensionId,
    DimensionValue, FactPeriod, FactValueType, LanguageUsage, NonTextDatatype, NumericDatatype,
    ReportedDimensions, ReportedNumber, SourcePackageId, SourceSpan, TaxonomySet, TypedValueType,
    UnitExpr, UnsupportedFactValueType,
};

use super::{
    FactAspects, FactCandidate, InvalidNonNumericFactValue, NonNumericFactValue, ReportedFact,
    ReportedFactValue,
};

/// Why a fact candidate failed DTS-backed semantic validation.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum InvalidSemanticFact {
    #[error("fact and taxonomy set belong to different source packages")]
    TaxonomyPackageMismatch {
        fact: SourcePackageId,
        taxonomy: SourcePackageId,
    },
    #[error("fact concept is absent from the filing taxonomy set")]
    UnknownConcept { concept: ConceptId },
    #[error("an abstract taxonomy concept cannot carry a fact value")]
    AbstractConcept { concept: ConceptId },
    #[error("fact period is incompatible with the concept's {expected} period type")]
    PeriodTypeMismatch {
        concept: ConceptId,
        expected: ConceptPeriodType,
    },
    #[error("fact is nil but its taxonomy concept is not nillable")]
    NilNotAllowed { concept: ConceptId },
    #[error("numeric fact value supplied for a non-numeric taxonomy concept")]
    UnexpectedNumericValue { concept: ConceptId },
    #[error("non-numeric fact value supplied for a numeric taxonomy concept")]
    ExpectedNumericValue { concept: ConceptId },
    #[error("numeric unit is incompatible with the concept datatype")]
    InvalidNumericUnit {
        concept: ConceptId,
        datatype: NumericDatatype,
    },
    #[error("numeric value is outside the concept datatype's supported value space")]
    InvalidNumericValue {
        concept: ConceptId,
        datatype: NumericDatatype,
    },
    #[error("language is present on a concept whose datatype forbids it")]
    UnexpectedLanguage { concept: ConceptId },
    #[error("language is required by the concept datatype")]
    MissingLanguage { concept: ConceptId },
    #[error("non-text value is outside the concept datatype's supported value space")]
    InvalidNonTextValue { concept: ConceptId },
    #[error("concept datatype is not supported by the semantic fact representation")]
    UnsupportedConceptDatatype {
        concept: ConceptId,
        datatype: crate::DatatypeId,
    },
    #[error("reported dimension is absent from the filing taxonomy set")]
    UnknownDimension { dimension: DimensionId },
    #[error("reported dimension value uses the wrong explicit or typed form")]
    DimensionKindMismatch { dimension: DimensionId },
    #[error("reported explicit member is outside the dimension's effective usable domain")]
    InvalidExplicitMember {
        dimension: DimensionId,
        member: ConceptId,
    },
    #[error("an explicit dimension default must be omitted rather than reported")]
    ReportedDefaultMember { dimension: DimensionId },
    #[error("typed dimension value is nil but its domain element is not nillable")]
    TypedDimensionNilNotAllowed { dimension: DimensionId },
    #[error("typed dimension uses a different domain element than the taxonomy declaration")]
    TypedDimensionDomainMismatch { dimension: DimensionId },
    #[error("typed dimension value is outside its declared datatype value space")]
    InvalidTypedDimensionValue { dimension: DimensionId },
    #[error("typed dimension datatype is not supported by the semantic representation")]
    UnsupportedTypedDimensionDatatype {
        dimension: DimensionId,
        datatype: crate::DatatypeId,
    },
}

pub(super) fn validate_candidate(
    candidate: &FactCandidate,
    source: SourceSpan,
    taxonomy: &TaxonomySet,
) -> Result<ReportedFact, InvalidSemanticFact> {
    let fact_package = source.document().package();
    if fact_package != taxonomy.package() {
        return Err(InvalidSemanticFact::TaxonomyPackageMismatch {
            fact: fact_package,
            taxonomy: taxonomy.package(),
        });
    }
    let declaration = taxonomy.concept(candidate.concept()).ok_or_else(|| {
        InvalidSemanticFact::UnknownConcept {
            concept: candidate.concept().clone(),
        }
    })?;
    if declaration.is_abstract() {
        return Err(InvalidSemanticFact::AbstractConcept {
            concept: candidate.concept().clone(),
        });
    }
    if !period_matches(declaration.period_type(), candidate.period()) {
        return Err(InvalidSemanticFact::PeriodTypeMismatch {
            concept: candidate.concept().clone(),
            expected: declaration.period_type(),
        });
    }
    if candidate.value().is_nil() && !declaration.is_nillable() {
        return Err(InvalidSemanticFact::NilNotAllowed {
            concept: candidate.concept().clone(),
        });
    }
    let value = validate_fact_value(candidate, declaration.datatype())?;
    let dimensions = ReportedDimensions::try_from_aspects(
        candidate
            .dimensions()
            .iter()
            .map(|aspect| validate_dimension(aspect.dimension(), aspect.value(), taxonomy))
            .collect::<Result<Vec<_>, _>>()?,
    )
    .expect("validation preserves dimension count and axis uniqueness");

    Ok(ReportedFact::new(
        source,
        candidate.occurrence().clone(),
        FactAspects::new(
            candidate.concept().clone(),
            candidate.entity().clone(),
            taxonomy.basis(),
            candidate.period(),
            dimensions,
        ),
        value,
        candidate.knowledge_times(),
    ))
}

const fn period_matches(expected: ConceptPeriodType, actual: FactPeriod) -> bool {
    matches!(
        (expected, actual),
        (ConceptPeriodType::Instant, FactPeriod::Instant(_))
            | (
                ConceptPeriodType::Duration,
                FactPeriod::Duration(_) | FactPeriod::Forever
            )
    )
}

fn validate_fact_value(
    candidate: &FactCandidate,
    datatype: &crate::FactDatatype,
) -> Result<ReportedFactValue, InvalidSemanticFact> {
    let concept = || candidate.concept().clone();
    match (datatype.value_type(), candidate.value()) {
        (FactValueType::Numeric(kind), ReportedFactValue::Numeric { unit, value }) => {
            if !numeric_unit_matches(kind, unit) {
                return Err(InvalidSemanticFact::InvalidNumericUnit {
                    concept: concept(),
                    datatype: kind,
                });
            }
            if value.is_some_and(|value| !numeric_value_matches(kind, value)) {
                return Err(InvalidSemanticFact::InvalidNumericValue {
                    concept: concept(),
                    datatype: kind,
                });
            }
            Ok(candidate.value().clone())
        }
        (FactValueType::Numeric(_), ReportedFactValue::NonNumeric { .. }) => {
            Err(InvalidSemanticFact::ExpectedNumericValue { concept: concept() })
        }
        (FactValueType::Text(language_usage), ReportedFactValue::NonNumeric { language, .. }) => {
            match (language_usage, language.is_some()) {
                (LanguageUsage::Required, false) => {
                    Err(InvalidSemanticFact::MissingLanguage { concept: concept() })
                }
                (LanguageUsage::Forbidden, true) => {
                    Err(InvalidSemanticFact::UnexpectedLanguage { concept: concept() })
                }
                _ => Ok(candidate.value().clone()),
            }
        }
        (FactValueType::NonText(kind), ReportedFactValue::NonNumeric { language, value }) => {
            if language.is_some() {
                return Err(InvalidSemanticFact::UnexpectedLanguage { concept: concept() });
            }
            let value = value
                .as_ref()
                .map(|value| collapse_xml_whitespace(value.as_str()))
                .transpose()
                .map_err(|_| InvalidSemanticFact::InvalidNonTextValue { concept: concept() })?;
            if value
                .as_ref()
                .is_some_and(|value| !non_text_value_matches(kind, value.as_str()))
            {
                return Err(InvalidSemanticFact::InvalidNonTextValue { concept: concept() });
            }
            Ok(ReportedFactValue::non_numeric(None, value))
        }
        (FactValueType::Text(_) | FactValueType::NonText(_), ReportedFactValue::Numeric { .. }) => {
            Err(InvalidSemanticFact::UnexpectedNumericValue { concept: concept() })
        }
        (FactValueType::Unsupported(family), _) => {
            validate_unsupported_fact(candidate, datatype, family)?;
            Ok(candidate.value().clone())
        }
    }
}

fn validate_unsupported_fact(
    candidate: &FactCandidate,
    datatype: &crate::FactDatatype,
    family: UnsupportedFactValueType,
) -> Result<(), InvalidSemanticFact> {
    let concept = || candidate.concept().clone();
    if !candidate.value().is_nil() {
        return Err(InvalidSemanticFact::UnsupportedConceptDatatype {
            concept: concept(),
            datatype: datatype.id().clone(),
        });
    }
    match (family, candidate.value()) {
        (UnsupportedFactValueType::Numeric(datatype), ReportedFactValue::Numeric { unit, .. }) => {
            if numeric_unit_matches(datatype, unit) {
                Ok(())
            } else {
                Err(InvalidSemanticFact::InvalidNumericUnit {
                    concept: concept(),
                    datatype,
                })
            }
        }
        (UnsupportedFactValueType::Numeric(_), ReportedFactValue::NonNumeric { .. }) => {
            Err(InvalidSemanticFact::ExpectedNumericValue { concept: concept() })
        }
        (
            UnsupportedFactValueType::Text(language_usage),
            ReportedFactValue::NonNumeric { language, .. },
        ) => match (language_usage, language.is_some()) {
            (LanguageUsage::Required, false) => {
                Err(InvalidSemanticFact::MissingLanguage { concept: concept() })
            }
            (LanguageUsage::Forbidden, true) => {
                Err(InvalidSemanticFact::UnexpectedLanguage { concept: concept() })
            }
            _ => Ok(()),
        },
        (UnsupportedFactValueType::NonText, ReportedFactValue::NonNumeric { language, .. }) => {
            if language.is_some() {
                Err(InvalidSemanticFact::UnexpectedLanguage { concept: concept() })
            } else {
                Ok(())
            }
        }
        (
            UnsupportedFactValueType::Text(_) | UnsupportedFactValueType::NonText,
            ReportedFactValue::Numeric { .. },
        ) => Err(InvalidSemanticFact::UnexpectedNumericValue { concept: concept() }),
    }
}

fn numeric_unit_matches(datatype: NumericDatatype, unit: &UnitExpr) -> bool {
    match datatype {
        NumericDatatype::Decimal
        | NumericDatatype::Integer
        | NumericDatatype::NonNegativeInteger => true,
        NumericDatatype::Monetary => unit.as_money().is_some(),
        NumericDatatype::Shares => unit.is_shares(),
        NumericDatatype::Pure => unit.is_pure(),
    }
}

fn numeric_value_matches(datatype: NumericDatatype, value: ReportedNumber) -> bool {
    match datatype {
        NumericDatatype::Decimal
        | NumericDatatype::Monetary
        | NumericDatatype::Shares
        | NumericDatatype::Pure => true,
        NumericDatatype::Integer => value.value().fract().is_zero(),
        NumericDatatype::NonNegativeInteger => {
            value.value().fract().is_zero() && value.value() >= rust_decimal::Decimal::ZERO
        }
    }
}

const fn non_text_value_matches(datatype: NonTextDatatype, value: &str) -> bool {
    match datatype {
        NonTextDatatype::Boolean => matches!(value.as_bytes(), b"true" | b"false" | b"1" | b"0"),
    }
}

fn validate_dimension(
    dimension: &DimensionId,
    value: &DimensionValue,
    taxonomy: &TaxonomySet,
) -> Result<DimensionAspect, InvalidSemanticFact> {
    let declaration =
        taxonomy
            .dimension(dimension)
            .ok_or_else(|| InvalidSemanticFact::UnknownDimension {
                dimension: dimension.clone(),
            })?;
    match value {
        DimensionValue::Explicit(member) => {
            if declaration.explicit_members().is_none() {
                return Err(InvalidSemanticFact::DimensionKindMismatch {
                    dimension: dimension.clone(),
                });
            }
            if declaration.default_member() == Some(member) {
                return Err(InvalidSemanticFact::ReportedDefaultMember {
                    dimension: dimension.clone(),
                });
            }
            if !declaration.contains_explicit_member(member) {
                return Err(InvalidSemanticFact::InvalidExplicitMember {
                    dimension: dimension.clone(),
                    member: member.clone(),
                });
            }
            Ok(DimensionAspect::explicit(dimension.clone(), member.clone()))
        }
        DimensionValue::Typed { domain, value } => {
            if declaration.typed_datatype().is_none() {
                Err(InvalidSemanticFact::DimensionKindMismatch {
                    dimension: dimension.clone(),
                })
            } else if declaration.typed_domain() != Some(domain) {
                Err(InvalidSemanticFact::TypedDimensionDomainMismatch {
                    dimension: dimension.clone(),
                })
            } else {
                validate_typed_dimension(dimension, value, declaration)
                    .map(|value| DimensionAspect::typed(dimension.clone(), domain.clone(), value))
            }
        }
    }
}

fn validate_typed_dimension(
    dimension: &DimensionId,
    value: &crate::TypedDimensionValue,
    declaration: &DimensionDeclaration,
) -> Result<crate::TypedDimensionValue, InvalidSemanticFact> {
    if value.is_nil() {
        return if declaration.is_nillable() {
            Ok(value.clone())
        } else {
            Err(InvalidSemanticFact::TypedDimensionNilNotAllowed {
                dimension: dimension.clone(),
            })
        };
    }
    let datatype = declaration
        .typed_datatype()
        .expect("typed dimension declarations carry a datatype");
    let value = value
        .value()
        .expect("non-nil typed dimension values carry text");
    let normalized;
    let value = match datatype.value_type() {
        TypedValueType::String => value,
        TypedValueType::Boolean | TypedValueType::Decimal | TypedValueType::Integer => {
            normalized = collapse_xml_whitespace_text(value);
            &normalized
        }
        TypedValueType::Unsupported => {
            return Err(InvalidSemanticFact::UnsupportedTypedDimensionDatatype {
                dimension: dimension.clone(),
                datatype: datatype.id().clone(),
            });
        }
    };
    let valid = match datatype.value_type() {
        TypedValueType::String => true,
        TypedValueType::Boolean => matches!(value.as_bytes(), b"true" | b"false" | b"1" | b"0"),
        TypedValueType::Decimal => is_xsd_decimal(value),
        TypedValueType::Integer => is_xsd_integer(value),
        TypedValueType::Unsupported => unreachable!("handled above"),
    };
    if valid {
        crate::TypedDimensionValue::new(value).map_err(|_| {
            InvalidSemanticFact::InvalidTypedDimensionValue {
                dimension: dimension.clone(),
            }
        })
    } else {
        Err(InvalidSemanticFact::InvalidTypedDimensionValue {
            dimension: dimension.clone(),
        })
    }
}

fn collapse_xml_whitespace(value: &str) -> Result<NonNumericFactValue, InvalidNonNumericFactValue> {
    NonNumericFactValue::new(&collapse_xml_whitespace_text(value))
}

fn collapse_xml_whitespace_text(value: &str) -> String {
    value
        .split([' ', '\t', '\n', '\r'])
        .filter(|part| !part.is_empty())
        .collect::<Vec<_>>()
        .join(" ")
}

pub(super) fn is_xsd_integer(value: &str) -> bool {
    let digits = value.strip_prefix(['+', '-']).unwrap_or(value).as_bytes();
    !digits.is_empty() && digits.iter().all(u8::is_ascii_digit)
}

pub(super) fn is_xsd_decimal(value: &str) -> bool {
    let unsigned = value.strip_prefix(['+', '-']).unwrap_or(value);
    let mut parts = unsigned.split('.');
    let integer = parts.next().unwrap_or_default().as_bytes();
    let fraction = parts.next().map(str::as_bytes);
    if parts.next().is_some() {
        return false;
    }
    let digits = integer.len() + fraction.map_or(0, <[u8]>::len);
    digits > 0
        && integer.iter().all(u8::is_ascii_digit)
        && fraction.is_none_or(|fraction| fraction.iter().all(u8::is_ascii_digit))
}
