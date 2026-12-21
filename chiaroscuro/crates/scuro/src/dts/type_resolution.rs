use std::collections::{BTreeMap, BTreeSet};
use std::mem;

use super::raw::{NameKey, RawType, SchemaContentKind, SchemaTypeKind};
use super::{
    AttributeEffect, DtsResolver, DtsResolverError, ResolverState, XBRL_INSTANCE_NS, XML_SCHEMA_NS,
    charge_raw_bytes, location_for_span, merge_attribute_effect, name_key_bytes,
};
use crate::{
    FactValueType, LanguageUsage, NonTextDatatype, NumericDatatype, TypedValueType,
    UnsupportedFactValueType,
};

impl ResolverState<'_> {
    pub(super) fn resolve_type_attribute_groups(&mut self) -> Result<(), DtsResolverError> {
        let resolution_bytes = self
            .attribute_groups
            .keys()
            .try_fold(0usize, |bytes, name| {
                bytes
                    .checked_add(mem::size_of::<(NameKey, AttributeEffect)>())
                    .and_then(|bytes| bytes.checked_add(name_key_bytes(name)))
                    .and_then(|bytes| {
                        bytes.checked_add(
                            mem::size_of::<&NameKey>()
                                + mem::size_of::<(&NameKey, AttributeEffect)>(),
                        )
                    })
            });
        charge_raw_bytes(
            &mut self.raw_retained_bytes,
            resolution_bytes.ok_or(DtsResolverError::TooManyRawBytes {
                maximum: DtsResolver::MAX_RAW_RETAINED_BYTES,
            })?,
            DtsResolver::MAX_RAW_RETAINED_BYTES,
        )?;

        let mut resolved = BTreeMap::new();
        for root in self.attribute_groups.keys() {
            if resolved.contains_key(root) {
                continue;
            }
            let mut active = BTreeSet::new();
            let mut work = vec![AttributeGroupVisit::Enter(root)];
            while let Some(visit) = work.pop() {
                match visit {
                    AttributeGroupVisit::Enter(name) => {
                        if resolved.contains_key(name) {
                            continue;
                        }
                        let group = &self.attribute_groups[name];
                        if !active.insert(name) {
                            return Err(DtsResolverError::InvalidSchemaDeclaration {
                                location: location_for_span(group.source),
                            });
                        }
                        work.push(AttributeGroupVisit::Exit(name));
                        for reference in group.references.iter().rev() {
                            let Some((reference, _)) =
                                self.attribute_groups.get_key_value(reference)
                            else {
                                return Err(DtsResolverError::InvalidSchemaDeclaration {
                                    location: location_for_span(group.source),
                                });
                            };
                            work.push(AttributeGroupVisit::Enter(reference));
                        }
                    }
                    AttributeGroupVisit::Exit(name) => {
                        let group = &self.attribute_groups[name];
                        let mut effect = AttributeEffect {
                            language_usage: group.language_usage,
                            constrained: group.constrained,
                        };
                        for reference in &group.references {
                            merge_attribute_effect(
                                &mut effect.language_usage,
                                &mut effect.constrained,
                                resolved[reference],
                                location_for_span(group.source),
                            )?;
                        }
                        resolved.insert(name.clone(), effect);
                        active.remove(name);
                    }
                }
            }
        }

        for datatype in self.types.values_mut() {
            for reference in &datatype.attribute_groups {
                let effect = resolved.get(reference).copied().ok_or(
                    DtsResolverError::InvalidSchemaDeclaration {
                        location: location_for_span(datatype.source),
                    },
                )?;
                merge_attribute_effect(
                    &mut datatype.language_usage,
                    &mut datatype.constrained,
                    effect,
                    location_for_span(datatype.source),
                )?;
            }
            datatype.attribute_groups.clear();
            datatype.attribute_groups.shrink_to_fit();
        }
        Ok(())
    }

    pub(super) fn validate_type_derivations(&self) -> Result<(), DtsResolverError> {
        for datatype in self.types.values() {
            let Some(base) = &datatype.base else {
                continue;
            };
            let base_shape = self
                .schema_type_shape(base)
                .ok_or(DtsResolverError::UnresolvedDatatype)?;
            let derivation =
                datatype
                    .derivation
                    .ok_or(DtsResolverError::InvalidSchemaDeclaration {
                        location: location_for_span(datatype.source),
                    })?;
            if self
                .types
                .get(base)
                .is_some_and(|base| base.final_derivations.prohibits(derivation))
            {
                return Err(DtsResolverError::InvalidSchemaDeclaration {
                    location: location_for_span(datatype.source),
                });
            }
            let compatible = match datatype.kind {
                SchemaTypeKind::Simple => base_shape.kind == SchemaTypeKind::Simple,
                SchemaTypeKind::Complex => match datatype.content_kind {
                    Some(SchemaContentKind::Simple) => {
                        base_shape.kind == SchemaTypeKind::Simple
                            || base_shape.content_kind == Some(SchemaContentKind::Simple)
                    }
                    Some(SchemaContentKind::Complex) => base_shape.kind == SchemaTypeKind::Complex,
                    None => false,
                },
            };
            if !compatible {
                return Err(DtsResolverError::InvalidSchemaDeclaration {
                    location: location_for_span(datatype.source),
                });
            }
        }
        Ok(())
    }

    fn schema_type_shape(&self, datatype: &NameKey) -> Option<SchemaTypeShape> {
        if datatype.namespace.as_ref() == XML_SCHEMA_NS {
            return if datatype.local.as_ref() == "anyType" {
                Some(SchemaTypeShape::complex(SchemaContentKind::Complex))
            } else if is_xml_schema_builtin_datatype(&datatype.local) {
                Some(SchemaTypeShape::simple())
            } else {
                None
            };
        }
        self.types.get(datatype).map(|datatype| SchemaTypeShape {
            kind: datatype.kind,
            content_kind: datatype.content_kind,
        })
    }

    fn trusted_standard_fact_value_type(
        &self,
        datatype: &NameKey,
    ) -> Result<Option<FactValueType>, DtsResolverError> {
        let Some(mut value_type) = standard_fact_value_type(datatype) else {
            return Ok(None);
        };
        if datatype.namespace.as_ref() == XBRL_INSTANCE_NS {
            if !self.standard_xbrl_datatype_is_compatible(datatype)? {
                return Err(DtsResolverError::UnresolvedDatatype);
            }
            let declaration = &self.types[datatype];
            if declaration.constrained {
                value_type = unsupported_fact_type(value_type);
            }
            if let Some(language_usage) = declaration.language_usage {
                value_type = apply_language_usage(value_type, language_usage, declaration)?;
            }
        }
        Ok(Some(value_type))
    }

    fn standard_xbrl_datatype_is_compatible(
        &self,
        datatype: &NameKey,
    ) -> Result<bool, DtsResolverError> {
        let Some(declaration) = self.types.get(datatype) else {
            return Ok(false);
        };
        if datatype.local.as_ref() == "fractionItemType" {
            return Ok(declaration.kind == SchemaTypeKind::Complex && declaration.base.is_none());
        }
        if declaration.kind != SchemaTypeKind::Complex
            || declaration.content_kind != Some(SchemaContentKind::Simple)
        {
            return Ok(false);
        }
        let Some(base) = &declaration.base else {
            return Ok(false);
        };
        let actual = self.declared_base_fact_value_type(base)?;
        let expected = standard_fact_value_type(datatype)
            .expect("callers pass a recognized XBRL item datatype");
        Ok(match expected {
            FactValueType::Unsupported(expected) => fact_type_family(actual) == expected,
            expected => actual == standard_xbrl_supported_base_type(expected),
        })
    }

    fn declared_base_fact_value_type(
        &self,
        datatype: &NameKey,
    ) -> Result<FactValueType, DtsResolverError> {
        let mut current = datatype;
        let mut path = Vec::new();
        let mut visiting = BTreeSet::new();
        let mut value_type = loop {
            if current.namespace.as_ref() == XML_SCHEMA_NS {
                break standard_fact_value_type(current)
                    .ok_or(DtsResolverError::UnresolvedDatatype)?;
            }
            if !visiting.insert(current) {
                return Err(DtsResolverError::DatatypeCycle);
            }
            let declaration = self
                .types
                .get(current)
                .ok_or(DtsResolverError::UnresolvedDatatype)?;
            path.push(current);
            current = declaration
                .base
                .as_ref()
                .ok_or(DtsResolverError::UnresolvedDatatype)?;
        };
        for name in path.into_iter().rev() {
            let declaration = &self.types[name];
            if declaration.constrained {
                value_type = unsupported_fact_type(value_type);
            }
            if let Some(language_usage) = declaration.language_usage {
                value_type = apply_language_usage(value_type, language_usage, declaration)?;
            }
        }
        Ok(value_type)
    }

    pub(super) fn fact_value_type(
        &self,
        datatype: &NameKey,
        resolved: &mut BTreeMap<NameKey, Result<FactValueType, DtsResolverError>>,
    ) -> Result<FactValueType, DtsResolverError> {
        if let Some(result) = resolved.get(datatype) {
            return result.clone();
        }
        match self.trusted_standard_fact_value_type(datatype) {
            Ok(Some(value_type)) => {
                resolved.insert(datatype.clone(), Ok(value_type));
                return Ok(value_type);
            }
            Ok(None) => {}
            Err(error) => {
                resolved.insert(datatype.clone(), Err(error.clone()));
                return Err(error);
            }
        }

        let mut path = Vec::new();
        let mut visiting = BTreeSet::new();
        let mut current = datatype;
        let mut value_type = loop {
            if let Some(result) = resolved.get(current) {
                break result.clone()?;
            }
            match self.trusted_standard_fact_value_type(current) {
                Ok(Some(value_type)) => {
                    resolved.insert(current.clone(), Ok(value_type));
                    break value_type;
                }
                Ok(None) => {}
                Err(error) => {
                    resolved.insert(current.clone(), Err(error.clone()));
                    return Err(error);
                }
            }
            if !visiting.insert(current) {
                return Err(DtsResolverError::DatatypeCycle);
            }
            let raw = self
                .types
                .get(current)
                .ok_or(DtsResolverError::UnresolvedDatatype)?;
            path.push(current);
            current = raw
                .base
                .as_ref()
                .ok_or(DtsResolverError::UnresolvedDatatype)?;
        };

        for name in path.into_iter().rev() {
            let declaration = &self.types[name];
            if declaration.constrained {
                value_type = unsupported_fact_type(value_type);
            }
            if let Some(language_usage) = declaration.language_usage {
                value_type = apply_language_usage(value_type, language_usage, declaration)?;
            }
            resolved.insert(name.clone(), Ok(value_type));
        }
        Ok(value_type)
    }

    pub(super) fn typed_value_type(
        &self,
        datatype: &NameKey,
        resolved: &mut BTreeMap<NameKey, Result<TypedValueType, DtsResolverError>>,
    ) -> Result<TypedValueType, DtsResolverError> {
        if let Some(result) = resolved.get(datatype) {
            return result.clone();
        }
        match self.trusted_standard_typed_value_type(datatype) {
            Ok(Some(value_type)) => {
                resolved.insert(datatype.clone(), Ok(value_type));
                return Ok(value_type);
            }
            Ok(None) => {}
            Err(error) => {
                resolved.insert(datatype.clone(), Err(error.clone()));
                return Err(error);
            }
        }

        let mut path = Vec::new();
        let mut visiting = BTreeSet::new();
        let mut current = datatype;
        let mut value_type = loop {
            if let Some(result) = resolved.get(current) {
                break result.clone()?;
            }
            match self.trusted_standard_typed_value_type(current) {
                Ok(Some(value_type)) => {
                    resolved.insert(current.clone(), Ok(value_type));
                    break value_type;
                }
                Ok(None) => {}
                Err(error) => {
                    resolved.insert(current.clone(), Err(error.clone()));
                    return Err(error);
                }
            }
            if !visiting.insert(current) {
                return Err(DtsResolverError::DatatypeCycle);
            }
            let raw = self
                .types
                .get(current)
                .ok_or(DtsResolverError::UnresolvedDatatype)?;
            path.push(current);
            current = raw
                .base
                .as_ref()
                .ok_or(DtsResolverError::UnresolvedDatatype)?;
        };

        for name in path.into_iter().rev() {
            if self.types[name].constrained {
                value_type = TypedValueType::Unsupported;
            }
            resolved.insert(name.clone(), Ok(value_type));
        }
        Ok(value_type)
    }

    fn trusted_standard_typed_value_type(
        &self,
        datatype: &NameKey,
    ) -> Result<Option<TypedValueType>, DtsResolverError> {
        let Some(mut value_type) = standard_typed_value_type(datatype) else {
            return Ok(None);
        };
        if datatype.namespace.as_ref() == XBRL_INSTANCE_NS {
            if !self.standard_xbrl_datatype_is_compatible(datatype)? {
                return Err(DtsResolverError::UnresolvedDatatype);
            }
            let declaration = &self.types[datatype];
            if declaration.constrained || declaration.language_usage.is_some() {
                value_type = TypedValueType::Unsupported;
            }
        }
        Ok(Some(value_type))
    }
}

fn unsupported_fact_type(inherited: FactValueType) -> FactValueType {
    let family = match inherited {
        FactValueType::Numeric(value) => UnsupportedFactValueType::Numeric(value),
        FactValueType::Text(usage) => UnsupportedFactValueType::Text(usage),
        FactValueType::NonText(_)
        | FactValueType::Unsupported(UnsupportedFactValueType::NonText) => {
            UnsupportedFactValueType::NonText
        }
        FactValueType::Unsupported(value) => value,
    };
    FactValueType::Unsupported(family)
}

fn apply_language_usage(
    value_type: FactValueType,
    usage: LanguageUsage,
    declaration: &RawType,
) -> Result<FactValueType, DtsResolverError> {
    if declaration.derivation.is_none() {
        return Err(DtsResolverError::InvalidSchemaDeclaration {
            location: location_for_span(declaration.source),
        });
    }
    let inherited = match value_type {
        FactValueType::Text(inherited)
        | FactValueType::Unsupported(UnsupportedFactValueType::Text(inherited)) => inherited,
        FactValueType::Numeric(_)
        | FactValueType::NonText(_)
        | FactValueType::Unsupported(
            UnsupportedFactValueType::Numeric(_) | UnsupportedFactValueType::NonText,
        ) => return Err(DtsResolverError::UnresolvedDatatype),
    };
    if inherited != usage
        && matches!(
            inherited,
            LanguageUsage::Required | LanguageUsage::Forbidden
        )
    {
        return Err(DtsResolverError::InvalidSchemaDeclaration {
            location: location_for_span(declaration.source),
        });
    }
    Ok(match value_type {
        FactValueType::Text(_) => FactValueType::Text(usage),
        FactValueType::Unsupported(UnsupportedFactValueType::Text(_)) => {
            FactValueType::Unsupported(UnsupportedFactValueType::Text(usage))
        }
        FactValueType::Numeric(_)
        | FactValueType::NonText(_)
        | FactValueType::Unsupported(
            UnsupportedFactValueType::Numeric(_) | UnsupportedFactValueType::NonText,
        ) => unreachable!("non-text types returned above"),
    })
}

fn fact_type_family(value_type: FactValueType) -> UnsupportedFactValueType {
    match value_type {
        FactValueType::Numeric(value) => UnsupportedFactValueType::Numeric(value),
        FactValueType::Text(usage) => UnsupportedFactValueType::Text(usage),
        FactValueType::NonText(_) => UnsupportedFactValueType::NonText,
        FactValueType::Unsupported(value) => value,
    }
}

fn standard_xbrl_supported_base_type(value_type: FactValueType) -> FactValueType {
    match value_type {
        FactValueType::Numeric(
            NumericDatatype::Monetary | NumericDatatype::Shares | NumericDatatype::Pure,
        ) => FactValueType::Numeric(NumericDatatype::Decimal),
        value_type => value_type,
    }
}

fn standard_fact_value_type(datatype: &NameKey) -> Option<FactValueType> {
    if datatype.namespace.as_ref() == XBRL_INSTANCE_NS {
        return match datatype.local.as_ref() {
            "monetaryItemType" => Some(FactValueType::Numeric(NumericDatatype::Monetary)),
            "sharesItemType" => Some(FactValueType::Numeric(NumericDatatype::Shares)),
            "pureItemType" => Some(FactValueType::Numeric(NumericDatatype::Pure)),
            "decimalItemType" => Some(FactValueType::Numeric(NumericDatatype::Decimal)),
            "integerItemType" => Some(FactValueType::Numeric(NumericDatatype::Integer)),
            "nonNegativeIntegerItemType" => {
                Some(FactValueType::Numeric(NumericDatatype::NonNegativeInteger))
            }
            "stringItemType" => Some(FactValueType::Text(LanguageUsage::Optional)),
            "normalizedStringItemType"
            | "tokenItemType"
            | "languageItemType"
            | "NameItemType"
            | "NCNameItemType" => Some(FactValueType::Unsupported(UnsupportedFactValueType::Text(
                LanguageUsage::Optional,
            ))),
            "booleanItemType" => Some(FactValueType::NonText(NonTextDatatype::Boolean)),
            "floatItemType" | "doubleItemType" | "fractionItemType" => {
                Some(FactValueType::Unsupported(
                    UnsupportedFactValueType::Numeric(NumericDatatype::Decimal),
                ))
            }
            "nonPositiveIntegerItemType"
            | "negativeIntegerItemType"
            | "longItemType"
            | "intItemType"
            | "shortItemType"
            | "byteItemType" => Some(FactValueType::Unsupported(
                UnsupportedFactValueType::Numeric(NumericDatatype::Integer),
            )),
            "positiveIntegerItemType"
            | "unsignedLongItemType"
            | "unsignedIntItemType"
            | "unsignedShortItemType"
            | "unsignedByteItemType" => Some(FactValueType::Unsupported(
                UnsupportedFactValueType::Numeric(NumericDatatype::NonNegativeInteger),
            )),
            local if is_xbrl_item_datatype(local) => Some(FactValueType::Unsupported(
                UnsupportedFactValueType::NonText,
            )),
            _ => None,
        };
    }
    if datatype.namespace.as_ref() != XML_SCHEMA_NS {
        return None;
    }
    match datatype.local.as_ref() {
        "decimal" => Some(FactValueType::Numeric(NumericDatatype::Decimal)),
        "integer" => Some(FactValueType::Numeric(NumericDatatype::Integer)),
        "nonNegativeInteger" => Some(FactValueType::Numeric(NumericDatatype::NonNegativeInteger)),
        "nonPositiveInteger" | "negativeInteger" | "long" | "int" | "short" | "byte" => Some(
            FactValueType::Unsupported(UnsupportedFactValueType::Numeric(NumericDatatype::Integer)),
        ),
        "positiveInteger" | "unsignedLong" | "unsignedInt" | "unsignedShort" | "unsignedByte" => {
            Some(FactValueType::Unsupported(
                UnsupportedFactValueType::Numeric(NumericDatatype::NonNegativeInteger),
            ))
        }
        "string" => Some(FactValueType::Text(LanguageUsage::Optional)),
        "normalizedString" | "token" | "language" | "Name" | "NCName" | "NMTOKEN" | "NMTOKENS"
        | "ID" | "IDREF" | "IDREFS" | "ENTITY" | "ENTITIES" => Some(FactValueType::Unsupported(
            UnsupportedFactValueType::Text(LanguageUsage::Optional),
        )),
        "boolean" => Some(FactValueType::NonText(NonTextDatatype::Boolean)),
        "float" | "double" => Some(FactValueType::Unsupported(
            UnsupportedFactValueType::Numeric(NumericDatatype::Decimal),
        )),
        local if is_xml_schema_builtin_datatype(local) => Some(FactValueType::Unsupported(
            UnsupportedFactValueType::NonText,
        )),
        _ => None,
    }
}

fn standard_typed_value_type(datatype: &NameKey) -> Option<TypedValueType> {
    if datatype.namespace.as_ref() == XBRL_INSTANCE_NS {
        return match datatype.local.as_ref() {
            "stringItemType" => Some(TypedValueType::String),
            "booleanItemType" => Some(TypedValueType::Boolean),
            "monetaryItemType" | "sharesItemType" | "pureItemType" | "decimalItemType" => {
                Some(TypedValueType::Decimal)
            }
            "integerItemType" => Some(TypedValueType::Integer),
            local if is_xbrl_item_datatype(local) => Some(TypedValueType::Unsupported),
            _ => None,
        };
    }
    if datatype.namespace.as_ref() != XML_SCHEMA_NS {
        return None;
    }
    match datatype.local.as_ref() {
        "string" => Some(TypedValueType::String),
        "boolean" => Some(TypedValueType::Boolean),
        "decimal" => Some(TypedValueType::Decimal),
        "integer" => Some(TypedValueType::Integer),
        local if is_xml_schema_builtin_datatype(local) => Some(TypedValueType::Unsupported),
        _ => None,
    }
}

fn is_xbrl_item_datatype(local: &str) -> bool {
    matches!(
        local,
        "monetaryItemType"
            | "sharesItemType"
            | "pureItemType"
            | "fractionItemType"
            | "stringItemType"
            | "booleanItemType"
            | "decimalItemType"
            | "floatItemType"
            | "doubleItemType"
            | "durationItemType"
            | "dateTimeItemType"
            | "timeItemType"
            | "dateItemType"
            | "gYearMonthItemType"
            | "gYearItemType"
            | "gMonthDayItemType"
            | "gDayItemType"
            | "gMonthItemType"
            | "hexBinaryItemType"
            | "base64BinaryItemType"
            | "anyURIItemType"
            | "QNameItemType"
            | "normalizedStringItemType"
            | "tokenItemType"
            | "languageItemType"
            | "NameItemType"
            | "NCNameItemType"
            | "integerItemType"
            | "nonPositiveIntegerItemType"
            | "negativeIntegerItemType"
            | "longItemType"
            | "intItemType"
            | "shortItemType"
            | "byteItemType"
            | "nonNegativeIntegerItemType"
            | "unsignedLongItemType"
            | "unsignedIntItemType"
            | "unsignedShortItemType"
            | "unsignedByteItemType"
            | "positiveIntegerItemType"
    )
}

fn is_xml_schema_builtin_datatype(local: &str) -> bool {
    matches!(
        local,
        "anyType"
            | "anySimpleType"
            | "anyAtomicType"
            | "string"
            | "boolean"
            | "decimal"
            | "float"
            | "double"
            | "duration"
            | "dateTime"
            | "time"
            | "date"
            | "gYearMonth"
            | "gYear"
            | "gMonthDay"
            | "gDay"
            | "gMonth"
            | "hexBinary"
            | "base64Binary"
            | "anyURI"
            | "QName"
            | "NOTATION"
            | "normalizedString"
            | "token"
            | "language"
            | "Name"
            | "NCName"
            | "ID"
            | "IDREF"
            | "IDREFS"
            | "ENTITY"
            | "ENTITIES"
            | "NMTOKEN"
            | "NMTOKENS"
            | "integer"
            | "nonPositiveInteger"
            | "negativeInteger"
            | "long"
            | "int"
            | "short"
            | "byte"
            | "nonNegativeInteger"
            | "unsignedLong"
            | "unsignedInt"
            | "unsignedShort"
            | "unsignedByte"
            | "positiveInteger"
            | "yearMonthDuration"
            | "dayTimeDuration"
            | "dateTimeStamp"
    )
}

enum AttributeGroupVisit<'a> {
    Enter(&'a NameKey),
    Exit(&'a NameKey),
}

#[derive(Debug, Clone, Copy)]
struct SchemaTypeShape {
    kind: SchemaTypeKind,
    content_kind: Option<SchemaContentKind>,
}

impl SchemaTypeShape {
    const fn simple() -> Self {
        Self {
            kind: SchemaTypeKind::Simple,
            content_kind: None,
        }
    }

    const fn complex(content_kind: SchemaContentKind) -> Self {
        Self {
            kind: SchemaTypeKind::Complex,
            content_kind: Some(content_kind),
        }
    }
}
