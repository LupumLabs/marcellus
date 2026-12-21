use std::mem;

use fluent_uri::{Uri, UriRef};

use super::lexical::{OwnedAttribute, attribute, trim_xml_whitespace};
use super::schema::permit_component_namespace;
use super::{DocumentParseState, ElementContext};
use crate::dts::raw::{DocumentReference, NameKey, ReferenceKind, TargetRef};
use crate::dts::{
    DtsLocation, DtsResolver, DtsResolverError, XBRL_INSTANCE_NS, XBRL_LINK_NS, XHTML_NS, XLINK_NS,
    XML_SCHEMA_INSTANCE_NS, XML_SCHEMA_NS, charge_raw_bytes,
};
use crate::expanded_name::validate_ncname;
use crate::{
    ConceptId, SourceDocumentId, SourceDocumentLocator, SourcePackage, SourcePackagePath,
    SourceSpan,
};

pub(super) fn parse_references(
    state: &mut DocumentParseState<'_>,
    name: &NameKey,
    attributes: &[OwnedAttribute],
    source: SourceSpan,
) -> Result<(), DtsResolverError> {
    let location = DtsLocation {
        document: state.document,
        offset: source.start(),
    };
    if name.is(XML_SCHEMA_NS, "redefine") || name.is(XML_SCHEMA_NS, "override") {
        return Err(DtsResolverError::InvalidSchemaDeclaration { location });
    }
    parse_schema_composition_reference(state, name, attributes, location)?;
    parse_link_reference(state, name, attributes, location)?;
    parse_instance_schema_locations(state, name, attributes, location)
}

fn parse_schema_composition_reference(
    state: &mut DocumentParseState<'_>,
    name: &NameKey,
    attributes: &[OwnedAttribute],
    location: DtsLocation,
) -> Result<(), DtsResolverError> {
    if name.is(XML_SCHEMA_NS, "import") || name.is(XML_SCHEMA_NS, "include") {
        if state.contexts.as_slice() != [ElementContext::Schema] {
            return Err(DtsResolverError::InvalidSchemaDeclaration { location });
        }
        let href = attribute(attributes, "", "schemaLocation")
            .map(trim_xml_whitespace)
            .ok_or(DtsResolverError::InvalidSchemaDeclaration { location })?;
        let target = resolve_reference(state.package, state.document, href, location)?;
        let expected_namespace: Box<str> = if name.local.as_ref() == "import" {
            attribute(attributes, "", "namespace")
                .map(trim_xml_whitespace)
                .filter(|namespace| !namespace.is_empty())
                .ok_or(DtsResolverError::InvalidSchemaDeclaration { location })?
                .into()
        } else {
            state
                .parsed
                .target_namespace
                .as_deref()
                .ok_or(DtsResolverError::InvalidSchemaDeclaration { location })?
                .into()
        };
        permit_component_namespace(state, &expected_namespace)?;
        push_document_reference(
            &mut state.parsed.references,
            &mut state.parsed.retained_bytes,
            state.retained_byte_limit,
            DocumentReference {
                target,
                kind: ReferenceKind::Schema,
                expected_namespace: Some(expected_namespace),
                location,
            },
        )?;
    }
    Ok(())
}

fn parse_link_reference(
    state: &mut DocumentParseState<'_>,
    name: &NameKey,
    attributes: &[OwnedAttribute],
    location: DtsLocation,
) -> Result<(), DtsResolverError> {
    if name.is(XBRL_LINK_NS, "schemaRef") || name.is(XBRL_LINK_NS, "linkbaseRef") {
        let permitted = state.contexts.as_slice() == [ElementContext::Xbrl]
            || is_inline_reference_context(state)
            || (name.local.as_ref() == "linkbaseRef"
                && state.contexts.as_slice()
                    == [
                        ElementContext::Schema,
                        ElementContext::Annotation,
                        ElementContext::Appinfo,
                    ]);
        if !permitted {
            return Err(DtsResolverError::InvalidReference { location });
        }
        if attribute(attributes, XLINK_NS, "type").map(trim_xml_whitespace) != Some("simple") {
            return Err(DtsResolverError::InvalidReference { location });
        }
        let href = attribute(attributes, XLINK_NS, "href")
            .map(trim_xml_whitespace)
            .ok_or(DtsResolverError::InvalidReference { location })?;
        push_document_reference(
            &mut state.parsed.references,
            &mut state.parsed.retained_bytes,
            state.retained_byte_limit,
            DocumentReference {
                target: resolve_reference(state.package, state.document, href, location)?,
                kind: if name.local.as_ref() == "schemaRef" {
                    ReferenceKind::Schema
                } else {
                    ReferenceKind::Linkbase
                },
                expected_namespace: None,
                location,
            },
        )?;
    }
    Ok(())
}

fn is_inline_reference_context(state: &DocumentParseState<'_>) -> bool {
    state
        .root
        .as_ref()
        .is_some_and(|root| root.is(XHTML_NS, "html"))
        && state
            .contexts
            .strip_suffix(&[
                ElementContext::InlineHeader,
                ElementContext::InlineReferences,
            ])
            .is_some_and(|ancestors| {
                !ancestors.is_empty()
                    && ancestors
                        .iter()
                        .all(|context| *context == ElementContext::Other)
            })
}

fn parse_instance_schema_locations(
    state: &mut DocumentParseState<'_>,
    name: &NameKey,
    attributes: &[OwnedAttribute],
    location: DtsLocation,
) -> Result<(), DtsResolverError> {
    if let Some(schema_locations) = attribute(attributes, XML_SCHEMA_INSTANCE_NS, "schemaLocation")
    {
        if !state.contexts.is_empty() || !name.is(XBRL_INSTANCE_NS, "xbrl") {
            return Err(DtsResolverError::InvalidReference { location });
        }
        let values = schema_locations
            .split_ascii_whitespace()
            .collect::<Vec<_>>();
        if values.len() % 2 != 0 {
            return Err(DtsResolverError::InvalidReference { location });
        }
        for pair in values.as_chunks::<2>().0 {
            push_document_reference(
                &mut state.parsed.references,
                &mut state.parsed.retained_bytes,
                state.retained_byte_limit,
                DocumentReference {
                    target: resolve_reference(state.package, state.document, pair[1], location)?,
                    kind: ReferenceKind::Schema,
                    expected_namespace: Some(pair[0].into()),
                    location,
                },
            )?;
        }
    }
    if attribute(
        attributes,
        XML_SCHEMA_INSTANCE_NS,
        "noNamespaceSchemaLocation",
    )
    .is_some()
    {
        return Err(DtsResolverError::InvalidReference { location });
    }
    Ok(())
}

fn push_document_reference(
    references: &mut Vec<DocumentReference>,
    retained_bytes: &mut usize,
    retained_byte_limit: usize,
    reference: DocumentReference,
) -> Result<(), DtsResolverError> {
    if references.iter().any(|existing| {
        existing.target.document == reference.target.document
            && existing.kind == reference.kind
            && existing.expected_namespace == reference.expected_namespace
    }) {
        return Ok(());
    }
    if references.len() == DtsResolver::MAX_DOCUMENT_REFERENCES {
        return Err(DtsResolverError::TooManyDocumentReferences {
            maximum: DtsResolver::MAX_DOCUMENT_REFERENCES,
        });
    }
    charge_raw_bytes(
        retained_bytes,
        mem::size_of::<DocumentReference>()
            + reference.target.fragment.as_deref().map_or(0, str::len)
            + reference.expected_namespace.as_deref().map_or(0, str::len),
        retained_byte_limit,
    )?;
    references.push(reference);
    Ok(())
}

pub(super) fn resolve_reference(
    package: &SourcePackage,
    current: SourceDocumentId,
    reference: &str,
    location: DtsLocation,
) -> Result<TargetRef, DtsResolverError> {
    if reference.len() > DtsResolver::MAX_ATTRIBUTE_BYTES {
        return Err(DtsResolverError::InvalidReference { location });
    }
    let (resource, fragment) = match reference.split_once('#') {
        Some((resource, fragment))
            if !fragment.is_empty()
                && !fragment.contains('#')
                && fragment.len() <= ConceptId::MAX_LOCAL_NAME_BYTES
                && validate_ncname(fragment).is_ok() =>
        {
            (resource, Some(fragment.into()))
        }
        Some(_) => return Err(DtsResolverError::InvalidReference { location }),
        None => (reference, None),
    };
    let current_document = package
        .document(current)
        .ok_or(DtsResolverError::InvalidReference { location })?;
    let uri_reference =
        UriRef::parse(resource).map_err(|_| DtsResolverError::InvalidReference { location })?;
    let locator = if resource.is_empty() {
        current_document.locator().clone()
    } else if uri_reference.scheme().is_some() {
        crate::ExternalResourceUri::new_credential_free(resource)
            .map(SourceDocumentLocator::External)
            .map_err(|_| DtsResolverError::InvalidReference { location })?
    } else {
        match current_document.locator() {
            SourceDocumentLocator::Package(path) => {
                if uri_reference.authority().is_some() {
                    return Err(DtsResolverError::InvalidReference { location });
                }
                SourceDocumentLocator::Package(
                    resolve_package_path(path, resource)
                        .ok_or(DtsResolverError::InvalidReference { location })?,
                )
            }
            SourceDocumentLocator::External(base) => {
                let base = Uri::parse(base.as_str())
                    .map_err(|_| DtsResolverError::InvalidReference { location })?;
                let resolved = uri_reference
                    .resolve_against(&base)
                    .map_err(|_| DtsResolverError::InvalidReference { location })?;
                crate::ExternalResourceUri::new_credential_free(resolved.as_str())
                    .map(SourceDocumentLocator::External)
                    .map_err(|_| DtsResolverError::InvalidReference { location })?
            }
        }
    };
    let document = package
        .document_id(&locator)
        .ok_or(DtsResolverError::MissingReferencedDocument { location })?;
    Ok(TargetRef { document, fragment })
}

fn resolve_package_path(base: &SourcePackagePath, reference: &str) -> Option<SourcePackagePath> {
    if reference.contains(['?', '#', '\\', ':']) {
        return None;
    }
    let (absolute, reference) = reference
        .strip_prefix('/')
        .map_or((false, reference), |reference| (true, reference));
    if reference.is_empty() {
        return None;
    }
    let mut components = if absolute {
        Vec::new()
    } else {
        let mut base = base.as_str().split('/').collect::<Vec<_>>();
        let _filename = base.pop();
        base
    };
    for component in reference.split('/') {
        match component {
            "" => return None,
            "." => {}
            ".." => {
                components.pop()?;
            }
            component => components.push(component),
        }
    }
    SourcePackagePath::new(&components.join("/")).ok()
}
