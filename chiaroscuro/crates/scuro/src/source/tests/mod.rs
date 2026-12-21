use super::*;
use proptest::prelude::*;

mod coordinates;
mod document;
mod package;
mod provenance;

const EXPECTED_MANIFEST_V1: &[u8] = b"scuro-source-package\0\
    \x01\x01\
    \x01\x00\x00\x00\x0creport.xhtml\
    \x00\x00\x00\x03\
    \x01\x00\x00\x00\x0dextension.xsd\
    \x00\x00\x00\x00\x00\x00\x00\x09\
    \x01\x26\xf1\xde\x33\x97\x9d\x06\x5b\xa8\xd8\x67\x89\xde\x63\x42\x28\xe3\x54\x0f\xee\x2f\x6e\x5a\x66\xee\xbf\x93\xf7\x8d\x83\x07\x7d\
    \x01\x00\x00\x00\x0creport.xhtml\
    \x00\x00\x00\x00\x00\x00\x00\x06\
    \x01\x84\x5e\x91\x83\x13\x19\xe8\x9c\x4d\x65\x6b\xdb\x80\xc2\x78\xac\x09\xa7\x23\x0d\x61\xe5\xdf\xd2\xe1\xb1\xfb\xb4\x36\xac\x89\x17\
    \x02\x00\x00\x00\x1dhttps://xbrl.example/base.xsd\
    \x00\x00\x00\x00\x00\x00\x00\x04\
    \x01\xca\xe6\x62\x17\x2f\xd4\x50\xbb\x0c\xd7\x10\xa7\x69\x07\x9c\x05\xbf\xc5\xd8\xe3\x5e\xfa\x65\x76\xed\xc7\xd0\x37\x7a\xfd\xd4\xa2";

fn package_path(value: &str) -> SourceDocumentLocator {
    SourceDocumentLocator::Package(SourcePackagePath::new(value).unwrap())
}

fn external_uri(value: &str) -> SourceDocumentLocator {
    SourceDocumentLocator::External(ExternalResourceUri::new_credential_free(value).unwrap())
}

fn document(locator: SourceDocumentLocator, bytes: &[u8]) -> SourceDocument {
    match locator {
        SourceDocumentLocator::Package(path) => {
            SourceDocument::package(path, bytes.into()).unwrap()
        }
        SourceDocumentLocator::External(resource) => {
            let retrieval = ExternalRetrievalUri::new(resource.as_str()).unwrap();
            SourceDocument::external(resource, retrieval, bytes.into()).unwrap()
        }
    }
}

fn manifest(package: &SourcePackage) -> Vec<u8> {
    let entry_point = &package.documents[package.entry_point_index as usize].locator;
    canonical_manifest_bytes(entry_point, &package.documents)
}

fn package() -> SourcePackage {
    SourcePackage::new(
        document(package_path("report.xhtml"), b"<p>reported</p>"),
        [
            document(package_path("extension.xsd"), b"extension"),
            document(
                external_uri("HTTPS://xbrl.example/2026/base.xsd"),
                b"taxonomy",
            ),
        ],
    )
    .unwrap()
}
