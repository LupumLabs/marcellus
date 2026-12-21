use super::*;

proptest! {
    #[test]
    fn arbitrary_entry_bytes_never_escape_the_typed_error_boundary(
        bytes in proptest::collection::vec(any::<u8>(), 0..4_096),
    ) {
        let entry = SourceDocument::package(
            SourcePackagePath::new("entry.xml").unwrap(),
            bytes.into_boxed_slice(),
        )
        .unwrap();
        let package = SourcePackage::new(entry, []).unwrap();
        let _result = DtsResolver::resolve(&package, DtsResolverProfile::Ifrs);
    }
}
