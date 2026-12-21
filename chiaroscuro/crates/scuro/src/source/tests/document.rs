use super::*;

#[test]
fn document_digest_matches_sha256_vector() {
    let digest = SourceDocumentDigest::from_bytes(b"abc");
    assert_eq!(
        digest.to_string(),
        "sha256:ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
    );
    assert_eq!(digest.algorithm(), DigestAlgorithm::Sha256);
}

proptest! {
    #[test]
    fn document_bytes_always_determine_digest(bytes in prop::collection::vec(any::<u8>(), 0..4096)) {
        let left = SourceDocumentDigest::from_bytes(&bytes);
        let right = SourceDocumentDigest::from_bytes(&bytes);
        prop_assert_eq!(left, right);
    }
}
