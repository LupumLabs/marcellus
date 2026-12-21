use serde_json::json;

use super::*;

#[test]
fn opaque_text_boundaries_revalidate_deserialization() {
    assert_eq!(EntityBindingId::new(""), Err(InvalidEntityBindingId::Empty));
    assert_eq!(
        EntityBindingEvidence::new(""),
        Err(InvalidEntityBindingEvidence::Empty)
    );
    assert!(EntityBindingId::new(&"i".repeat(EntityBindingId::MAX_BYTES)).is_ok());
    assert!(EntityBindingEvidence::new(&"e".repeat(EntityBindingEvidence::MAX_BYTES)).is_ok());
    assert!(EntityBindingId::new(&"i".repeat(EntityBindingId::MAX_BYTES + 1)).is_err());
    assert!(EntityBindingEvidence::new(&"e".repeat(EntityBindingEvidence::MAX_BYTES + 1)).is_err());
    assert!(serde_json::from_value::<EntityBindingId>(json!("")).is_err());
    assert!(serde_json::from_value::<EntityBindingEvidence>(json!("")).is_err());

    let evidence = evidence("registry:record:123");
    let debug = format!("{evidence:?}");
    assert!(!debug.contains("registry"));
    assert!(debug.contains("bytes"));
}
