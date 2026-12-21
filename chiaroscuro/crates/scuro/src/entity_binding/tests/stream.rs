use proptest::prelude::*;

use super::*;

#[test]
fn stream_selection_is_causal_canonical_and_bounded() {
    let validity = EconomicValidity::unbounded();
    let first = revision("2026-01-01T00:00:00Z", "firm-a", validity);
    let second = revision("2026-03-01T00:00:00Z", "firm-b", validity);
    let stream = stream("primary", [second.clone(), first.clone()]);

    assert_eq!(
        stream
            .revisions()
            .map(EntityBindingRevision::known_at)
            .collect::<Vec<_>>(),
        [first.known_at(), second.known_at()],
    );
    assert!(matches!(
        stream.latest_known_at(time("2025-12-31T23:59:59Z")),
        EntityBindingSelection::Unavailable { .. }
    ));
    let EntityBindingSelection::Available(selected) =
        stream.latest_known_at(time("2026-02-01T00:00:00Z"))
    else {
        panic!("first revision must be available");
    };
    assert_eq!(selected.revision(), &first);
    assert_eq!(selected.vendor().as_str(), "chiaro");
    assert_eq!(selected.entity().as_str(), "vendor-entity-1");
    assert_eq!(selected.id().as_str(), "primary");

    let json = serde_json::to_string(&stream).unwrap();
    assert!(!json.contains("retained_bytes"));
    assert_eq!(
        serde_json::from_str::<EntityBindingStream>(&json).unwrap(),
        stream
    );
}

#[test]
fn equal_time_revisions_are_rejected_instead_of_using_input_order() {
    let first = revision(
        "2026-01-01T00:00:00Z",
        "firm-a",
        EconomicValidity::unbounded(),
    );
    let second = revision(
        "2026-01-01T00:00:00Z",
        "firm-b",
        EconomicValidity::unbounded(),
    );
    assert!(matches!(
        EntityBindingStream::try_new(
            VendorId::new("chiaro").unwrap(),
            VendorEntityKey::new("entity").unwrap(),
            EntityBindingId::new("primary").unwrap(),
            [first, second],
        ),
        Err(InvalidEntityBindingStream::AmbiguousRevision { .. })
    ));
}

proptest! {
    #[test]
    fn future_revisions_do_not_change_past_selection(
        first_day in 1u8..=20,
        future_day in 21u8..=28,
    ) {
        let known_at = format!("2026-01-{first_day:02}T00:00:00Z");
        let future_at = format!("2026-01-{future_day:02}T00:00:00Z");
        let first = revision(&known_at, "firm-a", EconomicValidity::unbounded());
        let future = revision(&future_at, "firm-b", EconomicValidity::unbounded());
        let initial = stream("primary", [first.clone()]);
        let extended = stream("primary", [future, first]);
        let cutoff = time("2026-01-20T23:59:59Z");

        let EntityBindingSelection::Available(initial_at) = initial.latest_known_at(cutoff) else {
            return Err(TestCaseError::fail("initial revision unavailable"));
        };
        let EntityBindingSelection::Available(extended_at) = extended.latest_known_at(cutoff) else {
            return Err(TestCaseError::fail("extended revision unavailable"));
        };
        prop_assert_eq!(initial_at.revision(), extended_at.revision());
    }
}
