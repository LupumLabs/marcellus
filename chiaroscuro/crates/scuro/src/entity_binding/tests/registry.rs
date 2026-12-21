use std::cell::Cell;
use std::mem;

use serde_json::{Value, json};

use super::*;

#[test]
fn tables_reject_duplicate_streams_and_revalidate_deserialization() {
    let one = stream(
        "primary",
        [revision(
            "2026-01-01T00:00:00Z",
            "firm-a",
            EconomicValidity::unbounded(),
        )],
    );
    assert!(matches!(
        EntityBindings::try_new([one.clone(), one.clone()]),
        Err(InvalidEntityBindings::DuplicateStream { .. })
    ));

    let bindings = EntityBindings::try_new([one]).unwrap();
    let mut json = serde_json::to_value(&bindings).unwrap();
    let Value::Array(streams) = &mut json else {
        panic!("entity bindings must serialize as an array");
    };
    streams.push(streams[0].clone());
    assert!(serde_json::from_value::<EntityBindings>(json).is_err());

    let oversized = json!(vec![
        serde_json::to_value(stream(
            "primary",
            [revision(
                "2026-01-01T00:00:00Z",
                "firm-a",
                EconomicValidity::unbounded(),
            )],
        ))
        .unwrap();
        EntityBindings::MAX_STREAMS + 1
    ]);
    assert!(serde_json::from_value::<EntityBindings>(oversized).is_err());
}

#[test]
fn construction_stops_at_count_and_byte_bounds() {
    let base = stream(
        "primary",
        [revision(
            "2026-01-01T00:00:00Z",
            "firm-a",
            EconomicValidity::unbounded(),
        )],
    );
    let pulls = Cell::new(0usize);
    let streams = std::iter::from_fn(|| {
        pulls.set(pulls.get() + 1);
        Some(base.clone())
    });
    assert_eq!(
        EntityBindings::try_new_with_limit(
            streams,
            mem::size_of::<EntityBindings>() + base.retained_bytes(),
        ),
        Err(InvalidEntityBindings::TooManyBytes {
            maximum: mem::size_of::<EntityBindings>() + base.retained_bytes(),
        }),
    );
    assert_eq!(pulls.get(), 2);

    let repeated = std::iter::repeat_with(|| {
        revision(
            "2026-01-01T00:00:00Z",
            "firm-a",
            EconomicValidity::unbounded(),
        )
    })
    .take(EntityBindingStream::MAX_REVISIONS + 1);
    assert!(matches!(
        EntityBindingStream::try_new(
            VendorId::new("chiaro").unwrap(),
            VendorEntityKey::new("entity").unwrap(),
            EntityBindingId::new("primary").unwrap(),
            repeated,
        ),
        Err(InvalidEntityBindingStream::TooManyRevisions { .. })
    ));
}
