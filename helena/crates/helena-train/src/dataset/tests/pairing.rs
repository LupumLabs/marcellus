use helena::{Conditioning, Error, GlobalLatent, Tensor};
use proptest::prelude::*;

use super::*;

#[test]
fn pairs_each_window_with_its_item_row() {
    let conditioning = batched_conditioning(3, 4);
    // Two windows for item 0, one for item 2; item 1 has no encoded target.
    let targets = vec![target(0, 0, 5, 8), target(0, 1, 5, 8), target(2, 0, 5, 8)];

    let batches = assemble_batches(&conditioning, targets).unwrap();

    assert_eq!(batches.len(), 3);
    // Each per-item conditioning is a single-item `[1, cond_dim]` z_global carrying its
    // source row (rank-2 by the `GlobalLatent` invariant, not the old rank-1).
    for (batch, expected_item) in batches.iter().zip([0.0, 0.0, 2.0]) {
        let z = batch.conditioning.global().unwrap();
        assert_eq!((z.items(), z.dim()), (1, 4));
        assert!(z.tensor().data().iter().all(|&x| x == expected_item));
        assert!(batch.conditioning.temporal().is_none());
    }
}

#[test]
fn preserves_target_order() {
    let conditioning = batched_conditioning(2, 2);
    let targets = vec![target(1, 0, 3, 6), target(0, 0, 3, 6), target(1, 1, 3, 6)];

    let batches = assemble_batches(&conditioning, targets).unwrap();

    let rows: Vec<f32> = batches
        .iter()
        .map(|b| b.conditioning.global().unwrap().tensor().data()[0])
        .collect();
    assert_eq!(rows, vec![1.0, 0.0, 1.0]);
}

#[test]
fn empty_targets_yield_no_batches() {
    // A pure transform: even missing z_global is fine when nothing is paired.
    let batches = assemble_batches(&Conditioning::default(), Vec::new()).unwrap();
    assert!(batches.is_empty());
}

#[test]
fn item_index_out_of_range_is_rejected() {
    let conditioning = batched_conditioning(2, 4);
    let err = assemble_batches(&conditioning, vec![target(2, 0, 5, 8)]).unwrap_err();
    assert!(matches!(err, Error::Validation(_)), "got {err:?}");
}

#[test]
fn missing_z_global_with_targets_is_rejected() {
    let err = assemble_batches(&Conditioning::default(), vec![target(0, 0, 5, 8)]).unwrap_err();
    assert!(matches!(err, Error::Validation(_)), "got {err:?}");
}

#[test]
fn populated_temporal_is_rejected_not_dropped() {
    let global = GlobalLatent::new(Tensor::new([1, 2], vec![0.0, 0.0]).unwrap()).unwrap();
    let temporal = helena::TemporalLatent::new(Tensor::new([3, 2], vec![0.0; 6]).unwrap()).unwrap();
    let conditioning = Conditioning::new()
        .with_global(global)
        .with_temporal(temporal);
    let err = assemble_batches(&conditioning, vec![target(0, 0, 4, 4)]).unwrap_err();
    assert!(matches!(err, Error::Unsupported(_)), "got {err:?}");
}

#[test]
fn other_populated_conditioning_slots_are_rejected_not_erased() {
    // z_noise stands for any unsupported-but-populated slot: pairing must fail
    // closed rather than silently strip it on projection to per-item conditioning.
    let global = GlobalLatent::new(Tensor::new([1, 2], vec![0.0, 0.0]).unwrap()).unwrap();
    let conditioning = Conditioning::new()
        .with_global(global)
        .with_noise(Tensor::new([1, 2], vec![0.0, 0.0]).unwrap());
    let err = assemble_batches(&conditioning, vec![target(0, 0, 4, 4)]).unwrap_err();
    assert!(matches!(err, Error::Unsupported(_)), "got {err:?}");
}

proptest! {
    /// Pairing preserves count and routes each window to its item's row.
    #[test]
    fn pairing_routes_every_window_to_its_row(
        num_items in 1usize..6,
        cond_dim in 1usize..5,
        item_picks in proptest::collection::vec(0usize..6, 0..12),
    ) {
        let conditioning = batched_conditioning(num_items, cond_dim);
        let targets: Vec<TargetWindow> = item_picks
            .iter()
            .enumerate()
            .map(|(w, &i)| target(i % num_items, w, 2, 3))
            .collect();
        let expected: Vec<f32> = targets.iter().map(|t| t.item_index as f32).collect();

        let batches = assemble_batches(&conditioning, targets).unwrap();

        prop_assert_eq!(batches.len(), expected.len());
        for (batch, item) in batches.iter().zip(expected) {
            let z = batch.conditioning.global().unwrap();
            prop_assert_eq!((z.items(), z.dim()), (1, cond_dim));
            prop_assert!(z.tensor().data().iter().all(|&x| x == item));
        }
    }
}
