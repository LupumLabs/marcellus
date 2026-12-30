use super::*;

#[test]
fn temporal_encoder_emits_one_sequence() {
    let a = Tensor::new([2, 2], vec![1.0, 2.0, 3.0, 4.0]).unwrap();
    let z = TemporalEncoder.encode(&SourceBatch::new(vec![a])).unwrap();
    let t = z.temporal().unwrap();
    // The slot is rank-2 [steps, channels] — a single clip's sequence, not a
    // batched stack (the old rank-3 [batch, steps, channels] is unrepresentable).
    assert_eq!((t.steps(), t.channels()), (2, 2));
    assert_eq!(t.features().data(), &[1.0, 2.0, 3.0, 4.0]);
    assert!(t.mask().is_none());
    assert!(z.global().is_none());
}

#[test]
fn temporal_encoder_rejects_multi_item_batch() {
    // Stacking multiple sequences into z_temporal has no rank-2 home; the old
    // batched-stack behavior is gone with the type that hosted it.
    let a = Tensor::new([2, 1], vec![1.0, 2.0]).unwrap();
    let b = Tensor::new([2, 1], vec![3.0, 4.0]).unwrap();
    assert!(
        TemporalEncoder
            .encode(&SourceBatch::new(vec![a, b]))
            .is_err()
    );
}

#[test]
fn temporal_encoder_rejects_non_2d() {
    assert!(
        TemporalEncoder
            .encode(&SourceBatch::new(vec![Tensor::vector([1.0])]))
            .is_err()
    );
}

#[test]
fn temporal_encoder_empty_batch_is_empty() {
    let z = TemporalEncoder.encode(&SourceBatch::new(vec![])).unwrap();
    assert!(z.is_empty());
}
