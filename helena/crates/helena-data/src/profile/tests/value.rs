use super::*;

#[test]
fn value_summary_excludes_non_finite() {
    let batch = SourceBatch::new(vec![
        Tensor::vector([1.0, 2.0]),
        Tensor::vector([f32::NAN, 3.0]),
    ]);
    let p = value_profile(&batch);
    assert_eq!(p.non_finite, 1);
    let s = p.summary.unwrap();
    assert_eq!(s.count, 3);
    assert_eq!(s.min, 1.0);
    assert_eq!(s.max, 3.0);
    assert!((s.mean - 2.0).abs() < 1e-12);
}

#[test]
fn value_profile_empty_batch() {
    let p = value_profile(&SourceBatch::new(vec![]));
    assert_eq!(p.non_finite, 0);
    assert!(p.summary.is_none());
}
