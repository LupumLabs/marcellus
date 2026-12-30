use super::*;

#[test]
fn shape_uniform_when_items_agree() {
    let batch = SourceBatch::new(vec![Tensor::vector([1.0, 2.0]), Tensor::vector([3.0, 4.0])]);
    let p = shape_profile(&batch);
    assert_eq!(p.items, 2);
    assert_eq!(p.uniform_shape, Some(vec![2]));
    let s = p.elements.unwrap();
    assert_eq!(s.min, 2.0);
    assert_eq!(s.max, 2.0);
}

#[test]
fn shape_mixed_when_items_disagree() {
    let batch = SourceBatch::new(vec![
        Tensor::vector([1.0, 2.0]),
        Tensor::vector([3.0, 4.0, 5.0]),
    ]);
    let p = shape_profile(&batch);
    assert_eq!(p.uniform_shape, None);
    let s = p.elements.unwrap();
    assert_eq!(s.min, 2.0);
    assert_eq!(s.max, 3.0);
}

#[test]
fn shape_empty_batch_has_no_uniform_shape() {
    let p = shape_profile(&SourceBatch::new(vec![]));
    assert_eq!(p.items, 0);
    assert_eq!(p.uniform_shape, None);
    assert!(p.elements.is_none());
}
