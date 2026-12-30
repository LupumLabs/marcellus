use super::*;

#[test]
fn vector_encoder_stacks_items() {
    let batch = SourceBatch::new(vec![Tensor::vector([1.0, 2.0]), Tensor::vector([3.0, 4.0])]);
    let z = VectorEncoder.encode(&batch).unwrap();
    let g = z.global().unwrap();
    assert_eq!(g.tensor().shape(), &[2, 2]);
    assert_eq!(g.tensor().data(), &[1.0, 2.0, 3.0, 4.0]);
}

#[test]
fn vector_encoder_rejects_ragged_items() {
    let batch = SourceBatch::new(vec![Tensor::vector([1.0]), Tensor::vector([1.0, 2.0])]);
    assert!(VectorEncoder.encode(&batch).is_err());
}

#[test]
fn scalar_encoder_standardizes() {
    let enc = ScalarEncoder::new(1.0, 2.0).unwrap();
    let batch = SourceBatch::new(vec![Tensor::vector([3.0]), Tensor::vector([5.0])]);
    let z = enc.encode(&batch).unwrap();
    assert_eq!(z.global().unwrap().tensor().data(), &[1.0, 2.0]);
}

#[test]
fn scalar_encoder_rejects_zero_and_non_finite_std() {
    // The divisor invariant is proven once, at construction — not per encode.
    assert!(ScalarEncoder::new(0.0, 0.0).is_err());
    assert!(ScalarEncoder::new(0.0, f32::INFINITY).is_err());
    assert!(ScalarEncoder::new(f32::NAN, 1.0).is_err());
    assert!(ScalarEncoder::new(0.0, 1.0).is_ok());
}
