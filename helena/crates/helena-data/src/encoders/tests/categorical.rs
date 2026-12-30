use super::*;

#[test]
fn categorical_encoder_one_hots() {
    let enc = CategoricalEncoder::new(classes(3));
    let batch = SourceBatch::new(vec![Tensor::vector([0.0]), Tensor::vector([2.0])]);
    let z = enc.encode(&batch).unwrap();
    let g = z.global().unwrap();
    assert_eq!(g.tensor().shape(), &[2, 3]);
    assert_eq!(g.tensor().data(), &[1.0, 0.0, 0.0, 0.0, 0.0, 1.0]);
}

#[test]
fn categorical_encoder_rejects_bad_indices() {
    let enc = CategoricalEncoder::new(classes(2));
    for bad in [2.0, 1.5, -1.0] {
        assert!(
            enc.encode(&SourceBatch::new(vec![Tensor::vector([bad])]))
                .is_err()
        );
    }
    assert!(
        enc.encode(&SourceBatch::new(vec![Tensor::vector([])]))
            .is_err()
    );
}

#[test]
fn categorical_encoder_empty_batch_is_empty() {
    let z = CategoricalEncoder::new(classes(4))
        .encode(&SourceBatch::new(vec![]))
        .unwrap();
    assert!(z.is_empty());
}
