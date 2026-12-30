use proptest::prelude::*;

use super::*;

proptest! {
    #[test]
    fn categorical_rows_are_one_hot(
        indices in proptest::collection::vec(0usize..8, 1..16),
    ) {
        let enc = CategoricalEncoder::new(classes(8));
        let items = indices.iter().map(|&c| Tensor::vector([c as f32])).collect();
        let z = enc.encode(&SourceBatch::new(items)).unwrap();
        let g = z.global().unwrap();
        prop_assert_eq!(g.tensor().shape(), &[indices.len(), 8]);
        for (row, &class) in g.tensor().data().as_chunks::<8>().0.iter().zip(&indices) {
            prop_assert_eq!(row.iter().sum::<f32>(), 1.0);
            prop_assert_eq!(row[class], 1.0);
        }
    }
}
