use proptest::prelude::*;

use super::*;

proptest! {
    #[test]
    fn summary_invariants(values in prop::collection::vec(-1.0e6f32..1.0e6f32, 1..64)) {
        let mut acc = MomentAccumulator::default();
        for &v in &values {
            acc.push(v);
        }
        let s = Summary::from_moments(&acc).unwrap();
        prop_assert_eq!(s.count, values.len());
        prop_assert!(s.min <= s.max);
        prop_assert!(s.mean >= s.min as f64 - 1e-6);
        prop_assert!(s.mean <= s.max as f64 + 1e-6);
        prop_assert!(s.std >= 0.0);
    }

    #[test]
    fn compute_is_deterministic(
        durations in prop::collection::vec(prop::option::of(0.5f32..30.0), 0..8),
        width in 1usize..5,
    ) {
        let items: Vec<_> = durations
            .iter()
            .enumerate()
            .map(|(i, d)| raw_item(&format!("i{i}"), *d, true))
            .collect();
        let m = manifest("time_series", true, items);
        let batch = SourceBatch::new(
            durations
                .iter()
                .map(|_| Tensor::new([3, width], vec![1.0; 3 * width]).unwrap())
                .collect(),
        );
        let a = DatasetProfile::compute(&m, &batch);
        let b = DatasetProfile::compute(&m, &batch);
        prop_assert_eq!(a, b);
    }
}
