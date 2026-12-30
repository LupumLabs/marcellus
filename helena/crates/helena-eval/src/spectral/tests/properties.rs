use proptest::prelude::*;

use super::*;

proptest! {
    #[test]
    fn distance_is_nonnegative(
        a in prop::collection::vec(-1.0f32..1.0, 32..96),
        b in prop::collection::vec(-1.0f32..1.0, 32..96),
    ) {
        let n = a.len().min(b.len());
        let wa = mono(a[..n].to_vec());
        let wb = mono(b[..n].to_vec());
        let d = SpectralDistance::measure(&wa, &wb, &one(16)).unwrap();
        prop_assert!(d.total().is_finite());
        prop_assert!(d.total() >= 0.0);
        prop_assert!(d.spectral_convergence() >= 0.0);
        prop_assert!(d.log_magnitude() >= 0.0);
    }

    #[test]
    fn identity_is_zero(samples in prop::collection::vec(-1.0f32..1.0, 32..96)) {
        let w = mono(samples);
        let d = SpectralDistance::measure(&w, &w, &one(16)).unwrap();
        prop_assert_eq!(d.total(), 0.0);
    }
}
