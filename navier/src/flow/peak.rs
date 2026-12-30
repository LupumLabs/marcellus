//! Maximum absolute value in a dense cell field.

/// Positive binary64 words compare as integers. A NaN must not
/// disappear beside a finite value, so cap the result at infinity.
#[inline]
pub(super) fn magnitude<T: Copy>(values: &[T], bits: impl Fn(T) -> u64) -> u64 {
    let mut largest = 0;
    for &value in values {
        largest = core::cmp::max(largest, bits(value) & 0x7fff_ffff_ffff_ffff);
    }
    largest.min(0x7ff0_0000_0000_0000)
}

#[cfg(test)]
mod tests {
    use proptest::prelude::*;

    fn peak(values: &[f64]) -> f64 {
        f64::from_bits(super::magnitude(values, f64::to_bits))
    }

    #[test]
    fn signed_zeros_and_nonfinite_words_are_order_independent() {
        assert_eq!(peak(&[]).to_bits(), 0);
        assert_eq!(peak(&[-0.0, -0.0]).to_bits(), 0);
        assert_eq!(peak(&[-f64::from_bits(1), -0.0]).to_bits(), 1);
        for x in [
            f64::NAN,
            f64::INFINITY,
            f64::from_bits(0x7ff0_0000_0000_0001),
        ] {
            assert_eq!(peak(&[-x, f64::MAX]), f64::INFINITY);
            assert_eq!(peak(&[-f64::MAX, x]), f64::INFINITY);
        }
    }

    proptest! {
        #[test]
        fn the_maximum_is_finite_exactly_when_every_sample_is(
            words in proptest::collection::vec(any::<u64>(), 0..128)
        ) {
            let mut values: Vec<_> = words.into_iter().map(f64::from_bits).collect();
            let expected = if values.iter().all(|x| x.is_finite()) {
                values.iter().fold(0.0_f64, |p, x| p.max(x.abs()))
            } else {
                f64::INFINITY
            };
            prop_assert_eq!(peak(&values).to_bits(), expected.to_bits());
            values.reverse();
            prop_assert_eq!(peak(&values).to_bits(), expected.to_bits());
        }
    }
}
