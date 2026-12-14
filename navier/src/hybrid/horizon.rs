pub(super) const INFINITY_BITS: u64 = 0x7ff0_0000_0000_0000;

/// A finite horizon word, without normalization or source-time admission.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct Horizon(f64);

impl Horizon {
    pub fn new(value: f64) -> Option<Self> {
        if value.to_bits() & INFINITY_BITS == INFINITY_BITS {
            None
        } else {
            Some(Self(value))
        }
    }

    pub fn value(self) -> f64 {
        self.0
    }
}

#[cfg(test)]
mod tests {
    use proptest::prelude::*;

    use super::*;

    #[test]
    fn boundaries_preserve_zero_sign_and_subnormals() {
        for bits in [
            0,
            1,
            (1 << 63),
            (1 << 63) | 1,
            INFINITY_BITS - 1,
            (1 << 63) | (INFINITY_BITS - 1),
        ] {
            assert_eq!(
                Horizon::new(f64::from_bits(bits))
                    .unwrap()
                    .value()
                    .to_bits(),
                bits
            );
        }
        for bits in [
            INFINITY_BITS,
            (1 << 63) | INFINITY_BITS,
            INFINITY_BITS | 1,
            u64::MAX,
        ] {
            assert!(Horizon::new(f64::from_bits(bits)).is_none());
        }
    }

    proptest! {
        #[test]
        fn admission_preserves_every_finite_word(bits in any::<u64>()) {
            let value = f64::from_bits(bits);
            match Horizon::new(value) {
                Some(horizon) => {
                    prop_assert!(value.is_finite());
                    prop_assert_eq!(horizon.value().to_bits(), bits);
                }
                None => prop_assert!(!value.is_finite()),
            }
        }
    }
}
