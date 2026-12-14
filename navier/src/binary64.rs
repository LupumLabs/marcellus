//! Exact finite stored words in units of 2^-1074.

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct Nonnegative {
    significand: u64,
    shift: usize,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum InvalidWord {
    Nonfinite,
    Negative,
}

impl Nonnegative {
    #[cfg(any(feature = "simulation", feature = "periodic-reference"))]
    pub(crate) const ONE: Self = Self {
        significand: 1 << 52,
        shift: 1022,
    };

    #[cfg(any(test, feature = "simulation"))]
    pub(crate) const TWO: Self = Self {
        significand: 1 << 52,
        shift: 1023,
    };

    pub(crate) fn from_bits(word: u64) -> Result<Self, InvalidWord> {
        let exponent = (word >> 52) & 0x7ff;
        let fraction = word & ((1 << 52) - 1);
        if exponent == 0x7ff {
            return Err(InvalidWord::Nonfinite);
        }
        if word >> 63 != 0 && (exponent != 0 || fraction != 0) {
            return Err(InvalidWord::Negative);
        }
        let (significand, shift) = if exponent == 0 {
            (fraction, 0)
        } else {
            ((1 << 52) | fraction, (exponent - 1) as usize)
        };
        Ok(Self { significand, shift })
    }

    /// Both signed zeros denote zero; subnormals retain every fraction bit.
    pub(crate) fn parts(self) -> (u64, usize) {
        (self.significand, self.shift)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct Finite {
    magnitude: Nonnegative,
    negative: bool,
}

impl Finite {
    pub(crate) const ZERO: Self = Self {
        magnitude: Nonnegative {
            significand: 0,
            shift: 0,
        },
        negative: false,
    };

    #[cfg(any(test, feature = "simulation"))]
    pub(crate) fn from_nonnegative(magnitude: Nonnegative) -> Self {
        Self {
            magnitude,
            negative: false,
        }
    }

    pub(crate) fn from_bits(word: u64) -> Option<Self> {
        match Nonnegative::from_bits(word & !(1_u64 << 63)) {
            Ok(magnitude) => Some(Self {
                magnitude,
                negative: word >> 63 != 0 && magnitude.parts().0 != 0,
            }),
            Err(_) => None,
        }
    }

    pub(crate) fn magnitude(self) -> Nonnegative {
        self.magnitude
    }

    pub(crate) fn is_negative(self) -> bool {
        self.negative
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use proptest::prelude::*;

    #[test]
    fn zeros_and_exponent_boundaries() {
        for (word, significand, shift) in [
            (0, 0, 0),
            (1_u64 << 63, 0, 0),
            (1, 1, 0),
            ((1_u64 << 52) - 1, (1_u64 << 52) - 1, 0),
            (1_u64 << 52, 1_u64 << 52, 0),
            (f64::MAX.to_bits(), (1_u64 << 53) - 1, 2045),
        ] {
            let magnitude = Nonnegative::from_bits(word).unwrap();
            assert_eq!(magnitude.parts(), (significand, shift));
            assert_eq!(
                Some(Finite::from_nonnegative(magnitude)),
                Finite::from_bits(word)
            );
        }
    }

    #[test]
    fn nonfinite_refusal_precedes_sign() {
        for value in [f64::INFINITY, f64::NEG_INFINITY, f64::NAN, -f64::NAN] {
            assert_eq!(
                Nonnegative::from_bits(value.to_bits()),
                Err(InvalidWord::Nonfinite)
            );
        }
        assert_eq!(
            Nonnegative::from_bits((-f64::from_bits(1)).to_bits()),
            Err(InvalidWord::Negative)
        );
        assert_eq!(
            Nonnegative::from_bits((-f64::MAX).to_bits()),
            Err(InvalidWord::Negative)
        );
    }

    proptest! {
        #[test]
        fn validated_nonnegative_conversion_preserves_finite_value(word in any::<u64>()) {
            if let Ok(magnitude) = Nonnegative::from_bits(word) {
                prop_assert_eq!(Some(Finite::from_nonnegative(magnitude)), Finite::from_bits(word));
            }
        }

        #[test]
        fn admission_matches_binary64_classification(word in any::<u64>()) {
            let value = f64::from_bits(word);
            match Nonnegative::from_bits(word) {
                Ok(decoded) => {
                    prop_assert!(value.is_finite() && value >= 0.0);
                    let (significand, shift) = decoded.parts();
                    prop_assert!(significand < 1_u64 << 53);
                    prop_assert!(shift <= 2045);
                    prop_assert_eq!(significand == 0, value == 0.0);
                }
                Err(InvalidWord::Nonfinite) => prop_assert!(!value.is_finite()),
                Err(InvalidWord::Negative) => prop_assert!(value.is_finite() && value < 0.0),
            }
        }
    }
}
