//! Bounded exact signed sums of three finite binary64 factors.
//!
//! The result describes the submitted row in units of 2^-3222. It does not
//! attach operator, solver, or candidate-installation authority to those words.

use super::Register;
use crate::binary64::{Finite, Nonnegative};
use std::cmp::Ordering;

/// One raw three-factor product, optionally subtracted from the row.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Term {
    pub factors: [u64; 3],
    pub subtract: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum Error {
    #[error("exact triple row accepts at most 17 terms, received {actual}")]
    TermCount { actual: usize },
    /// Both indices are zero-based, in the supplied term and factor order.
    #[error("nonfinite triple factor at term {term}, factor {factor}")]
    Nonfinite { term: usize, factor: usize },
    #[error("exact triple row exceeded its admitted capacity")]
    Capacity,
}

/// The exact signed sum is `(-1)^negative * numerator / 2^3222`.
///
/// The original terms remain immutably borrowed. Exact zero has a false sign.
#[derive(Debug)]
pub struct Row<'a> {
    terms: &'a [Term],
    negative: bool,
    numerator: Register<99>,
}

impl<'a> Row<'a> {
    pub fn terms(&self) -> &'a [Term] {
        self.terms
    }

    pub fn negative(&self) -> bool {
        self.negative
    }

    pub fn numerator(&self) -> &Register<99> {
        &self.numerator
    }
}

#[derive(Clone, Copy)]
struct Decoded {
    factors: [Finite; 3],
    subtract: bool,
}

impl Decoded {
    const ZERO: Self = Self {
        factors: [Finite::ZERO; 3],
        subtract: false,
    };
}

struct Admitted {
    count: usize,
    terms: [Decoded; 17],
}

fn finite(word: u64, term: usize, factor: usize) -> Result<Finite, Error> {
    match Finite::from_bits(word) {
        Some(value) => Ok(value),
        None => Err(Error::Nonfinite { term, factor }),
    }
}

fn decode(term: Term, index: usize) -> Result<Decoded, Error> {
    let first = finite(term.factors[0], index, 0)?;
    let second = finite(term.factors[1], index, 1)?;
    let third = finite(term.factors[2], index, 2)?;
    Ok(Decoded {
        factors: [first, second, third],
        subtract: term.subtract,
    })
}

fn admit(terms: &[Term]) -> Result<Admitted, Error> {
    let count = terms.len();
    if count > 17 {
        return Err(Error::TermCount { actual: count });
    }
    let mut decoded = [Decoded::ZERO; 17];
    let mut term = 0;
    while term < count {
        decoded[term] = decode(terms[term], term)?;
        term += 1;
    }
    Ok(Admitted {
        count,
        terms: decoded,
    })
}

fn product(first: Nonnegative, second: Nonnegative, third: Nonnegative) -> Register<99> {
    let (first, first_shift) = first.parts();
    let (second, second_shift) = second.parts();
    let (third, third_shift) = third.parts();
    let (low, high) = Register::from_limbs([first]).mul_word(second);
    let pair = Register::from_limbs([low.limbs[0], high]);
    let (low, high) = pair.mul_word(third);
    let full = Register::from_limbs([low.limbs[0], low.limbs[1], high]);
    let shift = first_shift + second_shift + third_shift;
    let mut result = Register { limbs: [0; 99] };
    let mut index = 0;
    while index < 99 {
        result.limbs[index] = full.shifted_limb(shift, index);
        index += 1;
    }
    result
}

fn add(target: &mut Register<99>, value: &Register<99>) -> Result<(), Error> {
    if target.overflowing_add(value) {
        Err(Error::Capacity)
    } else {
        Ok(())
    }
}

struct SignedSum {
    positive: Register<99>,
    negative: Register<99>,
}

impl SignedSum {
    fn term(&mut self, term: Decoded) -> Result<(), Error> {
        let magnitude = product(
            term.factors[0].magnitude(),
            term.factors[1].magnitude(),
            term.factors[2].magnitude(),
        );
        let negative = (term.factors[0].is_negative() != term.factors[1].is_negative())
            != term.factors[2].is_negative();
        if negative != term.subtract {
            add(&mut self.negative, &magnitude)
        } else {
            add(&mut self.positive, &magnitude)
        }
    }

    fn finish(mut self) -> (bool, Register<99>) {
        match self.positive.compare(&self.negative) {
            Ordering::Less => {
                self.negative.subtract(&self.positive);
                (true, self.negative)
            }
            Ordering::Equal => (false, Register::ZERO),
            Ordering::Greater => {
                self.positive.subtract(&self.negative);
                (false, self.positive)
            }
        }
    }
}

impl Admitted {
    fn sum(&self) -> Result<(bool, Register<99>), Error> {
        let mut sum = SignedSum {
            positive: Register { limbs: [0; 99] },
            negative: Register { limbs: [0; 99] },
        };
        let mut term = 0;
        while term < self.count {
            sum.term(self.terms[term])?;
            term += 1;
        }
        Ok(sum.finish())
    }
}

/// Evaluates at most 17 terms; an empty row is exact zero.
///
/// All factors are decoded before product or sum arithmetic begins. Finite
/// shifts are at most 2045 and significands are below 2^53, so each numerator
/// is below 2^6294 and either sign's 17-term sum is below 2^6299. The 6336-bit
/// registers retain every bit. No allocation or cancellation point occurs.
pub fn evaluate(terms: &[Term]) -> Result<Row<'_>, Error> {
    let (negative, numerator) = admit(terms)?.sum()?;
    Ok(Row {
        terms,
        negative,
        numerator,
    })
}

#[cfg(any(test, feature = "simulation"))]
fn add_row(sum: &mut SignedSum, negative: bool, magnitude: &Register<99>) -> Result<(), Error> {
    if negative {
        add(&mut sum.negative, magnitude)
    } else {
        add(&mut sum.positive, magnitude)
    }
}

/// Two admitted nine-term rows share the same lattice. Combine their signed integers.
#[cfg(any(test, feature = "simulation"))]
pub(crate) fn evaluate_two_nines(terms: &[Term; 18]) -> Result<(bool, Register<99>), Error> {
    let (left, right) = terms.split_at(9);
    let left = evaluate(left)?;
    let right = evaluate(right).map_err(|error| match error {
        Error::Nonfinite { term, factor } => Error::Nonfinite {
            term: term + 9,
            factor,
        },
        other => other,
    })?;
    let mut sum = SignedSum {
        positive: Register::ZERO,
        negative: Register::ZERO,
    };
    add_row(&mut sum, left.negative(), left.numerator())?;
    add_row(&mut sum, right.negative(), right.numerator())?;
    Ok(sum.finish())
}

/// Compare a triple-lattice magnitude with the exact product `2 * step * limit`.
#[cfg(any(test, feature = "simulation"))]
pub(crate) fn magnitude_le_doubled_product(
    magnitude: &Register<99>,
    step: Nonnegative,
    limit: Nonnegative,
) -> bool {
    magnitude.compare(&product(Nonnegative::TWO, step, limit)) != Ordering::Greater
}

#[cfg(test)]
mod tests {
    use super::*;
    use num_bigint::{BigInt, Sign};
    use proptest::prelude::*;

    // Independent raw-word decoder: its output is the signed word / 2^-1074.
    fn word(word: u64) -> Option<BigInt> {
        let exponent = (word >> 52) & 0x7ff;
        if exponent == 0x7ff {
            return None;
        }
        let fraction = word & ((1_u64 << 52) - 1);
        let integer = if exponent == 0 {
            BigInt::from(fraction)
        } else {
            BigInt::from((1_u64 << 52) | fraction) << (exponent - 1) as usize
        };
        Some(if word >> 63 == 0 { integer } else { -integer })
    }

    fn expected(terms: &[Term]) -> BigInt {
        terms
            .iter()
            .map(|term| {
                let value = word(term.factors[0]).unwrap()
                    * word(term.factors[1]).unwrap()
                    * word(term.factors[2]).unwrap();
                if term.subtract { -value } else { value }
            })
            .sum()
    }

    fn integer(row: &Row<'_>) -> BigInt {
        let bytes: Vec<_> = row
            .numerator()
            .limbs()
            .iter()
            .flat_map(|limb| limb.to_le_bytes())
            .collect();
        let magnitude = BigInt::from_bytes_le(Sign::Plus, &bytes);
        if row.negative() {
            -magnitude
        } else {
            magnitude
        }
    }

    fn check(terms: &[Term]) -> BigInt {
        let row = evaluate(terms).unwrap();
        assert!(std::ptr::eq(row.terms(), terms));
        let actual = integer(&row);
        assert_eq!(actual, expected(terms));
        assert!(actual.magnitude().bits() <= 6299);
        if actual == BigInt::ZERO {
            assert!(!row.negative());
            assert!(row.numerator().is_zero());
        }
        actual
    }

    fn finite_word() -> impl Strategy<Value = u64> {
        (any::<bool>(), 0_u16..=2046, 0_u64..(1_u64 << 52)).prop_map(
            |(negative, exponent, fraction)| {
                (u64::from(negative) << 63) | (u64::from(exponent) << 52) | fraction
            },
        )
    }

    fn finite_term() -> impl Strategy<Value = Term> {
        (finite_word(), finite_word(), finite_word(), any::<bool>()).prop_map(
            |(first, second, third, subtract)| Term {
                factors: [first, second, third],
                subtract,
            },
        )
    }

    #[test]
    fn joined_rows_retain_big_cancellation_and_the_full_signed_capacity() {
        let large = Term {
            factors: [f64::MAX.to_bits(); 3],
            subtract: false,
        };
        let opposite = Term {
            subtract: true,
            ..large
        };
        let mut terms = [large; 18];
        for replacement in [None, Some(opposite)] {
            if let Some(term) = replacement {
                terms[9..].fill(term);
            }
            let (negative, numerator) = evaluate_two_nines(&terms).unwrap();
            assert_eq!(
                integer(&Row {
                    terms: &terms,
                    negative,
                    numerator
                }),
                expected(&terms)
            );
            assert!(!negative);
        }
        terms[8] = Term {
            factors: [1; 3],
            subtract: false,
        };
        terms[17] = Term {
            factors: [0; 3],
            subtract: false,
        };
        let (negative, numerator) = evaluate_two_nines(&terms).unwrap();
        assert!(!negative);
        assert_eq!(numerator.limbs()[0], 1);
        assert!(numerator.limbs()[1..].iter().all(|arm| *arm == 0));

        terms[11].factors[1] = f64::NAN.to_bits();
        assert_eq!(
            evaluate_two_nines(&terms),
            Err(Error::Nonfinite {
                term: 11,
                factor: 1
            }),
        );
        assert!(matches!(
            evaluate(&terms),
            Err(Error::TermCount { actual: 18 })
        ));
    }

    #[test]
    fn doubled_product_compares_exactly_below_and_above_binary64_range() {
        let word = |value: f64| Nonnegative::from_bits(value.to_bits()).unwrap();
        let tiny = f64::from_bits(1);
        for (step, limit) in [(0.25, tiny), (f64::MAX, 1.0)] {
            let terms = [Term {
                factors: [2.0_f64.to_bits(), step.to_bits(), limit.to_bits()],
                subtract: false,
            }];
            let equal = evaluate(&terms).unwrap();
            assert!(!equal.numerator().is_zero());
            assert!(magnitude_le_doubled_product(
                equal.numerator(),
                word(step),
                word(limit)
            ));
            let below = f64::from_bits(limit.to_bits() - 1);
            assert!(!magnitude_le_doubled_product(
                equal.numerator(),
                word(step),
                word(below)
            ));
        }
    }

    #[test]
    fn empty_and_unit_rows() {
        assert_eq!(check(&[]), BigInt::ZERO);
        assert_eq!(
            check(&[Term {
                factors: [1.0_f64.to_bits(); 3],
                subtract: false,
            }]),
            BigInt::from(1) << 3222,
        );
    }

    #[test]
    fn minimum_subnormal_cubed_retains_one_unit() {
        let mut term = Term {
            factors: [1; 3],
            subtract: false,
        };
        assert_eq!(check(&[term]), BigInt::from(1));
        term.subtract = true;
        assert_eq!(check(&[term]), BigInt::from(-1));
    }

    #[test]
    fn an_underflowing_hardware_intermediate_keeps_its_exact_product() {
        let minimum = f64::from_bits(1);
        assert_eq!((minimum * 0.5) * f64::MAX, 0.0);
        assert!((minimum * f64::MAX) * 0.5 > 0.0);
        let terms = [Term {
            factors: [1, 0.5_f64.to_bits(), f64::MAX.to_bits()],
            subtract: false,
        }];
        assert!(check(&terms) > BigInt::ZERO);
    }

    #[test]
    fn maximum_cubed_retains_the_third_limb_carry() {
        let terms = [Term {
            factors: [f64::MAX.to_bits(); 3],
            subtract: false,
        }];
        let row = evaluate(&terms).unwrap();
        let expected = BigInt::from((1_u64 << 53) - 1).pow(3) << 6135;
        assert_eq!(check(&terms), expected);
        let highest = row.numerator().highest_bit().unwrap();
        assert_eq!(64 * highest.limb() + highest.bit() as usize, 6293);
    }

    #[test]
    fn exact_cancellation_and_subtraction_choose_the_canonical_sign() {
        let positive = Term {
            factors: [f64::MAX.to_bits(); 3],
            subtract: false,
        };
        let negative = Term {
            subtract: true,
            ..positive
        };
        assert_eq!(check(&[negative, positive]), BigInt::ZERO);
        assert_eq!(check(&[positive, negative]), BigInt::ZERO);
        assert_eq!(
            check(&[negative, positive, negative]),
            expected(&[negative])
        );
    }

    #[test]
    fn signed_zeros_are_canonical_in_every_factor_position() {
        for zero in [0, 1_u64 << 63] {
            for factor in 0..3 {
                for subtract in [false, true] {
                    let mut term = Term {
                        factors: [(-f64::MAX).to_bits(); 3],
                        subtract,
                    };
                    term.factors[factor] = zero;
                    assert_eq!(check(&[term]), BigInt::ZERO);
                }
            }
        }
    }

    #[test]
    fn seventeen_maximum_terms_fit_in_either_sign() {
        for subtract in [false, true] {
            let terms = [Term {
                factors: [f64::MAX.to_bits(); 3],
                subtract,
            }; 17];
            let row = evaluate(&terms).unwrap();
            assert_eq!(row.negative(), subtract);
            check(&terms);
            let highest = row.numerator().highest_bit().unwrap();
            assert_eq!(64 * highest.limb() + highest.bit() as usize, 6298);
        }
    }

    #[test]
    fn eighteen_terms_are_refused_before_factor_admission() {
        let terms = [Term {
            factors: [f64::NAN.to_bits(); 3],
            subtract: false,
        }; 18];
        assert_eq!(
            evaluate(&terms).unwrap_err(),
            Error::TermCount { actual: 18 }
        );
    }

    #[test]
    fn nonfinite_words_report_the_actual_term_and_factor() {
        let nonfinite = [
            0x7ff0_0000_0000_0000,
            0xfff0_0000_0000_0000,
            0x7ff0_0000_0000_0001,
            0xfff0_0000_0000_0001,
            0x7ff8_0000_0000_0000,
            0xfff8_0000_0000_0000,
        ];
        // Zero products still require all three finite factors.
        for term in 0..17 {
            for factor in 0..3 {
                for word in nonfinite {
                    let mut terms = [Term {
                        factors: [0; 3],
                        subtract: false,
                    }; 17];
                    terms[term].factors[factor] = word;
                    assert_eq!(
                        evaluate(&terms).unwrap_err(),
                        Error::Nonfinite { term, factor },
                    );
                }
            }
        }
        let terms = [
            Term {
                factors: [0, 0, nonfinite[2]],
                subtract: false,
            },
            Term {
                factors: [nonfinite[0], 0, 0],
                subtract: false,
            },
        ];
        assert_eq!(
            evaluate(&terms).unwrap_err(),
            Error::Nonfinite { term: 0, factor: 2 },
        );
    }

    #[test]
    fn accumulator_overflow_has_a_typed_refusal() {
        let mut target = Register::from_limbs([u64::MAX; 99]);
        let mut one = [0; 99];
        one[0] = 1;
        assert_eq!(
            add(&mut target, &Register::from_limbs(one)),
            Err(Error::Capacity)
        );
    }

    proptest! {
        #![proptest_config(ProptestConfig::with_cases(256))]

        #[test]
        fn finite_triples_match_the_independent_integer_and_sign_oracles(term in finite_term()) {
            let row = evaluate(std::slice::from_ref(&term)).unwrap();
            prop_assert_eq!(integer(&row), expected(std::slice::from_ref(&term)));
            let nonzero = term.factors.iter().all(|word| word & !(1_u64 << 63) != 0);
            let parity = ((term.factors[0] ^ term.factors[1] ^ term.factors[2]) >> 63 != 0)
                != term.subtract;
            prop_assert_eq!(row.negative(), nonzero && parity);
        }

        #[test]
        fn finite_rows_match_independent_bigint(terms in prop::collection::vec(finite_term(), 0..=17)) {
            check(&terms);
        }

        #[test]
        fn term_and_factor_permutations_preserve_the_exact_row(
            terms in prop::collection::vec(finite_term(), 0..=17),
            rotation in 0_usize..3,
            swap in any::<bool>(),
        ) {
            let mut permuted = terms.clone();
            permuted.reverse();
            for term in &mut permuted {
                term.factors.rotate_left(rotation);
                if swap {
                    term.factors.swap(0, 1);
                }
            }
            prop_assert_eq!(check(&terms), check(&permuted));
        }

        #[test]
        fn toggling_any_factor_sign_or_subtraction_negates_a_term(term in finite_term()) {
            let original = check(std::slice::from_ref(&term));
            for factor in 0..3 {
                let mut changed = term;
                changed.factors[factor] ^= 1_u64 << 63;
                prop_assert_eq!(check(&[changed]), -original.clone());
            }
            let changed = Term { subtract: !term.subtract, ..term };
            prop_assert_eq!(check(&[changed]), -original);
        }
    }
}
