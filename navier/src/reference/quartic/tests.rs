use super::*;
use crate::reference::quartic_square::square132;
use num_bigint::{BigInt, Sign};
use proptest::prelude::*;

const ZERO: Term = Term {
    coefficient: 0,
    factors: [0; 4],
};

// An independent decoder of the integer numerator in minimum-subnormal units.
fn word(word: u64) -> Option<BigInt> {
    let exponent = (word >> 52) & 2047;
    if exponent == 2047 {
        return None;
    }
    let fraction = word & ((1_u64 << 52) - 1);
    let magnitude = if exponent == 0 {
        BigInt::from(fraction)
    } else {
        BigInt::from((1_u64 << 52) + fraction) << (exponent - 1) as usize
    };
    Some(if word >> 63 == 0 {
        magnitude
    } else {
        -magnitude
    })
}

fn integer<const N: usize>(number: &Register<N>) -> BigInt {
    let mut result = BigInt::from(0);
    for limb in number.limbs().iter().rev() {
        result = (result << 64) + BigInt::from(*limb);
    }
    result
}

fn expected(terms: &[Term; 46]) -> BigInt {
    terms.iter().fold(BigInt::from(0), |sum, term| {
        sum + term
            .factors
            .iter()
            .fold(BigInt::from(term.coefficient), |p, factor| {
                p * word(*factor).unwrap()
            })
    })
}

fn check(terms: &[Term; 46]) -> BigInt {
    let want = expected(terms);
    let row = evaluate(terms).unwrap();
    assert!(std::ptr::eq(row.terms(), terms));
    let magnitude = integer(row.numerator());
    let value = if row.negative() {
        -magnitude.clone()
    } else {
        magnitude.clone()
    };
    assert_eq!(value, want);
    assert_eq!(row.negative(), want.sign() == Sign::Minus);
    assert!(magnitude < BigInt::from(1) << 8413);
    assert_eq!(integer(&square132(row.numerator())), &want * &want);
    want
}

#[test]
fn minimum_subnormal_quartic_retains_one_unit() {
    let mut terms = [ZERO; 46];
    terms[0] = Term {
        coefficient: 1,
        factors: [1; 4],
    };
    assert_eq!(check(&terms), BigInt::from(1));
}

#[test]
fn maximum_factors_and_minimum_coefficient_retain_all_carries() {
    let terms = [Term {
        coefficient: i16::MIN,
        factors: [f64::MAX.to_bits(); 4],
    }; 46];
    assert!(check(&terms) < BigInt::from(0));
    let terms = [Term {
        coefficient: i16::MAX,
        ..terms[0]
    }; 46];
    assert!(check(&terms) > BigInt::from(0));
}

#[test]
fn signs_cancellation_and_both_zeros_are_canonical() {
    let mut terms = [ZERO; 46];
    terms[0] = Term {
        coefficient: -17,
        factors: [(-3.0_f64).to_bits(), 2.0_f64.to_bits(), 1, 1],
    };
    terms[1] = Term {
        coefficient: 17,
        ..terms[0]
    };
    assert_eq!(check(&terms), BigInt::from(0));
    for factor in 0..4 {
        terms[2] = Term {
            coefficient: i16::MIN,
            factors: [f64::MAX.to_bits(); 4],
        };
        terms[2].factors[factor] = 1_u64 << 63;
        assert_eq!(check(&terms), BigInt::from(0));
    }
}

#[test]
fn all_nonfinite_positions_refuse_even_with_zero_coefficients() {
    for term in 0..46 {
        for factor in 0..4 {
            for invalid in [
                f64::INFINITY.to_bits(),
                f64::NEG_INFINITY.to_bits(),
                f64::NAN.to_bits(),
            ] {
                let mut terms = [ZERO; 46];
                terms[term].factors[factor] = invalid;
                assert_eq!(
                    evaluate(&terms).unwrap_err(),
                    Error::Nonfinite { term, factor }
                );
            }
        }
    }
    let mut terms = [ZERO; 46];
    terms[1].factors[2] = f64::NAN.to_bits();
    terms[2].factors[0] = f64::INFINITY.to_bits();
    assert_eq!(
        evaluate(&terms).unwrap_err(),
        Error::Nonfinite { term: 1, factor: 2 }
    );
}

#[test]
fn square132_handles_the_entire_register_not_only_evaluated_rows() {
    for limbs in [[0; 132], [u64::MAX; 132]] {
        let input = Register::from_limbs(limbs);
        let before = input.clone();
        let value = integer(&input);
        assert_eq!(integer(&square132(&input)), &value * &value);
        assert_eq!(input, before);
    }
}

fn finite_word() -> impl Strategy<Value = u64> {
    any::<u64>().prop_filter("finite binary64 encoding", |w| (w >> 52) & 2047 != 2047)
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(48))]

    #[test]
    fn finite_rows_match_independent_bigint(
        values in prop::collection::vec((any::<i16>(), prop::array::uniform4(finite_word())), 46)
    ) {
        let terms: [Term; 46] = values.into_iter().map(|(coefficient, factors)| Term { coefficient, factors })
            .collect::<Vec<_>>().try_into().unwrap();
        check(&terms);
        let mut reversed = terms;
        reversed.reverse();
        prop_assert_eq!(check(&reversed), expected(&terms));
    }

    #[test]
    fn arbitrary_full_register_squares_match_bigint(limbs in prop::collection::vec(any::<u64>(), 132)) {
        let input = Register::from_limbs(<[u64; 132]>::try_from(limbs).unwrap());
        let value = integer(&input);
        prop_assert_eq!(integer(&square132(&input)), &value * &value);
    }
}
