use super::*;
use crate::reference::quartic::{Term, evaluate};
use num_bigint::BigInt;

const ZERO: Term = Term {
    coefficient: 0,
    factors: [0; 4],
};

fn integer<const N: usize>(number: &Register<N>) -> BigInt {
    number
        .limbs()
        .iter()
        .rev()
        .fold(BigInt::from(0), |sum, limb| {
            (sum << 64) + BigInt::from(*limb)
        })
}

#[test]
fn exact_successful_prefix_counts_zero_and_repeated_rows() {
    let zero = [ZERO; 46];
    let zero_row = evaluate(&zero).unwrap();
    let terms = [Term {
        coefficient: i16::MIN,
        factors: [f64::MAX.to_bits(); 4],
    }; 46];
    let row = evaluate(&terms).unwrap();
    let magnitude = integer(row.numerator());
    let mut sum = RowSquares::new(3);
    assert_eq!(sum.limit(), 3);
    sum.push(&row).unwrap();
    sum.push(&zero_row).unwrap();
    sum.push(&row).unwrap();
    assert_eq!(sum.count(), 3);
    assert_eq!(integer(sum.numerator()), 2 * &magnitude * &magnitude);
    let before = sum.clone();
    assert_eq!(sum.push(&row), Err(Error::RowLimit));
    assert_eq!(sum, before);
}

#[test]
fn defensive_capacity_refusal_retains_every_field() {
    let mut terms = [ZERO; 46];
    terms[0] = Term {
        coefficient: 1,
        factors: [1; 4],
    };
    let row = evaluate(&terms).unwrap();
    let mut sum = RowSquares {
        numerator: Register::from_limbs([u64::MAX; 264]),
        count: 0,
        limit: 1,
    };
    let before = sum.clone();
    assert_eq!(sum.push(&row), Err(Error::Capacity));
    assert_eq!(sum, before);
    sum.count = 1;
    let before = sum.clone();
    assert_eq!(sum.push(&row), Err(Error::RowLimit));
    assert_eq!(sum, before);
}

#[test]
fn final_u64_count_is_admitted_once_without_wrapping() {
    let terms = [ZERO; 46];
    let row = evaluate(&terms).unwrap();
    let mut sum = RowSquares {
        numerator: Register::ZERO,
        count: u64::MAX - 1,
        limit: u64::MAX,
    };
    sum.push(&row).unwrap();
    assert_eq!(sum.count(), u64::MAX);
    assert!(sum.numerator().is_zero());
    let before = sum.clone();
    assert_eq!(sum.push(&row), Err(Error::RowLimit));
    assert_eq!(sum, before);
}
