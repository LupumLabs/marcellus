use navier::reference::{
    squares::{Error as SquaresError, RowSquares},
    triple::{self, Row, Term},
};
use num_bigint::{BigInt, Sign};
use proptest::prelude::*;

const NEGATIVE_ZERO: u64 = 0x8000_0000_0000_0000;
const ONE: u64 = 0x3ff0_0000_0000_0000;
const NEGATIVE_ONE: u64 = 0xbff0_0000_0000_0000;
const MAX_FINITE: u64 = 0x7fef_ffff_ffff_ffff;
const MIN_NORMAL: u64 = 0x0010_0000_0000_0000;
const MIN_SUBNORMAL: u64 = 0x0000_0000_0000_0001;

fn integer_from_limbs(limbs: &[u64]) -> BigInt {
    let bytes = limbs
        .iter()
        .flat_map(|limb| limb.to_le_bytes())
        .collect::<Vec<_>>();
    BigInt::from_bytes_le(Sign::Plus, &bytes)
}

// Decode a finite binary64 word as an integer in units of 2^-1074. This
// deliberately derives every expected triple and square from source words.
fn word_units(word: u64) -> BigInt {
    let exponent = (word >> 52) & 0x7ff;
    assert_ne!(exponent, 0x7ff, "oracle input must be finite");
    let fraction = word & ((1_u64 << 52) - 1);
    let magnitude = if exponent == 0 {
        BigInt::from(fraction)
    } else {
        BigInt::from((1_u64 << 52) | fraction) << (exponent - 1) as usize
    };
    if word >> 63 == 0 {
        magnitude
    } else {
        -magnitude
    }
}

fn expected_row_numerator(terms: &[Term]) -> BigInt {
    terms
        .iter()
        .map(|term| {
            let product = word_units(term.factors[0])
                * word_units(term.factors[1])
                * word_units(term.factors[2]);
            if term.subtract { -product } else { product }
        })
        .sum()
}

fn signed_row_numerator(row: &Row<'_>) -> BigInt {
    let magnitude = integer_from_limbs(row.numerator().limbs());
    if row.negative() {
        -magnitude
    } else {
        magnitude
    }
}

fn assert_state(sum: &RowSquares, expected: &BigInt, count: u64, limit: u64) {
    assert_eq!(sum.count(), count);
    assert_eq!(sum.limit(), limit);
    assert_eq!(
        integer_from_limbs(sum.numerator().limbs()),
        *expected,
        "accumulated numerator must equal the independent sum of exact row squares"
    );
}

fn append_checked(
    sum: &mut RowSquares,
    terms: &[Term],
    expected_sum: &mut BigInt,
    next_count: u64,
    limit: u64,
) {
    let row = triple::evaluate(terms).expect("the supplied finite row is admitted");
    let oracle = expected_row_numerator(terms);
    assert_eq!(signed_row_numerator(&row), oracle);
    assert_eq!(row.terms(), terms);

    let expected_square = &oracle * &oracle;
    sum.push(&row)
        .expect("row fits within the configured prefix limit");
    *expected_sum += expected_square;
    assert_state(sum, expected_sum, next_count, limit);
}

fn one_term(factors: [u64; 3], subtract: bool) -> Term {
    Term { factors, subtract }
}

#[test]
fn empty_and_zero_rows_add_zero_but_each_success_increments_the_count() {
    let mut sum = RowSquares::new(3);
    let mut expected = BigInt::from(0);
    assert_state(&sum, &expected, 0, 3);

    append_checked(&mut sum, &[], &mut expected, 1, 3);
    let zero_terms = [one_term([NEGATIVE_ZERO, ONE, MAX_FINITE], false)];
    append_checked(&mut sum, &zero_terms, &mut expected, 2, 3);
    append_checked(&mut sum, &[], &mut expected, 3, 3);
}

#[test]
fn zero_limit_repeatedly_refuses_without_changing_any_readout() {
    let terms = [one_term([MAX_FINITE; 3], false)];
    let row = triple::evaluate(&terms).unwrap();
    let mut sum = RowSquares::new(0);
    let before = sum.clone();

    for _ in 0..3 {
        assert!(matches!(sum.push(&row), Err(SquaresError::RowLimit)));
        assert_eq!(sum, before);
        assert_state(&sum, &BigInt::from(0), 0, 0);
    }
}

#[test]
fn one_row_exhaustion_after_success_preserves_the_complete_prefix() {
    let terms = [one_term([ONE, ONE, ONE], false)];
    let row_oracle = expected_row_numerator(&terms);
    let expected_square = &row_oracle * &row_oracle;
    let row = triple::evaluate(&terms).unwrap();
    let mut sum = RowSquares::new(1);
    assert_eq!(sum.push(&row), Ok(()));
    let before = sum.clone();
    assert_state(&sum, &expected_square, 1, 1);

    assert!(matches!(sum.push(&row), Err(SquaresError::RowLimit)));
    assert_eq!(sum, before);
    assert_state(&sum, &expected_square, 1, 1);
}

#[test]
fn negative_rows_and_cancelling_rows_contribute_their_exact_squares() {
    let positive = [one_term([ONE; 3], false)];
    let negative_factor = [one_term([NEGATIVE_ONE, ONE, ONE], false)];
    let negative_subtraction = [one_term([ONE; 3], true)];
    let cancelling = [one_term([ONE; 3], false), one_term([ONE; 3], true)];

    let mut sum = RowSquares::new(4);
    let mut expected = BigInt::from(0);
    append_checked(&mut sum, &positive, &mut expected, 1, 4);
    append_checked(&mut sum, &negative_factor, &mut expected, 2, 4);
    append_checked(&mut sum, &negative_subtraction, &mut expected, 3, 4);
    append_checked(&mut sum, &cancelling, &mut expected, 4, 4);
    assert_eq!(expected, BigInt::from(3) << 6444_usize);
}

#[test]
fn maximal_seventeen_term_rows_and_repeated_rows_match_bigint_squares() {
    let terms = vec![one_term([MAX_FINITE; 3], false); 17];
    let oracle = expected_row_numerator(&terms);
    let row = triple::evaluate(&terms).unwrap();
    assert_eq!(signed_row_numerator(&row), oracle);
    assert!(oracle.magnitude().bits() <= 6299);

    let mut sum = RowSquares::new(2);
    let mut expected = BigInt::from(0);
    let expected_square = &oracle * &oracle;
    assert_eq!(sum.push(&row), Ok(()));
    expected += &expected_square;
    assert_state(&sum, &expected, 1, 2);
    assert_eq!(sum.push(&row), Ok(()));
    expected += &expected_square;
    assert_state(&sum, &expected, 2, 2);
}

#[test]
fn subnormal_and_mixed_scale_rows_keep_all_exact_bits() {
    let rows = [
        vec![one_term([MIN_SUBNORMAL; 3], false)],
        vec![one_term([MAX_FINITE, MIN_SUBNORMAL, ONE], false)],
        vec![one_term([MIN_NORMAL, MIN_SUBNORMAL, MAX_FINITE], true)],
        vec![
            one_term([MAX_FINITE, MIN_NORMAL, MIN_SUBNORMAL], false),
            one_term([MIN_SUBNORMAL, MIN_SUBNORMAL, MIN_SUBNORMAL], true),
        ],
    ];

    let mut sum = RowSquares::new(rows.len() as u64);
    let mut expected = BigInt::from(0);
    for (index, terms) in rows.iter().enumerate() {
        append_checked(
            &mut sum,
            terms,
            &mut expected,
            index as u64 + 1,
            rows.len() as u64,
        );
    }
}

#[test]
fn push_preserves_input_readouts_and_does_not_retain_row_or_term_borrows() {
    let mut terms = vec![
        one_term([MIN_SUBNORMAL, ONE, MAX_FINITE], false),
        one_term([NEGATIVE_ONE, MIN_NORMAL, ONE], true),
    ];
    let original_terms = terms.clone();
    let mut sum = RowSquares::new(1);
    let oracle = expected_row_numerator(&terms);
    let mut expected_sum = BigInt::from(0);

    {
        let row = triple::evaluate(&terms).unwrap();
        let original_numerator = *row.numerator().limbs();
        let original_sign = row.negative();
        let original_accumulator = sum.clone();

        assert_eq!(row.terms(), original_terms.as_slice());
        assert_eq!(signed_row_numerator(&row), oracle);
        sum.push(&row).unwrap();
        expected_sum += &oracle * &oracle;

        assert_eq!(row.terms(), original_terms.as_slice());
        assert_eq!(*row.numerator().limbs(), original_numerator);
        assert_eq!(row.negative(), original_sign);
        assert_eq!(terms, original_terms);
        assert_eq!(original_accumulator.count(), 0);
        assert_state(&sum, &expected_sum, 1, 1);
    }

    // This mutation is accepted only if neither the accumulator nor its result
    // retains a borrow into the input terms or evaluated row.
    terms.clear();
    assert!(terms.is_empty());
    assert_state(&sum, &expected_sum, 1, 1);
}

#[test]
fn permuting_rows_preserves_the_exact_sum_and_success_count() {
    let rows = [
        vec![one_term([MIN_SUBNORMAL, ONE, ONE], false)],
        vec![
            one_term([MAX_FINITE, MIN_NORMAL, ONE], false),
            one_term([ONE, ONE, ONE], true),
        ],
        vec![one_term([NEGATIVE_ONE, MIN_SUBNORMAL, MAX_FINITE], true)],
    ];
    let order_a = [0, 1, 2];
    let order_b = [2, 0, 1];
    let mut first = RowSquares::new(3);
    let mut second = RowSquares::new(3);
    let mut expected_a = BigInt::from(0);
    let mut expected_b = BigInt::from(0);

    for (index, row_index) in order_a.into_iter().enumerate() {
        append_checked(
            &mut first,
            &rows[row_index],
            &mut expected_a,
            index as u64 + 1,
            3,
        );
    }
    for (index, row_index) in order_b.into_iter().enumerate() {
        append_checked(
            &mut second,
            &rows[row_index],
            &mut expected_b,
            index as u64 + 1,
            3,
        );
    }

    assert_eq!(expected_a, expected_b);
    assert_eq!(first, second);
}

fn finite_word() -> impl Strategy<Value = u64> {
    (any::<bool>(), 0_u16..2047, 0_u64..(1_u64 << 52)).prop_map(|(negative, exponent, fraction)| {
        (u64::from(negative) << 63) | (u64::from(exponent) << 52) | fraction
    })
}

fn finite_row() -> impl Strategy<Value = Vec<Term>> {
    prop::collection::vec(
        (finite_word(), finite_word(), finite_word(), any::<bool>()).prop_map(
            |(first, second, third, subtract)| one_term([first, second, third], subtract),
        ),
        0..18,
    )
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(32))]

    #[test]
    fn arbitrary_finite_row_prefixes_match_the_independent_bigint_oracle(
        rows in prop::collection::vec(finite_row(), 0..6)
    ) {
        let limit = 5_u64;
        let mut sum = RowSquares::new(limit);
        let mut expected_sum = BigInt::from(0);
        assert_state(&sum, &expected_sum, 0, limit);

        for (index, terms) in rows.iter().enumerate() {
            let row = triple::evaluate(terms).expect("generated rows contain only finite words");
            let oracle = expected_row_numerator(terms);
            prop_assert_eq!(signed_row_numerator(&row), oracle.clone());
            prop_assert_eq!(row.terms(), terms.as_slice());

            let expected_square = &oracle * &oracle;
            prop_assert_eq!(sum.push(&row), Ok(()));
            expected_sum += expected_square;
            prop_assert_eq!(sum.count(), index as u64 + 1);
            prop_assert_eq!(sum.limit(), limit);
            prop_assert_eq!(integer_from_limbs(sum.numerator().limbs()), expected_sum.clone());
        }
    }
}
