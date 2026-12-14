use navier::reference::{NonZeroRegister, Register};
use num_bigint::BigUint;
use proptest::prelude::*;

fn integer<const N: usize>(value: &Register<N>) -> BigUint {
    BigUint::from_bytes_le(
        &value
            .limbs()
            .iter()
            .flat_map(|word| word.to_le_bytes())
            .collect::<Vec<_>>(),
    )
}

fn check<const N: usize>(numerator: [u64; N], denominator: [u64; N]) {
    let numerator = Register::from_limbs(numerator);
    let denominator = Register::from_limbs(denominator);
    let a = integer(&numerator);
    let b = integer(&denominator);
    let divisor = NonZeroRegister::new(denominator.clone()).unwrap();
    let division = numerator.div_rem(&divisor);
    let quotient = integer(division.quotient());
    let remainder = integer(division.remainder());
    assert_eq!(quotient, &a / &b);
    assert_eq!(remainder, &a % &b);
    assert_eq!(&quotient * &b + &remainder, a);
    assert!(remainder < b);
    assert_eq!(integer(&numerator), a);
    assert_eq!(divisor.register(), &denominator);
    let (q, r) = division.into_parts();
    assert_eq!(integer(&q), quotient);
    assert_eq!(integer(&r), remainder);
}

#[test]
fn zero_divisor_has_no_inhabitant() {
    assert!(NonZeroRegister::new(Register::<0>::ZERO).is_none());
    assert!(NonZeroRegister::new(Register::<1>::ZERO).is_none());
    assert!(NonZeroRegister::new(Register::<72>::ZERO).is_none());
    assert!(Register::<0>::ZERO.is_zero());
}

#[test]
fn zero_unit_equal_and_smaller_numerators() {
    check([0], [1]);
    check([0], [u64::MAX]);
    check([u64::MAX], [1]);
    check([u64::MAX], [u64::MAX]);
    check([u64::MAX - 1], [u64::MAX]);
    check([1], [u64::MAX]);
}

#[test]
fn division_retains_the_low_remainder_and_limb_order() {
    check([3, 1], [2, 0]);
    check([u64::MAX, 1], [0, 1]);
    check([0, 1], [u64::MAX, 0]);
    check([0, 0, 1], [u64::MAX, u64::MAX, 0]);
    check([1, 0, 1], [0, 1, 0]);
}

#[test]
fn highest_bits_and_borrow_chains() {
    check([u64::MAX; 4], [1, 0, 0, 1 << 63]);
    check([0, 0, 0, 1 << 63], [u64::MAX, u64::MAX, u64::MAX, 0]);
    check([u64::MAX; 4], [u64::MAX; 4]);
    check([u64::MAX; 4], [u64::MAX, 0, 0, 0]);
}

#[test]
fn prepared_word_width_is_not_limited_by_inventory_width() {
    let mut numerator = [0; 72];
    let mut denominator = [0; 72];
    numerator[4196 / 64] = 1 << (4196 % 64);
    numerator[0] = 37;
    denominator[2148 / 64] = 1 << (2148 % 64);
    check(numerator, denominator);
}

proptest! {
    #[test]
    fn native_division_matches_independent_integers(
        numerator in any::<[u64; 4]>(),
        denominator in any::<[u64; 4]>().prop_filter("positive divisor", |limbs| limbs.iter().any(|&x| x != 0)),
    ) {
        check(numerator, denominator);
    }

    #[test]
    fn full_quotients_and_short_divisors(
        numerator in any::<[u64; 4]>(),
        denominator in 1_u64..=u64::MAX,
    ) {
        check(numerator, [denominator, 0, 0, 0]);
    }
}

fn check_product<const N: usize>(limbs: [u64; N], factor: u64) {
    let source = Register::from_limbs(limbs);
    let (low, high) = source.mul_word(factor);
    assert_eq!(
        integer(&low) + (BigUint::from(high) << (64 * N)),
        integer(&source) * BigUint::from(factor),
    );
}

fn check_sum<const N: usize>(left: [u64; N], right: [u64; N]) {
    let mut left = Register::from_limbs(left);
    let right = Register::from_limbs(right);
    let expected = integer(&left) + integer(&right);
    let carry = left.overflowing_add(&right);
    assert_eq!(
        integer(&left) + (BigUint::from(u8::from(carry)) << (64 * N)),
        expected
    );
}

#[test]
fn addition_retains_carry_and_zero_width() {
    check_sum([], []);
    check_sum([0; 4], [0; 4]);
    check_sum([u64::MAX; 4], [1, 0, 0, 0]);
    check_sum([u64::MAX; 66], [u64::MAX; 66]);
    check_sum([u64::MAX, 0, u64::MAX, 0], [1, u64::MAX, 1, 0]);
}

fn check_shift<const N: usize>(limbs: [u64; N], shift: usize, output: usize) {
    let source = Register::from_limbs(limbs);
    let expected = ((integer(&source) << shift) >> (64 * output)) & BigUint::from(u64::MAX);
    assert_eq!(BigUint::from(source.shifted_limb(shift, output)), expected);
}

#[test]
fn multiplication_retains_high_carry_and_zero_width() {
    check_product([], u64::MAX);
    check_product([u64::MAX; 4], 0);
    check_product([u64::MAX; 4], 1);
    check_product([u64::MAX; 33], u64::MAX);
    check_product([0, 1, 0, 1 << 63], u64::MAX);
}

#[test]
fn shifted_limbs_include_boundary_spills_and_zero_extension() {
    for shift in [0, 1, 63, 64, 65, 127, 128, 2045] {
        for output in [0, 1, 2, 3, 31, 32, 33, 34] {
            check_shift([], shift, output);
            check_shift([u64::MAX, 1 << 63], shift, output);
        }
    }
}

#[test]
fn extreme_shift_and_output_indices_do_not_overflow() {
    let source = Register::from_limbs([1]);
    assert_eq!(source.shifted_limb(usize::MAX, 0), 0);
    assert_eq!(source.shifted_limb(usize::MAX, usize::MAX / 64), 1 << 63);
    assert_eq!(source.shifted_limb(usize::MAX, usize::MAX), 0);
    assert_eq!(source.shifted_limb(0, usize::MAX), 0);
}

proptest! {
    #[test]
    fn full_register_sums_match_independent_integers(
        left in any::<[u64; 4]>(), right in any::<[u64; 4]>(),
    ) {
        check_sum(left, right);
    }

    #[test]
    fn full_word_products_match_independent_integers(
        limbs in any::<[u64; 4]>(), factor in any::<u64>(),
    ) {
        check_product(limbs, factor);
    }

    #[test]
    fn shifted_output_limbs_match_independent_integers(
        limbs in any::<[u64; 4]>(), shift in 0_usize..2200, output in 0_usize..40,
    ) {
        check_shift(limbs, shift, output);
    }
}

fn check_nearest<const N: usize>(numerator: [u64; N], denominator: [u64; N]) {
    let numerator = Register::from_limbs(numerator);
    let denominator = Register::from_limbs(denominator);
    let divisor = NonZeroRegister::new(denominator.clone()).unwrap();
    let a = integer(&numerator);
    let b = integer(&denominator);
    let rounded = integer(&numerator.div_round_ties_even(&divisor));
    let floor = &a / &b;
    let ceil = &floor + BigUint::from(1_u8);
    let distance = |candidate: &BigUint| {
        let point = candidate * &b;
        if point <= a { &a - point } else { point - &a }
    };
    assert!(rounded == floor || rounded == ceil);
    assert!(distance(&rounded) <= distance(&floor));
    assert!(distance(&rounded) <= distance(&ceil));
    if distance(&floor) == distance(&ceil) {
        assert_eq!(&rounded % 2_u8, BigUint::from(0_u8));
    }
    assert_eq!(integer(&numerator), a);
    assert_eq!(divisor.register(), &denominator);
}

#[test]
fn nearest_rounding_covers_both_midpoint_parities_and_exact_points() {
    for numerator in 0..=16 {
        check_nearest([numerator], [4]);
    }
    assert_eq!(
        Register::from_limbs([2])
            .div_round_ties_even(&NonZeroRegister::new(Register::from_limbs([4])).unwrap())
            .limbs(),
        &[0]
    );
    assert_eq!(
        Register::from_limbs([6])
            .div_round_ties_even(&NonZeroRegister::new(Register::from_limbs([4])).unwrap())
            .limbs(),
        &[2]
    );
    check_nearest([u64::MAX], [1]);
    check_nearest([u64::MAX], [u64::MAX]);
}

#[test]
fn nearest_rounding_retains_carries_and_wide_remainders() {
    check_nearest([u64::MAX, 1], [2, 0]);
    check_nearest([u64::MAX / 2], [u64::MAX]);
    check_nearest([u64::MAX / 2 + 1], [u64::MAX]);
    check_nearest([u64::MAX - 1], [u64::MAX]);
    check_nearest([u64::MAX; 72], [u64::MAX; 72]);
    let mut denominator = [0; 72];
    denominator[0] = 2;
    check_nearest([u64::MAX; 72], denominator);
}

proptest! {
    #[test]
    fn nearest_quotients_minimize_independent_integer_distance(
        numerator in any::<[u64; 4]>(),
        denominator in any::<[u64; 4]>().prop_filter("positive divisor", |limbs| limbs.iter().any(|&x| x != 0)),
    ) {
        check_nearest(numerator, denominator);
    }

    #[test]
    fn nearest_full_quotients_minimize_distance(
        numerator in any::<[u64; 4]>(), denominator in 1_u64..=u64::MAX,
    ) {
        check_nearest(numerator, [denominator, 0, 0, 0]);
    }
}
