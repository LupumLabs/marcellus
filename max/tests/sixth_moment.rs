//! Exact native checks for the sixth-moment cube bound.

#[path = "../verification/sixth_moment.rs"]
mod sixth_moment;

use sixth_moment::{Ratio, Verdict, check_cube};

fn ratio(numerator: u16, denominator: u16, exponent: i8) -> Ratio {
    Ratio {
        numerator,
        denominator,
        exponent,
    }
}

#[test]
fn checks_the_retained_cube_and_its_exact_threshold() {
    let volume = ratio(1, 1, 0);
    let alpha = ratio(1, 1, -2);
    assert_eq!(
        check_cube(ratio(27, 1792, 0), volume, alpha),
        Verdict::Certified
    );
    assert_eq!(
        check_cube(ratio(28, 1792, 0), volume, alpha),
        Verdict::Certified
    );
    assert_eq!(
        check_cube(ratio(29, 1792, 0), volume, alpha),
        Verdict::Insufficient
    );
}

#[test]
fn keeps_single_word_differences_at_tiny_volume() {
    // At volume 2^-43 and alpha 2^-29, the threshold for moment is 2^-1.
    let volume = ratio(1, 1, -43);
    let alpha = ratio(1, 1, -29);
    assert_eq!(
        check_cube(ratio(65_534, 65_535, -1), volume, alpha),
        Verdict::Certified
    );
    assert_eq!(
        check_cube(ratio(65_535, 65_535, -1), volume, alpha),
        Verdict::Certified
    );
    assert_eq!(
        check_cube(ratio(65_535, 65_534, -1), volume, alpha),
        Verdict::Insufficient
    );
}

#[test]
fn uses_exact_order_on_both_sides_of_a_shift() {
    let one = ratio(1, 1, 0);
    assert_eq!(check_cube(ratio(2, 1, -1), one, one), Verdict::Certified);
    assert_eq!(check_cube(ratio(3, 1, -1), one, one), Verdict::Insufficient);
    assert_eq!(check_cube(ratio(1, 2, 1), one, one), Verdict::Certified);
    assert_eq!(check_cube(ratio(2, 3, 1), one, one), Verdict::Insufficient);
    assert_eq!(
        check_cube(ratio(1, 1, 127), one, one),
        Verdict::Insufficient
    );
    assert_eq!(
        check_cube(ratio(1, 1, 126), ratio(1, 1, 1), one),
        Verdict::Insufficient
    );
    assert_eq!(check_cube(ratio(1, 1, -127), one, one), Verdict::Certified);
    assert_eq!(check_cube(ratio(1, 1, -128), one, one), Verdict::Certified);
}

#[test]
fn handles_zero_bounds_and_rejects_each_zero_denominator() {
    let zero = ratio(0, 1, i8::MAX);
    let one = ratio(1, 1, 0);
    let invalid = ratio(0, 0, 0);
    assert_eq!(check_cube(one, zero, zero), Verdict::Certified);
    assert_eq!(check_cube(zero, one, zero), Verdict::Certified);
    assert_eq!(check_cube(one, one, zero), Verdict::Insufficient);
    assert_eq!(check_cube(invalid, zero, one), Verdict::InvalidRatio);
    assert_eq!(check_cube(zero, invalid, one), Verdict::InvalidRatio);
    assert_eq!(check_cube(one, zero, invalid), Verdict::InvalidRatio);
}

#[test]
fn compares_the_largest_products_at_extreme_exponents() {
    let large = ratio(u16::MAX, u16::MAX, i8::MAX);
    let small = ratio(u16::MAX, u16::MAX, i8::MIN);
    assert_eq!(check_cube(large, large, large), Verdict::Certified);
    assert_eq!(check_cube(small, small, small), Verdict::Certified);
    assert_eq!(check_cube(large, large, small), Verdict::Insufficient);
    assert_eq!(check_cube(small, small, large), Verdict::Certified);
}
