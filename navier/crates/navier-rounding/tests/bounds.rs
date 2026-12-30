//! The promises of `bounds`, and of `round` between them, in exact integers.
use std::cmp::Ordering;

use navier_rounding::{Divisor, RangeRefusal};
use num_bigint::{BigInt, BigUint, Sign};
use num_rational::BigRational;
use proptest::prelude::*;

/// `x * 2^1074`, an integer. Infinity counts as `2^1024`, the next value up from
/// `f64::MAX` if the exponent had no limit, against which IEEE rounds.
fn units(x: f64) -> BigInt {
    let scale = BigInt::from(1) << 1074_u32;
    match BigRational::from_float(x) {
        Some(x) => (x * scale).to_integer(),
        None => (scale << 1024_u32) * x.signum() as i8,
    }
}

/// Check every promise for `q = n / d * 2^e`.
fn check(n: &BigInt, d: &BigUint, e: i64) {
    let divisor = Divisor::new(d).unwrap();
    let (lower, upper) = divisor.bounds(n, e);
    let rounded = divisor.round(n, e).unwrap_or_else(RangeRefusal::ieee_word);
    let case = format!("{n} / {d} * 2^{e}: {lower:e}, {rounded:e}, {upper:e}");
    // In units, `q` is `a / b`.
    let a = n << (e + 1074).max(0) as u64;
    let b = BigInt::from(d.clone()) << (-1074 - e).max(0) as u64;
    let (below, above) = (units(lower) * &b, units(upper) * &b);
    let nearest = if lower == upper {
        assert!(lower.is_finite() && below == a, "{case}");
        lower
    } else {
        assert_eq!(upper.to_bits(), lower.next_up().to_bits(), "{case}");
        assert!(lower.is_infinite() || below < a, "{case}");
        assert!(upper.is_infinite() || a < above, "{case}");
        match (a * 2_u8).cmp(&(below + above)) {
            Ordering::Less => lower,
            Ordering::Equal if lower.to_bits().is_multiple_of(2) => lower,
            Ordering::Equal | Ordering::Greater => upper,
        }
    };
    assert_eq!(rounded.to_bits(), nearest.to_bits(), "{case}");
    for bound in [lower, upper] {
        assert_eq!(bound.is_sign_negative(), n.sign() == Sign::Minus, "{case}");
    }
}

#[test]
fn bounds_hold_at_the_ends_of_the_range() {
    let one = BigUint::from(1_u8);
    let bounds = |n: i64, e| {
        let (lower, upper) = Divisor::new(&one).unwrap().bounds(&n.into(), e);
        [lower, upper].map(f64::to_bits)
    };
    let (tiny, top) = (f64::from_bits(1), (1 << 53) - 1);
    for (n, e, inner, outer) in [
        (1, i64::MIN, 0.0, tiny),
        (1, -1075, 0.0, tiny),
        (1, -1074, tiny, tiny),
        (top, 971, f64::MAX, f64::MAX),
        ((top << 10) + 1, 961, f64::MAX, f64::INFINITY),
        (1, 1024, f64::MAX, f64::INFINITY),
        (1, i64::MAX, f64::MAX, f64::INFINITY),
    ] {
        assert_eq!(bounds(n, e), [inner, outer].map(f64::to_bits), "{n}, {e}");
        assert_eq!(
            bounds(-n, e),
            [-outer, -inner].map(f64::to_bits),
            "-{n}, {e}"
        );
    }
    for e in [i64::MIN, 0, i64::MAX] {
        assert_eq!(bounds(0, e), [0, 0], "0, {e}");
    }
}

#[test]
fn midpoints_and_their_sides_are_exact_in_every_range() {
    const NORMAL: u64 = 1 << 52;
    // Between the least subnormals, below the normal range, then at both ends of
    // a binade: the lowest two, a middle one, those below 1/2 and 1, the highest.
    let subnormal = [0, 1, 2, NORMAL - 2, NORMAL - 1].map(|m| (m, -1075));
    let ends = [NORMAL, NORMAL + 1, 2 * NORMAL - 1];
    let normal = [-1075, -1074, -700, -55, -54, 970];
    let normal = normal.into_iter().flat_map(|e| ends.map(|m| (m, e)));
    for (m, e) in subnormal.into_iter().chain(normal) {
        for nudge in [-1, 0, 1] {
            // 5 and 6 have as many bits, so bit counts alone cannot place n / d.
            let (n, d) = (BigInt::from(2 * m + 1) * 5 + nudge, BigUint::from(5_u8));
            check(&n, &d, e);
            check(&-n, &d, e);
        }
    }
}

proptest! {
    #[test]
    fn bounds_are_tight_around_every_ratio(
        n in any::<i128>(), d in 1_u128..=u128::MAX, exponent in -1300_i64..1200,
        x in any::<f64>(), nudge in -1_i8..=1,
    ) {
        check(&BigInt::from(n), &BigUint::from(d), exponent);
        // An `f64` and the midpoint above it, or just off either.
        let six = BigUint::from(6_u8);
        check(&(units(x) * 6 + nudge), &six, -1074);
        check(&((units(x) + units(x.next_up())) * 3 + nudge), &six, -1074);
    }

    #[test]
    fn bounds_match_hce_on_dot_products(
        terms in prop::collection::vec(any::<(f64, f64)>(), 0..8),
    ) {
        let (mut sum, mut exact) = (hce::ExactSum64::new(), BigInt::ZERO);
        for (a, b) in terms {
            sum.add_product(a, b).unwrap();
            exact += units(a) * units(b);
        }
        let ours = Divisor::new(&BigUint::from(1_u8)).unwrap().bounds(&exact, -2148);
        let theirs = sum.to_f64_bounds();
        prop_assert_eq!([ours.0, ours.1].map(f64::to_bits), [theirs.0, theirs.1].map(f64::to_bits));
    }
}
