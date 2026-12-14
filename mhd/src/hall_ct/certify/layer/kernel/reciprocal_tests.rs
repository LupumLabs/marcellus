use super::{Number, reciprocal};

fn decoded(x: f64) -> Number {
    super::super::number(x).unwrap()
}

#[test]
fn exact_quotient_requires_coincident_endpoints() {
    let x = decoded(2.0);
    assert!(reciprocal(x, 4, 2, 2));
    for (lo, hi) in [(1, 2), (2, 3), (1, 3), (1, 1), (3, 3)] {
        assert!(!reciprocal(x, 4, lo, hi));
    }
}

#[test]
fn adjacent_binary64_words_straddle_an_integer() {
    let below = decoded(2.0_f64.next_down());
    let above = decoded(2.0_f64.next_up());
    assert!(reciprocal(below, 4, 2, 3));
    assert!(reciprocal(above, 4, 1, 2));
    assert!(!reciprocal(below, 4, 1, 2));
    assert!(!reciprocal(above, 4, 2, 3));
    assert!(!reciprocal(below, 4, 2, 2));
    assert!(!reciprocal(above, 4, 2, 2));
}

#[test]
fn rejects_inverted_loose_or_misplaced_bounds() {
    let x = decoded(3.0);
    assert!(reciprocal(x, 10, 3, 4));
    for (lo, hi) in [(4, 3), (2, 4), (3, 5), (2, 3), (4, 5), (u64::MAX, 0)] {
        assert!(!reciprocal(x, 10, lo, hi));
    }
}

#[test]
fn enforces_positive_domain_and_fails_closed_on_overflow() {
    for x in [-1.0, -0.0, 0.0] {
        assert!(!reciprocal(decoded(x), 1, 0, 1));
    }
    assert!(!reciprocal(decoded(1.0), 0, 0, 0));
    let x = Number {
        coefficient: i128::MAX,
        exponent: -127,
    };
    assert!(!reciprocal(x, 1, 1, 2));
    assert!(!reciprocal(x, 2, 2, 3));
}

#[test]
fn full_width_scales_and_extreme_exponents() {
    let max = u64::MAX;
    assert!(reciprocal(decoded(1.0), max, max, max));
    assert!(!reciprocal(decoded(1.0), max, max - 1, max));
    assert!(reciprocal(decoded(2.0), max, max / 2, max / 2 + 1));
    assert!(reciprocal(decoded(f64::MAX), max, 0, 1));
    assert!(!reciprocal(decoded(f64::from_bits(1)), 1, max - 1, max));
}

#[test]
fn rounded_binary64_product_can_hide_a_strict_endpoint() {
    // 0.1 rounds above one tenth, while 0.3 rounds below three tenths.
    for (x, scale, lo, hi) in [(0.1, 1, 9, 10), (0.3, 3, 10, 11)] {
        assert_eq!(10.0 * x, scale as f64);
        assert!(reciprocal(decoded(x), scale, lo, hi));
        assert!(!reciprocal(decoded(x), scale, 10, 10));
    }
}
