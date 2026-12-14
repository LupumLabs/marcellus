use super::*;
use num_bigint::Sign;

/// The integer a word denotes.
pub(super) fn big(word: kernel::Word) -> BigInt {
    let (negative, limbs) = word.parts();
    let mut magnitude = BigInt::from(0);
    for limb in limbs.iter().rev() {
        magnitude = (magnitude << 64) + BigInt::from(*limb);
    }
    if negative { -magnitude } else { magnitude }
}

/// Zero is never negative.
fn canonical(word: kernel::Word) -> bool {
    let (negative, limbs) = word.parts();
    !negative || limbs.iter().any(|limb| *limb != 0)
}

/// `2^2240`, the bound of the word magnitude.
fn bound() -> BigInt {
    BigInt::from(1) << 2240
}

fn in_range(value: &BigInt) -> bool {
    value.magnitude() < bound().magnitude()
}

/// The word of a product of `i128` factors, built by `word_mul`, with its exact value, or the
/// exact value alone when some partial product leaves the range.
fn build(factors: &[i128]) -> (Option<kernel::Word>, BigInt) {
    let mut word = Some(kernel::word_from_i128(1));
    let mut exact = BigInt::from(1);
    for factor in factors {
        exact *= BigInt::from(*factor);
        word = word.and_then(|w| kernel::word_mul(w, kernel::word_from_i128(*factor)));
        if word.is_none() {
            break;
        }
    }
    (word, exact)
}

/// `2^e` by repeated doubling, `e ≤ 2239`.
fn power_of_two(e: u32) -> kernel::Word {
    kernel::pow2(e).expect("2^e fits the word below 2^2240")
}

/// `x + y`, which must fit.
fn plus(x: kernel::Word, y: kernel::Word) -> kernel::Word {
    kernel::word_add(x, y).expect("the sum fits")
}

#[test]
fn conversions_are_exact_and_canonical() {
    for value in [
        0,
        1,
        -1,
        2,
        i128::MAX,
        i128::MIN,
        i128::MIN + 1,
        1 << 64,
        -(1 << 64),
    ] {
        let word = kernel::word_from_i128(value);
        assert_eq!(big(word), BigInt::from(value));
        assert!(canonical(word));
    }
    for value in [0, 1, u64::MAX] {
        let word = kernel::word_from_u64(value);
        assert_eq!(big(word), BigInt::from(value));
        assert!(canonical(word));
    }
    // i128::MIN has magnitude 2^127, one more than i128::MAX.
    let (negative, limbs) = kernel::word_from_i128(i128::MIN).parts();
    assert!(negative);
    assert_eq!((limbs[0], limbs[1]), (0, 1 << 63));
    assert!(limbs[2..].iter().all(|limb| *limb == 0));
}

#[test]
fn powers_of_two_stop_at_the_word_bound() {
    assert_eq!(big(power_of_two(2239)), BigInt::from(1) << 2239);
    assert!(kernel::pow2(2240).is_none());
}

#[test]
fn sums_and_products_refuse_exactly_at_the_bound() {
    let half = power_of_two(2239);
    let minus_one = kernel::word_from_i128(-1);
    // 2^2240 − 1 is the largest word; 2^2240 is not.
    let largest = plus(half, plus(half, minus_one));
    assert_eq!(big(largest), bound() - 1);
    assert!(kernel::word_add(half, half).is_none());
    assert!(kernel::word_add(largest, kernel::word_from_i128(1)).is_none());
    let smallest = kernel::word_mul(largest, minus_one).expect("negation fits");
    assert_eq!(big(smallest), 1 - bound());
    assert!(kernel::word_add(smallest, minus_one).is_none());
    // Opposite signs never overflow, and a zero result is canonical.
    let zero = plus(largest, smallest);
    assert_eq!(big(zero), BigInt::from(0));
    assert!(canonical(zero));
    assert!(kernel::word_is_zero(zero));
    // 2^1119 · 2^1120 fits, 2^1120 · 2^1120 does not, nor does the largest word squared.
    let low = power_of_two(1119);
    let high = power_of_two(1120);
    assert_eq!(
        big(kernel::word_mul(low, high).unwrap()),
        BigInt::from(1) << 2239
    );
    assert!(kernel::word_mul(high, high).is_none());
    assert!(kernel::word_mul(largest, largest).is_none());
    assert!(kernel::word_mul(largest, smallest).is_none());
    // A zero product of a negative word is canonical.
    let product = kernel::word_mul(smallest, kernel::word_from_i128(0)).unwrap();
    assert!(canonical(product) && kernel::word_is_zero(product));
}

#[test]
fn comparisons_order_signs_and_magnitudes() {
    let words = [
        kernel::word_mul(power_of_two(2239), kernel::word_from_i128(-1)).unwrap(),
        kernel::word_from_i128(i128::MIN),
        kernel::word_from_i128(-1),
        kernel::word_from_i128(0),
        kernel::word_from_i128(1),
        kernel::word_from_u64(u64::MAX),
        kernel::word_from_i128(i128::MAX),
        power_of_two(2239),
    ];
    for (i, x) in words.iter().enumerate() {
        for (j, y) in words.iter().enumerate() {
            assert_eq!(kernel::word_lt(*x, *y), i < j, "{i} < {j}");
            assert_eq!(kernel::word_eq(*x, *y), i == j, "{i} = {j}");
        }
        assert_eq!(kernel::word_is_negative(*x), big(*x).sign() == Sign::Minus);
        assert_eq!(kernel::word_is_positive(*x), big(*x).sign() == Sign::Plus);
        assert_eq!(kernel::word_is_zero(*x), big(*x).sign() == Sign::NoSign);
    }
}

/// Factors whose products cover every limb count, from one limb to past the bound.
fn factors() -> impl Strategy<Value = Vec<i128>> {
    let factor = prop_oneof![
        -3i128..=3,
        any::<i128>(),
        Just(i128::MIN),
        Just(i128::MAX),
        (0u32..127).prop_map(|e| 1i128 << e),
    ];
    prop::collection::vec(factor, 0..=19)
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(512))]

    #[test]
    fn products_of_factors_are_exact(factors in factors()) {
        let (word, exact) = build(&factors);
        match word {
            Some(word) => {
                prop_assert!(in_range(&exact));
                prop_assert_eq!(big(word), exact);
                prop_assert!(canonical(word));
            }
            // The partial product that left the range is the last one built.
            None => prop_assert!(!in_range(&exact)),
        }
    }

    #[test]
    fn operations_match_exact_integers(left in factors(), right in factors()) {
        let (Some(x), a) = build(&left) else { return Ok(()) };
        let (Some(y), b) = build(&right) else { return Ok(()) };
        let sum = &a + &b;
        match kernel::word_add(x, y) {
            Some(z) => {
                prop_assert_eq!(big(z), sum.clone());
                prop_assert!(canonical(z));
            }
            None => prop_assert!(!in_range(&sum)),
        }
        prop_assert_eq!(kernel::word_add(x, y).is_some(), in_range(&sum));
        let product = &a * &b;
        match kernel::word_mul(x, y) {
            Some(z) => {
                prop_assert_eq!(big(z), product.clone());
                prop_assert!(canonical(z));
            }
            None => prop_assert!(!in_range(&product)),
        }
        prop_assert_eq!(kernel::word_mul(x, y).is_some(), in_range(&product));
        prop_assert_eq!(kernel::word_lt(x, y), a < b);
        prop_assert_eq!(kernel::word_eq(x, y), a == b);
        prop_assert_eq!(kernel::word_is_negative(x), a.sign() == Sign::Minus);
        prop_assert_eq!(kernel::word_is_positive(x), a.sign() == Sign::Plus);
        prop_assert_eq!(kernel::word_is_zero(x), a.sign() == Sign::NoSign);
    }
}
