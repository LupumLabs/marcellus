#![cfg(feature = "simulation")]

use navier::free_surface::phase::{PhaseEnclosure, Q48Interval, TurnCoordinate, evaluate};
use proptest::prelude::*;

const SCALE: f64 = 281_474_976_710_656.0;
const QUARTER: u64 = 1 << 62;
const EIGHTH: u64 = 1 << 61;

fn coordinates(words: [u64; 2]) -> [TurnCoordinate; 2] {
    words.map(TurnCoordinate::from_word)
}

// This oracle uses one signed exact dot product and Euclidean remainder.
// The implementation instead reduces two unsigned sign/magnitude products.
fn exact_phase(mode: [i32; 2], words: [u64; 2]) -> u64 {
    let dot =
        i128::from(mode[0]) * i128::from(words[0]) + i128::from(mode[1]) * i128::from(words[1]);
    dot.rem_euclid(1_i128 << 64) as u64
}

fn center(interval: Q48Interval) -> i64 {
    assert_eq!(interval.upper_q48() - interval.lower_q48(), 128);
    assert!(interval.lower_q48() <= interval.upper_q48());
    interval.lower_q48() + 64
}

fn centers(pair: PhaseEnclosure) -> [i64; 2] {
    [center(pair.cosine()), center(pair.sine())]
}

fn check(mode: [i32; 2], words: [u64; 2]) {
    let pair = evaluate(mode, coordinates(words));
    let reduced = exact_phase(mode, words);
    assert_eq!(pair, evaluate([1, 0], coordinates([reduced, 0])));
    // Floating trigonometry is a test oracle, never a proof premise. Reducing
    // first avoids losing the integer phase in a large floating dot product.
    let theta = (reduced as f64 / 18_446_744_073_709_551_616.0) * std::f64::consts::TAU;
    for (interval, expected) in [
        (pair.cosine(), std::f64::consts::SQRT_2 * theta.cos()),
        (pair.sine(), std::f64::consts::SQRT_2 * theta.sin()),
    ] {
        center(interval);
        assert!(interval.lower_q48() as f64 / SCALE <= expected);
        assert!(expected <= interval.upper_q48() as f64 / SCALE);
    }
}

#[test]
fn coordinate_words_are_exact() {
    for word in [0, 1, EIGHTH, QUARTER, u64::MAX] {
        assert_eq!(TurnCoordinate::from_word(word).word(), word);
    }
}

#[test]
fn axes_and_eighth_turn_neighbors() {
    for eighth in 0_u64..8 {
        let word = eighth * EIGHTH;
        for neighbor in [word.wrapping_sub(1), word, word.wrapping_add(1)] {
            check([1, 0], [neighbor, 0]);
            check([-1, 0], [neighbor, 0]);
        }
    }
    let root = 398_065_729_532_860;
    assert_eq!(
        centers(evaluate([0, 0], coordinates([u64::MAX; 2]))),
        [root, 0]
    );
    assert_eq!(
        centers(evaluate([1, 0], coordinates([QUARTER, 0]))),
        [0, root]
    );
    assert_eq!(
        centers(evaluate([1, 0], coordinates([2 * QUARTER, 0]))),
        [-root, 0]
    );
    assert_eq!(
        centers(evaluate([1, 0], coordinates([3 * QUARTER, 0]))),
        [0, -root]
    );
}

#[test]
fn extreme_modes_coordinates_and_cancellation() {
    for k0 in [i32::MIN, i32::MIN + 1, -1, 0, 1, i32::MAX] {
        for k1 in [i32::MIN, -1, 0, 1, i32::MAX] {
            for x0 in [0, 1, EIGHTH, QUARTER, u64::MAX] {
                for x1 in [0, 1, EIGHTH - 1, u64::MAX] {
                    check([k0, k1], [x0, x1]);
                }
            }
        }
    }
    for word in [0, 1, EIGHTH, QUARTER, u64::MAX] {
        assert_eq!(
            evaluate([i32::MAX, -i32::MAX], coordinates([word; 2])),
            evaluate([0, 0], coordinates([0; 2])),
        );
        check([i32::MIN, 1], [word, word.wrapping_mul(1 << 31)]);
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(16_384))]

    #[test]
    fn all_input_shapes_agree_with_independent_modular_and_float_oracles(
        mode in any::<[i32; 2]>(), words in any::<[u64; 2]>()
    ) {
        check(mode, words);
    }

    #[test]
    fn quarter_turn_rotates_the_pair(word in any::<u64>()) {
        let [cosine, sine] = centers(evaluate([1, 0], coordinates([word, 0])));
        let rotated = evaluate([1, 0], coordinates([word.wrapping_add(QUARTER), 0]));
        prop_assert_eq!(centers(rotated), [-sine, cosine]);
    }
}
