//! Outward primitives, sinc, window factors and centre phases.

use super::super::centre::{
    MAX_WAVE_NORM, PHASE_BITS, PHASE_ONE, centre, scaled_phase, unit_phase,
};
use super::super::outward::{
    Interval, ceil_div, ceil_shift, clamp, floor_div, floor_shift, outward, product, product_words,
    scaled,
};
use super::super::reference::{self, Real, dyadic, q};
use super::super::sinc::{MAX_MULTIPLE, PI_LO, SINC_BITS, SINC_ONE, argument, sinc, window};
use crate::free_surface::phase::TurnCoordinate;
use crate::free_surface::response::WAVES;
use crate::free_surface::response::exposure_covariance::{EXPOSURE_TURN_Q64, ExposureRectangle};
use num_bigint::BigInt;
use num_rational::BigRational as Q;
use proptest::prelude::*;

const TURN: u128 = EXPOSURE_TURN_Q64;

fn big(x: i128) -> BigInt {
    BigInt::from(x)
}

fn floor_q(x: &Q) -> BigInt {
    x.floor().to_integer()
}

fn ceil_q(x: &Q) -> BigInt {
    x.ceil().to_integer()
}

fn width(x: Interval) -> i128 {
    x[1] - x[0]
}

/// Wavevectors the producer evaluates: each catalogue wave, and the sum and
/// difference of every pair.
fn evaluated_modes() -> Vec<[i32; 2]> {
    let mut modes = WAVES.to_vec();
    for (i, first) in WAVES.iter().enumerate() {
        for second in &WAVES[i..] {
            for sign in [1, -1] {
                modes.push([0, 1].map(|a| first[a] + sign * second[a]));
            }
        }
    }
    modes
}

#[test]
fn evaluated_modes_stay_inside_the_centre_pad() {
    for mode in evaluated_modes() {
        assert!(mode[0].abs() + mode[1].abs() <= MAX_WAVE_NORM, "{mode:?}");
        assert!(mode.iter().all(|k| k.unsigned_abs() <= MAX_MULTIPLE));
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(512))]

    #[test]
    fn primitives_match_big_integers(
        a in prop::array::uniform2(-(1_i128 << 62)..(1_i128 << 62)),
        b in prop::array::uniform2(-(1_i128 << 62)..(1_i128 << 62)),
        x in -(1_i128 << 126)..(1_i128 << 126),
        shift in 0_u32..127,
        divisor in 1_i128..(1 << 62),
        k in -(1_i128 << 40)..(1 << 40),
        bound in 0_i128..(1 << 64),
    ) {
        let a = [a[0].min(a[1]), a[0].max(a[1])];
        let b = [b[0].min(b[1]), b[0].max(b[1])];
        let corners = [a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1]];
        let hull = product(a, b);
        prop_assert_eq!(hull, [*corners.iter().min().unwrap(), *corners.iter().max().unwrap()]);
        let power = Q::from_integer(BigInt::from(1) << shift);
        let exact = Q::from_integer(big(x)) / &power;
        prop_assert_eq!(big(floor_shift(x, shift)), floor_q(&exact));
        prop_assert_eq!(big(ceil_shift(x, shift)), ceil_q(&exact));
        prop_assert_eq!(outward([x, x], shift), [floor_shift(x, shift), ceil_shift(x, shift)]);
        let ratio = Q::new(big(x), big(divisor));
        prop_assert_eq!(big(floor_div(x, divisor)), floor_q(&ratio));
        prop_assert_eq!(big(ceil_div(x, divisor)), ceil_q(&ratio));
        let product_shift = shift.min(60);
        prop_assert_eq!(product_words(a, b, product_shift), outward(hull, product_shift));
        let s = scaled(a, k);
        prop_assert_eq!(s, [(a[0] * k).min(a[1] * k), (a[0] * k).max(a[1] * k)]);
        let c = clamp(a, bound);
        prop_assert!(c[0] <= c[1] && -bound <= c[0] && c[1] <= bound);
        if a[1] >= -bound && a[0] <= bound {
            prop_assert_eq!(c, [a[0].max(-bound), a[1].min(bound)]);
        }
    }
}

/// Smallest `p = m s` whose Q62 upper argument bound passes `1/2`:
/// `ceil((PI_LO + 1) p / 2^50) <= 2^61` iff `(PI_LO + 1) p <= 2^111`.
fn branch_product() -> u128 {
    (1_u128 << 111) / (PI_LO as u128 + 1) + 1
}

fn taylor_branch(multiple: u32, span: u128) -> bool {
    let p = multiple as u128 * span;
    multiple != 0 && !p.is_multiple_of(TURN) && argument(p as i128, SINC_BITS)[1] <= 1 << 61
}

#[test]
fn sinc_is_exact_at_zero_multiples_and_integer_turns() {
    for span in [1, 2, 1 << 40, TURN - 1, TURN] {
        assert_eq!(sinc(0, span), [SINC_ONE, SINC_ONE]);
    }
    // m s / 2^64 a nonzero integer: sin(pi n) = 0.
    let zeros = [
        (1, TURN),
        (2, TURN / 2),
        (2, TURN),
        (4, TURN / 4),
        (4, 3 * TURN / 4),
        (16, TURN / 16),
        (16, 5 * TURN / 16),
    ];
    for (multiple, span) in zeros {
        assert_eq!(sinc(multiple, span), [0, 0], "m={multiple} s={span}");
        // One unit either side is not an integer turn and is enclosed.
        for neighbour in [span - 1, span + 1] {
            if neighbour <= TURN {
                let found = sinc(multiple, neighbour);
                assert_ne!(found, [0, 0]);
                assert!(reference::sinc(multiple, neighbour).inside(found, SINC_BITS));
            }
        }
    }
}

/// Adversarial arguments: just above zero, both sides of the branch at 1/2,
/// quarter and half turns, and the largest admitted `m s`.
fn adversarial() -> Vec<(u32, u128)> {
    let mut cases = Vec::new();
    for multiple in [1, 2, 3, 4, 16] {
        for span in [1, 2, 3, 1 << 10, 1 << 32] {
            cases.push((multiple, span));
        }
        let middle = branch_product() / multiple as u128;
        for offset in 0..6 {
            cases.push((multiple, middle + offset - 3));
        }
        for span in [TURN / 3, TURN / 2 - 1, TURN / 2 + 1, TURN - 1] {
            cases.push((multiple, span));
        }
    }
    cases
}

#[test]
fn sinc_encloses_its_reference_at_adversarial_arguments() {
    let mut branches = [0, 0];
    let mut worst = [0_i128, 0];
    for (multiple, span) in adversarial() {
        let found = sinc(multiple, span);
        assert!(found[0] <= found[1] && found[1] <= SINC_ONE);
        let exact = reference::sinc(multiple, span);
        assert!(
            exact.inside(found, SINC_BITS),
            "m={multiple} s={span}: {found:?}"
        );
        let branch = usize::from(!taylor_branch(multiple, span));
        branches[branch] += 1;
        worst[branch] = worst[branch].max(width(found));
    }
    // Both branches are exercised next to the switch.
    let middle = branch_product();
    assert!(taylor_branch(1, middle - 1) && !taylor_branch(1, middle));
    assert!(branches[0] > 0 && branches[1] > 0);
    // Widths in units of 2^-62: the Taylor branch is limited by the pi
    // bracket (relative 2^-48 of A <= 1/2), the quotient branch by the
    // evaluator radius over A > 1/2.
    eprintln!(
        "sinc worst widths: taylor {} quotient {} (2^-62)",
        worst[0], worst[1]
    );
    assert!(worst[0] <= 1 << 10, "taylor {}", worst[0]);
    assert!(worst[1] <= 1 << 23, "quotient {}", worst[1]);
}

#[test]
fn sinc_is_tight_just_above_zero() {
    // A = pi / 2^64: sinc A = 1 - A^2/6 rounds to one at Q62. Each of the
    // four subtracted terms rounds up to one unit, and one more is the
    // remainder.
    let found = sinc(1, 1);
    assert_eq!(found[1], SINC_ONE);
    assert_eq!(SINC_ONE - found[0], 5);
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(256))]

    #[test]
    fn sinc_contains_the_reference(multiple in 0_u32..=MAX_MULTIPLE, span in 1_u128..=TURN) {
        let found = sinc(multiple, span);
        prop_assert!(found[0] <= found[1]);
        prop_assert!(-SINC_ONE <= found[0] && found[1] <= SINC_ONE);
        prop_assert!(reference::sinc(multiple, span).inside(found, SINC_BITS));
        let bound = if taylor_branch(multiple, span) { 1 << 10 } else { 1 << 23 };
        prop_assert!(width(found) <= bound, "{:?}", found);
    }

    #[test]
    fn window_factors_contain_the_reference_product(
        mode in prop::array::uniform2(-16_i32..=16),
        span in prop::array::uniform2(prop_oneof![1_u128..=TURN, Just(TURN), Just(TURN / 2), Just(1)]),
    ) {
        let found = window(mode, span);
        let magnitude = mode.map(|k| k.unsigned_abs());
        let exact = reference::sinc(magnitude[0], span[0]).mul(&reference::sinc(magnitude[1], span[1]));
        prop_assert!(exact.inside(found, SINC_BITS), "{:?} {:?}: {:?}", mode, span, found);
        // An exact factor passes the other through unchanged.
        if mode[0] == 0 {
            prop_assert_eq!(found, sinc(magnitude[1], span[1]));
        }
        if sinc(magnitude[0], span[0]) == [0, 0] {
            prop_assert_eq!(found, [0, 0]);
        }
    }
}

fn rectangle(origin: [u64; 2], span: [u128; 2]) -> ExposureRectangle {
    ExposureRectangle::new(origin.map(TurnCoordinate::from_word), span).unwrap()
}

/// The exact centre in turns, including the half unit the word drops.
fn exact_centre(origin: [u64; 2], span: [u128; 2]) -> [Q; 2] {
    [0, 1].map(|a| dyadic(origin[a] as i128, 64) + dyadic(span[a] as i128, 65))
}

/// `(cos, sin)` of `2 pi k . c` at the exact centre.
fn centre_phase(mode: [i32; 2], centre: &[Q; 2]) -> (Real, Real) {
    let turn =
        &centre[0] * Q::from_integer(mode[0].into()) + &centre[1] * Q::from_integer(mode[1].into());
    reference::turn(&turn)
}

#[test]
fn centre_words_drop_at_most_half_a_unit() {
    let cases = [
        ([0, 0], [TURN, TURN], [1 << 63, 1 << 63]),
        ([u64::MAX, 5], [3, 1], [0, 5]),
        ([u64::MAX - 1, 0], [TURN, 2], [(1 << 63) - 2, 1]),
    ];
    for (origin, span, expected) in cases {
        let words = centre(&rectangle(origin, span)).map(TurnCoordinate::word);
        assert_eq!(words, expected);
        let exact = exact_centre(origin, span);
        for a in 0..2 {
            let drop = &exact[a] - dyadic(words[a] as i128, 64);
            let drop = &drop - drop.floor();
            assert!(drop == q(0, 1) || drop == dyadic(1, 65), "{drop}");
        }
    }
}

fn check_phases(mode: [i32; 2], origin: [u64; 2], span: [u128; 2]) -> [i128; 2] {
    let words = centre(&rectangle(origin, span));
    let (cosine, sine) = centre_phase(mode, &exact_centre(origin, span));
    let unit = unit_phase(mode, words);
    assert!(
        cosine.inside(unit[0], PHASE_BITS),
        "{mode:?} {origin:?} {span:?}"
    );
    assert!(
        sine.inside(unit[1], PHASE_BITS),
        "{mode:?} {origin:?} {span:?}"
    );
    let root = reference::sqrt_two();
    let scaled = scaled_phase(mode, words);
    assert!(root.mul(&cosine).inside(scaled[0], PHASE_BITS));
    assert!(root.mul(&sine).inside(scaled[1], PHASE_BITS));
    for x in unit {
        assert!(-PHASE_ONE <= x[0] && x[0] <= x[1] && x[1] <= PHASE_ONE);
    }
    [
        width(unit[0]).max(width(unit[1])),
        width(scaled[0]).max(width(scaled[1])),
    ]
}

/// Inverse of an odd word modulo `2^64`, by Newton's iteration.
fn inverse(odd: u64) -> u64 {
    let mut x = odd;
    for _ in 0..6 {
        x = x.wrapping_mul(2_u64.wrapping_sub(odd.wrapping_mul(x)));
    }
    assert_eq!(odd.wrapping_mul(x), 1);
    x
}

/// The evaluator's reduced phase `k . c` modulo one turn.
fn reduced(mode: [i32; 2], words: [u64; 2]) -> u64 {
    (mode[0] as i64 as u64)
        .wrapping_mul(words[0])
        .wrapping_add((mode[1] as i64 as u64).wrapping_mul(words[1]))
}

/// Centre words whose reduced phase is `target`, for a nonzero mode whose
/// components share the factor `2^shift` and a multiple of `2^shift`.
fn centre_for(mode: [i32; 2], target: u64, seed: u64) -> [u64; 2] {
    let shift = (mode[0] | mode[1]).trailing_zeros();
    let reduced_mode = mode.map(|k| (k >> shift) as i64 as u64);
    let (odd, other) = if reduced_mode[0] & 1 == 1 {
        (0, 1)
    } else {
        (1, 0)
    };
    let mut words = [0; 2];
    words[other] = seed;
    let rest = (target >> shift).wrapping_sub(reduced_mode[other].wrapping_mul(seed));
    words[odd] = rest.wrapping_mul(inverse(reduced_mode[odd]));
    words
}

#[test]
fn phases_enclose_the_exact_centre_at_octant_edges() {
    // For every nonzero evaluated wavevector, centre words whose reduced phase
    // is each multiple of 1/8 turn and the nearest reachable phase on either
    // side (a mode with components divisible by 2^t reaches only multiples of
    // 2^t), with and without the dropped half unit.
    let mut worst = [0, 0];
    let mut cases = 0;
    for mode in evaluated_modes() {
        if mode == [0, 0] {
            continue;
        }
        let step = 1_u64 << (mode[0] | mode[1]).trailing_zeros();
        for j in 0..8_u64 {
            for offset in [step.wrapping_neg(), 0, step] {
                let target = (j << 61).wrapping_add(offset);
                for odd in [0_u128, 1] {
                    let words = centre_for(mode, target, 0x5eed_0000_1234_5678);
                    assert_eq!(reduced(mode, words), target);
                    let span = [2 * 12_345 + odd, 2 * 777 + odd];
                    let origin = [words[0].wrapping_sub(12_345), words[1].wrapping_sub(777)];
                    let centre_words = centre(&rectangle(origin, span)).map(TurnCoordinate::word);
                    assert_eq!(centre_words, words);
                    let widths = check_phases(mode, origin, span);
                    worst = [worst[0].max(widths[0]), worst[1].max(widths[1])];
                    cases += 1;
                }
            }
        }
    }
    assert_eq!(cases, 12 * 8 * 3 * 2);
    // Off the octant edges too, at 1/32 turn.
    let widths = check_phases([1, 0], [(1 << 59) - 12_345, 0], [2 * 12_345, 2]);
    worst = [worst[0].max(widths[0]), worst[1].max(widths[1])];
    eprintln!(
        "phase worst widths: unit {} scaled {} (2^-48)",
        worst[0], worst[1]
    );
    // An evaluator width of 128 over sqrt 2, two directed roundings and two
    // pad units: below 95. The scaled phase is 128 plus two pads of two.
    assert!(worst[0] <= 95, "unit {}", worst[0]);
    assert!(worst[1] <= 132, "scaled {}", worst[1]);
}

#[test]
fn the_zero_mode_is_exact() {
    let words = centre(&rectangle([123, 456], [7, 9]));
    assert_eq!(unit_phase([0, 0], words), [[PHASE_ONE, PHASE_ONE], [0, 0]]);
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(128))]

    #[test]
    fn phases_enclose_the_exact_centre(
        index in 0_usize..15,
        origin in prop::array::uniform2(any::<u64>()),
        span in prop::array::uniform2(1_u128..=TURN),
    ) {
        let modes = evaluated_modes();
        check_phases(modes[index % modes.len()], origin, span);
    }
}
