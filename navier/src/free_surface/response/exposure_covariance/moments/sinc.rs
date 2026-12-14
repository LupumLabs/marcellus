//! Integer enclosures of `sinc(pi m s / 2^64)` and of window factors.
//!
//! On an axis of `s` Q64 turns the window mean of `e^(2 pi i k x)` is the
//! centre value times `sinc(pi k s / 2^64)` (Lean `cosWindow_center`). With
//! `A = pi m s / 2^64`, `m = |k| <= 16` and `1 <= s <= 2^64`, `A <= 16 pi`:
//!
//! * `m = 0` gives one and an integer `m s / 2^64` gives zero, exactly.
//! * Taylor branch, when the Q62 upper bound of `A` is at most `1/2`: the
//!   nine-term polynomial of `sinc_taylor_encloses` at the upper and lower
//!   argument bounds, each term rounded in the direction its sign needs, and
//!   one unit for the remainder `A^17 / 17! < 2^-65`.
//! * Quotient branch otherwise: the normalized evaluator sine at the turn
//!   `m s / 2^65` over the Q48 bracket of `A`, one floor and one ceiling
//!   division (`sinc_quotient_words`), no reciprocal.
//!
//! `pi` enters only as `PI_LO / 2^48 < pi < (PI_LO + 1) / 2^48`.

use super::centre::normalized;
use super::outward::{
    Interval, ceil_div, ceil_shift, clamp, floor_div, floor_shift, product_words,
};
use crate::free_surface::phase::{self, TurnCoordinate};

pub(super) const SINC_BITS: u32 = 62;
pub(super) const SINC_ONE: i128 = 1 << SINC_BITS;
/// `floor(pi 2^48)` (`pi_q48_bounds`).
pub(super) const PI_LO: i128 = 884_279_719_003_555;
/// Largest admitted multiple `m`.
pub(super) const MAX_MULTIPLE: u32 = 16;
const TURN: u128 = 1 << 64;
/// Upper argument bound of the Taylor branch, `1/2` at Q62.
const TAYLOR_LIMIT: i128 = 1 << (SINC_BITS - 1);
/// `(2j)(2j + 1)` for `j = 1..=8`: the recurrence of `A^(2j) / (2j + 1)!`.
const DENOMINATORS: [i128; 8] = [6, 20, 42, 72, 110, 156, 210, 272];

/// Outward `A 2^bits` for `A = pi p / 2^64`, `p = m s <= 2^68`, `bits <= 64`.
/// `PI_LO p < 2^118`.
pub(super) fn argument(multiple_span: i128, bits: u32) -> Interval {
    let shift = 112 - bits;
    [
        floor_shift(PI_LO * multiple_span, shift),
        ceil_shift((PI_LO + 1) * multiple_span, shift),
    ]
}

/// `[sum of lower terms, sum of upper terms]` of `sincPolyQ z` at Q62 for a
/// word `0 <= z <= 2^61`: each term below and above its exact value, odd
/// terms subtracted. `z^2 <= 2^122`, terms stay below `2^62`, so each
/// product is below `2^122`.
fn polynomial(z: i128) -> Interval {
    let square = [floor_shift(z * z, SINC_BITS), ceil_shift(z * z, SINC_BITS)];
    let mut low = SINC_ONE;
    let mut high = SINC_ONE;
    let mut total = [SINC_ONE, SINC_ONE];
    let mut index = 0;
    while index < 8 {
        // Nonnegative operands: `/` is the floor.
        low = floor_shift(low * square[0], SINC_BITS) / DENOMINATORS[index];
        high = ceil_div(ceil_shift(high * square[1], SINC_BITS), DENOMINATORS[index]);
        if index % 2 == 0 {
            total = [total[0] - high, total[1] - low];
        } else {
            total = [total[0] + low, total[1] + high];
        }
        index += 1;
    }
    total
}

/// `sinc_taylor_encloses` at `0 <= lo <= A <= hi <= 1/2`: the lower end at
/// `hi`, the upper at `lo`, one unit each for the remainder.
fn taylor(bracket: Interval) -> Interval {
    let lower = polynomial(bracket[1])[0] - 1;
    let upper = polynomial(bracket[0])[1] + 1;
    clamp([lower, upper], SINC_ONE)
}

/// `sin A / A` for `A > 0.49`: the sine at the turn `p / 2^65`, read at the
/// word `floor(p / 2)` modulo one turn (the dropped half unit is inside the
/// normalization pad), over the Q48 bracket of `A`.
fn quotient(multiple_span: i128) -> Interval {
    let word = ((multiple_span as u128 >> 1) % TURN) as u64;
    let pair = phase::evaluate(
        [1, 0],
        [
            TurnCoordinate::from_word(word),
            TurnCoordinate::from_word(0),
        ],
    );
    let sine = normalized(pair.sine());
    // A > 0.49, so divisor[0] > 2^46; |sine| <= 2^48, numerators below 2^110.
    let divisor = argument(multiple_span, 48);
    let numerator = [sine[0] * SINC_ONE, sine[1] * SINC_ONE];
    let lower = if numerator[0] >= 0 {
        floor_div(numerator[0], divisor[1])
    } else {
        floor_div(numerator[0], divisor[0])
    };
    let upper = if numerator[1] >= 0 {
        ceil_div(numerator[1], divisor[0])
    } else {
        ceil_div(numerator[1], divisor[1])
    };
    clamp([lower, upper], SINC_ONE)
}

/// `sinc(pi m s / 2^64)` at Q62 for `m <= 16` and `1 <= s <= 2^64`.
pub(super) fn sinc(multiple: u32, span: u128) -> Interval {
    let multiple_span = multiple as u128 * span;
    if multiple == 0 {
        [SINC_ONE, SINC_ONE]
    } else if multiple_span & (TURN - 1) == 0 {
        // sin(pi n) = 0 at a nonzero integer n = m s / 2^64.
        [0, 0]
    } else {
        let bracket = argument(multiple_span as i128, SINC_BITS);
        if bracket[1] <= TAYLOR_LIMIT {
            taylor(bracket)
        } else {
            quotient(multiple_span as i128)
        }
    }
}

fn magnitude(component: i32) -> u32 {
    if component < 0 {
        (-component) as u32
    } else {
        component as u32
    }
}

/// `sinc(pi k0 s0 / 2^64) sinc(pi k1 s1 / 2^64)` at Q62 for `|k_a| <= 16`
/// (Lean `windowFactor_turn`): one outward product of two Q62 words.
pub(super) fn window(mode: [i32; 2], span: [u128; 2]) -> Interval {
    let first = sinc(magnitude(mode[0]), span[0]);
    let second = sinc(magnitude(mode[1]), span[1]);
    clamp(product_words(first, second, SINC_BITS), SINC_ONE)
}
