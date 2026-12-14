//! Centre phases of the rectangle from the Q48 evaluator.
//!
//! The rectangle is the centred window `[c - w, c + w]` per axis, `w` half
//! the span. The evaluator reads the centre word `c'`: origin plus
//! `floor(span / 2)` modulo one turn, which drops at most half a Q64 unit.
//! For wavevectors with `|k0| + |k1| <= 16` that drop moves cosine and sine
//! by at most `2^-48` (Lean `centre_pad`), which every phase below pads.

use super::outward::{Interval, ceil_div, floor_div, larger, smaller};
use crate::free_surface::phase::{self, Q48Interval, TurnCoordinate};
use crate::free_surface::response::exposure_covariance::{EXPOSURE_TURN_Q64, ExposureRectangle};

pub(super) const PHASE_BITS: u32 = 48;
pub(super) const PHASE_ONE: i128 = 1 << PHASE_BITS;
/// `ROOT_LO / 2^48 < sqrt 2 < (ROOT_LO + 1) / 2^48` (`sqrt_two_q48_bounds`).
pub(super) const ROOT_LO: i128 = 398_065_729_532_860;
/// Largest admitted `|k0| + |k1|` of an evaluated wavevector.
pub(super) const MAX_WAVE_NORM: i32 = 16;
/// `sqrt 2 * 2^-48` in units of `2^-48`, rounded up: the pad of a `sqrt 2`
/// scaled phase.
const SCALED_PAD: i128 = 2;

// Checked at compile time only: the extraction does not carry it, so the
// Lean side re-proves it.
const _: () = assert!(
    ROOT_LO * ROOT_LO < 2 * PHASE_ONE * PHASE_ONE
        && 2 * PHASE_ONE * PHASE_ONE < (ROOT_LO + 1) * (ROOT_LO + 1)
);

/// Centre words with the half unit dropped. A span is in `[1, 2^64]`, so
/// `floor(span / 2) <= 2^63` and the sum is reduced modulo one turn.
pub(super) fn centre(rectangle: &ExposureRectangle) -> [TurnCoordinate; 2] {
    let mut words = [0_u64; 2];
    let mut axis = 0;
    while axis < 2 {
        let origin = rectangle.origin[axis].word() as u128;
        let half = rectangle.span_q64[axis] >> 1;
        words[axis] = ((origin + half) % EXPOSURE_TURN_Q64) as u64;
        axis += 1;
    }
    [
        TurnCoordinate::from_word(words[0]),
        TurnCoordinate::from_word(words[1]),
    ]
}

/// `n / sqrt 2` at Q48 in the named direction, `|n| < 2^63`: the divisor is
/// `ROOT_LO` or `ROOT_LO + 1`, whichever rounds the quotient that way.
fn directed(n: i128, upper: bool) -> i128 {
    let divisor = if (n >= 0) == upper {
        ROOT_LO
    } else {
        ROOT_LO + 1
    };
    if upper {
        ceil_div(n * PHASE_ONE, divisor)
    } else {
        floor_div(n * PHASE_ONE, divisor)
    }
}

/// An evaluator enclosure of `sqrt 2 x` divided by `sqrt 2` outward, one
/// unit wider for the centre pad, then cut at `[-1, 1]`. The same arithmetic
/// as the captured Stokes3 `row::normalized` (`normalized_encloses`).
pub(super) fn normalized(x: Q48Interval) -> Interval {
    let lower = directed(i128::from(x.lower_q48()), false) - 1;
    let upper = directed(i128::from(x.upper_q48()), true) + 1;
    [larger(lower, -PHASE_ONE), smaller(upper, PHASE_ONE)]
}

/// `[cos, sin]` of `2 pi k . c` at the exact centre `c`, Q48. The zero mode
/// is exact.
pub(super) fn unit_phase(mode: [i32; 2], centre: [TurnCoordinate; 2]) -> [Interval; 2] {
    if mode[0] == 0 && mode[1] == 0 {
        [[PHASE_ONE, PHASE_ONE], [0, 0]]
    } else {
        let pair = phase::evaluate(mode, centre);
        [normalized(pair.cosine()), normalized(pair.sine())]
    }
}

fn padded(x: Q48Interval) -> Interval {
    [
        i128::from(x.lower_q48()) - SCALED_PAD,
        i128::from(x.upper_q48()) + SCALED_PAD,
    ]
}

/// `sqrt 2 [cos, sin]` of `2 pi k . c` at the exact centre, Q48: the
/// evaluator's own scale, padded by two units.
pub(super) fn scaled_phase(mode: [i32; 2], centre: [TurnCoordinate; 2]) -> [Interval; 2] {
    let pair = phase::evaluate(mode, centre);
    [padded(pair.cosine()), padded(pair.sine())]
}
