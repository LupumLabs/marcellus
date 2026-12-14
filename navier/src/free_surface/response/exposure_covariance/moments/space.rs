//! Mask-free space tables of one rectangle.
//!
//! Basis index `b = 2 i + p` names mode `i` and phase `p` (0 cosine, 1 sine
//! coefficient). Its unit slope shape is `phi_b = sqrt 2 (rotate e_p) .
//! (cos, sin)(2 pi WAVES[i] . x)`: `-sqrt 2 sin` for `p = 0`, `sqrt 2 cos`
//! for `p = 1`. The factor `k0 (d . WAVES[i])` belongs to the amplitude, so
//! no direction or catalogue weight enters here. On the centred rectangle,
//! with `D = k_i - k_j`, `S = k_i + k_j` and window factors `w`:
//!
//! * `mean[b]` is `w(k_i) phi_b(c)` (Lean `spaceMean` without its
//!   direction factor), from the evaluator's `sqrt 2` scale;
//! * `pair[a][b]` is the window mean of `phi_a phi_b`, `w(D) wave(D,
//!   diffPair) + w(S) wave(S, sumPair)` of the rotated unit vectors (Lean
//!   `pairMoment` without its direction factors), from normalized phases.
//!
//! Every entry is one outward product of a Q62 window factor and a Q48
//! phase, shifted back to Q48, so `|mean| <= sqrt 2` and `|pair| <= 2` up to
//! rounding. `pair` is symmetric by construction.

use super::centre::{MAX_WAVE_NORM, centre, scaled_phase, unit_phase};
use super::outward::{Interval, product_words, scaled, sum};
use super::sinc::{MAX_MULTIPLE, SINC_BITS, window};
use crate::free_surface::phase::TurnCoordinate;
use crate::free_surface::response::exposure_covariance::ExposureRectangle;
use crate::free_surface::response::{MODES, WAVES};

/// Basis functions: two real phases per catalogue mode.
pub(super) const BASIS: usize = 2 * MODES;

// Every evaluated wavevector, a wave or the sum or difference of two, is
// inside the centre pad and the admitted sinc multiples. Checked at compile
// time only: the extraction does not carry it, so the Lean side re-proves it.
const _: () = {
    let mut i = 0;
    while i < MODES {
        let mut j = 0;
        while j < MODES {
            let mut sign = -1;
            while sign <= 1 {
                let x = WAVES[i][0] + sign * WAVES[j][0];
                let y = WAVES[i][1] + sign * WAVES[j][1];
                assert!(x.abs() + y.abs() <= MAX_WAVE_NORM);
                assert!(x.unsigned_abs() <= MAX_MULTIPLE && y.unsigned_abs() <= MAX_MULTIPLE);
                sign += 1;
            }
            j += 1;
        }
        i += 1;
    }
};

/// `rotate e_p = (e_p[1], -e_p[0])` for the two unit phase vectors.
const ROTATED: [[i128; 2]; 2] = [[0, -1], [1, 0]];

/// Window means at Q48 of the unit slope shapes and of their products.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct SpaceTables {
    pub(super) mean: [Interval; BASIS],
    pub(super) pair: [[Interval; BASIS]; BASIS],
}

/// `w(k) (cos, sin)(2 pi k . c)` at Q48: Q62 times Q48, below `2^110`.
fn weighted(mode: [i32; 2], span: [u128; 2], words: [TurnCoordinate; 2]) -> [Interval; 2] {
    let factor = window(mode, span);
    let phase = unit_phase(mode, words);
    [
        product_words(factor, phase[0], SINC_BITS),
        product_words(factor, phase[1], SINC_BITS),
    ]
}

/// One pair entry from the weighted difference and sum phases. The
/// `diffPair` and `sumPair` coefficients of rotated unit vectors lie in
/// `{-1, 0, 1}`.
fn pair_entry(
    first: usize,
    second: usize,
    difference: [Interval; 2],
    total: [Interval; 2],
) -> Interval {
    let a = ROTATED[first];
    let b = ROTATED[second];
    let minus = [a[0] * b[0] + a[1] * b[1], a[1] * b[0] - a[0] * b[1]];
    let plus = [a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0]];
    sum(
        sum(
            scaled(difference[0], minus[0]),
            scaled(difference[1], minus[1]),
        ),
        sum(scaled(total[0], plus[0]), scaled(total[1], plus[1])),
    )
}

pub(super) fn space_tables(rectangle: &ExposureRectangle) -> SpaceTables {
    let words = centre(rectangle);
    let span = rectangle.span_q64;
    let mut tables = SpaceTables {
        mean: [[0; 2]; BASIS],
        pair: [[[0; 2]; BASIS]; BASIS],
    };
    let mut i = 0;
    while i < MODES {
        let factor = window(WAVES[i], span);
        let phase = scaled_phase(WAVES[i], words);
        let cosine = product_words(factor, phase[0], SINC_BITS);
        let sine = product_words(factor, phase[1], SINC_BITS);
        tables.mean[2 * i] = scaled(sine, -1);
        tables.mean[2 * i + 1] = cosine;
        let mut j = i;
        while j < MODES {
            let difference = [WAVES[i][0] - WAVES[j][0], WAVES[i][1] - WAVES[j][1]];
            let total = [WAVES[i][0] + WAVES[j][0], WAVES[i][1] + WAVES[j][1]];
            let minus = weighted(difference, span, words);
            let plus = weighted(total, span, words);
            let mut p = 0;
            while p < 2 {
                // On the diagonal block only `q >= p`; the mirror fills the rest.
                let mut q = if i == j { p } else { 0 };
                while q < 2 {
                    let entry = pair_entry(p, q, minus, plus);
                    tables.pair[2 * i + p][2 * j + q] = entry;
                    tables.pair[2 * j + q][2 * i + p] = entry;
                    q += 1;
                }
                p += 1;
            }
            j += 1;
        }
        i += 1;
    }
    tables
}
