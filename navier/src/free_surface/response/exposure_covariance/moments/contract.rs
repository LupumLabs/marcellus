//! Contraction of the mask-free tables under the mask, and the root of the
//! producer kernel.
//!
//! With `R` the basis of retained modes and `O` its complement (Lean
//! `retained`, `dropped`):
//!
//! * `E r = sum_(b in R) space.mean[b] time.mean[b]`, `E s` over `O`
//!   (`means_contraction`);
//! * `E[r s] = sum_(a in R, b in O) space.pair[a][b] time.pair[a][b]`,
//!   `E[s^2]` over `O x O`, `E[r^2]` over `R x R` (`cross_contraction`,
//!   `square_contraction`, `retainedSquare_contraction`).
//!
//! The mask enters only here. Time entries are cut outward from Q62 to Q48,
//! each product of two Q48 words is cut outward to Q62 and summed there, and
//! the sums are floored and ceiled to `2^-q`. The retained-variance bound is
//! `v_hi = E[r^2]_hi - min (E r)^2` over the `E r` enclosure, at `2^-q` and
//! rounded up; it is at least the variance whenever the enclosures hold, and
//! is cut at zero, which then changes nothing. Only `v_hi`, not `E[r^2]`,
//! must fit a word.

use super::ExposureMomentRefusal;
use super::outward::{Interval, ceil_shift, floor_shift, larger, outward, product_words, sum};
use super::space::{BASIS, SpaceTables, space_tables};
use super::time::{TIME_BITS, TimeTables, time_tables};
use crate::free_surface::response::MODES;
use crate::free_surface::response::exposure_covariance::{
    EXPOSURE_COVARIANCE_MAX_FRACTIONAL_BITS, EXPOSURE_COVARIANCE_WORD_LIMIT, ExposureIdentity,
    ExposureWord, MomentEvidence,
};

/// Grid of the factors of every contracted product.
const FACTOR_BITS: u32 = 48;
const LIMIT: i128 = EXPOSURE_COVARIANCE_WORD_LIMIT as i128;

/// The moment words over `2^fractional_bits`, each `|w| < 2^62`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct MomentWords {
    pub(super) fractional_bits: u32,
    pub(super) retained_mean: [i64; 2],
    pub(super) omitted_mean: [i64; 2],
    pub(super) cross: [i64; 2],
    pub(super) omitted_square: [i64; 2],
    pub(super) retained_variance: i64,
}

/// The four sums of products and `E[r^2]`, at Q62.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Sums {
    pub(super) retained_mean: Interval,
    pub(super) omitted_mean: Interval,
    pub(super) cross: Interval,
    pub(super) omitted_square: Interval,
    pub(super) retained_square: Interval,
}

/// Bounds: `|space.mean| < 2^48.6`, `|space.pair| < 2^49.1`; time means
/// below `2^13.8` and time pairs below `2^27.6`, so at Q48 below `2^61.8`
/// and `2^75.6`. Each product stays below `2^124.7`, each Q62 term below
/// `2^90.7`, and 36 terms below `2^96`. Every sum is ordered, whatever the
/// tables: each term is the outward hull of the four endpoint products, and
/// endpoint sums keep the order.
pub(super) fn sums(space: &SpaceTables, time: &TimeTables, retained: [bool; MODES]) -> Sums {
    let shift = TIME_BITS - FACTOR_BITS;
    let product_shift = 2 * FACTOR_BITS - TIME_BITS;
    let mut out = Sums {
        retained_mean: [0, 0],
        omitted_mean: [0, 0],
        cross: [0, 0],
        omitted_square: [0, 0],
        retained_square: [0, 0],
    };
    let mut a = 0;
    while a < BASIS {
        let mean = product_words(space.mean[a], outward(time.mean[a], shift), product_shift);
        if retained[a / 2] {
            out.retained_mean = sum(out.retained_mean, mean);
        } else {
            out.omitted_mean = sum(out.omitted_mean, mean);
        }
        let mut b = 0;
        while b < BASIS {
            let term = product_words(
                space.pair[a][b],
                outward(time.pair[a][b], shift),
                product_shift,
            );
            if retained[a / 2] && retained[b / 2] {
                out.retained_square = sum(out.retained_square, term);
            } else if retained[a / 2] {
                out.cross = sum(out.cross, term);
            } else if !retained[b / 2] {
                out.omitted_square = sum(out.omitted_square, term);
            }
            b += 1;
        }
        a += 1;
    }
    out
}

/// `x` at `2^-q` outward, refused as `name` unless both words are admitted.
/// An ordered `x` stays ordered, since the floor of its lower end is at most
/// the ceiling of its upper one, so the outer ends bound both words.
fn word(x: Interval, q: u32, name: ExposureWord) -> Result<[i64; 2], ExposureMomentRefusal> {
    let rounded = outward(x, TIME_BITS - q);
    if -LIMIT < rounded[0] && rounded[1] < LIMIT {
        Ok([rounded[0] as i64, rounded[1] as i64])
    } else {
        Err(ExposureMomentRefusal::Range(name))
    }
}

/// The moment words at `2^-q`, `q <= 62`. Range refusals in output order.
/// `E[r^2]` itself is no word: only `v_hi` must be in range, so a nearly
/// constant retained slope with a large mean keeps its witness.
pub(super) fn words(sums: &Sums, q: u32) -> Result<MomentWords, ExposureMomentRefusal> {
    let retained_mean = word(sums.retained_mean, q, ExposureWord::RetainedMean)?;
    let omitted_mean = word(sums.omitted_mean, q, ExposureWord::OmittedMean)?;
    let cross = word(sums.cross, q, ExposureWord::Cross)?;
    let omitted_square = word(sums.omitted_square, q, ExposureWord::OmittedSquare)?;
    // E[r^2]_hi at 2^-q: below 2^96, since the Q62 sums are.
    let square = ceil_shift(sums.retained_square[1], TIME_BITS - q);
    // The square of the endpoint nearest zero, or zero inside: below 2^124.
    let mean = [i128::from(retained_mean[0]), i128::from(retained_mean[1])];
    let nearest = if mean[0] > 0 {
        mean[0]
    } else if mean[1] < 0 {
        mean[1]
    } else {
        0
    };
    let variance = larger(square - floor_shift(nearest * nearest, q), 0);
    if variance >= LIMIT {
        return Err(ExposureMomentRefusal::Range(ExposureWord::RetainedVariance));
    }
    Ok(MomentWords {
        fractional_bits: q,
        retained_mean,
        omitted_mean,
        cross,
        omitted_square,
        retained_variance: variance as i64,
    })
}

/// Root of the producer kernel: identity words and `q` to moment words.
/// Refusals, in order: `q`, then the time tables', then the output ranges.
pub(super) fn produce(
    identity: &ExposureIdentity,
    q: u32,
) -> Result<MomentWords, ExposureMomentRefusal> {
    if q > EXPOSURE_COVARIANCE_MAX_FRACTIONAL_BITS {
        return Err(ExposureMomentRefusal::FractionalBits);
    }
    let time = time_tables(identity)?;
    let space = space_tables(&identity.rectangle);
    words(&sums(&space, &time, identity.mask.retained()), q)
}

/// The `Moments` evidence of `produce`, built without re-admission because
/// every word `produce` returns passes `admit_moments`: `q <= 62` is checked
/// first; `sums` orders every interval, `word` keeps the order and checks
/// both ends below `2^62`; `words` cuts `v_hi` at zero and checks it below
/// `2^62`. `decide` admits evidence again before using it.
pub(super) fn evidence(
    identity: &ExposureIdentity,
    q: u32,
) -> Result<MomentEvidence, ExposureMomentRefusal> {
    let words = produce(identity, q)?;
    Ok(MomentEvidence {
        fractional_bits: words.fractional_bits,
        retained_mean: words.retained_mean,
        omitted_mean: words.omitted_mean,
        cross: words.cross,
        omitted_square: words.omitted_square,
        retained_variance_upper: Some(words.retained_variance),
    })
}
