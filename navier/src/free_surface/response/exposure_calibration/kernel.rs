//! Word-only score, directed threshold and acceptance of one calibration.
//!
//! Written for Aeneas capture: integer words, slices of score slices, plain
//! structs and enums, counted `while` loops without early exits, comparisons
//! only in branch conditions or behind named predicates, no floats. The roots
//! are `score`, `threshold` and `apply`; the record and borrowing layer of the
//! parent lies outside them.
//!
//! `threshold` is the directed count rule. Group `g` of `K` holds `N_g`
//! scores, `c_g(s)` of them at most `s`. Its mass at `s` is
//! `floor(c_g(s) 2^p / N_g)` under `Uniform`, and `2^p [x_g <= s]` for the
//! reduced score `x_g` (the record at the index, or the group maximum)
//! otherwise, which is the same rule on singleton groups. The requirement is
//! `R = ceil((K + 1)(d - n) 2^p / d)`. The threshold is the least word of the
//! whole word domain whose summed mass reaches `R`, found by bisection; it is
//! infinite, `None`, when the mass at `2^62 - 1`, at or above every admitted
//! score, is below `R`. The least such word is always an observed score.
//!
//! Ranges. Admission gives `p <= 62`, `d < 2^64`, `1 <= K <= 2^12`,
//! `1 <= N_g` and `sum_g N_g <= 2^16`, and scores below `2^62`. Each site
//! below names the bound that keeps it inside its type.

use super::*;
use crate::free_surface::response::EXPOSURE_COVARIANCE_WORD_LIMIT;

const LIMIT: i64 = EXPOSURE_COVARIANCE_WORD_LIMIT;
/// The largest admitted score word, `2^62 - 1`.
const TOP: u64 = (1 << 62) - 1;
/// Bisection steps: the word domain `[0, 2^62)` halves to one word.
const STEPS: u32 = 62;

fn admitted(word: i64) -> bool {
    -LIMIT < word && word < LIMIT
}

/// Whether a score or threshold word is below `2^62`.
fn admitted_word(word: u64) -> bool {
    word <= TOP
}

fn fewer(a: usize, b: usize) -> usize {
    if a < b { a } else { b }
}

/// Whether a tolerance satisfies `0 <= eps < 2^62`.
// `Range::contains` would be extracted as a library call.
#[allow(clippy::manual_range_contains)]
fn tolerated(eps: i64) -> bool {
    0 <= eps && eps < LIMIT
}

pub(super) fn admit_level(
    level: &ExposureCalibrationLevel,
) -> Result<(), ExposureCalibrationRefusal> {
    if level.denominator == 0 {
        return Err(ExposureCalibrationRefusal::ZeroDenominator);
    }
    if level.numerator >= level.denominator {
        return Err(ExposureCalibrationRefusal::Level);
    }
    Ok(())
}

pub(super) fn admit_base(base: [i64; 2]) -> Result<(), ExposureCalibrationRefusal> {
    if !admitted(base[0]) || !admitted(base[1]) {
        return Err(ExposureCalibrationRefusal::Range(
            ExposureCalibrationWord::Base,
        ));
    }
    if base[0] > base[1] {
        return Err(ExposureCalibrationRefusal::Malformed(
            ExposureCalibrationWord::Base,
        ));
    }
    Ok(())
}

/// The outward score `max(0, l - L, U - u)` of base `[l, u]` against
/// reference `[L, U]`, refused unless below `2^62`. Total on every `i128`
/// reference: no difference is formed before its sign and size are known.
pub(super) fn score(
    base: [i64; 2],
    reference: [i128; 2],
) -> Result<u64, ExposureCalibrationRefusal> {
    admit_base(base)?;
    if reference[0] > reference[1] {
        return Err(ExposureCalibrationRefusal::Malformed(
            ExposureCalibrationWord::Reference,
        ));
    }
    let lower = base[0] as i128;
    let upper = base[1] as i128;
    let limit = LIMIT as i128;
    // |l|, |u| < 2^62, so both bounds lie in (-2^63, 2^63).
    if reference[0] <= lower - limit || reference[1] >= upper + limit {
        return Err(ExposureCalibrationRefusal::Range(
            ExposureCalibrationWord::Score,
        ));
    }
    // Now l - 2^62 < L and U < u + 2^62: each difference formed is in (0, 2^62).
    let below = if reference[0] < lower {
        lower - reference[0]
    } else {
        0
    };
    let above = if reference[1] > upper {
        reference[1] - upper
    } else {
        0
    };
    let word = if below < above { above } else { below };
    Ok(word as u64)
}

/// Structure: `1 <= K <= 2^12`, no empty group, at most `2^16` scores.
fn admit_shape(groups: &[&[u64]]) -> Result<(), ExposureCalibrationRefusal> {
    let count = groups.len();
    if count == 0 {
        return Err(ExposureCalibrationRefusal::Empty);
    }
    if count > EXPOSURE_CALIBRATION_MAX_GROUPS {
        return Err(ExposureCalibrationRefusal::TooManyGroups);
    }
    // The first empty group, or `count` when none.
    let mut empty = count;
    let mut total: usize = 0;
    let mut index = 0;
    while index < count {
        let size = groups[index].len();
        if size == 0 && empty == count {
            empty = index;
        }
        // Each term is at most 2^16 + 1 and count <= 2^12, so total < 2^29.
        total += fewer(size, EXPOSURE_CALIBRATION_MAX_RECORDS + 1);
        index += 1;
    }
    if empty < count {
        return Err(ExposureCalibrationRefusal::EmptyGroup { group: empty });
    }
    if total > EXPOSURE_CALIBRATION_MAX_RECORDS {
        return Err(ExposureCalibrationRefusal::TooManyRecords);
    }
    Ok(())
}

/// Every score below `2^62`.
fn admit_scores(groups: &[&[u64]]) -> Result<(), ExposureCalibrationRefusal> {
    // Scores at or above 2^62; at most 2^16 after `admit_shape`.
    let mut outside: usize = 0;
    let mut group = 0;
    while group < groups.len() {
        let words = groups[group];
        let mut index = 0;
        while index < words.len() {
            if !admitted_word(words[index]) {
                outside += 1;
            }
            index += 1;
        }
        group += 1;
    }
    if outside > 0 {
        return Err(ExposureCalibrationRefusal::Range(
            ExposureCalibrationWord::Score,
        ));
    }
    Ok(())
}

/// Every group has a record at `position`.
fn admit_position(groups: &[&[u64]], position: usize) -> Result<(), ExposureCalibrationRefusal> {
    let count = groups.len();
    // The first short group, or `count` when none.
    let mut short = count;
    let mut index = 0;
    while index < count {
        if groups[index].len() <= position && short == count {
            short = index;
        }
        index += 1;
    }
    if short < count {
        return Err(ExposureCalibrationRefusal::ShortGroup { group: short });
    }
    Ok(())
}

/// `R = ceil((K + 1)(d - n) 2^p / d)`, as `ceil(A 2^p / d)` with
/// `A = (K + 1)(d - n) = w d + r`: `w 2^p + ceil(r 2^p / d)`, which equals
/// `(A 2^p + d - 1) / d` without forming `A 2^p`.
// `div_ceil` would be extracted as a library call; plain division is not.
#[allow(clippy::manual_div_ceil)]
pub(super) fn requirement(precision: u32, level: &ExposureCalibrationLevel, groups: usize) -> u128 {
    let denominator = level.denominator as u128;
    // K + 1 <= 2^12 + 1 and 1 <= d - n < 2^64, so A < 2^77.
    let total = (groups as u128 + 1) * (level.denominator - level.numerator) as u128;
    // d - n <= d, so w <= K + 1 and w 2^p < 2^75; r < d < 2^64.
    let whole = total / denominator;
    let rest = total % denominator;
    // r 2^p < 2^126 and d - 1 < 2^64, so the numerator is below 2^127.
    (whole << precision) + ((rest << precision) + (denominator - 1)) / denominator
}

/// Scores of `group` at most `word`; at most the group size.
fn count_at_most(group: &[u64], word: u64) -> usize {
    let mut count = 0;
    let mut index = 0;
    while index < group.len() {
        if group[index] <= word {
            count += 1;
        }
        index += 1;
    }
    count
}

/// The summed directed mass at `word`. Admitted inputs only: every group is
/// nonempty, holds the prescribed position, and `p <= 62`.
fn mass(precision: u32, selection: ExposureSelection, groups: &[&[u64]], word: u64) -> u128 {
    // p <= 62.
    let unit: u128 = 1 << precision;
    let mut total: u128 = 0;
    let mut index = 0;
    while index < groups.len() {
        let group = groups[index];
        let size = group.len();
        // Only the record at the position is read under `Prescribed`.
        let share = match selection {
            // c <= N <= 2^16, so c 2^p < 2^78 and the floor is at most 2^p.
            ExposureSelection::Uniform => {
                ((count_at_most(group, word) as u128) << precision) / size as u128
            }
            // position < N, by `admit_position`.
            ExposureSelection::Prescribed(position) => {
                if group[position] <= word {
                    unit
                } else {
                    0
                }
            }
            // The maximum is at most `word` iff every score is.
            ExposureSelection::Maximum => {
                if count_at_most(group, word) == size {
                    unit
                } else {
                    0
                }
            }
        };
        // Each share is at most 2^62 and K <= 2^12, so total <= 2^74.
        total += share;
        index += 1;
    }
    total
}

/// A threshold and the requirement it was found at.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Outcome {
    /// The threshold word, `None` when infinite.
    pub(super) threshold: Option<u64>,
    pub(super) requirement: u128,
}

/// Root of the calibration: admitted words, the requirement, then the least
/// word reaching it.
///
/// Refusals, in order: `p > 62`; `d = 0`; `n >= d`; no group; more than
/// `2^12` groups; the first empty group; more than `2^16` scores; a score at
/// or above `2^62`; under `Prescribed(j)`, the first group with `N_g <= j`.
pub(super) fn threshold(
    precision: u32,
    level: &ExposureCalibrationLevel,
    selection: ExposureSelection,
    groups: &[&[u64]],
) -> Result<Outcome, ExposureCalibrationRefusal> {
    if precision > EXPOSURE_CALIBRATION_PRECISION_BITS {
        return Err(ExposureCalibrationRefusal::Range(
            ExposureCalibrationWord::Precision,
        ));
    }
    admit_level(level)?;
    admit_shape(groups)?;
    admit_scores(groups)?;
    if let ExposureSelection::Prescribed(position) = selection {
        admit_position(groups, position)?;
    }
    let requirement = requirement(precision, level, groups.len());
    // Every score is at most TOP, so the mass at TOP is the largest.
    if mass(precision, selection, groups, TOP) < requirement {
        return Ok(Outcome {
            threshold: None,
            requirement,
        });
    }
    // Invariant: the mass at `high` reaches R, no word below `low` does, and
    // `high - low < 2^(62 - step)`. Each step at least halves the gap, and
    // `low = middle + 1` only when `middle < high`, so `low <= high` holds.
    let mut low: u64 = 0;
    let mut high: u64 = TOP;
    let mut step = 0;
    while step < STEPS {
        // low <= middle <= high <= TOP.
        let middle = low + (high - low) / 2;
        if mass(precision, selection, groups, middle) >= requirement {
            high = middle;
        } else {
            low = middle + 1;
        }
        step += 1;
    }
    // After 62 steps `low = high`: the least word whose mass reaches R.
    Ok(Outcome {
        threshold: Some(high),
        requirement,
    })
}

/// A calibrated interval, absent for an infinite threshold, and its verdict.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Applied {
    pub(super) interval: Option<[i128; 2]>,
    pub(super) verdict: ExposureCalibratedVerdict,
}

/// Root of the acceptance: `[l - q, u + q]` and Accept iff `-eps <= l - q`
/// and `u + q <= eps`. An infinite threshold, `None`, never accepts.
pub(super) fn apply(
    base: [i64; 2],
    tolerance: i64,
    threshold: Option<u64>,
) -> Result<Applied, ExposureCalibrationRefusal> {
    admit_base(base)?;
    if !tolerated(tolerance) {
        return Err(ExposureCalibrationRefusal::Range(
            ExposureCalibrationWord::Tolerance,
        ));
    }
    match threshold {
        None => Ok(Applied {
            interval: None,
            verdict: ExposureCalibratedVerdict::Unresolved,
        }),
        Some(word) => {
            if !admitted_word(word) {
                return Err(ExposureCalibrationRefusal::Range(
                    ExposureCalibrationWord::Threshold,
                ));
            }
            // |l|, |u|, q < 2^62, so both ends lie in (-2^63, 2^63).
            let lower = base[0] as i128 - word as i128;
            let upper = base[1] as i128 + word as i128;
            let eps = tolerance as i128;
            let verdict = if -eps <= lower && upper <= eps {
                ExposureCalibratedVerdict::Accept
            } else {
                ExposureCalibratedVerdict::Unresolved
            };
            Ok(Applied {
                interval: Some([lower, upper]),
                verdict,
            })
        }
    }
}
