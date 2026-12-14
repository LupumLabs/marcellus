//! Radau residual coefficients and the signed height tolerance test.

pub(crate) const RADAU_INVERSE_NUMERATORS: [[i64; 2]; 2] = [[3, 1], [-9, 5]];
pub(crate) const RADAU_INVERSE_DENOMINATOR: i64 = 2;
pub(crate) const RADAU_WEIGHT_NUMERATORS: [i64; 2] = [3, 1];
pub(crate) const RADAU_WEIGHT_DENOMINATOR: i64 = 4;
pub(crate) const HEIGHT_TOLERANCE_FM: i64 = 100_000_000;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum GraphHeightToleranceDecision {
    WithinTolerance,
    ExceedsTolerance,
    Inconclusive,
    Invalid,
}

pub(crate) type Decision = GraphHeightToleranceDecision;

pub(crate) fn classify(lower_fm: i64, upper_fm: i64, tolerance_fm: i64) -> Decision {
    if lower_fm > upper_fm || tolerance_fm < 0 {
        return Decision::Invalid;
    }
    // A nonnegative i64 can always be negated.
    let negative_tolerance = -tolerance_fm;
    if lower_fm >= negative_tolerance && upper_fm <= tolerance_fm {
        Decision::WithinTolerance
    } else if lower_fm > tolerance_fm || upper_fm < negative_tolerance {
        Decision::ExceedsTolerance
    } else {
        Decision::Inconclusive
    }
}
