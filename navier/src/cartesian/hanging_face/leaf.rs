/// The sign forced by an enclosure of a normalized subface readout.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum HangingFaceFluxSign {
    Negative,
    Positive,
    ExactZero,
    Unresolved,
}

fn upper_numerator(
    coarse: i64,
    fine_lower: i64,
    fine_upper: i64,
    far_lower: i64,
    far_upper: i64,
) -> i128 {
    // The partial sums have magnitude at most 20 * 2^63.
    4 * coarse as i128 - 5 * fine_lower as i128 + 3 * fine_upper as i128 + 3 * far_lower as i128
        - 5 * far_upper as i128
}

pub(super) fn upper_numerator_range(
    coarse: (i64, i64),
    fine_lower: (i64, i64),
    fine_upper: (i64, i64),
    far_lower: (i64, i64),
    far_upper: (i64, i64),
) -> (i128, i128) {
    (
        upper_numerator(
            coarse.0,
            fine_lower.1,
            fine_upper.0,
            far_lower.0,
            far_upper.1,
        ),
        upper_numerator(
            coarse.1,
            fine_lower.0,
            fine_upper.1,
            far_lower.1,
            far_upper.0,
        ),
    )
}

pub(super) fn interval_sign(numerators: (i128, i128)) -> HangingFaceFluxSign {
    let (lo, hi) = numerators;
    if lo > 0 {
        HangingFaceFluxSign::Positive
    } else if hi < 0 {
        HangingFaceFluxSign::Negative
    } else if lo == 0 && hi == 0 {
        HangingFaceFluxSign::ExactZero
    } else {
        HangingFaceFluxSign::Unresolved
    }
}

pub(super) fn lower_numerator_range(
    coarse: (i64, i64),
    fine_lower: (i64, i64),
    fine_upper: (i64, i64),
    far_lower: (i64, i64),
    far_upper: (i64, i64),
) -> (i128, i128) {
    upper_numerator_range(coarse, fine_upper, fine_lower, far_upper, far_lower)
}
