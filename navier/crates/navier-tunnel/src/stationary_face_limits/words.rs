use super::StationaryFaceLimitLabel;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum FacePolynomialSign {
    Negative,
    Zero,
    Positive,
}

#[derive(Clone, Copy)]
pub(super) enum FaceGermSide {
    Lower,
    Upper,
}

pub(super) fn leading_sign(c0: i128, c1: i128, c2: i128, c3: i128, c4: i128) -> FacePolynomialSign {
    let leading = if c0 != 0 {
        c0
    } else if c1 != 0 {
        c1
    } else if c2 != 0 {
        c2
    } else if c3 != 0 {
        c3
    } else {
        c4
    };
    if leading > 0 {
        FacePolynomialSign::Positive
    } else if leading < 0 {
        FacePolynomialSign::Negative
    } else {
        FacePolynomialSign::Zero
    }
}

pub(super) fn open_segment(
    side: FaceGermSide,
    duration: FacePolynomialSign,
    entry: FacePolynomialSign,
    exit: FacePolynomialSign,
) -> bool {
    matches!(
        (side, duration, entry, exit),
        (
            FaceGermSide::Lower,
            FacePolynomialSign::Positive,
            FacePolynomialSign::Negative,
            FacePolynomialSign::Negative | FacePolynomialSign::Zero
        ) | (
            FaceGermSide::Lower,
            FacePolynomialSign::Positive,
            FacePolynomialSign::Zero,
            FacePolynomialSign::Negative
        ) | (
            FaceGermSide::Upper,
            FacePolynomialSign::Positive,
            FacePolynomialSign::Positive,
            FacePolynomialSign::Positive | FacePolynomialSign::Zero
        ) | (
            FaceGermSide::Upper,
            FacePolynomialSign::Positive,
            FacePolynomialSign::Zero,
            FacePolynomialSign::Positive
        )
    )
}

pub(super) fn classify(
    clock: FacePolynomialSign,
    lower: FacePolynomialSign,
    upper: FacePolynomialSign,
) -> StationaryFaceLimitLabel {
    match (clock, lower, upper) {
        (FacePolynomialSign::Positive, _, _) => StationaryFaceLimitLabel::Deadline,
        (_, FacePolynomialSign::Negative, _) => StationaryFaceLimitLabel::Low,
        (_, _, FacePolynomialSign::Positive) => StationaryFaceLimitLabel::High,
        _ => StationaryFaceLimitLabel::Hit,
    }
}
