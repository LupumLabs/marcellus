//! Exact replay controls for the two-bath joint covariance receipt.

use std::num::{NonZeroU16, NonZeroU32};

use crate::replay::circuit::{
    Bath, TwoBathCovarianceError, TwoBathExteriorForm, TwoBathFrame, TwoBathHotGram,
    TwoBathVariances,
};

// [[s I, d I], [d R0, -s R0]] with s = 3/5, d = 4/5 and R0 a 3-4-5 rotation.
const REFERENCE: [[i32; 4]; 4] = [
    [15, 0, 12, 16],
    [0, 15, -16, 12],
    [20, 0, -9, -12],
    [0, 20, 12, -9],
];

fn variances(cold: u16, hot: u16, denominator: u16) -> TwoBathVariances {
    TwoBathVariances {
        cold,
        hot,
        denominator: NonZeroU16::new(denominator).unwrap(),
    }
}

fn hot_gram(first: u32, cross: i32, second: u32, denominator: u32) -> TwoBathHotGram {
    TwoBathHotGram {
        first,
        cross,
        second,
        denominator: NonZeroU32::new(denominator).unwrap(),
    }
}

fn assert_form(form: TwoBathExteriorForm, numerators: [i128; 3], denominator: u128) {
    assert_eq!(form.numerators(), numerators);
    assert_eq!(form.denominator(), denominator);
}

#[test]
fn equal_marginals_can_hide_an_inadmissible_cross_covariance() {
    let scale = NonZeroU32::new(25).unwrap();
    let frame = TwoBathFrame::register(REFERENCE, scale).unwrap();
    let variances = variances(1, 4, 1);
    let good = hot_gram(1, 1, 1, 2);
    let witness = frame.certify(variances, good).unwrap();
    assert!(std::ptr::eq(witness.frame(), &frame));
    assert_eq!(witness.frame().columns(), &REFERENCE);
    assert_eq!(witness.frame().denominator(), scale);
    assert_eq!(witness.variances(), variances);
    assert_eq!(witness.hot_gram(), good);
    assert!(!witness.has_real_rational_completion());
    assert_form(witness.exterior_gram(Bath::Cold), [400, -400, 400], 1250);
    assert_form(witness.exterior_gram(Bath::Hot), [400, 400, 400], 1250);
    // Exterior emission scales W = (5/2, 3/2, 5/2) by 16/25.
    assert_form(witness.covariance(), [2000, 1200, 2000], 1250);

    // W = (5/2, 1/2, 5/2) has the same marginals and gives this full-rank Gram.
    assert_eq!(
        frame.certify(variances, hot_gram(3, 1, 3, 6)).unwrap_err(),
        TwoBathCovarianceError::InvalidHotGram
    );
}

#[test]
fn cross_covariance_keeps_the_registered_polarity() {
    let frame = TwoBathFrame::register(REFERENCE, NonZeroU32::new(25).unwrap()).unwrap();
    let receipt = frame
        .certify(variances(1, 4, 1), hot_gram(1, -1, 1, 2))
        .unwrap();
    assert_form(receipt.exterior_gram(Bath::Cold), [400, 400, 400], 1250);
    assert_form(receipt.exterior_gram(Bath::Hot), [400, -400, 400], 1250);
    assert_form(receipt.covariance(), [2000, -1200, 2000], 1250);
    assert!(!receipt.has_real_rational_completion());
}

#[test]
fn anisotropic_emission_uses_the_full_block_and_ordered_bath_variances() {
    // Two different plane rotations, followed by an exterior row rotation.
    // The emission block has unequal singular values and four nonzero entries.
    let frame = TwoBathFrame::register(
        [
            [117, 156, 260, 0],
            [-100, 75, 0, -300],
            [156, 208, -195, 0],
            [240, -180, 0, -125],
        ],
        NonZeroU32::new(325).unwrap(),
    )
    .unwrap();
    let receipt = frame
        .certify(variances(2, 11, 3), hot_gram(9, 12, 16, 25))
        .unwrap();
    assert!(receipt.has_real_rational_completion());
    let gram_scale = 325_u128.pow(2) * 25;
    // Projecting the cold (4,-3)/5 and hot (3,4)/5 directions gives
    // exterior numerators (-96,1372) and (1428,-96), respectively.
    assert_form(
        receipt.exterior_gram(Bath::Cold),
        [9_216, -131_712, 1_882_384],
        gram_scale,
    );
    assert_form(
        receipt.exterior_gram(Bath::Hot),
        [2_039_184, -137_088, 9_216],
        gram_scale,
    );
    assert_form(
        receipt.covariance(),
        [22_449_456, -1_771_392, 3_866_144],
        gram_scale * 3,
    );

    for (cold, hot) in [(11, 2), (2, 2)] {
        assert_eq!(
            frame
                .certify(variances(cold, hot, 3), receipt.hot_gram())
                .unwrap_err(),
            TwoBathCovarianceError::VarianceOrder { cold, hot }
        );
    }
}

#[test]
fn registration_requires_both_orthogonality_and_invertible_emission() {
    let denominator = NonZeroU32::new(25).unwrap();
    let mut invalid = REFERENCE;
    invalid[0][0] += 1;
    assert_eq!(
        TwoBathFrame::register(invalid, denominator).unwrap_err(),
        TwoBathCovarianceError::FrameColumnDotMismatch { left: 0, right: 0 }
    );
    invalid = REFERENCE;
    invalid[1] = invalid[0];
    assert_eq!(
        TwoBathFrame::register(invalid, denominator).unwrap_err(),
        TwoBathCovarianceError::FrameColumnDotMismatch { left: 0, right: 1 }
    );
    let rank_one_emission = [[0, 0, 1, 0], [0, 1, 0, 0], [1, 0, 0, 0], [0, 0, 0, 1]];
    assert_eq!(
        TwoBathFrame::register(rank_one_emission, NonZeroU32::MIN).unwrap_err(),
        TwoBathCovarianceError::SingularEmission
    );
}

#[test]
fn zero_pivot_and_maximal_square_proposal_replay_at_large_scales() {
    let m = i32::MAX;
    let scale = u32::MAX - 1;
    let frame = TwoBathFrame::register(
        [[m, m, m, m], [m, -m, m, -m], [m, m, -m, -m], [m, -m, -m, m]],
        NonZeroU32::new(scale).unwrap(),
    )
    .unwrap();
    let projector_scale = u32::MAX;
    let value = i128::from(m).pow(2) * i128::from(projector_scale);
    let gram_scale = u128::from(scale).pow(2) * u128::from(projector_scale);
    let max_variance = i128::from(u16::MAX);
    let covariance_scale = gram_scale * u128::from(u16::MAX);
    for (projector, cross) in [
        (hot_gram(0, 0, projector_scale, projector_scale), -value),
        (hot_gram(projector_scale, 0, 0, projector_scale), value),
    ] {
        let receipt = frame
            .certify(variances(0, u16::MAX, u16::MAX), projector)
            .unwrap();
        assert!(receipt.has_real_rational_completion());
        assert_form(
            receipt.exterior_gram(Bath::Cold),
            [value, -cross, value],
            gram_scale,
        );
        assert_form(
            receipt.exterior_gram(Bath::Hot),
            [value, cross, value],
            gram_scale,
        );
        assert_form(
            receipt.covariance(),
            [
                value * max_variance,
                cross * max_variance,
                value * max_variance,
            ],
            covariance_scale,
        );
    }
}

#[test]
fn malformed_gram_checks_widen_before_testing_trace_and_determinant() {
    let frame = TwoBathFrame::register(REFERENCE, NonZeroU32::new(25).unwrap()).unwrap();
    for bad in [
        hot_gram(u32::MAX, 0, u32::MAX, u32::MAX),
        hot_gram(1 << 31, i32::MIN, i32::MAX as u32, u32::MAX),
    ] {
        assert_eq!(
            frame.certify(variances(1, 4, 1), bad).unwrap_err(),
            TwoBathCovarianceError::InvalidHotGram
        );
    }
}
