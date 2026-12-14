//! Public replay of receipt-bound curl budgets on exact Whitney meshes.

use std::num::{NonZeroU32, NonZeroU64};

use max::{
    EllipsoidCurlCheck, EllipsoidCurlDimension, EllipsoidCurlError, EllipsoidCurlInput,
    EllipsoidCurlMetric, EllipsoidCurlPair, EllipsoidCurlSupport, EllipsoidCurlTable,
    EllipsoidCurlUpper, EllipsoidParameterMetric, FrozenWorkCoordinates, FrozenWorkError,
    FrozenWorkGram, FrozenWorkSource, RationalChunk, RationalValue, ReceiptEllipsoidCurlSystem,
    SquaredCurlBudget,
};

#[path = "fixtures/ellipsoid_curl.rs"]
mod fixture;

use fixture::*;

const fn chunk(numerators: &[i64], denominator: u64) -> RationalChunk<'_> {
    RationalChunk {
        numerators,
        denominator: NonZeroU64::new(denominator).unwrap(),
    }
}

const fn scalar(numerator: i64, denominator: u64) -> RationalValue {
    RationalValue {
        numerator,
        denominator: NonZeroU64::new(denominator).unwrap(),
    }
}

const fn budget(numerator: u32, denominator: u32) -> SquaredCurlBudget {
    SquaredCurlBudget {
        numerator,
        denominator: NonZeroU32::new(denominator).unwrap(),
    }
}

const PHYSICAL_CURL: EllipsoidCurlMetric<'static> = EllipsoidCurlMetric {
    coefficients: CURL,
    weights: CURL_WEIGHTS,
};

const ZERO_CURL: EllipsoidCurlMetric<'static> = EllipsoidCurlMetric {
    coefficients: &[],
    weights: &[],
};

const UNIT_GRAM: FrozenWorkGram<'static> = FrozenWorkGram {
    numerators: &[1],
    denominator: NonZeroU32::MIN,
};

const UNIT_WORK: FrozenWorkCoordinates<'static> = FrozenWorkCoordinates {
    numerators: &[1],
    denominator: NonZeroU32::MIN,
};

const NEAR_INPUT: EllipsoidCurlInput<'static> = EllipsoidCurlInput {
    columns: 6,
    parameters: 1,
    work: RANK_ONE_WORK,
    frame: NEAR_FRAME,
    actual_parameter: ACTUAL,
    curl_metric: PHYSICAL_CURL,
    parameter_metric: EllipsoidParameterMetric {
        upper: ONE,
        weights: ONE,
    },
};

const NEAR_PAIR: EllipsoidCurlPair<'static> = EllipsoidCurlPair {
    curl_direction: PAIR_DIRECTION,
    work_multipliers: PAIR_MULTIPLIERS,
};

const NEAR_SUPPORT: EllipsoidCurlSupport<'static> = EllipsoidCurlSupport {
    pair: NEAR_PAIR,
    solve: NEAR_SOLVE,
};

fn rank_one_source(edges: FrozenWorkCoordinates<'static>) -> FrozenWorkSource<'static> {
    FrozenWorkSource::new(2, RANK_ONE_GRAM, edges).unwrap()
}

#[test]
fn neutral_directions_preserve_the_exact_curl_budget() {
    let original = rank_one_source(NEUTRAL_SOURCE);
    let receipt = original.check_receipt(NEUTRAL_MOMENTS).unwrap();
    let input = EllipsoidCurlInput {
        frame: NEUTRAL_FRAME,
        ..NEAR_INPUT
    };
    let target = ReceiptEllipsoidCurlSystem::new(&original, receipt, input).unwrap();
    assert!(std::ptr::eq(target.receipt().origin(), &original));
    let reachable = target.check_reachability(NEUTRAL_LIFT).unwrap();
    let zero_pencil = EllipsoidCurlUpper {
        multiplier: scalar(0, 1),
        coefficients: &[],
        weights: &[],
    };
    assert_eq!(
        reachable.check_admission(NEUTRAL_BUDGET, zero_pencil),
        Ok(())
    );
    let zero_variance = EllipsoidCurlSupport {
        pair: NEAR_PAIR,
        solve: &[chunk(&[0], 7)],
    };
    assert_eq!(
        reachable.check_exclusion(SUPPORT_BUDGET, zero_variance),
        Ok(())
    );
    assert_eq!(
        reachable.check_exclusion(NEUTRAL_BUDGET, zero_variance),
        Err(EllipsoidCurlError::SupportDoesNotExclude)
    );
}

#[test]
fn near_neutral_family_admits_with_slack_and_at_its_maximum() {
    let original = rank_one_source(NEAR_SOURCE);
    let receipt = original.check_receipt(NEAR_MOMENTS).unwrap();
    let target = ReceiptEllipsoidCurlSystem::new(&original, receipt, NEAR_INPUT).unwrap();
    let reachable = target.check_reachability(NEAR_LIFT).unwrap();
    let upper = EllipsoidCurlUpper {
        multiplier: NEAR_MULTIPLIER,
        coefficients: NEAR_FACTOR,
        weights: NEAR_WEIGHTS,
    };
    assert_eq!(reachable.check_admission(NEAR_BUDGET, upper), Ok(()));

    let tight = EllipsoidCurlUpper {
        weights: NEAR_TIGHT_WEIGHTS,
        ..upper
    };
    assert_eq!(reachable.check_admission(NEAR_MAXIMUM, tight), Ok(()));
    assert_eq!(
        reachable.check_admission(NEAR_MINIMUM, tight),
        Err(EllipsoidCurlError::PencilMismatch { row: 1, column: 1 })
    );
    // At this budget the pencil has zero diagonal and a nonzero cross term.
    let diagonal_only = EllipsoidCurlUpper {
        multiplier: scalar(1, 150),
        coefficients: &[],
        weights: &[],
    };
    assert_eq!(
        reachable.check_admission(budget(101, 150), diagonal_only),
        Err(EllipsoidCurlError::PencilMismatch { row: 0, column: 1 })
    );
}

#[test]
fn support_replay_requires_a_positive_gap_and_strict_squared_comparison() {
    let original = rank_one_source(NEAR_SOURCE);
    let receipt = original.check_receipt(NEAR_MOMENTS).unwrap();
    let target = ReceiptEllipsoidCurlSystem::new(&original, receipt, NEAR_INPUT).unwrap();
    let reachable = target.check_reachability(NEAR_LIFT).unwrap();
    assert_eq!(
        reachable.check_exclusion(SUPPORT_BUDGET, NEAR_SUPPORT),
        Ok(())
    );

    // The gap is positive at the minimum, where the squared comparison is equality.
    assert_eq!(
        reachable.check_exclusion(NEAR_MINIMUM, NEAR_SUPPORT),
        Err(EllipsoidCurlError::SupportDoesNotExclude)
    );
    // At budget one the squared comparison passes with a negative gap.
    assert_eq!(
        reachable.check_exclusion(NEAR_BUDGET, NEAR_SUPPORT),
        Err(EllipsoidCurlError::SupportDoesNotExclude)
    );
    assert_eq!(
        reachable.check_exclusion(
            SUPPORT_BUDGET,
            EllipsoidCurlSupport {
                solve: &[chunk(&[0], 1)],
                ..NEAR_SUPPORT
            },
        ),
        Err(EllipsoidCurlError::SupportSolveMismatch { row: 0 })
    );
}

#[test]
fn overflowing_support_variance_precedes_solve_mismatch() {
    let original = rank_one_source(NEAR_SOURCE);
    let receipt = original.check_receipt(NEAR_MOMENTS).unwrap();
    let input = EllipsoidCurlInput {
        parameter_metric: EllipsoidParameterMetric {
            upper: ONE,
            weights: &[chunk(&[3], 1)],
        },
        ..NEAR_INPUT
    };
    let target = ReceiptEllipsoidCurlSystem::new(&original, receipt, input).unwrap();
    let reachable = target.check_reachability(NEAR_LIFT).unwrap();
    let oversized = EllipsoidCurlSupport {
        solve: &[chunk(&[i64::MAX], 1)],
        ..NEAR_SUPPORT
    };
    assert_eq!(
        reachable.check_exclusion(SUPPORT_BUDGET, oversized),
        Err(EllipsoidCurlError::ArithmeticOutOfRange {
            check: EllipsoidCurlCheck::Support,
        })
    );
}

#[test]
fn correlated_support_requires_the_transposed_metric_factor() {
    let moments = FrozenWorkCoordinates {
        numerators: &[2],
        denominator: NonZeroU32::new(3).unwrap(),
    };
    let original = FrozenWorkSource::new(1, UNIT_GRAM, moments).unwrap();
    let receipt = original.check_receipt(moments).unwrap();
    let frame = &[chunk(&[1, 0, 2], 1)];
    let input = EllipsoidCurlInput {
        columns: 1,
        parameters: 2,
        work: ONE,
        frame,
        actual_parameter: &[chunk(&[-4, 2], 3)],
        curl_metric: EllipsoidCurlMetric {
            coefficients: ONE,
            weights: ONE,
        },
        parameter_metric: EllipsoidParameterMetric {
            upper: &[chunk(&[1, 1, 0, 1], 1)],
            weights: &[chunk(&[1, 1], 1)],
        },
    };
    let target = ReceiptEllipsoidCurlSystem::new(&original, receipt, input).unwrap();
    let reachable = target.check_reachability(frame).unwrap();
    let support = EllipsoidCurlSupport {
        pair: EllipsoidCurlPair {
            curl_direction: ONE,
            work_multipliers: ONE,
        },
        solve: &[chunk(&[2, -1], 1)],
    };
    // The original parameter is inside and its squared curl is 4/9.
    assert_eq!(
        reachable.check_exclusion(
            budget(1, 2),
            EllipsoidCurlSupport {
                solve: &[chunk(&[1, 0], 1)],
                ..support
            },
        ),
        Err(EllipsoidCurlError::SupportSolveMismatch { row: 1 })
    );
    assert_eq!(reachable.check_exclusion(budget(1, 4), support), Ok(()));
}

#[test]
fn mixed_replay_accepts_an_affordable_endpoint_at_equality() {
    let original = rank_one_source(NEAR_SOURCE);
    let receipt = original.check_receipt(NEAR_MOMENTS).unwrap();
    let target = ReceiptEllipsoidCurlSystem::new(&original, receipt, NEAR_INPUT).unwrap();
    let reachable = target.check_reachability(NEAR_LIFT).unwrap();
    assert_eq!(
        reachable.check_mixed(NEAR_MINIMUM, LOW, HIGH, NEAR_PAIR),
        Ok(())
    );
    assert_eq!(
        reachable.check_mixed(NEAR_MINIMUM, LOW, LOW, NEAR_PAIR),
        Err(EllipsoidCurlError::PairDoesNotExcludeAtParameter)
    );
    assert_eq!(
        reachable.check_mixed(NEAR_MINIMUM, HIGH, LOW, NEAR_PAIR),
        Err(EllipsoidCurlError::AffordableExceedsBudget)
    );
    assert_eq!(
        reachable.check_mixed(NEAR_MINIMUM, LOW, OUTSIDE, NEAR_PAIR),
        Err(EllipsoidCurlError::OverBudgetParameterOutside)
    );
    assert_eq!(
        reachable.check_mixed(SUPPORT_BUDGET, OUTSIDE, HIGH, NEAR_PAIR),
        Err(EllipsoidCurlError::AffordableParameterOutside)
    );
}

#[test]
fn halving_a_curl_direction_cannot_certify_exclusion() {
    let original = rank_one_source(NEAR_SOURCE);
    let receipt = original.check_receipt(NEAR_MOMENTS).unwrap();
    let target = ReceiptEllipsoidCurlSystem::new(&original, receipt, NEAR_INPUT).unwrap();
    let reachable = target.check_reachability(NEAR_LIFT).unwrap();
    let unbalanced = EllipsoidCurlPair {
        curl_direction: &[chunk(&[-3, 0, 0], 4)],
        ..NEAR_PAIR
    };
    // The smaller energy would pass the strict scalar bound at budget one.
    assert_eq!(
        reachable.check_exclusion(
            NEAR_BUDGET,
            EllipsoidCurlSupport {
                pair: unbalanced,
                ..NEAR_SUPPORT
            },
        ),
        Err(EllipsoidCurlError::UnbalancedColumn { column: 3 })
    );
    assert_eq!(
        reachable.check_mixed(NEAR_MINIMUM, LOW, HIGH, unbalanced),
        Err(EllipsoidCurlError::UnbalancedColumn { column: 3 })
    );
}

#[test]
fn hard_whitney_family_replays_a_rational_upper_witness_with_slack() {
    let original = FrozenWorkSource::new(3, HARD_GRAM, HARD_SOURCE).unwrap();
    let receipt = original.check_receipt(HARD_MOMENTS).unwrap();
    let input = EllipsoidCurlInput {
        columns: 6,
        parameters: 3,
        work: HARD_WORK,
        frame: HARD_FRAME,
        actual_parameter: HARD_ACTUAL,
        curl_metric: PHYSICAL_CURL,
        parameter_metric: EllipsoidParameterMetric {
            upper: HARD_PARAMETER_UPPER,
            weights: HARD_PARAMETER_WEIGHTS,
        },
    };
    let target = ReceiptEllipsoidCurlSystem::new(&original, receipt, input).unwrap();
    let reachable = target.check_reachability(HARD_LIFT).unwrap();
    let upper = EllipsoidCurlUpper {
        multiplier: HARD_MULTIPLIER,
        coefficients: HARD_FACTOR,
        weights: HARD_WEIGHTS,
    };
    assert_eq!(reachable.check_admission(HARD_SLACK_BUDGET, upper), Ok(()));
    assert_eq!(
        reachable.check_admission(HARD_SHARP_BUDGET, upper),
        Err(EllipsoidCurlError::PencilMismatch { row: 3, column: 3 })
    );
    let signed_hard_pencil = EllipsoidCurlUpper {
        weights: HARD_SHARP_WEIGHTS,
        ..upper
    };
    assert_eq!(
        reachable.check_admission(HARD_SHARP_BUDGET, signed_hard_pencil),
        Err(EllipsoidCurlError::InvalidWeight {
            table: EllipsoidCurlTable::UpperWeights,
            row: 3,
        })
    );
    let mut padded_coefficients = HARD_FACTOR.to_vec();
    padded_coefficients.push(chunk(&[0; 4], 1));
    let padded = EllipsoidCurlUpper {
        coefficients: &padded_coefficients,
        weights: &[chunk(&[294, 102, 2142, 119, 0], 1071)],
        ..upper
    };
    assert_eq!(
        reachable.check_admission(HARD_SLACK_BUDGET, padded),
        Err(EllipsoidCurlError::DimensionLimit {
            dimension: EllipsoidCurlDimension::UpperRows,
            limit: 4,
            actual: 5,
        })
    );
}

#[test]
fn registration_binds_the_receipt_origin_and_checks_the_frame_order() {
    let original = rank_one_source(NEAR_SOURCE);
    let same_data = rank_one_source(NEAR_SOURCE);
    let receipt = original.check_receipt(NEAR_MOMENTS).unwrap();
    assert_eq!(
        original.check_receipt(NEUTRAL_MOMENTS).unwrap_err(),
        FrozenWorkError::MomentMismatch { row: 0 }
    );
    assert_eq!(
        ReceiptEllipsoidCurlSystem::new(&same_data, receipt, NEAR_INPUT).unwrap_err(),
        EllipsoidCurlError::ForeignReceipt
    );
    let center_first = EllipsoidCurlInput {
        frame: &[chunk(&[10, 11, 0, 10], 10)],
        ..NEAR_INPUT
    };
    assert_eq!(
        ReceiptEllipsoidCurlSystem::new(&original, receipt, center_first).unwrap_err(),
        EllipsoidCurlError::ReceiptMomentMismatch { row: 0 }
    );
    let erased_tilt = EllipsoidCurlInput {
        frame: NEUTRAL_FRAME,
        ..NEAR_INPUT
    };
    assert_eq!(
        ReceiptEllipsoidCurlSystem::new(&original, receipt, erased_tilt).unwrap_err(),
        EllipsoidCurlError::ReceiptMomentMismatch { row: 0 }
    );

    // The center alone can realize the frozen datum while losing the affine dependence.
    let target = ReceiptEllipsoidCurlSystem::new(&original, receipt, NEAR_INPUT).unwrap();
    let frozen_only = &[chunk(&[0, -10, 0, 0, 0, 0, 0, 19, 0, 0, 0, 0], 20)];
    assert_eq!(
        target.check_reachability(frozen_only).unwrap_err(),
        EllipsoidCurlError::LiftMismatch { row: 0, column: 0 }
    );
}

#[test]
fn a_valid_original_receipt_can_lie_outside_the_proposed_ellipsoid() {
    let original = rank_one_source(OUTSIDE_SOURCE);
    let receipt = original.check_receipt(OUTSIDE_MOMENTS).unwrap();
    let input = EllipsoidCurlInput {
        actual_parameter: OUTSIDE,
        ..NEAR_INPUT
    };
    assert_eq!(
        ReceiptEllipsoidCurlSystem::new(&original, receipt, input).unwrap_err(),
        EllipsoidCurlError::ActualParameterOutside
    );
}

#[test]
fn registration_requires_positive_metric_weights_and_a_unit_upper_factor() {
    let original = rank_one_source(NEAR_SOURCE);
    let receipt = original.check_receipt(NEAR_MOMENTS).unwrap();
    let unreduced_unit = EllipsoidCurlInput {
        parameter_metric: EllipsoidParameterMetric {
            upper: &[chunk(&[2], 2)],
            ..NEAR_INPUT.parameter_metric
        },
        ..NEAR_INPUT
    };
    assert!(ReceiptEllipsoidCurlSystem::new(&original, receipt, unreduced_unit).is_ok());
    let zero_weight = EllipsoidCurlInput {
        parameter_metric: EllipsoidParameterMetric {
            weights: &[chunk(&[0], 1)],
            ..NEAR_INPUT.parameter_metric
        },
        ..NEAR_INPUT
    };
    assert_eq!(
        ReceiptEllipsoidCurlSystem::new(&original, receipt, zero_weight).unwrap_err(),
        EllipsoidCurlError::InvalidWeight {
            table: EllipsoidCurlTable::ParameterWeights,
            row: 0,
        }
    );
    let singular = EllipsoidCurlInput {
        parameter_metric: EllipsoidParameterMetric {
            upper: &[chunk(&[0], 1)],
            ..NEAR_INPUT.parameter_metric
        },
        ..NEAR_INPUT
    };
    assert_eq!(
        ReceiptEllipsoidCurlSystem::new(&original, receipt, singular).unwrap_err(),
        EllipsoidCurlError::ParameterUpperMismatch { row: 0, column: 0 }
    );
    let signed_weights = EllipsoidCurlInput {
        curl_metric: EllipsoidCurlMetric {
            weights: &[chunk(&[2, 2, -2], 3)],
            ..PHYSICAL_CURL
        },
        ..NEAR_INPUT
    };
    assert_eq!(
        ReceiptEllipsoidCurlSystem::new(&original, receipt, signed_weights).unwrap_err(),
        EllipsoidCurlError::InvalidWeight {
            table: EllipsoidCurlTable::CurlWeights,
            row: 2,
        }
    );
}

#[test]
fn a_direction_column_can_be_unreachable_even_when_the_original_work_is_reachable() {
    let moments = FrozenWorkCoordinates {
        numerators: &[1, 0, 0],
        denominator: NonZeroU32::MIN,
    };
    let gram = FrozenWorkGram {
        numerators: &[1, 0, 0, 0, 1, 0, 0, 0, 1],
        denominator: NonZeroU32::MIN,
    };
    let original = FrozenWorkSource::new(3, gram, moments).unwrap();
    let receipt = original.check_receipt(moments).unwrap();
    let target = ReceiptEllipsoidCurlSystem::new(
        &original,
        receipt,
        EllipsoidCurlInput {
            columns: 1,
            parameters: 1,
            work: &[chunk(&[1, 0, 0], 1)],
            frame: &[chunk(&[0, 1, 1, 0, 0, 0], 1)],
            actual_parameter: &[chunk(&[0], 1)],
            curl_metric: ZERO_CURL,
            parameter_metric: EllipsoidParameterMetric {
                upper: ONE,
                weights: ONE,
            },
        },
    )
    .unwrap();
    assert_eq!(
        target.check_range_obstruction(&[chunk(&[0, 1, 0], 1)]),
        Ok(())
    );
    assert_eq!(
        target.check_range_obstruction(&[chunk(&[1, 0, 0], 1)]),
        Err(EllipsoidCurlError::RangeAnnihilatorMismatch { column: 0 })
    );
    assert_eq!(
        target.check_range_obstruction(&[chunk(&[0, 0, 1], 1)]),
        Err(EllipsoidCurlError::TrivialRangeObstruction)
    );
    assert_eq!(
        target.check_reachability(&[chunk(&[0, 1], 1)]).unwrap_err(),
        EllipsoidCurlError::LiftMismatch { row: 1, column: 0 }
    );
}

#[test]
fn independent_local_denominators_need_no_common_word() {
    let moments = FrozenWorkCoordinates {
        numerators: &[1, -2, 3],
        denominator: NonZeroU32::MIN,
    };
    let gram = FrozenWorkGram {
        numerators: &[1, 0, 0, 0, 1, 0, 0, 0, 1],
        denominator: NonZeroU32::MIN,
    };
    let original = FrozenWorkSource::new(3, gram, moments).unwrap();
    let receipt = original.check_receipt(moments).unwrap();
    let identity = &[chunk(&[1, 0, 0, 0, 1, 0, 0, 0, 1], 1)];
    // The three pairwise coprime denominators have a 192-bit common multiple.
    let frame = &[
        chunk(&[1], u64::MAX),
        chunk(&[0, 0, 1], 1),
        chunk(&[0, 1, 0], u64::MAX - 1),
        chunk(&[-2], 1),
        chunk(&[0, 0, 1], u64::MAX - 2),
        chunk(&[3], 1),
    ];
    let target = ReceiptEllipsoidCurlSystem::new(
        &original,
        receipt,
        EllipsoidCurlInput {
            columns: 3,
            parameters: 3,
            work: identity,
            frame,
            actual_parameter: &[chunk(&[0, 0, 0], 1)],
            curl_metric: ZERO_CURL,
            parameter_metric: EllipsoidParameterMetric {
                upper: identity,
                weights: &[chunk(&[1, 1, 1], 1)],
            },
        },
    )
    .unwrap();
    let reachable = target.check_reachability(frame).unwrap();
    assert_eq!(
        reachable.check_admission(
            budget(0, 1),
            EllipsoidCurlUpper {
                multiplier: scalar(0, 1),
                coefficients: &[],
                weights: &[],
            },
        ),
        Ok(())
    );
}

#[test]
fn a_singleton_enclosure_checks_its_nonzero_center() {
    let original = FrozenWorkSource::new(1, UNIT_GRAM, UNIT_WORK).unwrap();
    let receipt = original.check_receipt(UNIT_WORK).unwrap();
    let target = ReceiptEllipsoidCurlSystem::new(
        &original,
        receipt,
        EllipsoidCurlInput {
            columns: 1,
            parameters: 0,
            work: ONE,
            frame: ONE,
            actual_parameter: &[],
            curl_metric: EllipsoidCurlMetric {
                coefficients: ONE,
                weights: ONE,
            },
            parameter_metric: EllipsoidParameterMetric {
                upper: &[],
                weights: &[],
            },
        },
    )
    .unwrap();
    let reachable = target.check_reachability(ONE).unwrap();
    let zero_pencil = EllipsoidCurlUpper {
        multiplier: scalar(0, 1),
        coefficients: &[],
        weights: &[],
    };
    assert_eq!(reachable.check_admission(budget(1, 1), zero_pencil), Ok(()));
    assert_eq!(
        reachable.check_admission(budget(0, 1), zero_pencil),
        Err(EllipsoidCurlError::PencilMismatch { row: 0, column: 0 })
    );
}

#[test]
fn the_maximum_parameter_count_accepts_a_full_rank_augmented_factor() {
    const P: usize = 64;
    const HOMOGENEOUS: usize = P + 1;
    let original = FrozenWorkSource::new(1, UNIT_GRAM, UNIT_WORK).unwrap();
    let receipt = original.check_receipt(UNIT_WORK).unwrap();
    let mut point = [0; P];
    point[P - 1] = 1;
    let mut work_frame = [0; HOMOGENEOUS];
    work_frame[P - 1] = -1;
    work_frame[P] = 2;
    let frame = &[chunk(&work_frame, 1)];
    let mut metric = [0; P * P];
    for i in 0..P {
        metric[i * P + i] = 1;
    }
    let target = ReceiptEllipsoidCurlSystem::new(
        &original,
        receipt,
        EllipsoidCurlInput {
            columns: 1,
            parameters: P,
            work: ONE,
            frame,
            actual_parameter: &[chunk(&point, 1)],
            curl_metric: ZERO_CURL,
            parameter_metric: EllipsoidParameterMetric {
                upper: &[chunk(&metric, 1)],
                weights: &[chunk(&[1; P], 1)],
            },
        },
    )
    .unwrap();
    let reachable = target.check_reachability(frame).unwrap();
    let mut factor = [0; HOMOGENEOUS * HOMOGENEOUS];
    for i in 0..HOMOGENEOUS {
        factor[i * HOMOGENEOUS + i] = 1;
    }
    let upper = EllipsoidCurlUpper {
        multiplier: scalar(1, 1),
        coefficients: &[chunk(&factor, 1)],
        weights: &[chunk(&[1; HOMOGENEOUS], 1)],
    };
    assert_eq!(reachable.check_admission(budget(2, 1), upper), Ok(()));
    assert_eq!(
        reachable.check_admission(budget(1, 1), upper),
        Err(EllipsoidCurlError::PencilMismatch { row: P, column: P })
    );
}

#[test]
fn excessive_dimensions_and_chunk_counts_have_distinct_errors() {
    let original = rank_one_source(NEAR_SOURCE);
    let receipt = original.check_receipt(NEAR_MOMENTS).unwrap();
    let input = EllipsoidCurlInput {
        columns: 65,
        ..NEAR_INPUT
    };
    assert_eq!(
        ReceiptEllipsoidCurlSystem::new(&original, receipt, input).unwrap_err(),
        EllipsoidCurlError::DimensionLimit {
            dimension: EllipsoidCurlDimension::Fields,
            limit: 64,
            actual: 65,
        }
    );
    let input = EllipsoidCurlInput {
        frame: &[chunk(&[0], 1); 5],
        ..NEAR_INPUT
    };
    assert_eq!(
        ReceiptEllipsoidCurlSystem::new(&original, receipt, input).unwrap_err(),
        EllipsoidCurlError::ChunkLimit {
            table: EllipsoidCurlTable::Frame,
            limit: 4,
            actual: 5,
        }
    );
}

#[test]
fn an_overwide_prefix_refuses_a_lift_with_exact_zero_work() {
    let zero = FrozenWorkCoordinates {
        numerators: &[0],
        denominator: NonZeroU32::MIN,
    };
    let original = FrozenWorkSource::new(1, UNIT_GRAM, zero).unwrap();
    let receipt = original.check_receipt(zero).unwrap();
    let largest = i64::MAX;
    let target = ReceiptEllipsoidCurlSystem::new(
        &original,
        receipt,
        EllipsoidCurlInput {
            columns: 6,
            parameters: 0,
            work: &[chunk(&[largest; 6], 1)],
            frame: &[chunk(&[0], 1)],
            actual_parameter: &[],
            curl_metric: ZERO_CURL,
            parameter_metric: EllipsoidParameterMetric {
                upper: &[],
                weights: &[],
            },
        },
    )
    .unwrap();
    let lift = [largest, largest, largest, -largest, -largest, -largest];
    assert_eq!(
        target.check_reachability(&[chunk(&lift, 1)]).unwrap_err(),
        EllipsoidCurlError::ArithmeticOutOfRange {
            check: EllipsoidCurlCheck::Reachability,
        }
    );
}

#[test]
fn overwide_exact_support_product_returns_a_resource_error() {
    let original = rank_one_source(NEAR_SOURCE);
    let receipt = original.check_receipt(NEAR_MOMENTS).unwrap();
    let target = ReceiptEllipsoidCurlSystem::new(&original, receipt, NEAR_INPUT).unwrap();
    let reachable = target.check_reachability(NEAR_LIFT).unwrap();

    // Scaling the valid support witness preserves its equations and comparison.
    // Squaring the resulting gap exceeds the replay accumulator range.
    const SCALE: i64 = 1 << 40;
    let witness = EllipsoidCurlSupport {
        pair: EllipsoidCurlPair {
            curl_direction: &[chunk(&[-3 * SCALE, 0, 0], 2)],
            work_multipliers: &[chunk(&[-SCALE, SCALE], 1)],
        },
        solve: &[chunk(&[-SCALE], 10)],
    };
    assert_eq!(
        reachable.check_exclusion(SUPPORT_BUDGET, witness),
        Err(EllipsoidCurlError::ArithmeticOutOfRange {
            check: EllipsoidCurlCheck::Support,
        })
    );
}
