//! Exact bracket, row, and certificate replay checks for the near-tangent profile.

#[path = "../verification/near_tangent_slab.rs"]
mod near_tangent_slab;

use near_tangent_slab::{
    CrossingBracket, QuadraticStoredRow, ReplayError, SlabHeight, SlabPartition, WorkAssessment,
    emit_height_dependent_midpoint_row, emit_midpoint_row, emit_quadratic_height_midpoint_row,
    emit_row, replay_quadratic_height,
};

const CURRENT_CHART: SlabHeight = SlabHeight {
    offset: 0,
    cubic: 0,
};
const FIELD_CHART: SlabHeight = SlabHeight {
    offset: -3,
    cubic: 524_288,
};
const ROW_SCALE: i128 = 7_605_903_601_369_376_408_980_219_232_256;
const MIDPOINT_ROW: QuadraticStoredRow = QuadraticStoredRow {
    cut: 5,
    denominator: ROW_SCALE,
    a: 13_310_330_729_071_602_904_822_519_431_168,
    b: -1_822_253_177_981_544_174_625_138_330_321,
};
const CUT_FOUR_ROW: QuadraticStoredRow = QuadraticStoredRow {
    cut: 4,
    denominator: ROW_SCALE,
    a: 13_310_330_735_712_430_771_357_958_012_928,
    b: -1_822_253_177_982_162_297_509_736_611_840,
};
const TIGHT_BRACKET: CrossingBracket = CrossingBracket {
    lower: 18,
    upper: 21,
};
const COARSE_BRACKET: CrossingBracket = CrossingBracket {
    lower: 15,
    upper: 25,
};
const CUT_FOUR_BRACKET: CrossingBracket = CrossingBracket {
    lower: 15,
    upper: 19,
};
const WORK_BUDGET: u64 = 32_768;

fn partition_at(cut: u8) -> SlabPartition {
    SlabPartition {
        left_lower: -256,
        left_upper: i16::from(cut),
        right_lower: i16::from(cut),
        right_upper: 256,
    }
}

fn replay(
    row: QuadraticStoredRow,
    bracket: CrossingBracket,
    budget: u64,
) -> Result<WorkAssessment, ReplayError> {
    replay_quadratic_height(
        CURRENT_CHART,
        FIELD_CHART,
        partition_at(row.cut),
        row,
        bracket,
        budget,
    )
}

#[test]
fn omitted_bracket_straddles_the_cubic_switch() {
    let ((grid, lower, upper), _) = emit_row();
    assert_eq!((grid, lower, upper), (128, 2, 3));
    // Compare x^3 / 2 against 3 / 2^20 with a common positive denominator.
    let switch = 6 * grid.pow(3);
    assert!(lower.pow(3) * (1 << 20) < switch);
    assert!(switch < upper.pow(3) * (1 << 20));
}

#[test]
fn both_columns_equal_the_exterior_primitive_differences() {
    let (_, (denominator, a, b)) = emit_row();
    assert_eq!(denominator, 336 * 128_i64.pow(7));
    let denominator = i128::from(denominator);
    // Reduced rational values from the left primitive at 2/128 and -1
    // and the right primitive at 1 and 3/128.
    assert_eq!(i128::from(a) * 2_147_483_648, 3_741_319_025 * denominator);
    assert_eq!(
        i128::from(b) * 7_881_299_347_898_368,
        -5_910_955_004_778_625 * denominator
    );
}

#[test]
fn midpoint_row_uses_the_bracket_midpoint_and_both_primitive_differences() {
    let (exterior_bracket, (exterior_denominator, _, _)) = emit_row();
    let (bracket, cut, (denominator, a, b)) = emit_midpoint_row();
    assert_eq!(bracket, exterior_bracket);
    let (grid, lower, upper) = bracket;
    assert_eq!(cut, (lower + upper, 2 * grid));
    assert_eq!(cut, (5, 256));

    assert_eq!(denominator, 16 * exterior_denominator);
    let denominator = i128::from(denominator);
    // Reduced rational values from the left and right primitives at 5/256.
    assert_eq!(i128::from(a) * 17_179_869_184, 30_064_769_777 * denominator);
    assert_eq!(
        i128::from(b) * 1_008_806_316_530_991_104,
        -756_606_902_054_175_887 * denominator
    );
}

#[test]
fn height_dependent_midpoint_row_uses_exact_scaled_words() {
    let (midpoint_bracket, midpoint_cut, _) = emit_midpoint_row();
    let (bracket, cut, row) = emit_height_dependent_midpoint_row();
    assert_eq!((bracket, cut), (midpoint_bracket, midpoint_cut));
    // The two primitive differences are scaled by 24*256^9.
    assert_eq!(
        row,
        (
            113_336_795_588_871_485_128_704,
            198_339_383_737_319_751_155_712,
            -42_501_379_410_198_571_131_067,
        )
    );
}

#[test]
fn quadratic_height_midpoint_row_uses_exact_scaled_words() {
    // The two primitive differences are scaled by 96*256^12.
    assert_eq!(
        emit_quadratic_height_midpoint_row(),
        (
            (128, 2, 3),
            (5, 256),
            (MIDPOINT_ROW.denominator, MIDPOINT_ROW.a, MIDPOINT_ROW.b),
        )
    );
}

#[test]
fn one_stored_row_admits_tight_and_coarse_evidence() {
    assert_eq!(
        replay(MIDPOINT_ROW, TIGHT_BRACKET, WORK_BUDGET),
        Ok(WorkAssessment::Certified(5_292)),
    );
    assert_eq!(
        replay(MIDPOINT_ROW, COARSE_BRACKET, WORK_BUDGET),
        Ok(WorkAssessment::Insufficient(46_875)),
    );
    assert_eq!(
        replay(MIDPOINT_ROW, TIGHT_BRACKET, 5_292),
        Ok(WorkAssessment::Certified(5_292)),
    );
    assert_eq!(
        replay(MIDPOINT_ROW, TIGHT_BRACKET, 5_291),
        Ok(WorkAssessment::Insufficient(5_292)),
    );
}

#[test]
fn checks_the_exact_row_at_another_cut() {
    assert_eq!(
        replay(CUT_FOUR_ROW, CUT_FOUR_BRACKET, WORK_BUDGET),
        Ok(WorkAssessment::Certified(9_747)),
    );
    let sampled = QuadraticStoredRow {
        b: -1_525_147_568_555_832_759_355_105_607_680,
        ..CUT_FOUR_ROW
    };
    assert_eq!(
        replay(sampled, CUT_FOUR_BRACKET, u64::MAX),
        Err(ReplayError::RowMismatch),
    );
}

#[test]
fn accepts_a_cut_at_the_lower_bracket_endpoint() {
    let at_cut = CrossingBracket {
        lower: 16,
        upper: 19,
    };
    assert_eq!(
        replay(CUT_FOUR_ROW, at_cut, WORK_BUDGET),
        Ok(WorkAssessment::Certified(9_747)),
    );
    // Both brackets straddle the crossing. The second excludes the cut.
    let beyond_cut = CrossingBracket {
        lower: 17,
        ..at_cut
    };
    assert_eq!(
        replay(CUT_FOUR_ROW, beyond_cut, WORK_BUDGET),
        Err(ReplayError::InvalidBracket),
    );
}

#[test]
fn checks_both_charts_in_their_registered_roles() {
    let shifted_current = SlabHeight {
        offset: 1,
        ..CURRENT_CHART
    };
    let shifted_field = SlabHeight {
        offset: -2,
        ..FIELD_CHART
    };
    for (current, field) in [
        (CURRENT_CHART, CURRENT_CHART),
        (FIELD_CHART, CURRENT_CHART),
        (shifted_current, shifted_field),
        (shifted_current, FIELD_CHART),
        (
            SlabHeight {
                cubic: 1,
                ..CURRENT_CHART
            },
            FIELD_CHART,
        ),
        (CURRENT_CHART, shifted_field),
        (
            CURRENT_CHART,
            SlabHeight {
                cubic: i32::MAX,
                ..FIELD_CHART
            },
        ),
    ] {
        assert_eq!(
            replay_quadratic_height(
                current,
                field,
                partition_at(MIDPOINT_ROW.cut),
                MIDPOINT_ROW,
                TIGHT_BRACKET,
                WORK_BUDGET,
            ),
            Err(ReplayError::WrongCharts),
            "current chart {current:?}, field chart {field:?}",
        );
    }
}

#[test]
fn checks_the_stored_scale_and_both_columns() {
    let wrong_inverse = QuadraticStoredRow {
        b: -1_822_242_297_649_167_764_983_257_942_737,
        ..MIDPOINT_ROW
    };
    for row in [
        wrong_inverse,
        QuadraticStoredRow {
            a: MIDPOINT_ROW.a + 1,
            ..MIDPOINT_ROW
        },
        QuadraticStoredRow {
            denominator: 0,
            ..MIDPOINT_ROW
        },
        QuadraticStoredRow {
            denominator: i128::MIN,
            ..MIDPOINT_ROW
        },
        QuadraticStoredRow {
            denominator: 2 * ROW_SCALE,
            a: 2 * MIDPOINT_ROW.a,
            b: 2 * MIDPOINT_ROW.b,
            ..MIDPOINT_ROW
        },
    ] {
        assert_eq!(
            replay(row, TIGHT_BRACKET, u64::MAX),
            Err(ReplayError::RowMismatch),
        );
    }
}

#[test]
fn checks_both_owner_intervals_cover_the_base_once() {
    let partition = partition_at(MIDPOINT_ROW.cut);
    for partition in [
        SlabPartition {
            left_lower: -255,
            ..partition
        },
        SlabPartition {
            left_upper: 4,
            ..partition
        },
        SlabPartition {
            right_lower: 4,
            ..partition
        },
        SlabPartition {
            right_upper: i16::MAX,
            ..partition
        },
        SlabPartition {
            left_lower: partition.right_lower,
            left_upper: partition.right_upper,
            right_lower: partition.left_lower,
            right_upper: partition.left_upper,
        },
    ] {
        assert_eq!(
            replay_quadratic_height(
                CURRENT_CHART,
                FIELD_CHART,
                partition,
                MIDPOINT_ROW,
                TIGHT_BRACKET,
                WORK_BUDGET,
            ),
            Err(ReplayError::InvalidPartition),
        );
    }
}

#[test]
fn checks_the_crossing_and_cut_before_arithmetic() {
    for (row, bracket) in [
        (
            MIDPOINT_ROW,
            CrossingBracket {
                lower: 19,
                upper: 21,
            },
        ),
        (
            CUT_FOUR_ROW,
            CrossingBracket {
                lower: 15,
                upper: 18,
            },
        ),
        (
            MIDPOINT_ROW,
            CrossingBracket {
                lower: 18,
                upper: 19,
            },
        ),
        (
            MIDPOINT_ROW,
            CrossingBracket {
                lower: 21,
                upper: 18,
            },
        ),
        (
            MIDPOINT_ROW,
            CrossingBracket {
                lower: 18,
                upper: 513,
            },
        ),
        (
            MIDPOINT_ROW,
            CrossingBracket {
                lower: 0,
                upper: u16::MAX,
            },
        ),
        (
            QuadraticStoredRow {
                cut: u8::MAX,
                ..MIDPOINT_ROW
            },
            CrossingBracket {
                lower: 0,
                upper: 512,
            },
        ),
    ] {
        assert_eq!(
            replay(row, bracket, u64::MAX),
            Err(ReplayError::InvalidBracket),
        );
    }
}

#[test]
fn largest_admitted_debit_is_exact() {
    let row = QuadraticStoredRow {
        cut: 128,
        denominator: ROW_SCALE,
        a: 13_429_151_785_503_052_158_780_554_870_784,
        b: -1_836_507_552_690_355_017_946_809_499_648,
    };
    let bracket = CrossingBracket {
        lower: 0,
        upper: 512,
    };
    assert_eq!(
        replay(row, bracket, 0),
        Ok(WorkAssessment::Insufficient(206_158_430_208)),
    );
    assert_eq!(
        replay(row, bracket, u64::MAX),
        Ok(WorkAssessment::Certified(206_158_430_208)),
    );
}
