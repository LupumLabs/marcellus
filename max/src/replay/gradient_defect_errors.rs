//! Registration, shape, and arithmetic boundaries for gradient defect verification.

use std::num::NonZeroU32;

use crate::replay::curl::{GradientDefectBlock::*, GradientDefectError::*};
use crate::replay::curl::{
    GradientDefectResidual, GradientDefectRows, GradientDefectWeight, GradientDefectWitness,
    ReciprocalGradientSystem,
};

const UNIT: GradientDefectWeight = GradientDefectWeight {
    numerator: 1,
    denominator: 1,
};
const EMPTY_ROWS: GradientDefectRows<'static> = rows(&[], &[], &[]);
const EMPTY_RESIDUAL: GradientDefectResidual<'static> = residual(&[], &[]);
const EMPTY_WITNESS: GradientDefectWitness<'static> = GradientDefectWitness {
    edge_numerators: &[],
    edge_denominator: NonZeroU32::MIN,
    forward: EMPTY_RESIDUAL,
    reverse: EMPTY_RESIDUAL,
    weight_denominator: NonZeroU32::MIN,
};

const fn rows<'a>(
    coefficients: &'a [i32],
    rhs: &'a [i32],
    weights: &'a [GradientDefectWeight],
) -> GradientDefectRows<'a> {
    GradientDefectRows {
        coefficients,
        rhs,
        weights,
    }
}

const fn residual<'a>(
    numerators: &'a [i32],
    weighted_numerators: &'a [i64],
) -> GradientDefectResidual<'a> {
    GradientDefectResidual {
        numerators,
        weighted_numerators,
    }
}

#[test]
fn registration_checks_dimensions_and_positive_row_weights() {
    assert_eq!(
        ReciprocalGradientSystem::new(65, EMPTY_ROWS, EMPTY_ROWS).unwrap_err(),
        ColumnLimit { actual: 65 },
    );
    let oversized = rows(&[], &[0; 65], &[]);
    assert_eq!(
        ReciprocalGradientSystem::new(0, oversized, EMPTY_ROWS).unwrap_err(),
        RowLimit {
            block: Forward,
            actual: 65
        },
    );
    assert_eq!(
        ReciprocalGradientSystem::new(0, EMPTY_ROWS, oversized).unwrap_err(),
        RowLimit {
            block: Reverse,
            actual: 65
        },
    );
    assert_eq!(
        ReciprocalGradientSystem::new(2, rows(&[1], &[1], &[UNIT]), EMPTY_ROWS).unwrap_err(),
        CoefficientShape {
            block: Forward,
            expected: 2,
            actual: 1
        },
    );
    assert_eq!(
        ReciprocalGradientSystem::new(0, EMPTY_ROWS, rows(&[], &[1], &[])).unwrap_err(),
        WeightShape {
            block: Reverse,
            expected: 1,
            actual: 0
        },
    );
    let zero_numerator = GradientDefectWeight {
        numerator: 0,
        ..UNIT
    };
    let zero_denominator = GradientDefectWeight {
        denominator: 0,
        ..UNIT
    };
    assert_eq!(
        ReciprocalGradientSystem::new(0, rows(&[], &[1, 1], &[UNIT, zero_numerator]), EMPTY_ROWS)
            .unwrap_err(),
        InvalidWeight {
            block: Forward,
            row: 1
        },
    );
    assert_eq!(
        ReciprocalGradientSystem::new(0, EMPTY_ROWS, rows(&[], &[1], &[zero_denominator]))
            .unwrap_err(),
        InvalidWeight {
            block: Reverse,
            row: 0
        },
    );
}

#[test]
fn malformed_witnesses_report_the_missing_or_extra_entries() {
    let block = rows(&[1], &[0], &[UNIT]);
    let system = ReciprocalGradientSystem::new(1, block, block).unwrap();
    assert_eq!(
        system.check_minimum(EMPTY_WITNESS).unwrap_err(),
        EdgeShape {
            expected: 1,
            actual: 0
        },
    );
    let witness = GradientDefectWitness {
        edge_numerators: &[0],
        ..EMPTY_WITNESS
    };
    assert_eq!(
        system.check_minimum(witness).unwrap_err(),
        ResidualShape {
            block: Forward,
            expected: 1,
            actual: 0
        },
    );
    assert_eq!(
        system
            .check_minimum(GradientDefectWitness {
                forward: residual(&[1], &[0]),
                reverse: residual(&[0], &[0, 0]),
                ..witness
            })
            .unwrap_err(),
        WeightedResidualShape {
            block: Reverse,
            expected: 1,
            actual: 2
        },
    );
}

#[test]
fn an_empty_objective_preserves_the_full_unreduced_denominator() {
    let system = ReciprocalGradientSystem::new(1, EMPTY_ROWS, EMPTY_ROWS).unwrap();
    let maximum = NonZeroU32::new(u32::MAX).unwrap();
    let minimum = system
        .check_minimum(GradientDefectWitness {
            edge_numerators: &[i64::MIN],
            edge_denominator: maximum,
            weight_denominator: maximum,
            ..EMPTY_WITNESS
        })
        .unwrap();
    assert_eq!(minimum.numerator(), 0);
    assert_eq!(minimum.denominator(), u128::from(u32::MAX).pow(3));
}

#[test]
fn weight_cross_products_at_the_signed_boundary_are_compared_exactly() {
    let weight = GradientDefectWeight {
        numerator: u64::MAX,
        denominator: u64::MAX,
    };
    let weights = [weight];
    let system =
        ReciprocalGradientSystem::new(0, EMPTY_ROWS, rows(&[], &[1 << 30], &weights)).unwrap();
    let weighted = i64::from(i32::MIN) * i64::from(u32::MAX);
    let weighted_numerators = [weighted];
    let witness = GradientDefectWitness {
        edge_denominator: NonZeroU32::new(2).unwrap(),
        reverse: residual(&[i32::MIN], &weighted_numerators),
        weight_denominator: NonZeroU32::new(u32::MAX).unwrap(),
        ..EMPTY_WITNESS
    };
    let minimum = system.check_minimum(witness).unwrap();
    assert_eq!(minimum.numerator(), (1u128 << 62) * u128::from(u32::MAX));
    assert_eq!(minimum.denominator(), 4 * u128::from(u32::MAX));
    assert_eq!(
        system
            .check_minimum(GradientDefectWitness {
                reverse: residual(&[i32::MIN], &[i64::MIN]),
                ..witness
            })
            .unwrap_err(),
        WeightMismatch {
            block: Reverse,
            row: 0
        },
    );
}

#[test]
fn both_blocks_at_the_dimension_cap_can_cancel_with_a_wide_score() {
    const DIMENSION: usize = 64;
    let forward = [i32::MAX; DIMENSION * DIMENSION];
    let reverse = [-i32::MAX; DIMENSION * DIMENSION];
    let rhs = [1 << 30; DIMENSION];
    let weights = [GradientDefectWeight {
        numerator: 1 << 32,
        ..UNIT
    }; DIMENSION];
    let system = ReciprocalGradientSystem::new(
        DIMENSION,
        rows(&forward, &rhs, &weights),
        rows(&reverse, &rhs, &weights),
    )
    .unwrap();
    let mut edges = [0; DIMENSION];
    // These have zero sum after cancellation of wide terms in every row.
    edges[..31].fill(i64::MIN);
    edges[31..62].fill(i64::MAX);
    edges[62] = 31;
    let residuals = residual(&[i32::MIN; DIMENSION], &[i64::MIN; DIMENSION]);
    let minimum = system
        .check_minimum(GradientDefectWitness {
            edge_numerators: &edges,
            edge_denominator: NonZeroU32::new(2).unwrap(),
            forward: residuals,
            reverse: residuals,
            ..EMPTY_WITNESS
        })
        .unwrap();
    assert_eq!(minimum.numerator(), 1u128 << 101);
    assert_eq!(minimum.denominator(), 4);
}
