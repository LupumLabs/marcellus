//! Exact physical bipyramid replays through the reciprocal gradient checker.

use super::fixtures::reciprocal_gradient_bipyramid as bipyramid;

use std::num::NonZeroU32;

use crate::replay::curl::{
    GradientDefectBlock::{Forward, Reverse},
    GradientDefectError::{NonzeroNormalColumn, ResidualMismatch, WeightMismatch},
    GradientDefectResidual, GradientDefectWitness, ReciprocalGradientSystem,
};
use bipyramid::*;

#[test]
fn midpoint_split_has_a_positive_exact_minimum() {
    let system =
        ReciprocalGradientSystem::new(COLUMNS, POSITIVE_FORWARD, POSITIVE_REVERSE).unwrap();
    let minimum = system.check_minimum(POSITIVE_WITNESS).unwrap();
    assert_eq!(
        (minimum.numerator(), minimum.denominator()),
        POSITIVE_MINIMUM
    );
    assert_eq!(minimum.numerator() * 39_168, minimum.denominator() * 13_225);

    // The last entry of X lies in the joint nullspace.
    let mut edges: [i64; COLUMNS] = POSITIVE_WITNESS.edge_numerators.try_into().unwrap();
    edges[COLUMNS - 1] = i64::MIN;
    let alternative = system
        .check_minimum(GradientDefectWitness {
            edge_numerators: &edges,
            ..POSITIVE_WITNESS
        })
        .unwrap();
    assert_eq!(
        (alternative.numerator(), alternative.denominator()),
        POSITIVE_MINIMUM
    );
}

#[test]
fn reflected_split_has_zero_exact_minimum() {
    let system =
        ReciprocalGradientSystem::new(COLUMNS, REFLECTED_FORWARD, REFLECTED_REVERSE).unwrap();
    let minimum = system.check_minimum(REFLECTED_WITNESS).unwrap();
    assert_eq!(
        (minimum.numerator(), minimum.denominator()),
        REFLECTED_MINIMUM
    );
    assert_eq!(minimum.numerator(), 0);
}

#[test]
fn altered_denominators_break_the_residual_equalities() {
    let system =
        ReciprocalGradientSystem::new(COLUMNS, POSITIVE_FORWARD, POSITIVE_REVERSE).unwrap();
    assert_eq!(
        system
            .check_minimum(GradientDefectWitness {
                edge_denominator: NonZeroU32::new(POSITIVE_WITNESS.edge_denominator.get() + 1)
                    .unwrap(),
                ..POSITIVE_WITNESS
            })
            .unwrap_err(),
        ResidualMismatch {
            block: Forward,
            row: 0
        }
    );
    assert_eq!(
        system
            .check_minimum(GradientDefectWitness {
                weight_denominator: NonZeroU32::new(POSITIVE_WITNESS.weight_denominator.get() + 1)
                    .unwrap(),
                ..POSITIVE_WITNESS
            })
            .unwrap_err(),
        WeightMismatch {
            block: Forward,
            row: 0
        }
    );
}

#[test]
fn inactive_directions_still_contribute_to_the_normal_equations() {
    let system =
        ReciprocalGradientSystem::new(COLUMNS, REFLECTED_FORWARD, REFLECTED_REVERSE).unwrap();
    let mut edges: [i64; COLUMNS] = REFLECTED_WITNESS.edge_numerators.try_into().unwrap();

    // In X[1,0], the forward weight is 16/2529 and λ is 1. The affine
    // residual and its weighted numerator are valid, with a nonzero normal column.
    edges[5] = 2529;
    assert_eq!(
        system
            .check_minimum(GradientDefectWitness {
                edge_numerators: &edges,
                forward: GradientDefectResidual {
                    numerators: &[0, 2529, 0, 0, 0],
                    weighted_numerators: &[0, 16, 0, 0, 0],
                },
                ..REFLECTED_WITNESS
            })
            .unwrap_err(),
        NonzeroNormalColumn { column: 5 }
    );

    // X[0,1] belongs to the reverse block, with weight 4/261.
    edges[5] = 0;
    edges[1] = 261;
    assert_eq!(
        system
            .check_minimum(GradientDefectWitness {
                edge_numerators: &edges,
                reverse: GradientDefectResidual {
                    numerators: &[0, 261, 0, 0, 0],
                    weighted_numerators: &[0, 4, 0, 0, 0],
                },
                ..REFLECTED_WITNESS
            })
            .unwrap_err(),
        NonzeroNormalColumn { column: 1 }
    );
}

#[test]
fn both_blocks_bind_their_witness_to_the_registered_rows() {
    let system =
        ReciprocalGradientSystem::new(COLUMNS, POSITIVE_FORWARD, POSITIVE_REVERSE).unwrap();
    assert_eq!(
        system
            .check_minimum(GradientDefectWitness {
                reverse: GradientDefectResidual {
                    numerators: &[0; 5],
                    ..POSITIVE_WITNESS.reverse
                },
                ..POSITIVE_WITNESS
            })
            .unwrap_err(),
        ResidualMismatch {
            block: Reverse,
            row: 0
        }
    );
    assert_eq!(
        system
            .check_minimum(GradientDefectWitness {
                reverse: GradientDefectResidual {
                    weighted_numerators: &[0; 5],
                    ..POSITIVE_WITNESS.reverse
                },
                ..POSITIVE_WITNESS
            })
            .unwrap_err(),
        WeightMismatch {
            block: Reverse,
            row: 0
        }
    );
}
