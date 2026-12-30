//! Curl-budget verdicts against exact and malformed witnesses.

use std::num::NonZeroU32;

use crate::replay::curl::{
    CurlBudgetAdjoint, CurlBudgetError, CurlBudgetMetric, CurlBudgetPrimal, CurlBudgetSystem,
    CurlBudgetVector, SquaredCurlBudget, WorkCurlBlock, WorkCurlRows,
};

use super::fixtures::curl_budget_bipyramid as bipyramid;

use bipyramid::*;

const NO_WORK: WorkCurlRows<'static> = WorkCurlRows {
    coefficients: &[],
    rhs: &[],
};
const NO_CURL: CurlBudgetMetric<'static> = CurlBudgetMetric {
    coefficients: &[],
    weights: &[],
    denominator: NonZeroU32::MIN,
};

fn limit(numerator: u32, denominator: u32) -> SquaredCurlBudget {
    SquaredCurlBudget {
        numerator,
        denominator: NonZeroU32::new(denominator).unwrap(),
    }
}

fn axial_work(coefficients: &[i32]) -> WorkCurlRows<'_> {
    WorkCurlRows {
        coefficients,
        rhs: &RHS,
    }
}

fn axial_metric() -> CurlBudgetMetric<'static> {
    CurlBudgetMetric {
        coefficients: &CURL,
        weights: &WEIGHTS,
        denominator: NonZeroU32::new(METRIC_DENOMINATOR).unwrap(),
    }
}

fn axial_system() -> CurlBudgetSystem<'static> {
    CurlBudgetSystem::new(5, axial_work(&WORK), axial_metric()).unwrap()
}

const AXIAL_PRIMAL: CurlBudgetPrimal<'static> = CurlBudgetPrimal {
    edge_numerators: &PRIMAL_NUMERATORS,
    denominator: NonZeroU32::new(PRIMAL_DENOMINATOR).unwrap(),
    curl_numerators: &PRIMAL_IMAGE,
};

const AXIAL_ADJOINT: CurlBudgetAdjoint<'static> = CurlBudgetAdjoint {
    lift: &ADJOINT_LIFT,
    curl_image: &ADJOINT_IMAGE,
    work_multipliers: &ADJOINT_MULTIPLIERS,
};

#[test]
fn axial_witnesses_bracket_and_attain_the_exact_squared_minimum() {
    let system = axial_system();
    let small = limit(9, 1);
    let large = limit(49, 4);
    let minimum = limit(MINIMUM_NUMERATOR, MINIMUM_DENOMINATOR);
    assert_eq!(
        system.check_primal(small, AXIAL_PRIMAL),
        Err(CurlBudgetError::PrimalExceedsBudget)
    );
    assert_eq!(system.check_adjoint(small, AXIAL_ADJOINT), Ok(()));
    assert_eq!(system.check_primal(large, AXIAL_PRIMAL), Ok(()));
    assert_eq!(system.check_primal(minimum, AXIAL_PRIMAL), Ok(()));
    for budget in [minimum, large] {
        assert_eq!(
            system.check_adjoint(budget, AXIAL_ADJOINT),
            Err(CurlBudgetError::AdjointDoesNotExclude)
        );
    }
}

#[test]
fn negative_signed_pairing_excludes_the_same_budget() {
    let system = axial_system();
    let witness = CurlBudgetAdjoint {
        lift: &ADJOINT_LIFT.map(|value| -value),
        curl_image: &ADJOINT_IMAGE.map(|value| -value),
        work_multipliers: &ADJOINT_MULTIPLIERS.map(|value| -value),
    };
    assert_eq!(system.check_adjoint(limit(9, 1), witness), Ok(()));
}

#[test]
fn a_primal_must_realize_work_and_its_claimed_image() {
    let system = axial_system();
    let mut edges = PRIMAL_NUMERATORS;
    edges[0] += 1;
    assert_eq!(
        system.check_primal(
            limit(49, 4),
            CurlBudgetPrimal {
                edge_numerators: &edges,
                ..AXIAL_PRIMAL
            },
        ),
        Err(CurlBudgetError::PrimalWorkMismatch { row: 0 })
    );
    let mut image = PRIMAL_IMAGE;
    image[10] += 1;
    assert_eq!(
        system.check_primal(
            limit(49, 4),
            CurlBudgetPrimal {
                curl_numerators: &image,
                ..AXIAL_PRIMAL
            },
        ),
        Err(CurlBudgetError::CurlImageMismatch { row: 10 })
    );
}

#[test]
fn an_adjoint_must_realize_its_image_and_equilibrate_every_column() {
    let mut image = ADJOINT_IMAGE;
    image[10] += 1;
    assert_eq!(
        axial_system().check_adjoint(
            limit(9, 1),
            CurlBudgetAdjoint {
                curl_image: &image,
                ..AXIAL_ADJOINT
            },
        ),
        Err(CurlBudgetError::CurlImageMismatch { row: 10 })
    );
    let mut work = WORK;
    work[4] += 1;
    let system = CurlBudgetSystem::new(5, axial_work(&work), axial_metric()).unwrap();
    assert_eq!(
        system.check_adjoint(limit(9, 1), AXIAL_ADJOINT),
        Err(CurlBudgetError::UnbalancedColumn { column: 4 })
    );
}

#[test]
fn zero_curl_can_meet_a_zero_budget_and_gives_no_quantitative_adjoint() {
    let system = CurlBudgetSystem::new(0, NO_WORK, NO_CURL).unwrap();
    let primal = CurlBudgetPrimal {
        edge_numerators: &[],
        denominator: NonZeroU32::MIN,
        curl_numerators: &[],
    };
    assert_eq!(system.check_primal(limit(0, 1), primal), Ok(()));
    let inconsistent_work = WorkCurlRows {
        coefficients: &[],
        rhs: &[1],
    };
    let system = CurlBudgetSystem::new(0, inconsistent_work, NO_CURL).unwrap();
    let adjoint = CurlBudgetAdjoint {
        lift: &[],
        curl_image: &[],
        work_multipliers: &[1],
    };
    assert_eq!(
        system.check_adjoint(limit(0, 1), adjoint),
        Err(CurlBudgetError::ZeroAdjointEnergy)
    );
}

#[test]
fn registration_checks_caps_layout_and_positive_weights() {
    assert_eq!(
        CurlBudgetSystem::new(65, NO_WORK, NO_CURL).unwrap_err(),
        CurlBudgetError::ColumnLimit { actual: 65 }
    );
    assert_eq!(
        CurlBudgetSystem::new(
            0,
            WorkCurlRows {
                rhs: &[0; 65],
                ..NO_WORK
            },
            NO_CURL,
        )
        .unwrap_err(),
        CurlBudgetError::RowLimit {
            block: WorkCurlBlock::Work,
            actual: 65,
        }
    );
    assert_eq!(
        CurlBudgetSystem::new(
            0,
            NO_WORK,
            CurlBudgetMetric {
                weights: &[1; 65],
                ..NO_CURL
            },
        )
        .unwrap_err(),
        CurlBudgetError::RowLimit {
            block: WorkCurlBlock::Curl,
            actual: 65,
        }
    );
    assert_eq!(
        CurlBudgetSystem::new(
            1,
            NO_WORK,
            CurlBudgetMetric {
                weights: &[1],
                ..NO_CURL
            },
        )
        .unwrap_err(),
        CurlBudgetError::CoefficientShape {
            block: WorkCurlBlock::Curl,
            expected: 1,
            actual: 0,
        }
    );
    assert_eq!(
        CurlBudgetSystem::new(
            0,
            NO_WORK,
            CurlBudgetMetric {
                weights: &[1, 0],
                ..NO_CURL
            },
        )
        .unwrap_err(),
        CurlBudgetError::ZeroWeight { row: 1 }
    );
}

#[test]
fn witness_shapes_are_checked_before_arithmetic() {
    let system = axial_system();
    assert_eq!(
        system.check_primal(
            limit(49, 4),
            CurlBudgetPrimal {
                curl_numerators: &PRIMAL_IMAGE[..10],
                ..AXIAL_PRIMAL
            },
        ),
        Err(CurlBudgetError::WitnessShape {
            vector: CurlBudgetVector::PrimalCurl,
            expected: 11,
            actual: 10,
        })
    );
    assert_eq!(
        system.check_adjoint(
            limit(9, 1),
            CurlBudgetAdjoint {
                work_multipliers: &[0],
                ..AXIAL_ADJOINT
            },
        ),
        Err(CurlBudgetError::WitnessShape {
            vector: CurlBudgetVector::WorkMultipliers,
            expected: 2,
            actual: 1,
        })
    );
}

#[test]
fn out_of_range_primal_comparison_cannot_be_admitted() {
    let metric = CurlBudgetMetric {
        coefficients: &[1; 64],
        weights: &[u32::MAX; 64],
        denominator: NonZeroU32::MIN,
    };
    let system = CurlBudgetSystem::new(1, NO_WORK, metric).unwrap();
    let primal = CurlBudgetPrimal {
        edge_numerators: &[i64::from(i32::MIN)],
        denominator: NonZeroU32::MIN,
        curl_numerators: &[i32::MIN; 64],
    };
    assert_eq!(
        system.check_primal(limit(1, u32::MAX), primal),
        Err(CurlBudgetError::ComparisonOutOfRange)
    );
    assert_eq!(
        system.check_primal(limit(0, 1), primal),
        Err(CurlBudgetError::PrimalExceedsBudget)
    );
}

#[test]
fn out_of_range_adjoint_comparisons_cannot_exclude() {
    let metric = CurlBudgetMetric {
        coefficients: &[1],
        weights: &[u32::MAX],
        denominator: NonZeroU32::MAX,
    };
    let multiplier = i64::from(u32::MAX) * i64::from(i32::MIN);
    let witness = CurlBudgetAdjoint {
        lift: &[i64::from(i32::MIN)],
        curl_image: &[i32::MIN],
        work_multipliers: &[multiplier],
    };
    for (rhs, budget) in [(i32::MAX, limit(0, 1)), (1, limit(u32::MAX, 1))] {
        let rhs = [rhs];
        let system = CurlBudgetSystem::new(
            1,
            WorkCurlRows {
                coefficients: &[1],
                rhs: &rhs,
            },
            metric,
        )
        .unwrap();
        assert_eq!(
            system.check_adjoint(budget, witness),
            Err(CurlBudgetError::ComparisonOutOfRange)
        );
    }
}

#[test]
fn zero_budget_avoids_an_unused_out_of_range_energy_product() {
    let weight = u32::MAX;
    let image = i32::MIN;
    let metric = CurlBudgetMetric {
        coefficients: &[1; 4],
        weights: &[weight; 4],
        denominator: NonZeroU32::MAX,
    };
    let system = CurlBudgetSystem::new(
        1,
        WorkCurlRows {
            coefficients: &[4],
            rhs: &[1],
        },
        metric,
    )
    .unwrap();
    let multiplier = i64::from(weight) * i64::from(image);
    let witness = CurlBudgetAdjoint {
        lift: &[i64::from(image)],
        curl_image: &[image; 4],
        work_multipliers: &[multiplier],
    };
    let energy = 4 * i128::from(weight) * i128::from(image).pow(2);
    assert!(
        energy
            .checked_mul(i128::from(metric.denominator.get()))
            .is_none()
    );
    assert_eq!(system.check_adjoint(limit(0, 1), witness), Ok(()));
}
