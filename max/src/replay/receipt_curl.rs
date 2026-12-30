//! Exact curl budgets for original signed work across a nonmatching mesh chain.

use std::{num::NonZeroU32, ptr};

use crate::replay::curl::{
    CurlBudgetAdjoint, CurlBudgetError, CurlBudgetMetric, CurlBudgetPrimal, FrozenWorkCoordinates,
    FrozenWorkError, FrozenWorkGram, FrozenWorkSource, FrozenWorkTest, ReceiptCurlBudgetError,
    ReceiptCurlBudgetSystem, SquaredCurlBudget, WorkCurlBlock,
};

use super::fixtures::frozen_work_bipyramid as chain;
use super::fixtures::receipt_curl_bipyramid as budget;

use budget::*;

const NO_CURL: CurlBudgetMetric<'static> = CurlBudgetMetric {
    coefficients: &[],
    weights: &[],
    denominator: NonZeroU32::MIN,
};

fn nonzero(value: u32) -> NonZeroU32 {
    NonZeroU32::new(value).unwrap()
}

fn gram(numerators: &[i32], denominator: u32) -> FrozenWorkGram<'_> {
    FrozenWorkGram {
        numerators,
        denominator: nonzero(denominator),
    }
}

fn coordinates(numerators: &[i64], denominator: u32) -> FrozenWorkCoordinates<'_> {
    FrozenWorkCoordinates {
        numerators,
        denominator: nonzero(denominator),
    }
}

fn limit(numerator: u32) -> SquaredCurlBudget {
    SquaredCurlBudget {
        numerator,
        denominator: NonZeroU32::MIN,
    }
}

fn check_action(
    matrix: FrozenWorkGram<'_>,
    source: FrozenWorkCoordinates<'_>,
    result: FrozenWorkCoordinates<'_>,
) {
    FrozenWorkSource::new(result.numerators.len(), matrix, source)
        .unwrap()
        .check_receipt(result)
        .unwrap();
}

#[test]
fn nonmatching_chain_certifies_a_budget_for_the_original_work() {
    let source_a = coordinates(&chain::SOURCE_A, chain::SOURCE_A_DENOMINATOR);
    let native_b = coordinates(&chain::NATIVE_B, chain::NATIVE_B_DENOMINATOR);
    let native_d = coordinates(&chain::NATIVE_D, chain::NATIVE_D_DENOMINATOR);
    let original = FrozenWorkSource::new(
        chain::COLUMNS,
        gram(&chain::GRAM_DA, chain::GRAM_DA_DENOMINATOR),
        source_a,
    )
    .unwrap();
    let frozen = original
        .check_receipt(coordinates(&chain::FROZEN, chain::FROZEN_DENOMINATOR))
        .unwrap();
    let load_b = coordinates(&chain::LOAD_B, chain::LOAD_B_DENOMINATOR);
    check_action(
        gram(&chain::GRAM_BA, chain::GRAM_BA_DENOMINATOR),
        source_a,
        load_b,
    );
    check_action(
        gram(&chain::GRAM_BB, chain::GRAM_BB_DENOMINATOR),
        native_b,
        load_b,
    );
    let after_b = (native_b, frozen);

    let load_d = coordinates(&chain::LOAD_D, chain::LOAD_D_DENOMINATOR);
    check_action(
        gram(&chain::GRAM_DB, chain::GRAM_DB_DENOMINATOR),
        after_b.0,
        load_d,
    );
    let final_source = FrozenWorkSource::new(
        chain::COLUMNS,
        gram(&chain::GRAM_DD, chain::GRAM_DD_DENOMINATOR),
        native_d,
    )
    .unwrap();
    let native_receipt = final_source.check_receipt(load_d).unwrap();
    let after_d = (native_d, after_b.1);
    let test = FrozenWorkTest {
        numerators: &chain::TEST,
        denominator: nonzero(chain::TEST_DENOMINATOR),
    };
    let frozen_work = original.evaluate(&after_d.1, test).unwrap();
    let native_work = final_source.evaluate(&native_receipt, test).unwrap();
    assert_eq!(
        (frozen_work.numerator(), frozen_work.denominator()),
        (chain::DIRECT_WORK_NUMERATOR, chain::DIRECT_WORK_DENOMINATOR)
    );
    assert_eq!(
        (native_work.numerator(), native_work.denominator()),
        (chain::NATIVE_WORK_NUMERATOR, chain::NATIVE_WORK_DENOMINATOR)
    );

    let metric = CurlBudgetMetric {
        coefficients: &CURL,
        weights: &WEIGHTS,
        denominator: nonzero(METRIC_DENOMINATOR),
    };
    let system = {
        let scales = ROW_SCALES.map(nonzero);
        assert_eq!(
            ReceiptCurlBudgetSystem::new(
                &original,
                native_receipt,
                chain::COLUMNS,
                &WORK,
                &scales,
                metric
            )
            .unwrap_err(),
            ReceiptCurlBudgetError::ForeignReceipt
        );
        ReceiptCurlBudgetSystem::new(&original, after_d.1, chain::COLUMNS, &WORK, &scales, metric)
            .unwrap()
    };
    assert!(ptr::eq(system.receipt().origin(), &original));
    assert_eq!(system.cleared_rhs(), RHS);
    assert_eq!(
        original
            .check_receipt(native_receipt.moments())
            .unwrap_err(),
        FrozenWorkError::MomentMismatch { row: 0 }
    );

    let primal = CurlBudgetPrimal {
        edge_numerators: &PRIMAL_NUMERATORS,
        denominator: nonzero(PRIMAL_DENOMINATOR),
        curl_numerators: &PRIMAL_IMAGE,
    };
    let adjoint = CurlBudgetAdjoint {
        lift: &ADJOINT_LIFT,
        curl_image: &ADJOINT_IMAGE,
        work_multipliers: &ADJOINT_MULTIPLIERS,
    };
    assert_eq!(system.check_primal(limit(UPPER_BUDGET), primal), Ok(()));
    assert_eq!(system.check_adjoint(limit(LOWER_BUDGET), adjoint), Ok(()));
    assert_eq!(
        system.check_primal(limit(LOWER_BUDGET), primal),
        Err(CurlBudgetError::PrimalExceedsBudget)
    );
    assert_eq!(
        system.check_adjoint(limit(UPPER_BUDGET), adjoint),
        Err(CurlBudgetError::AdjointDoesNotExclude)
    );

    let whitney = after_d.0.numerators;
    let native_trial: [i64; chain::COLUMNS] = std::array::from_fn(|i| {
        if i == 0 {
            15 * whitney[0]
        } else {
            whitney[i] - whitney[0]
        }
    });
    // The native field fails the first work row before its separate curl image is checked.
    let native_primal = CurlBudgetPrimal {
        edge_numerators: &native_trial,
        denominator: after_d.0.denominator,
        curl_numerators: &[0; WEIGHTS.len()],
    };
    assert_eq!(
        system.check_primal(limit(UPPER_BUDGET), native_primal),
        Err(CurlBudgetError::PrimalWorkMismatch { row: 0 })
    );
}

#[test]
fn signed_row_clearing_preserves_unreduced_moments_and_requires_integrality() {
    let original = FrozenWorkSource::new(1, gram(&[1], 2), coordinates(&[-3], 3)).unwrap();
    let receipt = original.check_receipt(coordinates(&[-4], 8)).unwrap();
    let registered =
        ReceiptCurlBudgetSystem::new(&original, receipt, 1, &[1], &[nonzero(2)], NO_CURL).unwrap();
    assert_eq!(registered.cleared_rhs(), [-1]);
    assert_eq!(
        ReceiptCurlBudgetSystem::new(&original, receipt, 1, &[1], &[nonzero(3)], NO_CURL)
            .unwrap_err(),
        ReceiptCurlBudgetError::FractionalRhs { row: 0 }
    );
}

#[test]
fn row_clearing_checks_both_signed_word_boundaries() {
    for expected in [i32::MIN, i32::MAX] {
        let numerator = [i64::from(expected) * i64::from(u32::MAX)];
        let moment = coordinates(&numerator, u32::MAX);
        let original = FrozenWorkSource::new(1, gram(&[1], 1), moment).unwrap();
        let receipt = original.check_receipt(moment).unwrap();
        let registered =
            ReceiptCurlBudgetSystem::new(&original, receipt, 1, &[1], &[NonZeroU32::MIN], NO_CURL)
                .unwrap();
        assert_eq!(registered.cleared_rhs(), [expected]);
    }
    for numerator in [i64::from(i32::MIN) - 1, i64::from(i32::MAX) + 1, i64::MIN] {
        let numerators = [numerator];
        let moment = coordinates(&numerators, u32::MAX);
        let original = FrozenWorkSource::new(1, gram(&[1], 1), moment).unwrap();
        let receipt = original.check_receipt(moment).unwrap();
        assert_eq!(
            ReceiptCurlBudgetSystem::new(&original, receipt, 1, &[1], &[NonZeroU32::MAX], NO_CURL)
                .unwrap_err(),
            ReceiptCurlBudgetError::RhsOutOfRange { row: 0 }
        );
    }
}

#[test]
fn row_clearing_reports_the_first_invalid_row_after_a_valid_prefix() {
    let original =
        FrozenWorkSource::new(3, gram(&[-2, -1, i32::MIN], 1), coordinates(&[1], 2)).unwrap();
    let moments = [-2, -1, i64::from(i32::MIN)];
    let receipt = original.check_receipt(coordinates(&moments, 2)).unwrap();
    let work = &[1; 3];
    assert_eq!(
        ReceiptCurlBudgetSystem::new(
            &original,
            receipt,
            1,
            work,
            &[nonzero(1), nonzero(1), nonzero(3)],
            NO_CURL,
        )
        .unwrap_err(),
        ReceiptCurlBudgetError::FractionalRhs { row: 1 }
    );
    assert_eq!(
        ReceiptCurlBudgetSystem::new(
            &original,
            receipt,
            1,
            work,
            &[nonzero(1), nonzero(2), nonzero(3)],
            NO_CURL,
        )
        .unwrap_err(),
        ReceiptCurlBudgetError::RhsOutOfRange { row: 2 }
    );
}

#[test]
fn row_scales_and_operator_shapes_match_the_receipt_frame() {
    let original = FrozenWorkSource::new(1, gram(&[1], 1), coordinates(&[1], 1)).unwrap();
    let receipt = original.check_receipt(coordinates(&[1], 1)).unwrap();
    assert_eq!(
        ReceiptCurlBudgetSystem::new(&original, receipt, 1, &[1], &[], NO_CURL).unwrap_err(),
        ReceiptCurlBudgetError::RowScaleShape {
            expected: 1,
            actual: 0
        }
    );
    assert_eq!(
        ReceiptCurlBudgetSystem::new(&original, receipt, 1, &[], &[NonZeroU32::MIN], NO_CURL)
            .unwrap_err(),
        ReceiptCurlBudgetError::CurlBudget(CurlBudgetError::CoefficientShape {
            block: WorkCurlBlock::Work,
            expected: 1,
            actual: 0,
        })
    );
}

#[test]
fn an_equal_registration_cannot_rebind_the_receipt() {
    let table = gram(&[1], 1);
    let values = coordinates(&[1], 1);
    let original = FrozenWorkSource::new(1, table, values).unwrap();
    let other = FrozenWorkSource::new(1, table, values).unwrap();
    let receipt = original.check_receipt(values).unwrap();
    assert_eq!(
        ReceiptCurlBudgetSystem::new(&other, receipt, 1, &[1], &[NonZeroU32::MIN], NO_CURL)
            .unwrap_err(),
        ReceiptCurlBudgetError::ForeignReceipt
    );
}
