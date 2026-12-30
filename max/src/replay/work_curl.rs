//! Exact work and curl certificate regressions.

use super::fixtures::work_curl_bipyramid as bipyramid;

use std::num::NonZeroU64;

use crate::replay::curl::{WorkCurlBlock::*, WorkCurlError::*};
use crate::replay::curl::{WorkCurlRows, WorkCurlSystem};
use bipyramid::*;

const COLUMNS: usize = 5;
const ZERO_CURL: [i32; 9] = [0; 9];
const EMPTY: WorkCurlRows<'static> = rows(&[], &[]);

const fn rows<'a>(coefficients: &'a [i32], rhs: &'a [i32]) -> WorkCurlRows<'a> {
    WorkCurlRows { coefficients, rhs }
}

#[test]
fn generic_nonmatching_bipyramid_has_an_exact_dual() {
    let system = WorkCurlSystem::new(
        COLUMNS,
        rows(&GENERIC_WORK, &GENERIC_RHS),
        rows(&CURL, &ZERO_CURL),
    )
    .unwrap();
    assert_eq!(system.check_dual(&GENERIC_Y, &GENERIC_Z), Ok(()));

    let mut shifted = GENERIC_Z;
    shifted[8] = 1;
    assert_eq!(
        system.check_dual(&GENERIC_Y, &shifted),
        Err(DualNonzeroColumn { column: 3 })
    );
}

#[test]
fn raw_axial_probes_are_blind_but_fixed_axial_radial_probes_detect_the_same_split() {
    let curl = rows(&CURL, &ZERO_CURL);
    let denominator = NonZeroU64::new(BLIND_AXIAL_DENOMINATOR).unwrap();
    let axial =
        WorkCurlSystem::new(COLUMNS, rows(&BLIND_AXIAL_WORK, &BLIND_AXIAL_RHS), curl).unwrap();
    assert_eq!(axial.check_primal(&BLIND_AXIAL_V, denominator), Ok(()));

    let fixed =
        WorkCurlSystem::new(COLUMNS, rows(&BLIND_FIXED_WORK, &BLIND_FIXED_RHS), curl).unwrap();
    assert_eq!(fixed.check_dual(&BLIND_FIXED_Y, &BLIND_FIXED_Z), Ok(()));
    assert_eq!(
        fixed.check_primal(&BLIND_AXIAL_V, denominator),
        Err(PrimalMismatch {
            block: Work,
            row: 1
        })
    );
}

#[test]
fn coincident_bipyramid_has_a_closed_primal() {
    let system = WorkCurlSystem::new(
        COLUMNS,
        rows(&COINCIDENT_WORK, &COINCIDENT_RHS),
        rows(&CURL, &ZERO_CURL),
    )
    .unwrap();
    assert_eq!(
        system.check_primal(
            &COINCIDENT_V,
            NonZeroU64::new(COINCIDENT_DENOMINATOR).unwrap()
        ),
        Ok(())
    );
}

#[test]
fn primal_checks_work_and_nonzero_curl_rows() {
    // Prescribe the exact moments and circulations of the inward r0 edge field.
    let v = [0, 0, 1, 0, 0];
    let work_rhs = [GENERIC_WORK[2], GENERIC_WORK[COLUMNS + 2]];
    let curl_rhs = [1, 0, 0, 1, 0, 0, -1, -1, 0];
    let work = rows(&GENERIC_WORK, &work_rhs);
    let curl = rows(&CURL, &curl_rhs);
    let system = WorkCurlSystem::new(COLUMNS, work, curl).unwrap();
    assert_eq!(system.check_primal(&v, NonZeroU64::MIN), Ok(()));

    let wrong_work_rhs = [work_rhs[0], work_rhs[1] + 1];
    let wrong_work =
        WorkCurlSystem::new(COLUMNS, rows(&GENERIC_WORK, &wrong_work_rhs), curl).unwrap();
    assert_eq!(
        wrong_work.check_primal(&v, NonZeroU64::MIN),
        Err(PrimalMismatch {
            block: Work,
            row: 1
        })
    );

    let mut wrong_curl_rhs = curl_rhs;
    wrong_curl_rhs[8] = -1;
    let wrong_curl = WorkCurlSystem::new(COLUMNS, work, rows(&CURL, &wrong_curl_rhs)).unwrap();
    assert_eq!(
        wrong_curl.check_primal(&v, NonZeroU64::MIN),
        Err(PrimalMismatch {
            block: Curl,
            row: 8
        })
    );
}

#[test]
fn rejects_dimension_caps_and_malformed_coefficient_blocks() {
    let over_limit = [0; 65];
    let oversized = rows(&[], &over_limit);
    assert_eq!(
        WorkCurlSystem::new(65, oversized, oversized).unwrap_err(),
        ColumnLimit { actual: 65 }
    );
    assert_eq!(
        WorkCurlSystem::new(0, oversized, EMPTY).unwrap_err(),
        RowLimit {
            block: Work,
            actual: 65
        }
    );
    assert_eq!(
        WorkCurlSystem::new(0, EMPTY, oversized).unwrap_err(),
        RowLimit {
            block: Curl,
            actual: 65
        }
    );
    assert_eq!(
        WorkCurlSystem::new(2, rows(&[1], &[1]), EMPTY).unwrap_err(),
        CoefficientShape {
            block: Work,
            expected: 2,
            actual: 1
        }
    );
    assert_eq!(
        WorkCurlSystem::new(2, EMPTY, rows(&[1, 2, 3], &[1])).unwrap_err(),
        CoefficientShape {
            block: Curl,
            expected: 2,
            actual: 3
        }
    );
}

#[test]
fn rejects_malformed_witness_vectors() {
    let system = WorkCurlSystem::new(2, rows(&[1, 0], &[1]), rows(&[1, 2], &[0])).unwrap();
    assert_eq!(
        system.check_primal(&[1], NonZeroU64::MIN),
        Err(PrimalShape {
            expected: 2,
            actual: 1
        })
    );
    assert_eq!(
        system.check_dual(&[], &[0]),
        Err(DualShape {
            block: Work,
            expected: 1,
            actual: 0
        })
    );
    assert_eq!(
        system.check_dual(&[0], &[0, 1]),
        Err(DualShape {
            block: Curl,
            expected: 1,
            actual: 2
        })
    );
}

#[test]
fn empty_dimensions_obey_the_same_certificate_equalities() {
    let empty = WorkCurlSystem::new(0, EMPTY, EMPTY).unwrap();
    assert_eq!(empty.check_primal(&[], NonZeroU64::MIN), Ok(()));
    assert_eq!(empty.check_dual(&[], &[]), Err(DualZeroPairing));

    let contradiction = WorkCurlSystem::new(0, EMPTY, rows(&[], &[-1])).unwrap();
    assert_eq!(contradiction.check_dual(&[], &[1]), Ok(()));
    assert_eq!(
        contradiction.check_primal(&[], NonZeroU64::MIN),
        Err(PrimalMismatch {
            block: Curl,
            row: 0
        })
    );
}

#[test]
fn primal_at_column_cap_handles_signed_extrema_and_the_maximum_denominator() {
    let coefficients = [i32::MIN; 64];
    let system = WorkCurlSystem::new(64, rows(&coefficients, &[i32::MIN]), EMPTY).unwrap();
    let mut numerators = [0; 64];
    // These sum to 2^64 − 1 after cancellation.
    numerators[..31].fill(i64::MAX);
    numerators[31..60].fill(i64::MIN);
    numerators[60] = 30;
    let denominator = NonZeroU64::new(u64::MAX).unwrap();
    assert_eq!(system.check_primal(&numerators, denominator), Ok(()));
    numerators[60] -= 1;
    assert_eq!(
        system.check_primal(&numerators, denominator),
        Err(PrimalMismatch {
            block: Work,
            row: 0
        })
    );
}

#[test]
fn dual_at_both_row_caps_distinguishes_zero_from_unit_residuals() {
    let coefficients = [i32::MIN; 64];
    let work = rows(&coefficients, &coefficients);
    let mut y = [i64::MIN; 64];
    let mut z = [i64::MAX; 64];
    // Both blocks contain wide products and their complete sum is zero.
    y[62..].fill(0);
    z[62..].copy_from_slice(&[61, 1]);

    let system = WorkCurlSystem::new(1, work, rows(&coefficients, &coefficients)).unwrap();
    assert_eq!(system.check_dual(&y, &z), Err(DualZeroPairing));

    let mut near = coefficients;
    near[63] += 1;
    let pairing_one = WorkCurlSystem::new(1, work, rows(&coefficients, &near)).unwrap();
    assert_eq!(pairing_one.check_dual(&y, &z), Ok(()));

    let column_one = WorkCurlSystem::new(1, work, rows(&near, &near)).unwrap();
    assert_eq!(
        column_one.check_dual(&y, &z),
        Err(DualNonzeroColumn { column: 0 })
    );
}
