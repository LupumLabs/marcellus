//! Frozen signed-work receipts across independent tetrahedral meshes.

use std::{num::NonZeroU32, ptr};

use crate::replay::curl::{
    FrozenWorkCoordinates, FrozenWorkError, FrozenWorkGram, FrozenWorkSource, FrozenWorkTest,
    FrozenWorkValue,
};

use super::fixtures::frozen_work_bipyramid as bipyramid;

use bipyramid::*;

fn gram(numerators: &[i32], denominator: u32) -> FrozenWorkGram<'_> {
    FrozenWorkGram {
        numerators,
        denominator: NonZeroU32::new(denominator).unwrap(),
    }
}

fn values(numerators: &[i64], denominator: u32) -> FrozenWorkCoordinates<'_> {
    FrozenWorkCoordinates {
        numerators,
        denominator: NonZeroU32::new(denominator).unwrap(),
    }
}

fn test(numerators: &[i32], denominator: u32) -> FrozenWorkTest<'_> {
    FrozenWorkTest {
        numerators,
        denominator: NonZeroU32::new(denominator).unwrap(),
    }
}

fn fraction(work: FrozenWorkValue) -> (i128, u64) {
    (work.numerator(), work.denominator())
}

#[test]
fn original_signed_work_survives_both_nonmatching_projections() {
    let source_a = values(&SOURCE_A, SOURCE_A_DENOMINATOR);
    let native_b = values(&NATIVE_B, NATIVE_B_DENOMINATOR);
    let native_d = values(&NATIVE_D, NATIVE_D_DENOMINATOR);
    let query = test(&TEST, TEST_DENOMINATOR);
    let original =
        FrozenWorkSource::new(COLUMNS, gram(&GRAM_DA, GRAM_DA_DENOMINATOR), source_a).unwrap();
    let receipt = original
        .check_receipt(values(&FROZEN, FROZEN_DENOMINATOR))
        .unwrap();
    let expected = (DIRECT_WORK_NUMERATOR, DIRECT_WORK_DENOMINATOR);
    assert_eq!(
        fraction(original.evaluate(&receipt, query).unwrap()),
        expected
    );

    let load_b = values(&LOAD_B, LOAD_B_DENOMINATOR);
    FrozenWorkSource::new(COLUMNS, gram(&GRAM_BA, GRAM_BA_DENOMINATOR), source_a)
        .unwrap()
        .check_receipt(load_b)
        .unwrap();
    FrozenWorkSource::new(COLUMNS, gram(&GRAM_BB, GRAM_BB_DENOMINATOR), native_b)
        .unwrap()
        .check_receipt(load_b)
        .unwrap();
    let after_b = (native_b, receipt);
    assert_eq!(
        fraction(original.evaluate(&after_b.1, query).unwrap()),
        expected
    );

    let load_d = values(&LOAD_D, LOAD_D_DENOMINATOR);
    FrozenWorkSource::new(COLUMNS, gram(&GRAM_DB, GRAM_DB_DENOMINATOR), after_b.0)
        .unwrap()
        .check_receipt(load_d)
        .unwrap();
    let final_source =
        FrozenWorkSource::new(COLUMNS, gram(&GRAM_DD, GRAM_DD_DENOMINATOR), native_d).unwrap();
    let final_receipt = final_source.check_receipt(load_d).unwrap();
    let after_d = (native_d, after_b.1);
    let original_work = fraction(original.evaluate(&after_d.1, query).unwrap());
    let native_work = fraction(final_source.evaluate(&final_receipt, query).unwrap());
    assert_eq!(original_work, expected);
    assert_eq!(
        native_work,
        (NATIVE_WORK_NUMERATOR, NATIVE_WORK_DENOMINATOR)
    );
    assert_ne!(original_work.0.signum(), native_work.0.signum());
    assert!(ptr::eq(after_d.1.origin(), &original));
    assert_eq!(
        original.evaluate(&final_receipt, query).unwrap_err(),
        FrozenWorkError::ForeignReceipt
    );
    assert_eq!(
        original.check_receipt(final_receipt.moments()).unwrap_err(),
        FrozenWorkError::MomentMismatch { row: 0 }
    );
}

#[test]
fn equal_registration_data_cannot_change_a_receipts_origin() {
    let first = FrozenWorkSource::new(1, gram(&[2], 3), values(&[9], 1)).unwrap();
    let second = FrozenWorkSource::new(1, gram(&[2], 3), values(&[9], 1)).unwrap();
    let receipt = first.check_receipt(values(&[6], 1)).unwrap();
    assert_eq!(
        second.evaluate(&receipt, test(&[1], 1)).unwrap_err(),
        FrozenWorkError::ForeignReceipt
    );
    let admitted = second.check_receipt(receipt.moments()).unwrap();
    assert!(ptr::eq(admitted.origin(), &second));
}

#[test]
fn signed_work_keeps_independent_rational_scales() {
    let source = FrozenWorkSource::new(1, gram(&[3], 2), values(&[-14], 7)).unwrap();
    let receipt = source.check_receipt(values(&[-33], 11)).unwrap();
    assert_eq!(
        fraction(source.evaluate(&receipt, test(&[2], 13)).unwrap()),
        (-66, 143)
    );
}

#[test]
fn every_claimed_row_is_bound_to_the_source() {
    let source = FrozenWorkSource::new(2, gram(&[2, 3], 1), values(&[-4], 1)).unwrap();
    assert_eq!(
        source.check_receipt(values(&[-8, 12], 1)).unwrap_err(),
        FrozenWorkError::MomentMismatch { row: 1 }
    );
}

#[test]
fn an_overwide_cross_product_proves_a_mismatch() {
    let mut entries = [0; 128];
    entries[64..].fill(i32::MIN);
    // The second row's exact cross product is ±2^128. Wrapping would
    // turn either product into the claimed zero moment.
    for (coefficient, denominator) in [(i64::MIN, 1 << 28), (1 << 62, 1 << 29)] {
        let source_values = [coefficient; 64];
        let source = FrozenWorkSource::new(
            2,
            gram(&entries, u32::MAX),
            values(&source_values, u32::MAX),
        )
        .unwrap();
        assert_eq!(
            source
                .check_receipt(values(&[0, 0], denominator))
                .unwrap_err(),
            FrozenWorkError::MomentMismatch { row: 1 }
        );
    }
}

#[test]
fn maximum_evaluation_uses_the_full_signed_accumulator() {
    let mut entries = [0; 64 * 64];
    for i in 0..64 {
        entries[i * 65] = 1;
    }
    let source =
        FrozenWorkSource::new(64, gram(&entries, u32::MAX), values(&[i64::MIN; 64], 1)).unwrap();
    let receipt = source
        .check_receipt(values(&[i64::MIN; 64], u32::MAX))
        .unwrap();
    let work = source
        .evaluate(&receipt, test(&[i32::MIN; 64], u32::MAX))
        .unwrap();
    assert_eq!(fraction(work), (1_i128 << 100, u64::from(u32::MAX).pow(2)));
}

#[test]
fn empty_bases_have_zero_work() {
    let source = FrozenWorkSource::new(2, gram(&[], 7), values(&[], 3)).unwrap();
    let receipt = source.check_receipt(values(&[0, 0], 23)).unwrap();
    assert_eq!(
        fraction(source.evaluate(&receipt, test(&[7, -4], 11)).unwrap()),
        (0, 253)
    );
    let source = FrozenWorkSource::new(0, gram(&[], 13), values(&[1], 19)).unwrap();
    let receipt = source.check_receipt(values(&[], 29)).unwrap();
    assert_eq!(
        fraction(source.evaluate(&receipt, test(&[], 3)).unwrap()),
        (0, 87)
    );
}

#[test]
fn registration_and_queries_enforce_both_basis_shapes() {
    assert_eq!(
        FrozenWorkSource::new(0, gram(&[], 1), values(&[0; 65], 1)).unwrap_err(),
        FrozenWorkError::SourceLimit { actual: 65 }
    );
    assert_eq!(
        FrozenWorkSource::new(65, gram(&[], 1), values(&[], 1)).unwrap_err(),
        FrozenWorkError::TestLimit { actual: 65 }
    );
    assert_eq!(
        FrozenWorkSource::new(1, gram(&[], 1), values(&[1], 1)).unwrap_err(),
        FrozenWorkError::GramShape {
            expected: 1,
            actual: 0
        }
    );
    let source = FrozenWorkSource::new(1, gram(&[2], 1), values(&[1], 1)).unwrap();
    assert_eq!(
        source.check_receipt(values(&[], 1)).unwrap_err(),
        FrozenWorkError::MomentShape {
            expected: 1,
            actual: 0
        }
    );
    let receipt = source.check_receipt(values(&[2], 1)).unwrap();
    assert_eq!(
        source.evaluate(&receipt, test(&[0, 1], 1)).unwrap_err(),
        FrozenWorkError::TestShape {
            expected: 1,
            actual: 2
        }
    );
}
