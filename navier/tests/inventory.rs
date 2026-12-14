use navier::inventory::{InventoryBudget, InventoryError, InventoryPolicy, InventorySide};
use num_bigint::BigUint;
use proptest::prelude::*;

fn scaled(value: f64) -> BigUint {
    let word = value.to_bits();
    let exponent = ((word >> 52) & 0x7ff) as usize;
    let fraction = word & ((1 << 52) - 1);
    if exponent == 0 {
        BigUint::from(fraction)
    } else {
        BigUint::from((1 << 52) | fraction) << (exponent - 1)
    }
}

fn drift(source: &[f64], candidate: &[f64]) -> BigUint {
    let source: BigUint = source.iter().map(|&value| scaled(value)).sum();
    let candidate: BigUint = candidate.iter().map(|&value| scaled(value)).sum();
    if source < candidate {
        candidate - source
    } else {
        source - candidate
    }
}

fn from_limbs(limbs: &[u64]) -> BigUint {
    BigUint::from_bytes_le(
        &limbs
            .iter()
            .flat_map(|limb| limb.to_le_bytes())
            .collect::<Vec<_>>(),
    )
}

fn nonnegative_word() -> impl Strategy<Value = f64> {
    prop_oneof![
        Just(-0.0),
        Just(0.0),
        Just(f64::MAX),
        (0_u64..2047, 0_u64..(1 << 52))
            .prop_map(|(exponent, fraction)| f64::from_bits((exponent << 52) | fraction)),
    ]
}

#[test]
fn rounded_sum_cannot_hide_a_lost_unit() {
    let source = [1e16, 1.0];
    let candidate = [1e16, 0.0];
    assert_eq!(source.iter().sum::<f64>(), candidate.iter().sum::<f64>());
    let mut budget = InventoryBudget::new(3);
    assert_eq!(
        InventoryPolicy::new(2, 0, 1)
            .unwrap()
            .check(&source, &candidate, &mut budget),
        Err(InventoryError::Drift)
    );
    let report = InventoryPolicy::new(2, 1, 1)
        .unwrap()
        .check(&source, &candidate, &mut budget)
        .unwrap();
    assert_eq!(
        from_limbs(report.scaled_drift()),
        BigUint::from(1_u8) << 1074
    );
    assert!(!report.is_exact());
    assert_eq!(
        InventoryPolicy::new(2, 1, 2)
            .unwrap()
            .check(&source, &candidate, &mut budget),
        Err(InventoryError::Drift)
    );
    assert_eq!(budget.remaining(), 0);
}

#[test]
fn rational_thresholds_are_exact_and_inclusive() {
    let mut budget = InventoryBudget::new(10);
    let half = InventoryPolicy::new(1, 1, 2).unwrap();
    assert!(half.check(&[0.0], &[0.5], &mut budget).is_ok());
    assert_eq!(
        half.check(&[0.0], &[0.5_f64.next_up()], &mut budget),
        Err(InventoryError::Drift)
    );
    // The stored approximation of 1/3 is below 1/3, while that of 1/10 is above.
    assert!(
        InventoryPolicy::new(1, 1, 3)
            .unwrap()
            .check(&[0.0], &[1.0 / 3.0], &mut budget)
            .is_ok()
    );
    assert_eq!(
        InventoryPolicy::new(1, 1, 10)
            .unwrap()
            .check(&[0.0], &[0.1], &mut budget),
        Err(InventoryError::Drift)
    );
    let one = InventoryPolicy::new(1, u64::MAX, u64::MAX).unwrap();
    assert!(one.check(&[0.0], &[1.0], &mut budget).is_ok());
    assert_eq!(
        one.check(&[0.0], &[1.0_f64.next_up()], &mut budget),
        Err(InventoryError::Drift)
    );
}

#[test]
fn signed_zeros_retain_bits_and_subnormals_retain_value() {
    let source = [-0.0, f64::from_bits(1)];
    let candidate = [0.0, 0.0];
    let mut budget = InventoryBudget::new(4);
    let report = InventoryPolicy::new(2, 1, u64::MAX)
        .unwrap()
        .check(&source, &candidate, &mut budget)
        .unwrap();
    assert_eq!(from_limbs(report.scaled_drift()), BigUint::from(1_u8));
    assert!(!report.is_exact());
    assert_eq!(source[0].to_bits(), (-0.0_f64).to_bits());
    assert_eq!(candidate[0].to_bits(), 0.0_f64.to_bits());
    assert_eq!(
        InventoryPolicy::new(2, 0, 1)
            .unwrap()
            .check(&source, &candidate, &mut budget),
        Err(InventoryError::Drift)
    );
    assert_eq!(
        InventoryPolicy::new(1, u64::MAX, 1).unwrap().check(
            &[0.0],
            &[-f64::from_bits(1)],
            &mut budget
        ),
        Err(InventoryError::Negative {
            side: InventorySide::Candidate,
            cell: 0
        })
    );
}

#[test]
fn full_width_accumulation_and_comparison_do_not_overflow() {
    let full = [f64::MAX; 64];
    let mut budget = InventoryBudget::new(3);
    let policy = InventoryPolicy::new(64, u64::MAX, u64::MAX).unwrap();
    let report = policy.check(&full, &full, &mut budget).unwrap();
    assert!(report.is_exact());
    assert_eq!(
        policy.check(&full, &[0.0; 64], &mut budget),
        Err(InventoryError::Drift)
    );
    let mut next = full;
    next[63] = f64::MAX.next_down();
    assert_eq!(
        policy.check(&full, &next, &mut budget),
        Err(InventoryError::Drift)
    );
}

#[test]
fn malformed_metadata_and_nonfinite_words_are_structured_refusals() {
    for actual in [0, 65, usize::MAX] {
        for denominator in [0, 1, u64::MAX] {
            assert_eq!(
                InventoryPolicy::new(actual, 0, denominator),
                Err(InventoryError::Dimension { actual })
            );
        }
    }
    for cells in [1, 64] {
        assert_eq!(
            InventoryPolicy::new(cells, 0, 0),
            Err(InventoryError::Denominator)
        );
        for numerator in [0, u64::MAX] {
            for denominator in [1, u64::MAX] {
                let policy = InventoryPolicy::new(cells, numerator, denominator).unwrap();
                assert_eq!(policy.cells(), cells);
                assert_eq!(policy.tolerance().0, numerator);
                assert_eq!(policy.tolerance().1.get(), denominator);
            }
        }
    }
    let policy = InventoryPolicy::new(2, 0, 1).unwrap();
    let mut budget = InventoryBudget::new(20);
    for (source, candidate, side) in [
        (&[0.0][..], &[0.0, 0.0][..], InventorySide::Source),
        (&[0.0, 0.0][..], &[0.0][..], InventorySide::Candidate),
    ] {
        assert_eq!(
            policy.check(source, candidate, &mut budget),
            Err(InventoryError::Shape {
                side,
                expected: 2,
                actual: 1
            })
        );
    }
    for value in [
        f64::NAN,
        f64::INFINITY,
        f64::NEG_INFINITY,
        f64::from_bits(0x7ff0_0000_0000_0001),
    ] {
        for side in [InventorySide::Source, InventorySide::Candidate] {
            let bad = [0.0, value];
            let good = [0.0, 0.0];
            let (source, candidate) = match side {
                InventorySide::Source => (&bad, &good),
                InventorySide::Candidate => (&good, &bad),
            };
            assert_eq!(
                policy.check(source, candidate, &mut budget),
                Err(InventoryError::Nonfinite { side, cell: 1 })
            );
        }
    }
}

#[test]
fn charge_precedes_checking_and_refusals_do_not_refund_work() {
    let policy = InventoryPolicy::new(1, 0, 1).unwrap();
    let mut budget = InventoryBudget::new(1);
    assert!(policy.check(&[], &[], &mut budget).is_err());
    assert_eq!(budget.remaining(), 0);
    assert_eq!(
        policy.check(&[], &[], &mut budget),
        Err(InventoryError::Work)
    );
    assert_eq!(budget.remaining(), 0);
    let mut budget = InventoryBudget::new(u64::MAX);
    assert!(policy.check(&[0.0], &[0.0], &mut budget).is_ok());
    assert_eq!(budget.remaining(), u64::MAX - 1);
}

#[test]
fn first_refusal_follows_cells_then_sides() {
    let policy = InventoryPolicy::new(2, 0, 1).unwrap();
    for (source, candidate, expected) in [
        (
            [-1.0, f64::NAN],
            [f64::NAN, 0.0],
            InventoryError::Negative {
                side: InventorySide::Source,
                cell: 0,
            },
        ),
        (
            [f64::MAX, f64::NAN],
            [-1.0, 0.0],
            InventoryError::Negative {
                side: InventorySide::Candidate,
                cell: 0,
            },
        ),
        (
            [-0.0, f64::NEG_INFINITY],
            [0.0, -1.0],
            InventoryError::Nonfinite {
                side: InventorySide::Source,
                cell: 1,
            },
        ),
    ] {
        let mut budget = InventoryBudget::new(1);
        assert_eq!(
            policy.check(&source, &candidate, &mut budget),
            Err(expected)
        );
        assert_eq!(budget.remaining(), 0);
    }
    let mut budget = InventoryBudget::new(1);
    assert_eq!(
        policy.check(&[f64::NAN, 0.0], &[], &mut budget),
        Err(InventoryError::Shape {
            side: InventorySide::Candidate,
            expected: 2,
            actual: 0
        })
    );
    assert_eq!(budget.remaining(), 0);
}

proptest! {
    #[test]
    fn arbitrary_buffers_report_the_first_domain_refusal(
        pairs in prop::collection::vec((any::<u64>(), any::<u64>()), 1..=64),
    ) {
        let (source, candidate): (Vec<_>, Vec<_>) = pairs.iter()
            .map(|&(source, candidate)| (f64::from_bits(source), f64::from_bits(candidate)))
            .unzip();
        let expected = source.iter().zip(&candidate).enumerate().find_map(|(cell, (&source, &candidate))| {
            [(InventorySide::Source, source), (InventorySide::Candidate, candidate)]
                .into_iter().find_map(|(side, value)| {
                    if !value.is_finite() {
                        Some(InventoryError::Nonfinite { side, cell })
                    } else if value < 0.0 {
                        Some(InventoryError::Negative { side, cell })
                    } else {
                        None
                    }
                })
        });
        let mut budget = InventoryBudget::new(1);
        let result = InventoryPolicy::new(source.len(), 0, 1).unwrap()
            .check(&source, &candidate, &mut budget);
        match expected {
            Some(error) => prop_assert_eq!(result, Err(error)),
            None => {
                let exact_drift = drift(&source, &candidate);
                if exact_drift == BigUint::from(0_u8) {
                    prop_assert_eq!(from_limbs(result.unwrap().scaled_drift()), exact_drift);
                } else {
                    prop_assert_eq!(result, Err(InventoryError::Drift));
                }
            }
        }
        prop_assert_eq!(budget.remaining(), 0);
        let returned_words: Vec<_> = source.iter().zip(&candidate)
            .map(|(&source, &candidate)| (source.to_bits(), candidate.to_bits())).collect();
        prop_assert_eq!(returned_words, pairs);
    }

    #[test]
    fn every_word_obeys_the_binary64_domain(word in any::<u64>()) {
        let value = f64::from_bits(word);
        let mut budget = InventoryBudget::new(1);
        let result = InventoryPolicy::new(1, 0, 1).unwrap().check(&[value], &[value], &mut budget);
        if !value.is_finite() {
            prop_assert_eq!(result, Err(InventoryError::Nonfinite { side: InventorySide::Source, cell: 0 }));
        } else if value < 0.0 {
            prop_assert_eq!(result, Err(InventoryError::Negative { side: InventorySide::Source, cell: 0 }));
        } else {
            prop_assert!(result.is_ok());
        }
        prop_assert_eq!(budget.remaining(), 0);
    }

    #[test]
    fn comparison_and_summary_match_independent_big_integers(
        pairs in prop::collection::vec((nonnegative_word(), nonnegative_word()), 1..=64),
        numerator in any::<u64>(),
        denominator in 1_u64..=u64::MAX,
        permute in any::<bool>(),
    ) {
        let (source, mut candidate): (Vec<_>, Vec<_>) = pairs.into_iter().unzip();
        if permute { candidate = source.iter().rev().copied().collect(); }
        let exact_drift = drift(&source, &candidate);
        let accepted = &exact_drift * BigUint::from(denominator) <= BigUint::from(numerator) << 1074;
        let policy = InventoryPolicy::new(source.len(), numerator, denominator).unwrap();
        let mut budget = InventoryBudget::new(1);
        let result = policy.check(&source, &candidate, &mut budget);
        prop_assert_eq!(result.is_ok(), accepted);
        match result {
            Ok(report) => {
                prop_assert_eq!(report.policy(), policy);
                prop_assert_eq!(report.is_exact(), exact_drift == BigUint::from(0_u8));
                prop_assert_eq!(from_limbs(report.scaled_drift()), exact_drift);
            }
            Err(error) => prop_assert_eq!(error, InventoryError::Drift),
        }
    }

    #[test]
    fn finite_word_decode_matches_independent_big_integer(value in nonnegative_word()) {
        let policy = InventoryPolicy::new(1, u64::MAX, 1).unwrap();
        let mut budget = InventoryBudget::new(1);
        let result = policy.check(&[0.0], &[value], &mut budget);
        let expected = scaled(value);
        if expected <= BigUint::from(u64::MAX) << 1074 {
            prop_assert_eq!(from_limbs(result.unwrap().scaled_drift()), expected);
        } else {
            prop_assert_eq!(result, Err(InventoryError::Drift));
        }
    }
}
