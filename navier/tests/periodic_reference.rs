use navier::periodic::PeriodicTransport;
use navier::reference::operations::FiniteBinary64;
use navier::reference::rhs::AuditBudget;
use navier::reference::transport::FaceOverflow;
use navier::reference::transport::periodic::{InputError, Overflow, Periodic, Rate};
use proptest::prelude::*;

fn finite(word: u64) -> FiniteBinary64 {
    FiniteBinary64::from_bits(word).unwrap()
}

fn reference(source: &[u64], right: u64, left: u64) -> Result<Vec<u64>, Overflow> {
    let source: Vec<_> = source.iter().copied().map(finite).collect();
    Periodic::new(&source, finite(right), finite(left))
        .unwrap()
        .evaluate()
        .map(|result| {
            result
                .values()
                .iter()
                .map(|value| value.to_bits())
                .collect()
        })
}

fn native(source: &[u64], right: u64, left: u64) -> Result<Vec<u64>, Overflow> {
    let right = f64::from_bits(right);
    let left = f64::from_bits(left);
    let mut result = vec![0.0; source.len()];
    for cell in 0..source.len() {
        let next = (cell + 1) % source.len();
        let p = right * f64::from_bits(source[cell]);
        if !p.is_finite() {
            return Err(Overflow {
                face: cell,
                stage: FaceOverflow::RightProduct,
            });
        }
        let q = left * f64::from_bits(source[next]);
        if !q.is_finite() {
            return Err(Overflow {
                face: cell,
                stage: FaceOverflow::LeftProduct,
            });
        }
        let flux = p - q;
        if !flux.is_finite() {
            return Err(Overflow {
                face: cell,
                stage: FaceOverflow::Flux,
            });
        }
        let a = result[cell] - flux;
        if !a.is_finite() {
            return Err(Overflow {
                face: cell,
                stage: FaceOverflow::LeftAccumulator,
            });
        }
        let b = result[next] + flux;
        if !b.is_finite() {
            return Err(Overflow {
                face: cell,
                stage: FaceOverflow::RightAccumulator,
            });
        }
        result[cell] = a;
        result[next] = b;
    }
    Ok(result.into_iter().map(f64::to_bits).collect())
}

#[test]
fn admission_checks_shape_then_right_and_left_rates() {
    let negative = finite((-f64::from_bits(1)).to_bits());
    for count in [0, 1, 2, 65] {
        let source = vec![FiniteBinary64::ZERO; count];
        assert!(matches!(Periodic::new(&source, negative, negative),
            Err(InputError::Dimension { actual }) if actual == count));
    }
    let source = [FiniteBinary64::ZERO; 3];
    assert!(matches!(
        Periodic::new(&source, negative, negative),
        Err(InputError::NegativeRate { rate: Rate::Right })
    ));
    assert!(matches!(
        Periodic::new(&source, FiniteBinary64::ZERO, negative),
        Err(InputError::NegativeRate { rate: Rate::Left })
    ));
    assert!(Periodic::new(&source, finite((-0.0_f64).to_bits()), FiniteBinary64::ZERO).is_ok());
}

#[test]
fn wraparound_reuses_the_first_cell_accumulator() {
    let source = [1.0, 2.0, 3.0].map(f64::to_bits);
    assert_eq!(
        reference(&source, 1.0_f64.to_bits(), 0),
        Ok([2.0, -1.0, -1.0].map(f64::to_bits).to_vec())
    );
}

#[test]
fn zero_initialization_and_signed_sources_preserve_native_bits() {
    for count in [3, 64] {
        let source: Vec<_> = (0..count)
            .map(|i| if i % 2 == 0 { 0 } else { 1_u64 << 63 })
            .collect();
        for right in [0, 1_u64 << 63, 1.0_f64.to_bits()] {
            for left in [0, 1_u64 << 63, 1.0_f64.to_bits()] {
                assert_eq!(
                    reference(&source, right, left),
                    native(&source, right, left)
                );
            }
        }
        assert_eq!(reference(&vec![0; count], 0, 0), Ok(vec![0; count]));
    }
}

#[test]
fn first_overflow_reports_the_face_and_operation() {
    let max = f64::MAX;
    for (source, right, left, face, stage) in [
        (
            [max, 0.0, 0.0],
            2.0_f64,
            0.0_f64,
            0,
            FaceOverflow::RightProduct,
        ),
        ([0.0, max, 0.0], 0.0, 2.0, 0, FaceOverflow::LeftProduct),
        ([max, -max, 0.0], 1.0, 1.0, 0, FaceOverflow::Flux),
        ([-max, max, 0.0], 1.0, 0.0, 1, FaceOverflow::LeftAccumulator),
        (
            [-max, 0.0, max],
            1.0,
            0.0,
            2,
            FaceOverflow::RightAccumulator,
        ),
    ] {
        let source = source.map(f64::to_bits);
        let expected = Err(Overflow { face, stage });
        assert_eq!(
            reference(&source, right.to_bits(), left.to_bits()),
            expected
        );
        assert_eq!(native(&source, right.to_bits(), left.to_bits()), expected);
    }
    let mut source = [0; 64];
    source[63] = max.to_bits();
    assert_eq!(
        reference(&source, 2.0_f64.to_bits(), 0),
        Err(Overflow {
            face: 63,
            stage: FaceOverflow::RightProduct
        })
    );
}

#[test]
fn rounded_products_are_retained_through_the_ring() {
    let epsilon = 2.0_f64.powi(-27);
    let source = [1.0 - epsilon, 1.0, -epsilon].map(f64::to_bits);
    let right = (1.0 + epsilon).to_bits();
    let left = 1.0_f64.to_bits();
    assert_eq!(
        reference(&source, right, left),
        native(&source, right, left)
    );
}

#[test]
fn captured_native_rhs_words_match_the_reference_loop() {
    for cells in [3, 4, 7, 16, 64] {
        let model = PeriodicTransport::new(cells, cells as f64, 0.25, -0.125).unwrap();
        let values: Vec<_> = (0..cells)
            .map(|i| match i % 5 {
                0 => -0.0,
                1 => f64::from_bits(1),
                2 => -0.5,
                3 => 1.0 + f64::EPSILON,
                _ => 4.0,
            })
            .collect();
        let captured = model
            .rhs_audited(&values, &mut AuditBudget::new(1))
            .unwrap();
        let words = captured.audit().words();
        assert_eq!(
            reference(words.source, words.right_rate, words.left_rate).unwrap(),
            words.derivative
        );
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(32))]

    #[test]
    fn bounded_ring_matches_sequential_native_words(
        source in prop::collection::vec(any::<u64>().prop_filter("finite source",
            |word| f64::from_bits(*word).is_finite()), 3..=64),
        right in any::<u64>().prop_filter("nonnegative finite rate", |word| {
            let value = f64::from_bits(*word); value.is_finite() && value >= 0.0
        }),
        left in any::<u64>().prop_filter("nonnegative finite rate", |word| {
            let value = f64::from_bits(*word); value.is_finite() && value >= 0.0
        }),
    ) {
        prop_assert_eq!(reference(&source, right, left), native(&source, right, left));
    }
}
