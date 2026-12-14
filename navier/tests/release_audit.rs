use navier::reference::Register;
use navier::reference::release::CoordinateError;
use navier::reference::release::audit::{
    AuditBudget, AuditError, Component, Residual, Words, evaluate,
};
use num_bigint::{BigInt, BigUint};
use proptest::prelude::*;

const MAX_WORD: u64 = 0x7fef_ffff_ffff_ffff;

fn integer<const N: usize>(value: &Register<N>) -> BigUint {
    BigUint::from_bytes_le(
        &value
            .limbs()
            .iter()
            .flat_map(|word| word.to_le_bytes())
            .collect::<Vec<_>>(),
    )
}

fn scaled(word: u64) -> BigUint {
    let exponent = (word >> 52) & 0x7ff;
    let fraction = word & ((1_u64 << 52) - 1);
    if exponent == 0 {
        BigUint::from(fraction)
    } else {
        BigUint::from((1_u64 << 52) + fraction) << (exponent - 1) as usize
    }
}

fn expected(words: Words<'_>) -> BigUint {
    let length = scaled(words.length);
    let stock = scaled(words.stock);
    let numerator = scaled(words.position) * words.source.len();
    let left: usize = (&numerator / &length).try_into().unwrap();
    let remainder = numerator % &length;
    let right = (left + 1) % words.source.len();
    let mut result = BigUint::from(0_u8);
    for (cell, (&source, &candidate)) in words.source.iter().zip(words.candidate).enumerate() {
        let weight = if cell == left {
            &length - &remainder
        } else if cell == right {
            remainder.clone()
        } else {
            BigUint::from(0_u8)
        };
        let delta = BigInt::from(scaled(candidate)) - BigInt::from(scaled(source));
        let error = BigInt::from(length.clone()) * delta - BigInt::from(&stock * weight);
        result += error.magnitude();
    }
    result
}

fn check(words: Words<'_>) -> BigUint {
    let mut budget = AuditBudget::new(2);
    let result = evaluate(words, &mut budget).unwrap();
    assert_eq!(budget.remaining(), 1);
    check_residual(words, &result)
}

fn check_residual(words: Words<'_>, result: &Residual<'_>) -> BigUint {
    assert!(std::ptr::eq(result.words().source, words.source));
    assert!(std::ptr::eq(result.words().candidate, words.candidate));
    assert_eq!(result.words().length, words.length);
    assert_eq!(result.words().position, words.position);
    assert_eq!(result.words().stock, words.stock);
    assert_eq!(integer(result.scaled_length()), scaled(words.length));
    let numerator = integer(result.numerator());
    assert_eq!(numerator, expected(words));
    assert!(numerator.bits() <= 4203);
    numerator
}

fn invalid_word(word: u64, component: Component) -> Option<AuditError> {
    let value = f64::from_bits(word);
    if !value.is_finite() {
        Some(AuditError::Nonfinite { component })
    } else if value < 0.0 {
        Some(AuditError::Negative { component })
    } else {
        None
    }
}

// Native comparisons provide an admission oracle independent of integer decoding.
fn refusal(words: Words<'_>) -> Option<AuditError> {
    if !(3..=64).contains(&words.source.len()) {
        return Some(AuditError::Dimension {
            actual: words.source.len(),
        });
    }
    if words.candidate.len() != words.source.len() {
        return Some(AuditError::Shape {
            source_cells: words.source.len(),
            candidate_cells: words.candidate.len(),
        });
    }
    for (word, component) in [
        (words.length, Component::Length),
        (words.position, Component::Position),
        (words.stock, Component::Stock),
    ] {
        if let Some(error) = invalid_word(word, component) {
            return Some(error);
        }
        if component == Component::Position {
            if f64::from_bits(word) >= f64::from_bits(words.length) {
                return Some(AuditError::Coordinate(CoordinateError::Position));
            }
        } else if f64::from_bits(word) == 0.0 {
            return Some(AuditError::Zero { component });
        }
    }
    for (cell, (&source, &candidate)) in words.source.iter().zip(words.candidate).enumerate() {
        for (word, component) in [
            (source, Component::Source { cell }),
            (candidate, Component::Candidate { cell }),
        ] {
            if let Some(error) = invalid_word(word, component) {
                return Some(error);
            }
        }
    }
    None
}

fn word() -> impl Strategy<Value = u64> {
    prop_oneof![
        any::<u64>(),
        0_u64..=MAX_WORD,
        prop::sample::select(vec![
            0,
            (-0.0_f64).to_bits(),
            1,
            1.0_f64.to_bits(),
            MAX_WORD,
            f64::INFINITY.to_bits(),
            f64::NEG_INFINITY.to_bits(),
            f64::NAN.to_bits(),
            (-f64::NAN).to_bits(),
        ]),
    ]
}

#[test]
fn exact_center_split_and_periodic_seam() {
    for (position, candidate) in [
        (0.0, [1.0, 0.0, 0.0, 0.0]),
        (0.25, [0.75, 0.25, 0.0, 0.0]),
        (3.5, [0.5, 0.0, 0.0, 0.5]),
    ] {
        let candidate = candidate.map(f64::to_bits);
        assert_eq!(
            check(Words {
                source: &[0; 4],
                candidate: &candidate,
                length: 4.0_f64.to_bits(),
                position: f64::to_bits(position),
                stock: 1.0_f64.to_bits(),
            }),
            BigUint::from(0_u8)
        );
    }
}

#[test]
fn absorbed_stock_wrong_support_and_remote_mutation() {
    let unit = BigUint::from(1_u8) << 1074;
    let length = 4.0_f64.to_bits();
    let denominator = &unit * scaled(length);
    let source = [1.0e300_f64.to_bits(), 0, 0, 0];
    assert_eq!(
        check(Words {
            source: &source,
            candidate: &source,
            length,
            position: 0,
            stock: 1.0_f64.to_bits(),
        }),
        denominator
    );
    assert_eq!(
        check(Words {
            source: &[0; 4],
            candidate: &[0, 0, 1.0_f64.to_bits(), 0],
            length,
            position: 0,
            stock: 1.0_f64.to_bits(),
        }),
        &denominator * 2_u8
    );
    assert_eq!(
        check(Words {
            source: &[0; 4],
            candidate: &[1.0_f64.to_bits(), 0, 0, 2.0_f64.to_bits()],
            length,
            position: 0,
            stock: 1.0_f64.to_bits(),
        }),
        denominator * 2_u8
    );
}

#[test]
fn subnormal_split_and_signed_zero() {
    assert_eq!(
        check(Words {
            source: &[0, 1_u64 << 63, 0, 0],
            candidate: &[1_u64 << 63, 0, 0, 0],
            length: 4,
            position: 1,
            stock: 1,
        }),
        BigUint::from(4_u8)
    );
    assert_eq!(
        check(Words {
            source: &[0; 3],
            candidate: &[0; 3],
            length: 2,
            position: 1,
            stock: 1,
        }),
        BigUint::from(2_u8)
    );
}

#[test]
fn maximal_numerator_needs_4203_bits() {
    let numerator = check(Words {
        source: &[MAX_WORD; 64],
        candidate: &[0; 64],
        length: MAX_WORD,
        position: 0,
        stock: MAX_WORD,
    });
    assert_eq!(numerator, scaled(MAX_WORD).pow(2) * 65_u8);
    assert_eq!(numerator.bits(), 4203);
}

#[test]
fn positions_on_both_sides_of_a_rounded_center_keep_the_exact_residual() {
    let center = (1.0_f64 / 3.0).to_bits();
    let length = 1.0_f64.to_bits();
    let stock = 1.0_f64.to_bits();
    for position in [center, center + 1] {
        let numerator = check(Words {
            source: &[0; 3],
            candidate: &[0, stock, 0],
            length,
            position,
            stock,
        });
        let displacement = BigInt::from(scaled(position) * 3_u8) - BigInt::from(scaled(length));
        assert_ne!(numerator, BigUint::from(0_u8));
        assert_eq!(numerator, displacement.magnitude() * scaled(stock) * 2_u8);
    }
}

#[test]
fn all_dimensions_and_support_locations_include_negative_changes() {
    for cells in 3..=64 {
        let source = vec![8.0_f64.to_bits(); cells];
        let candidate = (0..cells)
            .map(|i| ((i % 11) as f64).to_bits())
            .collect::<Vec<_>>();
        for left in 0..cells {
            check(Words {
                source: &source,
                candidate: &candidate,
                length: (cells as f64).to_bits(),
                position: (left as f64 + 0.5).to_bits(),
                stock: 3.0_f64.to_bits(),
            });
        }
    }
}

#[test]
fn admission_priority_and_spent_credit() {
    let valid = Words {
        source: &[0; 3],
        candidate: &[0; 3],
        length: 1.0_f64.to_bits(),
        position: 0,
        stock: 1.0_f64.to_bits(),
    };
    let cases = [
        (
            Words {
                source: &[],
                candidate: &[],
                length: f64::NAN.to_bits(),
                ..valid
            },
            AuditError::Dimension { actual: 0 },
        ),
        (
            Words {
                candidate: &[],
                length: f64::NAN.to_bits(),
                ..valid
            },
            AuditError::Shape {
                source_cells: 3,
                candidate_cells: 0,
            },
        ),
        (
            Words {
                length: (-f64::NAN).to_bits(),
                ..valid
            },
            AuditError::Nonfinite {
                component: Component::Length,
            },
        ),
        (
            Words {
                length: (-0.0_f64).to_bits(),
                ..valid
            },
            AuditError::Zero {
                component: Component::Length,
            },
        ),
        (
            Words {
                position: (-1.0_f64).to_bits(),
                ..valid
            },
            AuditError::Negative {
                component: Component::Position,
            },
        ),
        (
            Words {
                position: valid.length,
                stock: 0,
                ..valid
            },
            AuditError::Coordinate(CoordinateError::Position),
        ),
        (
            Words { stock: 0, ..valid },
            AuditError::Zero {
                component: Component::Stock,
            },
        ),
        (
            Words {
                source: &[0, f64::NAN.to_bits(), 0],
                candidate: &[0, f64::NEG_INFINITY.to_bits(), 0],
                ..valid
            },
            AuditError::Nonfinite {
                component: Component::Source { cell: 1 },
            },
        ),
        (
            Words {
                candidate: &[0, 0, (-1.0_f64).to_bits()],
                ..valid
            },
            AuditError::Negative {
                component: Component::Candidate { cell: 2 },
            },
        ),
    ];
    for (words, expected) in cases {
        let mut budget = AuditBudget::new(1);
        assert_eq!(evaluate(words, &mut budget).unwrap_err(), expected);
        assert_eq!(budget.remaining(), 0);
        assert_eq!(
            evaluate(words, &mut budget).unwrap_err(),
            AuditError::Exhausted
        );
        assert_eq!(budget.remaining(), 0);
    }
}

proptest! {
    #[test]
    fn arbitrary_words_return_with_exact_refusal_priority_and_credit(
        pairs in prop_oneof![
            prop::collection::vec((word(), word()), 0..=66),
            prop::collection::vec((0_u64..=MAX_WORD, 0_u64..=MAX_WORD), 3..=64),
        ],
        candidate_length in prop::option::of(0_usize..=66),
        length in word(), position in word(), stock in word(),
        credit in prop_oneof![Just(0_usize), Just(1), Just(usize::MAX), any::<usize>()],
    ) {
        let (source, mut candidate): (Vec<_>, Vec<_>) = pairs.into_iter().unzip();
        if let Some(length) = candidate_length {
            candidate.resize(length, 0);
        }
        let words = Words { source: &source, candidate: &candidate, length, position, stock };
        let expected = if credit == 0 { Some(AuditError::Exhausted) } else { refusal(words) };
        let mut budget = AuditBudget::new(credit);
        let result = evaluate(words, &mut budget);
        prop_assert_eq!(budget.remaining(), credit.saturating_sub(1));
        prop_assert_eq!(result.as_ref().err(), expected.as_ref());
        if let Ok(residual) = result {
            check_residual(words, &residual);
        }
    }

    #[test]
    fn complete_residual_matches_independent_signed_integer_sum(
        pairs in prop::collection::vec((0_u64..=MAX_WORD, 0_u64..=MAX_WORD), 3..=64),
        length in 1_u64..=MAX_WORD, stock in 1_u64..=MAX_WORD, position in any::<u64>(),
    ) {
        let (source, candidate): (Vec<_>, Vec<_>) = pairs.into_iter().unzip();
        check(Words { source: &source, candidate: &candidate, length, position: position % length, stock });
    }
}
