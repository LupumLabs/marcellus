//! Exact replay and evolution-semantics controls for quadratic reads.

use std::{array, num::NonZeroU64};

use crate::replay::euler::switched_quadratic_read::{
    Basis, Equation, Error, MAX_COLUMNS, MAX_DIMENSION, Model, Square, Table, Vector, verify,
};

fn vector(numerators: &[i128], denominator: u64) -> Vector<'_> {
    Vector {
        numerators,
        denominator: NonZeroU64::new(denominator).unwrap(),
    }
}

fn square(numerators: &[i128], denominator: u64) -> Square<'_> {
    Square {
        numerators,
        denominator: NonZeroU64::new(denominator).unwrap(),
    }
}

fn read_numerator(read: &[i128; 9], field: &[i128; 9]) -> i128 {
    read.iter().zip(field).map(|(a, b)| a * b).sum()
}

#[test]
fn fifth_order_witness_refutes_the_truncated_span() {
    let rates = [[0i128, 1, 3], [3, 2, 0]];
    let read = [-10, 24, 40, 24, -90, -15, 40, -15, 2];
    for order in 0..5 {
        for word in 0..(1 << order) {
            let field = array::from_fn(|entry| {
                let (a, b) = (entry / 3, entry % 3);
                (0..order)
                    .map(|k| {
                        let mode = (word >> k) & 1;
                        -rates[mode][a] - rates[mode][b]
                    })
                    .product()
            });
            assert_eq!(read_numerator(&read, &field), 0);
        }
    }
    let fifth = array::from_fn(|k| (-rates[0][k / 3] - rates[0][k % 3]).pow(5));
    assert_eq!(read_numerator(&read, &fifth), 2 * -720);

    let generators = [
        square(&[0, 0, 0, 0, 1, 0, 0, 0, 3], 1),
        square(&[3, 0, 0, 0, 2, 0, 0, 0, 0], 1),
    ];
    let model = Model {
        initial: vector(&[1, 1, 1], 1),
        read: square(&read, 2),
        generators: &generators,
    };

    let columns: [i128; 45] = array::from_fn(|k| {
        let (order, entry) = (k / 9, k % 9);
        (-rates[0][entry / 3] - rates[0][entry % 3]).pow(order as u32)
    });
    let mut action_a = [0; 25];
    for j in 0..4 {
        action_a[(j + 1) * 5 + j] = 1;
    }
    let action_b: [i128; 25] =
        array::from_fn(|k| -action_a[k] - if k / 5 == k % 5 { 6 } else { 0 });
    let basis = Basis {
        columns: vector(&columns, 1),
        seed: vector(&[1, 0, 0, 0, 0], 1),
        actions: &[square(&action_a, 1), square(&action_b, 1)],
    };
    assert_eq!(
        verify(&model, &basis).unwrap_err(),
        Error::Equation(Equation::Action {
            generator: 0,
            column: 4,
            coordinate: (0, 1),
        }),
    );
}

#[test]
fn midpoint_step_has_a_different_quadratic_read_from_the_exact_flow() {
    let read = [0, 0, 1, 0, -2, 0, 1, 0, 0];
    let model = Model {
        initial: vector(&[1, 1, 1], 1),
        read: square(&read, 2),
        generators: &[square(&[0, 0, 0, 0, 1, 0, 0, 0, 2], 1)],
    };
    let mut columns = [0; 45];
    for a in 0..3 {
        for b in 0..3 {
            columns[(a + b) * 9 + a * 3 + b] = 1;
        }
    }
    let mut coefficients = [0; 25];
    for k in 0..5 {
        coefficients[k * 5 + k] = -(k as i128);
    }
    let basis = Basis {
        columns: vector(&columns, 1),
        seed: vector(&[1, 1, 1, 1, 1], 1),
        actions: &[square(&coefficients, 1)],
    };
    let admitted = verify(&model, &basis).unwrap();
    assert_eq!(admitted.model(), &model);
    assert_eq!(admitted.basis(), &basis);

    // At h = 1, the midpoint equation is 2(y - x) = -L(x + y).
    // Both states are scaled by three below.
    let endpoint = [3, 1, 0];
    for (rate, value) in [0, 1, 2].into_iter().zip(endpoint) {
        assert_eq!(2 * (value - 3), -rate * (value + 3));
    }
    let midpoint_outer = array::from_fn(|k| endpoint[k / 3] * endpoint[k % 3]);
    // The read is -2/(2 * 3²).
    assert_eq!(read_numerator(&read, &midpoint_outer), -2);
}

#[test]
fn nonnormal_generator_uses_the_transpose_and_column_coordinates() {
    let model = Model {
        initial: vector(&[0, 1], 2),
        read: square(&[0, 2, -2, 0], 2),
        generators: &[square(&[0, 2, 0, 0], 2), square(&[1, 0, 0, 2], 1)],
    };
    let nilpotent_action = square(&[0, 0, 0, -5, 0, 0, 0, -10, 0], 5);
    let diagonal_action = square(&[-12, 0, 0, 0, -9, 0, 0, 0, -6], 3);
    let basis = Basis {
        columns: vector(&[0, 0, 0, 3, 0, 3, 3, 0, 3, 0, 0, 0], 3),
        seed: vector(&[1, 0, 0], 4),
        actions: &[nilpotent_action, diagonal_action],
    };
    assert!(verify(&model, &basis).is_ok());

    let visible_model = Model {
        read: square(&[0, 2, -2, 1], 2),
        ..model
    };
    assert_eq!(
        verify(&visible_model, &basis).unwrap_err(),
        Error::Equation(Equation::Read(0)),
    );
    let wrong_actions = Basis {
        actions: &[square(&[0, -5, 0, 0, 0, -10, 0, 0, 0], 5), diagonal_action],
        ..basis
    };
    assert_eq!(
        verify(&model, &wrong_actions).unwrap_err(),
        Error::Equation(Equation::Action {
            generator: 0,
            column: 0,
            coordinate: (0, 1),
        }),
    );
    let wrong_second_action = Basis {
        actions: &[nilpotent_action, square(&[0; 9], 1)],
        ..basis
    };
    assert_eq!(
        verify(&model, &wrong_second_action).unwrap_err(),
        Error::Equation(Equation::Action {
            generator: 1,
            column: 0,
            coordinate: (1, 1),
        }),
    );
}

#[test]
fn row_major_read_weights_distinguish_asymmetric_columns() {
    let model = Model {
        initial: vector(&[0, 1], 1),
        read: square(&[0, 0, 1, 0], 1),
        generators: &[square(&[1, 0, 0, 2], 1)],
    };
    let basis = Basis {
        columns: vector(&[0, 0, 0, 1, 0, 1, 0, 0], 1),
        seed: vector(&[1, 0], 1),
        actions: &[square(&[-4, 0, 0, -3], 1)],
    };
    assert!(verify(&model, &basis).is_ok());
    let transposed_read = Model {
        read: square(&[0, 1, 0, 0], 1),
        ..model
    };
    assert_eq!(
        verify(&transposed_read, &basis).unwrap_err(),
        Error::Equation(Equation::Read(1)),
    );
}

#[test]
fn an_empty_span_admits_only_the_zero_initial_state() {
    let model = Model {
        initial: vector(&[0], 1),
        read: square(&[1], 1),
        generators: &[square(&[2], 1)],
    };
    let basis = Basis {
        columns: vector(&[], 1),
        seed: vector(&[], 1),
        actions: &[square(&[], 1)],
    };
    assert!(verify(&model, &basis).is_ok());
    let nonzero = Model {
        initial: vector(&[1], 1),
        ..model
    };
    assert_eq!(
        verify(&nonzero, &basis).unwrap_err(),
        Error::Equation(Equation::Seed(0, 0)),
    );
}

#[test]
fn large_denominators_compare_without_cross_product_overflow() {
    let d = u64::MAX - 1;
    let model = Model {
        initial: vector(&[2], d),
        read: square(&[0], 1),
        generators: &[square(&[1], d)],
    };
    let basis = Basis {
        columns: vector(&[1], d / 2),
        seed: vector(&[2], d),
        actions: &[square(&[-1], d / 2)],
    };
    assert!(verify(&model, &basis).is_ok());
}

#[test]
fn minimum_numerator_compares_equal_across_denominators() {
    const HALF_MAGNITUDE: i128 = 1 << 126;
    let model = Model {
        initial: vector(&[0], 1),
        read: square(&[0], 1),
        generators: &[square(&[HALF_MAGNITUDE], 2)],
    };
    let basis = Basis {
        columns: vector(&[1], 1),
        seed: vector(&[0], 1),
        actions: &[square(&[-HALF_MAGNITUDE], 1)],
    };
    assert!(verify(&model, &basis).is_ok());
}

#[test]
fn generator_partial_sum_overflow_refuses_exact_cancellation() {
    const HALF_MAGNITUDE: i128 = 1 << 126;
    let generator = [
        -HALF_MAGNITUDE,
        HALF_MAGNITUDE,
        -HALF_MAGNITUDE,
        HALF_MAGNITUDE,
    ];
    let model = Model {
        initial: vector(&[0, 0], 1),
        read: square(&[0; 4], 1),
        generators: &[square(&generator, 1)],
    };
    let basis = Basis {
        columns: vector(&[1; 4], 1),
        seed: vector(&[0], 1),
        actions: &[square(&[0], 1)],
    };
    // The generator has zero row sums. The second partial subtraction overflows.
    assert_eq!(
        verify(&model, &basis).unwrap_err(),
        Error::Overflow(Equation::Action {
            generator: 0,
            column: 0,
            coordinate: (0, 0),
        }),
    );
}

#[test]
fn a_true_seed_equation_can_be_refused_for_overflow() {
    let large = [1i128 << 64];
    let model = Model {
        initial: vector(&large, 1),
        read: square(&[0], 1),
        generators: &[],
    };
    let basis = Basis {
        columns: vector(&large, 1),
        seed: vector(&large, 1),
        actions: &[],
    };
    // Both sides of the seed equation are 2^128 in the rational checker.
    assert_eq!(
        verify(&model, &basis).unwrap_err(),
        Error::Overflow(Equation::Seed(0, 0)),
    );
}

#[test]
fn seed_dot_product_overflow_is_refused_when_the_expected_product_fits() {
    let large = [1i128 << 64];
    let model = Model {
        initial: vector(&[0], 1),
        read: square(&[0], 1),
        generators: &[],
    };
    let basis = Basis {
        columns: vector(&large, 1),
        seed: vector(&large, 1),
        actions: &[],
    };
    assert_eq!(
        verify(&model, &basis).unwrap_err(),
        Error::Overflow(Equation::Seed(0, 0)),
    );
}

#[test]
fn read_partial_sum_overflow_refuses_exact_cancellation() {
    let model = Model {
        initial: vector(&[0, 0], 1),
        read: square(&[1; 4], 1),
        generators: &[],
    };
    let basis = Basis {
        columns: vector(&[i128::MAX, 1, -1, -i128::MAX], 1),
        seed: vector(&[0], 1),
        actions: &[],
    };
    assert_eq!(
        verify(&model, &basis).unwrap_err(),
        Error::Overflow(Equation::Read(0)),
    );
}

#[test]
fn refuses_short_second_generator_and_action_tables() {
    let zero = square(&[0], 1);
    let short = square(&[], 1);
    let model = Model {
        initial: vector(&[0], 1),
        read: zero,
        generators: &[zero, zero],
    };
    let basis = Basis {
        columns: vector(&[1], 1),
        seed: vector(&[0], 1),
        actions: &[zero, zero],
    };
    let short_generator = Model {
        generators: &[zero, short],
        ..model
    };
    let short_action = Basis {
        actions: &[zero, short],
        ..basis
    };
    assert_eq!(
        verify(&short_generator, &basis).unwrap_err(),
        Error::Shape {
            table: Table::Generator(1),
            expected: 1,
            actual: 0,
        },
    );
    assert_eq!(
        verify(&model, &short_action).unwrap_err(),
        Error::Shape {
            table: Table::Action(1),
            expected: 1,
            actual: 0,
        },
    );
}

#[test]
fn refuses_bad_shapes_and_limits_before_checked_arithmetic() {
    let model = Model {
        initial: vector(&[i128::MIN], 1),
        read: square(&[0], 1),
        generators: &[square(&[0], 1)],
    };
    let basis = Basis {
        columns: vector(&[1], 1),
        seed: vector(&[1], 1),
        actions: &[square(&[0], 1)],
    };
    assert_eq!(
        verify(&model, &basis).unwrap_err(),
        Error::Overflow(Equation::Seed(0, 0)),
    );
    let missing_action = Basis {
        actions: &[],
        ..basis
    };
    assert_eq!(
        verify(&model, &missing_action).unwrap_err(),
        Error::Shape {
            table: Table::Actions,
            actual: 0,
            expected: 1,
        },
    );
    let too_wide = Model {
        initial: vector(&[0; MAX_DIMENSION + 1], 1),
        ..model
    };
    assert_eq!(
        verify(&too_wide, &basis).unwrap_err(),
        Error::DimensionLimit(MAX_DIMENSION + 1),
    );
    let too_many_columns = Basis {
        seed: vector(&[0; MAX_COLUMNS + 1], 1),
        ..basis
    };
    assert_eq!(
        verify(&model, &too_many_columns).unwrap_err(),
        Error::ColumnLimit(MAX_COLUMNS + 1),
    );
}
