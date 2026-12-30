//! Exact production and bounded arithmetic controls for implicit Euler rows.

use std::num::NonZeroU32;

use crate::replay::euler::implicit_euler_rows::{Duration, Error, ForwardRow, MAX_ROWS, produce};

fn row(numerators: &[u32], denominator: u32) -> ForwardRow<'_> {
    ForwardRow {
        numerators,
        denominator: NonZeroU32::new(denominator).unwrap(),
    }
}

fn duration(numerator: u32, denominator: u32) -> Duration {
    Duration {
        numerator,
        denominator: NonZeroU32::new(denominator).unwrap(),
    }
}

#[test]
fn zero_duration_returns_the_exact_identity() {
    let forward = [row(&[2, 2], 4), row(&[3, 6], 9)];
    let result = produce(&forward, duration(1, u32::MAX), duration(0, u32::MAX)).unwrap();

    assert_eq!(result.row_count(), 2);
    assert_eq!(result.denominator().get(), 1);
    assert_eq!(result.row(0).unwrap(), &[1, 0]);
    assert_eq!(result.row(1).unwrap(), &[0, 1]);
    assert_eq!(result.get(1, 0), Some(0));
    assert_eq!(result.get(1, 2), None);
    assert_eq!(result.row(usize::MAX), None);
}

#[test]
fn near_one_gamma_preserves_the_asymmetric_rows_and_right_identity() {
    let forward = [row(&[1, 1], 2), row(&[1, 2], 3)];
    let result = produce(&forward, duration(1, 1), duration(u32::MAX, 1)).unwrap();

    let denominator = result.denominator().get();
    assert_eq!(denominator, 21_474_836_481);
    assert_eq!(result.row(0).unwrap(), &[8_589_934_596, 12_884_901_885]);
    assert_eq!(result.row(1).unwrap(), &[8_589_934_590, 12_884_901_891]);

    // Check the right product against independently cleared forward weights.
    let a = u128::from(u32::MAX);
    let b = a + 1;
    let forward_over_six = [[3_u128, 3], [2, 4]];
    for i in 0..2 {
        assert_eq!(result.row(i).unwrap().iter().sum::<u128>(), denominator);
        for j in 0..2 {
            let weighted = forward_over_six
                .iter()
                .enumerate()
                .map(|(k, forward_row)| result.get(i, k).unwrap() * forward_row[j])
                .sum::<u128>();
            assert_eq!(
                6 * b * result.get(i, j).unwrap(),
                a * weighted + 6 * (b - a) * denominator * u128::from(i == j),
            );
        }
    }
}

#[test]
fn a_sparse_cycle_produces_all_positive_implicit_weights() {
    let forward = [
        row(&[0, 1, 0, 0], 1),
        row(&[0, 0, 1, 0], 1),
        row(&[0, 0, 0, 1], 1),
        row(&[1, 0, 0, 0], 1),
    ];
    let result = produce(&forward, duration(2, 4), duration(3, 6)).unwrap();

    // With gamma = 1/2, the geometric weights repeat around the cycle.
    let denominator = result.denominator().get();
    for i in 0..4 {
        for (offset, expected) in [8, 4, 2, 1].into_iter().enumerate() {
            assert_eq!(
                15 * result.get(i, (i + offset) % 4).unwrap(),
                denominator * expected,
            );
        }
        assert_eq!(result.row(i).unwrap().iter().sum::<u128>(), denominator);
    }
}

#[test]
fn a_cycle_fits_at_the_dimension_limit() {
    let mut weights = [[0; MAX_ROWS]; MAX_ROWS];
    for (i, weights) in weights.iter_mut().enumerate() {
        weights[(i + 1) % MAX_ROWS] = 1;
    }
    let forward = weights.each_ref().map(|weights| row(weights, 1));
    let result = produce(&forward, duration(1, 1), duration(1, 1)).unwrap();

    assert_eq!(result.row_count(), MAX_ROWS);
    let cycle_mass = (1_u128 << MAX_ROWS) - 1;
    let denominator = result.denominator().get();
    for i in 0..MAX_ROWS {
        for offset in 0..MAX_ROWS {
            let mass = 1_u128 << (MAX_ROWS - 1 - offset);
            assert_eq!(
                cycle_mass * result.get(i, (i + offset) % MAX_ROWS).unwrap(),
                denominator * mass,
            );
        }
    }
}

#[test]
fn invalid_forward_inputs_refuse_even_at_zero_implicit_duration() {
    let one = duration(1, 1);
    let zero = duration(0, 1);
    assert_eq!(produce(&[], one, zero), Err(Error::EmptyMatrix));
    assert_eq!(
        produce(&[row(&[1], 1); MAX_ROWS + 1], one, zero),
        Err(Error::TooManyRows),
    );
    assert_eq!(
        produce(&[row(&[1, 0], 1), row(&[1], 1)], one, zero),
        Err(Error::RowWidth(1)),
    );
    assert_eq!(
        produce(&[row(&[1, 0], 1), row(&[u32::MAX, 2], 1)], one, zero),
        Err(Error::RowMass(1)),
    );
    assert_eq!(
        produce(&[row(&[1], 1)], zero, zero),
        Err(Error::ZeroForwardDuration),
    );
}

#[test]
fn exact_rows_can_exceed_the_elimination_range() {
    let forward = [row(&[0, 1], 1), row(&[1, 0], 1)];

    // Both durations fit, while the first pivot square exceeds i128.
    assert_eq!(
        produce(&forward, duration(1, u32::MAX), duration(u32::MAX, 1)),
        Err(Error::EliminationOverflow),
    );
}

#[test]
fn exact_rows_can_exceed_the_residual_range() {
    let forward = [row(&[1, 0], 1), row(&[1, 0], 1)];

    // Elimination succeeds here. The residual multiplies before cancellation.
    assert_eq!(
        produce(&forward, duration(1, u32::MAX), duration(u32::MAX, 1)),
        Err(Error::ResidualOverflow),
    );
}
