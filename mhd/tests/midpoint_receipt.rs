//! The midpoint model is bound to one installed electrical endpoint.

use std::num::NonZeroU32;

use mhd::signed_current_replay::{
    HeatInterval, ReplayLimits,
    midpoint::{MidpointError, MidpointWitness},
};
use mhd::{
    Axis3, Grid3, GridLimits, PeriodicMhd3, SolveOptions, StepBudget, StepLimits, Stokes3Limits,
};

const CURRENT_EXPONENT: i16 = -58;

fn exact_mantissa(value: f64, target: i16) -> i128 {
    let bits = value.to_bits();
    let field = ((bits >> 52) & 0x7ff) as i32;
    let fraction = i128::from(bits & ((1 << 52) - 1));
    assert!(field < 0x7ff);
    if field == 0 && fraction == 0 {
        return 0;
    }
    let (significand, exponent) = if field == 0 {
        (fraction, -1074)
    } else {
        ((1 << 52) + fraction, field - 1075)
    };
    let shift = exponent - i32::from(target);
    let magnitude = if shift >= 0 {
        significand.checked_mul(1_i128 << shift).unwrap()
    } else {
        let divisor = 1_i128 << -shift;
        assert_eq!(significand % divisor, 0);
        significand / divisor
    };
    if bits >> 63 == 0 {
        magnitude
    } else {
        -magnitude
    }
}

#[test]
fn accepted_current_oracle_distinguishes_a_lost_low_bit() {
    let word = exact_mantissa(-1.0, CURRENT_EXPONENT);
    let adjacent = word + 1;
    assert_eq!(word, -(1_i128 << 58));
    assert_eq!(word as f64, adjacent as f64);
    assert_ne!(adjacent, exact_mantissa(-1.0, CURRENT_EXPONENT));
}

#[test]
fn accepted_receipt_keeps_signed_currents_stored_conductances_and_the_original_duration() {
    let grid = Grid3::new(
        [4; 3],
        [4.0, 8.0, 16.0],
        GridLimits {
            cells: 64,
            faces: 192,
        },
    )
    .unwrap();
    let model = PeriodicMhd3::new(grid, 2.0, 0.125, &[3.0; 192], [0.0, 0.125, 0.0]).unwrap();
    let limits = StepLimits {
        fluid: Stokes3Limits {
            workspace_values: 100_000,
            momentum: 1e-12,
            divergence: 1e-12,
            velocity_imaginary: 1e-12,
            pressure_imaginary: 1e-12,
            work_balance: 1e-9,
        },
        electric: SolveOptions {
            tolerance_amperes: 1e-12,
            max_iterations: 200,
        },
        coupling_iterations: NonZeroU32::new(40).unwrap(),
        energy_joules: 1e-9,
    };
    let initial = model
        .grid()
        .faces()
        .map(|face| {
            if face.axis() == Axis3::X {
                let [_, y, _] = model.grid().coordinates(face.tail()).unwrap();
                [1.0, 0.0, -1.0, 0.0][y]
            } else {
                0.0
            }
        })
        .collect();
    let mut state = model
        .state(initial, 2.0_f64.powi(52), limits.fluid.divergence)
        .unwrap();
    let receipt = state
        .advance(1.25, limits, &mut StepBudget::new(1_000_000))
        .unwrap();
    state
        .advance(1.0, limits, &mut StepBudget::new(1_000_000))
        .unwrap();

    assert_eq!(receipt.endpoint_time - receipt.source_time, 1.0);
    assert_eq!(receipt.duration(), 1.25);
    let replay = receipt
        .midpoint_replay(
            CURRENT_EXPONENT,
            ReplayLimits {
                faces: 192,
                cells: 64,
                owners: 64,
            },
        )
        .unwrap();
    let units = replay.units();
    assert_eq!(units.duration_significand.get(), 5);
    assert_eq!(units.duration_exponent, -2);
    assert_eq!(units.resistance_denominator.get(), 3);
    assert_eq!(units.resistance_exponent, -3);
    assert_eq!(units.heat_exponent(), -124);

    let accepted = receipt.electric().currents();
    let z_current_by_y: [_; 4] = std::array::from_fn(|y| {
        let (_, face) = model
            .grid()
            .faces()
            .zip(accepted.faces())
            .find(|(native, _)| {
                native.axis() == Axis3::Z
                    && model.grid().coordinates(native.tail()) == Some([0, y, 0])
            })
            .unwrap();
        exact_mantissa(face.current(), CURRENT_EXPONENT)
    });
    assert!(z_current_by_y[0] > 1 << 53);
    assert!(z_current_by_y[2] < -(1 << 53));
    assert_eq!([z_current_by_y[1], z_current_by_y[3]], [0; 2]);
    for (((native, replayed), saved), &conductance) in model
        .grid()
        .faces()
        .zip(replay.faces())
        .zip(accepted.faces())
        .zip(accepted.circuit().conductances())
    {
        let [_, y, _] = model.grid().coordinates(native.tail()).unwrap();
        let (expected_conductance, expected_coefficient, expected_current) = match native.axis() {
            Axis3::X => (24.0_f64, 1, 0),
            Axis3::Y => (6.0_f64, 4, 0),
            Axis3::Z => (1.5_f64, 16, z_current_by_y[y]),
        };
        assert_eq!(conductance.to_bits(), expected_conductance.to_bits());
        assert_eq!(replayed.resistance(), expected_coefficient);
        assert_eq!(replayed.endpoints(), (native.tail(), native.head()));
        assert_eq!(
            exact_mantissa(saved.current(), CURRENT_EXPONENT),
            expected_current
        );
        assert_eq!(i128::from(replayed.current()), expected_current);
    }
    let mut correction = [0; 192];
    let gradient = [0; 192];
    let potential = [0; 64];
    // Each cell receives two z half-slots with heat (5/4) * I² / (3/2) per face.
    // The z current uses 2^-58 A and one heat unit is (5/3) * 2^-124 J.
    let heat_by_y = z_current_by_y.map(|word| 128 * word.unsigned_abs().pow(2));
    let bounds: [_; 64] = std::array::from_fn(|cell| {
        let [_, y, _] = model.grid().coordinates(cell).unwrap();
        HeatInterval::exact(heat_by_y[y])
    });
    replay
        .verify(
            MidpointWitness {
                correction: &correction,
                gradient: &gradient,
                potential: &potential,
            },
            &bounds,
        )
        .unwrap();
    let (tail, head) = replay.faces()[0].endpoints();
    correction[0] += 1;
    let first = tail.min(head);
    assert_eq!(
        replay.verify(
            MidpointWitness {
                correction: &correction,
                gradient: &gradient,
                potential: &potential
            },
            &bounds
        ),
        Err(MidpointError::Unbalanced {
            cell: first,
            difference: if first == tail { -1 } else { 1 }
        })
    );
}
