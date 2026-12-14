//! Exterior-flow replay in native periodic face order on an accepted receipt.

use std::num::{NonZeroU32, NonZeroU128};

use max::{Axis, Node};
use mhd::signed_current_replay::exterior::*;
use mhd::{
    Axis3, Grid3, GridLimits, PeriodicMhd3, SolveOptions, StepBudget, StepLimits, Stokes3Limits,
};

const CELLS: usize = 4 * 4 * 4;
const FACES: usize = 3 * CELLS;

fn fraction(numerator: i128, denominator: u128) -> Rational {
    Rational::new(numerator, NonZeroU128::new(denominator).unwrap()).unwrap()
}

#[test]
fn periodic_seam_uses_original_face_records_and_the_saved_step_duration() {
    let grid = Grid3::new(
        [4; 3],
        [4.0; 3],
        GridLimits {
            cells: CELLS,
            faces: FACES,
        },
    )
    .unwrap();
    let model = PeriodicMhd3::new(grid, 1.0, 1.0, &[1.0; FACES], [0.0; 3]).unwrap();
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
        coupling_iterations: NonZeroU32::new(4).unwrap(),
        energy_joules: 1e-9,
    };
    let mut state = model
        .state(vec![0.0; FACES], 2.0_f64.powi(52), limits.fluid.divergence)
        .unwrap();
    let receipt = state
        .advance(1.25, limits, &mut StepBudget::new(1_000_000))
        .unwrap();
    assert_eq!(receipt.endpoint_time - receipt.source_time, 1.0);
    let duration = Rational::from_f64(receipt.duration()).unwrap();
    assert_eq!(duration, fraction(5, 4));

    let grid = model.grid();
    let [tail, head, next_tail, next_head] =
        [[0, 0, 3], [0, 0, 0], [1, 0, 3], [1, 0, 0]].map(|xyz| grid.cell_index(xyz).unwrap());
    let [seam, tail_side, detour_seam, head_side] = [
        (tail, head, Axis3::Z),
        (tail, next_tail, Axis3::X),
        (next_tail, next_head, Axis3::Z),
        (head, next_head, Axis3::X),
    ]
    .map(|(tail, head, axis)| {
        let id = grid.face_index(tail, axis).unwrap();
        let face = grid.faces().nth(id).unwrap();
        assert_eq!((face.tail(), face.head(), face.axis()), (tail, head, axis));
        id
    });
    assert_eq!([seam, tail_side, detour_seam, head_side], [176, 48, 177, 0]);

    let accepted = receipt.electric().currents();
    let circuit = accepted.circuit();
    let current: Vec<_> = accepted
        .faces()
        .iter()
        .map(|face| Rational::from_f64(face.current()).unwrap())
        .collect();
    assert_eq!(current, [Rational::ZERO; FACES]);
    let faces: Vec<_> = grid
        .faces()
        .zip(circuit.faces())
        .zip(circuit.conductances())
        .map(|((native, face), &conductance)| {
            let (Node::Cell(tail), Node::Cell(head)) = (face.tail, face.head) else {
                panic!("periodic circuit face must join two cells");
            };
            assert_eq!((tail, head), (native.tail(), native.head()));
            let conductance = Rational::from_f64(conductance).unwrap();
            assert_eq!(conductance, Rational::ONE);
            Face::from_conductance(tail, head, conductance).unwrap()
        })
        .collect();
    let mut potential = [Rational::ZERO; CELLS];
    potential[tail] = Rational::integer(-1);
    let source = Source::verify(
        &faces,
        grid.cells(),
        duration,
        SourceWitness {
            current: &current,
            correction: &[Rational::ZERO; FACES],
            potential: &potential,
        },
        Limits {
            faces: FACES,
            cells: CELLS,
            probes: 1,
            scratch_values: 32,
            exterior_reads: 1,
        },
    )
    .unwrap();
    assert_eq!(source.residual_budget(), Rational::integer(6));
    let probes = [Probe {
        face: seam,
        share: Rational::ONE,
        potential: &[Rational::ZERO; CELLS],
    }];
    let mut replay = Replay::new(&source, &[head, tail], &probes).unwrap();
    let request = HeatRange::new(Rational::ZERO, fraction(25, 2)).unwrap();
    let before = replay
        .verify(
            PrimalWitness {
                exterior: &[],
                flow: &[FlowRow {
                    face: seam,
                    currents: &[Rational::ONE],
                }],
            },
            request,
        )
        .unwrap();
    assert_eq!(before.gram_entry(0, 0), Some(Rational::ONE));
    assert_eq!(before.verdict(), Verdict::Unresolved);
    assert_eq!((replay.exterior_reads(), replay.row_visits()), (0, 11));

    // The detour takes the head's positively oriented x face in reverse.
    let quarter = [fraction(1, 4)];
    let minus_quarter = [fraction(-1, 4)];
    let three_quarters = [fraction(3, 4)];
    let after = replay
        .verify(
            PrimalWitness {
                exterior: &[detour_seam],
                flow: &[
                    FlowRow {
                        face: head_side,
                        currents: &minus_quarter,
                    },
                    FlowRow {
                        face: tail_side,
                        currents: &quarter,
                    },
                    FlowRow {
                        face: seam,
                        currents: &three_quarters,
                    },
                    FlowRow {
                        face: detour_seam,
                        currents: &quarter,
                    },
                ],
            },
            request,
        )
        .unwrap();
    assert_eq!(after.gram_entry(0, 0), Some(three_quarters[0]));
    assert_eq!(after.interval().bounds().0, Rational::ZERO);
    assert_eq!(after.verdict(), Verdict::Contained);
    assert_eq!((replay.exterior_reads(), replay.row_visits()), (1, 23));
}

#[test]
fn nonzero_seam_heat_uses_the_current_and_conductance_at_its_native_id() {
    const CURRENT_DENOMINATOR: u128 = 1 << 58;

    let grid = Grid3::new(
        [4; 3],
        [4.0, 8.0, 16.0],
        GridLimits {
            cells: CELLS,
            faces: FACES,
        },
    )
    .unwrap();
    let model = PeriodicMhd3::new(grid, 2.0, 0.125, &[3.0; FACES], [0.0, 0.125, 0.0]).unwrap();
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
    let grid = model.grid();
    let velocity = grid
        .faces()
        .map(|face| {
            let [_, y, _] = grid.coordinates(face.tail()).unwrap();
            match face.axis() {
                Axis3::X => [1.0, 0.0, -1.0, 0.0][y],
                Axis3::Y | Axis3::Z => 0.0,
            }
        })
        .collect();
    let mut state = model
        .state(velocity, 2.0_f64.powi(52), limits.fluid.divergence)
        .unwrap();
    let receipt = state
        .advance(1.25, limits, &mut StepBudget::new(1_000_000))
        .unwrap();
    assert_eq!(receipt.endpoint_time - receipt.source_time, 1.0);
    let duration = Rational::from_f64(receipt.duration()).unwrap();
    assert_eq!(duration, fraction(5, 4));

    let accepted = receipt.electric().currents();
    let circuit = accepted.circuit();
    assert_eq!(circuit.faces().len(), FACES);
    assert_eq!(circuit.conductances().len(), FACES);
    assert_eq!(accepted.faces().len(), FACES);
    let z_current_words: [i128; 4] = std::array::from_fn(|y| {
        let cell = grid.cell_index([0, y, 0]).unwrap();
        let face = grid.face_index(cell, Axis3::Z).unwrap();
        // Multiplication by 2^58 is exact for these words and puts them in range for i128.
        let scaled = accepted.faces()[face].current() * 2.0_f64.powi(58);
        assert!(scaled.fract() == 0.0 && scaled.abs() < 2.0_f64.powi(58));
        scaled as i128
    });
    assert!(z_current_words[0] > 1 << 53);
    assert!(z_current_words[2] < -(1 << 53));
    assert_eq!([z_current_words[1], z_current_words[3]], [0; 2]);

    let (faces, currents): (Vec<_>, Vec<_>) = grid
        .faces()
        .enumerate()
        .map(|(id, native)| {
            let [_, y, _] = grid.coordinates(native.tail()).unwrap();
            let (axis, conductance, current_word) = match native.axis() {
                Axis3::X => (Axis::X, 24.0_f64, 0),
                Axis3::Y => (Axis::Y, 6.0_f64, 0),
                Axis3::Z => (Axis::Z, 1.5_f64, z_current_words[y]),
            };
            let record = &circuit.faces()[id];
            assert_eq!(grid.face_index(native.tail(), native.axis()), Some(id));
            assert_eq!(
                (record.tail, record.head, record.axis),
                (Node::Cell(native.tail()), Node::Cell(native.head()), axis)
            );
            let stored_conductance = circuit.conductances()[id];
            assert_eq!(stored_conductance.to_bits(), conductance.to_bits());
            let current = Rational::from_f64(accepted.faces()[id].current()).unwrap();
            assert_eq!(current, fraction(current_word, CURRENT_DENOMINATOR));
            let face = Face::from_conductance(
                native.tail(),
                native.head(),
                Rational::from_f64(stored_conductance).unwrap(),
            )
            .unwrap();
            (face, current)
        })
        .unzip();

    let potential = [Rational::ZERO; CELLS];
    let source = Source::verify(
        &faces,
        CELLS,
        duration,
        SourceWitness {
            current: &currents,
            correction: &[Rational::ZERO; FACES],
            potential: &potential,
        },
        Limits {
            faces: FACES,
            cells: CELLS,
            probes: 1,
            scratch_values: 32,
            exterior_reads: 0,
        },
    )
    .unwrap();
    assert_eq!(source.residual_budget(), Rational::ZERO);

    let tail = grid.cell_index([0, 2, 3]).unwrap();
    let head = grid.cell_index([0, 2, 0]).unwrap();
    let seam = grid.face_index(tail, Axis3::Z).unwrap();
    assert_eq!(seam, 184);
    assert_eq!(circuit.faces()[seam].head, Node::Cell(head));
    let probes = [Probe {
        face: seam,
        share: Rational::ONE,
        potential: &potential,
    }];
    let mut replay = Replay::new(&source, &[head, tail], &probes).unwrap();
    // The constant current along every z ring has zero nodal divergence.
    // Its projected seam heat is (5/4) * (2/3) * (word / 2^58)^2 J.
    let expected_heat = fraction(5 * z_current_words[2].pow(2), 3 << 117);
    let request = HeatRange::new(expected_heat, expected_heat).unwrap();
    let certificate = replay
        .verify(
            PrimalWitness {
                exterior: &[],
                flow: &[FlowRow {
                    face: seam,
                    currents: &[Rational::ONE],
                }],
            },
            request,
        )
        .unwrap();
    assert_eq!(certificate.gram_entry(0, 0), Some(fraction(2, 3)));
    assert_eq!(certificate.interval(), request);
    assert_eq!(certificate.verdict(), Verdict::Contained);
    assert_eq!((replay.exterior_reads(), replay.row_visits()), (0, 11));
}
