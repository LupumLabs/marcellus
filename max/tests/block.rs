//! `Block` against faces placed by hand, exact solutions, and what it refuses.
use max::{
    Axis, Block, BlockCircuit, BlockError, Error, Limits, Node, PotentialInputs, PotentialSolution,
    SolveOptions, Span, Wall,
};

const INSULATED: Span = Span::Between(Wall::Insulating, Wall::Insulating);
const PLATES: Span = Span::Between(Wall::Electrode(0), Wall::Electrode(1));
const LENGTHS: [f64; 3] = [2.0, 1.5, 0.75];
const LIMITS: Limits = Limits {
    cells: 4096,
    electrodes: 4,
    faces: 16384,
};

fn block(cells: [usize; 3], spans: [Span; 3]) -> Block {
    Block::new(LENGTHS, cells, spans).unwrap()
}

fn solve<'a>(
    made: &'a BlockCircuit,
    volts: &[f64],
    velocity: impl FnMut([f64; 3]) -> [f64; 3],
    induction: [f64; 3],
) -> PotentialSolution<'a> {
    let input = PotentialInputs {
        electrode_potential: volts,
        velocity: &made.on_faces(velocity).unwrap(),
        magnetic_induction: &made.on_faces(|_| induction).unwrap(),
        boundary_inflow: &vec![0.0; made.circuit().volumes().len()],
    };
    let options = SolveOptions {
        tolerance_amperes: 1e-12,
        max_iterations: 10_000,
    };
    made.circuit().solve_potential(input, options).unwrap()
}

#[test]
fn faces_are_where_they_would_be_placed_by_hand() {
    let spans = [
        Span::Between(Wall::Electrode(2), Wall::Insulating),
        Span::Periodic,
        INSULATED,
    ];
    let block = block([2, 3, 1], spans);
    let sigma = |[i, j, _]: [usize; 3]| (1 + i + 2 * j) as f64;
    let made = block.circuit(sigma, LIMITS).unwrap();
    assert_eq!(made.block(), &block);
    assert_eq!(made.circuit().electrode_count(), 3);
    assert_eq!(made.circuit().volumes(), &[1.0 * 0.5 * 0.75; 6]);

    let mut centres = Vec::new();
    made.on_faces(|x| {
        centres.push(x);
        x
    })
    .unwrap();
    let (anode, cell) = (Node::Electrode(2), Node::Cell);
    let series = |a: f64, b: f64| 2.0 * a * b / (a + b);
    // Cells (i, j) are number 3 i + j. Conductivities are 1, 3, 5 and 2, 4, 6.
    let expected = [
        (anode, cell(0), Axis::X, 0.5, 1.0, [0.0, 0.25]),
        (
            cell(0),
            cell(3),
            Axis::X,
            1.0,
            series(1.0, 2.0),
            [1.0, 0.25],
        ),
        (anode, cell(1), Axis::X, 0.5, 3.0, [0.0, 0.75]),
        (
            cell(1),
            cell(4),
            Axis::X,
            1.0,
            series(3.0, 4.0),
            [1.0, 0.75],
        ),
        (anode, cell(2), Axis::X, 0.5, 5.0, [0.0, 1.25]),
        (
            cell(2),
            cell(5),
            Axis::X,
            1.0,
            series(5.0, 6.0),
            [1.0, 1.25],
        ),
        (cell(0), cell(1), Axis::Y, 0.5, series(1.0, 3.0), [0.5, 0.5]),
        (cell(1), cell(2), Axis::Y, 0.5, series(3.0, 5.0), [0.5, 1.0]),
        (cell(2), cell(0), Axis::Y, 0.5, series(5.0, 1.0), [0.5, 1.5]),
        (cell(3), cell(4), Axis::Y, 0.5, series(2.0, 4.0), [1.5, 0.5]),
        (cell(4), cell(5), Axis::Y, 0.5, series(4.0, 6.0), [1.5, 1.0]),
        (cell(5), cell(3), Axis::Y, 0.5, series(6.0, 2.0), [1.5, 1.5]),
    ];
    let faces = made.circuit().faces();
    assert_eq!(faces.len(), expected.len());
    for ((face, centre), expected) in faces.iter().zip(centres).zip(expected) {
        let (tail, head, axis, distance, sigma, [x, y]) = expected;
        assert_eq!((face.tail, face.head, face.axis), (tail, head, axis));
        assert_eq!(face.distance, distance);
        assert_eq!(face.area, if axis == Axis::X { 0.375 } else { 0.75 });
        assert!((face.conductivity / sigma - 1.0).abs() < 1e-15);
        assert!((centre[0] - x).abs() + (centre[1] - y).abs() < 1e-15);
        assert_eq!(centre[2], 0.375);
    }
}

#[test]
fn cells_and_centres_follow_the_last_axis_first() {
    let block = block([2, 3, 4], [INSULATED; 3]);
    let mut number = 0;
    let made = block.circuit(
        |index| {
            assert_eq!(block.cell(index), Some(number));
            number += 1;
            1.0
        },
        LIMITS,
    );
    assert_eq!(made.unwrap().circuit().volumes().len(), 24);
    assert_eq!(block.cell([1, 2, 4]), None);
    assert_eq!(block.centre([1, 0, 3]), Some([1.5, 0.25, 0.65625]));
    assert_eq!(block.centre([1, 3, 0]), None);
    assert_eq!(block.lengths(), LENGTHS);
    assert_eq!(block.cells(), [2, 3, 4]);
    assert_eq!(block.spans(), [INSULATED; 3]);
}

#[test]
fn layers_between_plates_carry_the_current_of_resistors_in_series() {
    // Conductivity changes across the current, which half cells in series get right.
    let layers = [1.0, 1e3, 0.2, 7.0];
    let made = block([4, 3, 2], [PLATES, Span::Periodic, INSULATED])
        .circuit(|[i, ..]| layers[i], LIMITS)
        .unwrap();
    let solved = solve(&made, &[3.0, -1.0], |_| [0.0; 3], [0.0; 3]);
    let resistance = layers
        .map(|sigma| 0.5 / (sigma * 1.5 * 0.75))
        .iter()
        .sum::<f64>();
    let supply = solved.currents().electrode_supply();
    assert!((supply[0] * resistance / 4.0 - 1.0).abs() < 1e-11);
    assert!((supply[1] * resistance / 4.0 + 1.0).abs() < 1e-11);
}

#[test]
fn a_flowmeter_reads_the_mean_velocity_whatever_the_profile() {
    // Between electrodes that cover whole walls the current is
    // `sigma A (u B - V / d)` for the mean velocity `u`, also on a grid.
    let cells = [6, 5, 4];
    let made = block(cells, [PLATES, INSULATED, INSULATED])
        .circuit(|_| 2.5, LIMITS)
        .unwrap();
    let profile = |x: f64, z: f64| 1.0 + x * x - 3.0 * z * x + (9.0 * z).sin();
    // Over the points at which a current crosses the field: half weights at the ends.
    let mut mean = 0.0;
    for i in 0..=cells[0] {
        for k in 0..cells[2] {
            let weight = if i == 0 || i == cells[0] { 0.5 } else { 1.0 };
            let [x, z] = [2.0 * i as f64 / 6.0, 0.75 * (k as f64 + 0.5) / 4.0];
            mean += weight * profile(x, z) / (cells[0] * cells[2]) as f64;
        }
    }
    for volts in [0.0, 1.7] {
        let velocity = |[x, _, z]: [f64; 3]| [0.3, profile(x, z), 0.0];
        let solved = solve(&made, &[volts, 0.0], velocity, [0.0, 0.0, 0.8]);
        let expected = 2.5 * 1.5 * 0.75 * (0.8 * mean + volts / 2.0);
        let collected = solved.currents().electrode_supply()[0];
        assert!(
            (collected - expected).abs() < 1e-10,
            "{collected} {expected}"
        );
    }
}

#[test]
fn current_goes_around_cells_that_do_not_conduct() {
    let block = block([5, 5, 1], [PLATES, INSULATED, INSULATED]);
    let hole = |[i, j, _]: [usize; 3]| i == 2 && (1..5).contains(&j);
    let made = block
        .circuit(|index| if hole(index) { 0.0 } else { 1.0 }, LIMITS)
        .unwrap();
    for face in made.circuit().faces() {
        for node in [face.tail, face.head] {
            for j in 1..5 {
                assert_ne!(node, Node::Cell(block.cell([2, j, 0]).unwrap()));
            }
        }
    }
    let solved = solve(&made, &[1.0, 0.0], |_| [0.0; 3], [0.0; 3]);
    let through = solved.currents().electrode_supply()[0];
    // All of it passes the one gap, one fifth of the width.
    let gap = made.circuit().faces().iter().zip(solved.currents().faces());
    let gap = gap.filter(|(face, _)| face.head == Node::Cell(block.cell([2, 0, 0]).unwrap()));
    let gap: Vec<_> = gap.map(|(_, state)| state.current()).collect();
    assert_eq!(gap.len(), 1);
    assert!((gap[0] - through).abs() < 1e-11);
    assert!(through > 0.0 && through < 1.5 * 0.75 / 2.0);
}

#[test]
fn a_flow_across_a_field_drives_current_around_a_periodic_axis() {
    let made = block([3, 2, 2], [Span::Periodic, INSULATED, INSULATED])
        .circuit(|_| 4.0, LIMITS)
        .unwrap();
    let solved = solve(&made, &[], |_| [0.0, 0.5, 0.0], [0.0, 0.0, 2.0]);
    for (face, state) in made.circuit().faces().iter().zip(solved.currents().faces()) {
        let expected = if face.axis == Axis::X { 4.0 } else { 0.0 };
        assert!((state.current_density() - expected).abs() < 1e-11);
    }
}

#[test]
fn two_cells_around_a_periodic_axis_meet_at_two_faces() {
    let made = block([2, 1, 1], [Span::Periodic, INSULATED, INSULATED])
        .circuit(|_| 4.0, LIMITS)
        .unwrap();
    let ends = made.circuit().faces().iter().map(|f| (f.tail, f.head));
    let (first, second) = (Node::Cell(0), Node::Cell(1));
    assert_eq!(ends.collect::<Vec<_>>(), [(first, second), (second, first)]);
    // The flow crosses the field at one of them, so half of the current density that it
    // drives there on its own passes both.
    let half = |[x, ..]: [f64; 3]| [0.0, if x == 1.0 { 0.5 } else { 0.0 }, 0.0];
    let solved = solve(&made, &[], half, [0.0, 0.0, 2.0]);
    for state in solved.currents().faces() {
        assert!((state.current_density() - 2.0).abs() < 1e-11);
    }
}

#[test]
fn boxes_that_cannot_be_are_refused() {
    let spans = [PLATES, Span::Periodic, INSULATED];
    let refusal = |lengths, cells| Block::new(lengths, cells, spans).err();
    assert_eq!(refusal(LENGTHS, [1, 2, 1]), None);
    for length in [0.0, -1.0, f64::NAN, f64::INFINITY] {
        let refused = refusal([2.0, 1.5, length], [4, 3, 2]);
        assert_eq!(refused, Some(BlockError::Length { axis: 2 }));
    }
    // One periodic cell would be linked to itself.
    for (axis, cells) in [
        (0, [0, 3, 2]),
        (1, [4, 1, 2]),
        (1, [4, 0, 2]),
        (2, [4, 3, 0]),
    ] {
        assert_eq!(refusal(LENGTHS, cells), Some(BlockError::Cells { axis }));
    }
    // A product of two would underflow, though the volume would not.
    let two = |exponent| 2_f64.powi(exponent);
    let [x, y, z] = [two(-538), 3.0 * two(-538), two(76)];
    for lengths in [[x, y, z], [y, z, x], [z, x, y], [x, z, y], [1e-308; 3]] {
        let refused = refusal(lengths, [1, 2, 1]);
        assert_eq!(refused, Some(BlockError::Range), "{lengths:?}");
    }
    for lengths in [
        [1e200, 1e200, 1.0],
        [1e150, 1e150, 1e150],
        [1e-307, 1.0, 1.0],
    ] {
        let refused = refusal(lengths, [100, 2, 1]);
        assert_eq!(refused, Some(BlockError::Range), "{lengths:?}");
    }
    let thin = Block::new(
        [two(-500), 3.0 * two(-500), two(76)],
        [1; 3],
        [INSULATED; 3],
    );
    let thin = thin.unwrap().circuit(|_| 1.0, LIMITS).unwrap();
    assert_eq!(thin.circuit().volumes(), &[3.0 * two(-924)]);
    // So that no index of a cell can overflow.
    let capacity = Some(BlockError::Circuit(Error::Capacity));
    for cells in [
        [2, usize::MAX, 1],
        [usize::MAX / 2, 2, 2],
        [1, 2, usize::MAX],
    ] {
        assert_eq!(refusal(LENGTHS, cells), capacity, "{cells:?}");
    }
    let longest = Block::new(LENGTHS, [1, 1, usize::MAX], [INSULATED; 3]).unwrap();
    assert_eq!(longest.cell([0, 0, usize::MAX]), None);
    assert_eq!(longest.cell([0, 0, usize::MAX - 1]), Some(usize::MAX - 1));
    let [x, y, z] = longest.centre([0, 0, usize::MAX - 1]).unwrap();
    assert_eq!([x, y], [1.0, 0.75]);
    assert!(z > 0.7499 && z <= 0.75, "{z}");
}

#[test]
fn conductivities_and_samples_that_are_not_finite_are_refused() {
    let good = block([4, 3, 2], [PLATES, Span::Periodic, INSULATED]);
    for sigma in [-1.0, f64::NAN, f64::INFINITY] {
        let conductivity = |index| if index == [1, 2, 0] { sigma } else { 1.0 };
        let refused = good.circuit(conductivity, LIMITS).err();
        let expected = BlockError::Conductivity { cell: [1, 2, 0] };
        assert_eq!(refused, Some(expected), "{sigma}");
    }
    let made = good.circuit(|_| 1.0, LIMITS).unwrap();
    for bad in [f64::NAN, f64::INFINITY, f64::NEG_INFINITY] {
        for component in 0..3 {
            let mut face = 0;
            let refused = made.on_faces(|_| {
                let mut sample = [1.0; 3];
                if face == 7 {
                    sample[component] = bad;
                }
                face += 1;
                sample
            });
            assert_eq!(refused, Err(BlockError::Sample { face: 7 }));
        }
    }
}

#[test]
fn counts_beyond_the_limits_are_refused_before_any_conductivity_is_asked_for() {
    let capacity = Some(BlockError::Circuit(Error::Capacity));
    // Between the plates 5 across for each of 6 rows, 4 between them if periodic.
    for (span, faces) in [(INSULATED, 30 + 16 + 12), (Span::Periodic, 30 + 24 + 12)] {
        let good = block([4, 3, 2], [PLATES, span, INSULATED]);
        let exact = Limits {
            cells: 24,
            electrodes: 2,
            faces,
        };
        let made = good.circuit(|_| 1.0, exact).unwrap();
        assert_eq!(made.circuit().faces().len(), faces);
        for limits in [
            Limits { cells: 23, ..exact },
            Limits {
                electrodes: 1,
                ..exact
            },
            Limits {
                faces: faces - 1,
                ..exact
            },
        ] {
            assert_eq!(good.circuit(|_| unreachable!(), limits).err(), capacity);
        }
    }
    let unlimited = Limits {
        cells: usize::MAX,
        electrodes: usize::MAX,
        faces: usize::MAX,
    };
    let last = Span::Between(Wall::Insulating, Wall::Electrode(usize::MAX));
    let long = [usize::MAX, 1, 1];
    for beyond in [
        block([4, 3, 2], [last, INSULATED, INSULATED]),
        block(long, [PLATES, INSULATED, INSULATED]),
        block(long, [INSULATED, PLATES, INSULATED]),
    ] {
        let refused = beyond.circuit(|_| unreachable!(), unlimited).err();
        assert_eq!(refused, capacity);
    }
}
