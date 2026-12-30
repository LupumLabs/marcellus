//! Physical work and heat replay on two independently registered affine box meshes.

use max::mesh::{BoxIndex, BoxTransfer};
use max::{
    Axis, Circuit, Face, Limits, Node, PotentialInputs, PotentialSolution, SolveError, SolveOptions,
};

const CONDUCTOR: [&[u16]; 3] = [&[0, 2, 4]; 3];
const FIELD: [&[u16]; 3] = [&[0, 1, 4], &[0, 3, 4], &[0, 1, 3, 4]];
const CELLS: usize = 8;
const ELECTRODES: usize = 24;
const FACES: usize = 36;
const EDGES: usize = 75;
const VOLTAGE_SCALE: i32 = 16;
const CURRENT_SCALE: i32 = 8;
const GRADIENT: [i32; 3] = [9, -9, 0];
const MOTION_ENERGY: f64 = 19.0 / 8.0;
const AFFINE_VARIANCE: f64 = 1.0 / 8.0;

const EXACT: SolveOptions = SolveOptions {
    tolerance_amperes: 0.0,
    max_iterations: 1,
};

fn directions(axis: Axis) -> (usize, [usize; 2]) {
    match axis {
        Axis::X => (0, [1, 2]),
        Axis::Y => (1, [0, 2]),
        Axis::Z => (2, [0, 1]),
    }
}

fn center_tick(cell: usize) -> i32 {
    i32::from(CONDUCTOR[0][cell] + 1)
}

fn cell_index([x, y, z]: [usize; 3]) -> usize {
    4 * x + 2 * y + z
}

fn face_ticks(face: BoxIndex) -> [i32; 3] {
    let (axis, _) = directions(face.axis);
    std::array::from_fn(|direction| {
        let knot = face.knots[direction];
        if direction == axis {
            i32::from(CONDUCTOR[direction][knot])
        } else {
            center_tick(knot)
        }
    })
}

// One tick is 1/4 m. The affine velocity (x,y+1,z) crossed with (1,1,1)
// gives a field whose components are independent of their own coordinate.
fn motion_quarters([x, y, z]: [i32; 3]) -> [i32; 3] {
    [4 + y - z, z - x, x - y - 4]
}

fn potential(ticks: [i32; 3], sign: i32) -> f64 {
    let [x, y, _] = ticks;
    f64::from(sign * 9 * (x - y)) / 4.0
}

fn edge_circulation(edge: &BoxIndex) -> i32 {
    let (axis, _) = directions(edge.axis);
    let ticks = std::array::from_fn(|d| i32::from(FIELD[d][edge.knots[d]]));
    let width = i32::from(FIELD[axis][edge.knots[axis] + 1]) - ticks[axis];
    width * motion_quarters(ticks)[axis]
}

fn registered_face(index: BoxIndex, electrodes: &mut [f64; ELECTRODES]) -> Face {
    let (axis, [b, c]) = directions(index.axis);
    let [mut left, mut right] = [index.knots; 2];
    let plane = index.knots[axis];
    left[axis] = plane.saturating_sub(1);
    right[axis] = plane.min(1);
    let mut tail = Node::Cell(cell_index(left));
    let mut head = Node::Cell(cell_index(right));
    let distance = if plane == 1 {
        0.5
    } else {
        let electrode = 8 * axis + 4 * (plane / 2) + 2 * index.knots[b] + index.knots[c];
        electrodes[electrode] = potential(face_ticks(index), 1);
        if plane == 0 {
            tail = Node::Electrode(electrode);
        } else {
            head = Node::Electrode(electrode);
        }
        0.25
    };
    Face {
        tail,
        head,
        axis: index.axis,
        area: 0.25,
        distance,
        conductivity: 1.0,
    }
}

struct Fixture {
    transfer: BoxTransfer,
    circuit: Circuit,
    forward_drive: [f64; ELECTRODES],
    velocity: Vec<[f64; 3]>,
    edge_counts: Vec<i32>,
    voltage_numerators: Vec<i128>,
}

impl Fixture {
    fn new() -> Self {
        let transfer = BoxTransfer::new(CONDUCTOR, FIELD).unwrap();
        let denominator = i128::from(transfer.denominator());
        assert_eq!(denominator, 1152);
        assert_eq!(transfer.faces().len(), FACES);
        assert_eq!(transfer.edges().len(), EDGES);
        let edge_counts: Vec<_> = transfer.edges().iter().map(edge_circulation).collect();
        let voltage_numerators = transfer.voltage(&edge_counts).unwrap();
        assert_eq!(voltage_numerators.len(), FACES);
        let mut forward_drive = [0.0; ELECTRODES];
        let mut faces = Vec::with_capacity(FACES);
        let mut velocity = Vec::with_capacity(FACES);
        for (&index, &numerator) in transfer.faces().iter().zip(&voltage_numerators) {
            let face = registered_face(index, &mut forward_drive);
            let (axis, _) = directions(index.axis);
            let ticks = face_ticks(index);
            let half_links = if index.knots[axis] == 1 { 2 } else { 1 };
            let expected = i128::from(half_links * motion_quarters(ticks)[axis]);
            assert_eq!(numerator, denominator * expected, "{index:?}");
            // The exact signed face moment is fed into the solve. The reconstructed
            // sample must agree with all three components of the affine velocity.
            let motion = (numerator / denominator) as f64 / f64::from(VOLTAGE_SCALE);
            let component = motion / face.distance;
            let [x, y, z] = ticks.map(|tick| f64::from(tick) / 4.0);
            let affine = [x, y + 1.0, z];
            let mut sample = affine;
            sample[(axis + 1) % 3] = sample[(axis + 2) % 3] + component;
            assert_eq!(sample, affine, "{index:?}");
            velocity.push(sample);
            faces.push(face);
        }
        let circuit = Circuit::new(
            vec![1.0 / 8.0; CELLS],
            ELECTRODES,
            faces,
            Limits {
                cells: CELLS,
                electrodes: ELECTRODES,
                faces: FACES,
            },
        )
        .unwrap();
        Self {
            transfer,
            circuit,
            forward_drive,
            velocity,
            edge_counts,
            voltage_numerators,
        }
    }

    fn inputs<'a>(&'a self, electrode_potential: &'a [f64; ELECTRODES]) -> PotentialInputs<'a> {
        PotentialInputs {
            electrode_potential,
            velocity: &self.velocity,
            magnetic_induction: &[[1.0; 3]; FACES],
            boundary_inflow: &[0.0; CELLS],
        }
    }

    fn current_counts(solution: &PotentialSolution<'_>) -> Vec<i32> {
        solution
            .currents()
            .faces()
            .iter()
            .map(|face| {
                let scaled = face.current() * f64::from(CURRENT_SCALE);
                let count = scaled as i32;
                assert_eq!(f64::from(count), scaled);
                count
            })
            .collect()
    }

    fn signed_work(
        &self,
        solution: &PotentialSolution<'_>,
        currents: &[i32],
        loads: &[i128],
    ) -> f64 {
        assert_eq!(loads.len(), EDGES);
        let forward = integer_pairing(currents, &self.voltage_numerators);
        let transpose = integer_pairing(&self.edge_counts, loads);
        assert_eq!(forward, transpose);
        let scale = i128::from(self.transfer.denominator())
            * i128::from(VOLTAGE_SCALE)
            * i128::from(CURRENT_SCALE);
        // u · (J × B) = −J · (u × B). All fixture results are exact eighths.
        let eighths = -8 * forward;
        assert_eq!(eighths % scale, 0);
        let work = f64::from(i32::try_from(eighths / scale).unwrap()) / 8.0;
        assert_eq!(solution.currents().power().mechanical_power(), work);
        work
    }
}

fn integer_pairing(counts: &[i32], numerators: &[i128]) -> i128 {
    assert_eq!(counts.len(), numerators.len());
    counts
        .iter()
        .zip(numerators)
        .map(|(&count, &numerator)| i128::from(count) * numerator)
        .sum()
}

fn current_count(axis: usize, center_ticks: [i32; 3], sign: i32) -> i32 {
    // Eight counts per amp, with physical face area 1/4 m².
    (motion_quarters(center_ticks)[axis] - 4 * sign * GRADIENT[axis]) / 2
}

// Midpoint integration on each common segment is exact for the affine hat.
// Lengths and hat values have a common denominator 2 * 4 * 6 = 48.
fn integrated_hat_numerator(axis: usize, knot: usize, cell: usize) -> i128 {
    let low = CONDUCTOR[axis][cell];
    let high = CONDUCTOR[axis][cell + 1];
    let mut numerator = 0;
    for (segment, ends) in FIELD[axis].windows(2).enumerate() {
        let start = ends[0].max(low);
        let end = ends[1].min(high);
        if start >= end {
            continue;
        }
        let midpoint_twice = start + end;
        let height = if knot == segment {
            2 * ends[1] - midpoint_twice
        } else if knot == segment + 1 {
            midpoint_twice - 2 * ends[0]
        } else {
            continue;
        };
        let width_scale = 6 / (ends[1] - ends[0]);
        numerator += i128::from(end - start) * i128::from(height) * i128::from(width_scale);
    }
    numerator
}

fn physical_load_numerator(edge: BoxIndex, sign: i32) -> i128 {
    let (axis, [b, c]) = directions(edge.axis);
    let mut overlap = 0;
    for i in 0..2 {
        for j in 0..2 {
            let mut cell = [0; 3];
            cell[b] = i;
            cell[c] = j;
            // The longitudinal integral of the unit edge basis is one.
            let density_twice = current_count(axis, cell.map(center_tick), sign);
            overlap += i128::from(density_twice)
                * integrated_hat_numerator(b, edge.knots[b], i)
                * integrated_hat_numerator(c, edge.knots[c], j);
        }
    }
    // Convert from 2 * 48² (twice the flux density and two hat integrals)
    // to 1152 * 8, the denominator of the native load.
    2 * overlap
}

#[test]
fn nonmatching_boxes_certify_both_signs_of_physical_work_and_steady_heat() {
    let fixture = Fixture::new();
    for sign in [1, -1] {
        let electrode = fixture.forward_drive.map(|value| f64::from(sign) * value);
        let accepted = fixture
            .circuit
            .solve_potential_with_heat_certificate(fixture.inputs(&electrode), EXACT)
            .unwrap();
        let solution = accepted.solution();
        assert_eq!(solution.iterations(), 1);
        assert_eq!(solution.continuity_residual(), &[0.0; CELLS]);
        for x in 0..2 {
            for y in 0..2 {
                for z in 0..2 {
                    let cell = [x, y, z];
                    assert_eq!(
                        solution.cell_potential()[cell_index(cell)],
                        potential(cell.map(center_tick), sign)
                    );
                }
            }
        }

        let currents = Fixture::current_counts(solution);
        for (&index, &count) in fixture.transfer.faces().iter().zip(&currents) {
            let (axis, _) = directions(index.axis);
            assert_eq!(count, current_count(axis, face_ticks(index), sign));
        }
        let loads = fixture.transfer.weak_load(&currents).unwrap();
        for (&edge, &load) in fixture.transfer.edges().iter().zip(&loads) {
            assert_eq!(load, physical_load_numerator(edge, sign), "{edge:?}");
        }
        let work = fixture.signed_work(solution, &currents, &loads);
        let drive = f64::from(sign);
        assert_eq!(work, 9.0 * drive - MOTION_ENERGY);

        let heat = accepted.certificate().unwrap();
        let steady = heat.steady_heat();
        let expected_heat = 162.0 - 18.0 * drive + MOTION_ENERGY;
        assert_eq!(heat.gap_upper(), 0.0);
        assert_eq!(heat.reported_heat(), expected_heat);
        for interval in [heat.replay_heat(), steady] {
            assert_eq!([interval.lower(), interval.upper()], [expected_heat; 2]);
        }
        let error = heat.reported_error();
        assert_eq!([error.lower(), error.upper()], [0.0; 2]);
        assert_eq!(solution.electrode_power(), expected_heat + work);
        assert_eq!(solution.electrical_balance_residual(), 0.0);

        // The volume target with fully affine J uses the variance discarded
        // by the cell reconstruction. Heat gains it and fluid work loses it.
        let volume_heat = [steady.lower(), steady.upper()].map(|bound| bound + AFFINE_VARIANCE);
        let volume_work = [work - AFFINE_VARIANCE; 2];
        assert_eq!(volume_heat, [162.0 - 18.0 * drive + 2.5; 2]);
        assert_eq!(volume_work, [9.0 * drive - 2.5; 2]);
    }
}

#[test]
fn loose_continuity_acceptance_retains_a_positive_heat_gap() {
    let fixture = Fixture::new();
    let input = fixture.inputs(&fixture.forward_drive);
    let zero_iterations = SolveOptions {
        max_iterations: 0,
        ..EXACT
    };
    assert_eq!(
        fixture
            .circuit
            .solve_potential_with_heat_certificate(input, zero_iterations)
            .unwrap_err(),
        SolveError::Nonconvergence {
            iterations: 0,
            residual_amperes: 18.0,
        }
    );
    let accepted = fixture
        .circuit
        .solve_potential_with_heat_certificate(
            input,
            SolveOptions {
                tolerance_amperes: 18.0,
                ..zero_iterations
            },
        )
        .unwrap();
    let solution = accepted.solution();
    assert_eq!(solution.iterations(), 0);
    assert_eq!(solution.cell_potential(), &[0.0; CELLS]);
    let heat = accepted.certificate().unwrap();
    let steady = heat.steady_heat();
    assert!(heat.gap_upper().is_finite() && heat.gap_upper() >= 324.0);
    assert_eq!(heat.reported_heat(), 1171.0 / 8.0 + 324.0);
    assert!(steady.lower() <= 1171.0 / 8.0 && 1171.0 / 8.0 <= steady.upper());
    let error = heat.reported_error();
    assert!(error.lower() <= 324.0 && 324.0 <= error.upper());

    // The motion-only flux is balanced at every cell. With fixed electrode
    // voltages its work is orthogonal to changes in the cell potential.
    let currents = Fixture::current_counts(solution);
    let loads = fixture.transfer.weak_load(&currents).unwrap();
    assert_eq!(fixture.signed_work(solution, &currents, &loads), 53.0 / 8.0);
}
