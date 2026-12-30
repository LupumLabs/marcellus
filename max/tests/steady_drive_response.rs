//! Exact steady responses to two motional drives on the same admitted circuit.

use max::heat::HeatCheckedSolution;
use max::{Axis, Circuit, Face, FaceState, Limits, Node, PotentialInputs, SolveOptions};

const EXACT: SolveOptions = SolveOptions {
    tolerance_amperes: 0.0,
    max_iterations: 1,
};

fn one_cell_circuit<const N: usize>(gain: [f64; N]) -> Circuit {
    let faces = gain
        .into_iter()
        .enumerate()
        .map(|(electrode, conductivity)| Face {
            tail: Node::Electrode(electrode),
            head: Node::Cell(0),
            axis: Axis::X,
            distance: 1.0,
            area: 1.0,
            conductivity,
        })
        .collect();
    Circuit::new(
        vec![1.0],
        N,
        faces,
        Limits {
            cells: 1,
            electrodes: N,
            faces: N,
        },
    )
    .unwrap()
}

fn x_motion(circuit: &Circuit, input: PotentialInputs<'_>, face: usize) -> f64 {
    let geometry = &circuit.faces()[face];
    assert_eq!(geometry.axis, Axis::X);
    assert_eq!(input.velocity[face][2], 0.0);
    // This component of u cross B is positive for positive u_y and B_z.
    input.velocity[face][1] * input.magnetic_induction[face][2] * geometry.distance
}

fn check_exact_heat(checked: &HeatCheckedSolution<'_>, watts: f64) {
    assert_eq!(checked.solution().currents().power().ohmic_heat(), watts);
    let heat = checked.certificate().unwrap();
    assert_eq!(heat.reported_heat(), watts);
    assert_eq!(heat.gap_upper(), 0.0);
    for interval in [heat.replay_heat(), heat.steady_heat()] {
        assert_eq!([interval.lower(), interval.upper()], [watts; 2]);
    }
    let error = heat.reported_error();
    assert_eq!([error.lower(), error.upper()], [0.0; 2]);
}

#[test]
fn zero_work_at_the_old_current_allows_a_nonzero_steady_response() {
    let gain = [1.0, 2.0, 1.0];
    let circuit = one_cell_circuit(gain);
    let baseline = PotentialInputs {
        electrode_potential: &[0.0; 3],
        boundary_inflow: &[0.0],
        velocity: &[[0.0, 1.0, 0.0], [0.0, -1.0, 0.0], [0.0, 1.0, 0.0]],
        magnetic_induction: &[[0.0, 0.0, 1.0]; 3],
    };
    let inputs = [
        baseline,
        PotentialInputs {
            velocity: &[[0.0, 2.0, 0.0], [0.0, -1.0, 0.0], [0.0; 3]],
            ..baseline
        },
    ];
    let motion = inputs.map(|input| std::array::from_fn(|face| x_motion(&circuit, input, face)));
    assert_eq!(motion, [[1.0, -1.0, 1.0], [2.0, -1.0, 0.0]]);

    let solves = inputs.map(|input| {
        circuit
            .solve_potential_with_heat_certificate(input, EXACT)
            .unwrap()
    });
    let mut current = [[0.0; 3]; 2];
    for (run, (expected_current, heat, mechanical)) in
        [([1.0, -2.0, 1.0], 4.0, -4.0), ([2.0, -2.0, 0.0], 6.0, -6.0)]
            .into_iter()
            .enumerate()
    {
        let solution = solves[run].solution();
        let state = solution.currents();
        // All three faces are oriented into the cell. Each drive has zero
        // gain-weighted sum, so p = 0 satisfies continuity and I = G m.
        assert!(std::ptr::eq(state.circuit(), &circuit));
        assert_eq!(solution.cell_potential(), &[0.0]);
        assert_eq!(solution.continuity_residual(), &[0.0]);
        assert_eq!(state.charge_rates(), &[0.0]);
        let faces: &[FaceState; 3] = state.faces().try_into().unwrap();
        current[run] = faces.map(FaceState::current);
        assert_eq!(current[run], expected_current);
        assert_eq!(state.electrode_supply(), &expected_current);
        for (face, voltage) in faces.iter().zip(motion[run]) {
            assert_eq!(face.mechanical_power(), -voltage * face.current());
        }
        assert_eq!(state.power().mechanical_power(), mechanical);
        check_exact_heat(&solves[run], heat);
    }

    let delta_motion = std::array::from_fn(|f| motion[1][f] - motion[0][f]);
    let delta_current = std::array::from_fn(|f| current[1][f] - current[0][f]);
    assert_eq!(delta_motion, [1.0, 0.0, -1.0]);
    assert_eq!(delta_current, [1.0, 0.0, -1.0]);
    let old_current_work: f64 = delta_motion
        .iter()
        .zip(current[0])
        .map(|(m, i)| m * i)
        .sum();
    assert_eq!(old_current_work, 0.0);

    let response_work: f64 = delta_motion
        .iter()
        .zip(delta_current)
        .map(|(m, i)| m * i)
        .sum();
    let response_heat: f64 = delta_current.iter().zip(gain).map(|(i, g)| i * i / g).sum();
    let drive_energy: f64 = delta_motion.iter().zip(gain).map(|(m, g)| g * m * m).sum();
    assert_eq!(response_heat, 2.0);
    assert_eq!(response_work, response_heat);
    // The squared resistance norm of the response attains its drive bound.
    assert_eq!(response_heat, drive_energy);
}

#[test]
fn gradient_drive_with_an_ideal_port_shifts_signed_mechanical_power() {
    let circuit = one_cell_circuit([1.0]);
    let baseline = PotentialInputs {
        electrode_potential: &[0.0],
        boundary_inflow: &[1.0],
        velocity: &[[0.0; 3]],
        magnetic_induction: &[[0.0, 0.0, 1.0]],
    };
    let inputs = [
        baseline,
        PotentialInputs {
            velocity: &[[0.0, 1.0, 0.0]],
            ..baseline
        },
    ];
    let motion = inputs.map(|input| x_motion(&circuit, input, 0));
    assert_eq!(motion, [0.0, 1.0]);
    let solves = inputs.map(|input| {
        circuit
            .solve_potential_with_port_heat_certificate(input, EXACT)
            .unwrap()
    });
    let [before, after] = solves.each_ref().map(HeatCheckedSolution::solution);

    // The represented face must carry -1 A to balance the +1 A ideal inflow.
    // The face law I = m - p then gives p = m + 1 on both drives.
    for (run, (potential, mechanical)) in [(1.0, 0.0), (2.0, 1.0)].into_iter().enumerate() {
        let solution = solves[run].solution();
        let state = solution.currents();
        assert!(std::ptr::eq(state.circuit(), &circuit));
        assert_eq!(solution.cell_potential(), &[potential]);
        assert_eq!(solution.continuity_residual(), &[0.0]);
        assert_eq!(state.charge_rates(), &[-1.0]);
        assert_eq!(state.electrode_supply(), &[-1.0]);
        let [face] = state.faces() else {
            panic!("expected one represented face");
        };
        assert_eq!(face.current(), -1.0);
        assert_eq!(face.lorentz_force(), [0.0, 1.0, 0.0]);
        assert_eq!(face.mechanical_power(), -motion[run] * face.current());
        assert_eq!(state.power().mechanical_power(), mechanical);
        assert_eq!(solution.electrode_power(), 0.0);
        assert_eq!(solution.boundary_current_power(), potential);
        assert_eq!(solution.electrical_balance_residual(), 0.0);
        assert_eq!(state.power().balance_residual(), 0.0);
        check_exact_heat(&solves[run], 1.0);
    }

    // The added motion is the head-minus-tail difference of the potential shift.
    assert_eq!(
        after.cell_potential()[0] - before.cell_potential()[0],
        motion[1] - motion[0]
    );
    let mechanical_change =
        after.currents().power().mechanical_power() - before.currents().power().mechanical_power();
    let port_change = after.boundary_current_power() - before.boundary_current_power();
    assert_eq!(mechanical_change, 1.0);
    assert_eq!(port_change - mechanical_change, 0.0);
}

#[test]
fn certified_replay_gap_and_drive_response_compose() {
    let gain = [2.0; 2];
    let circuit = one_cell_circuit(gain);
    let baseline = PotentialInputs {
        electrode_potential: &[0.0; 2],
        boundary_inflow: &[0.0],
        velocity: &[[0.0, 1.0, 0.0], [0.0; 3]],
        magnetic_induction: &[[0.0, 0.0, 1.0]; 2],
    };
    let changed = PotentialInputs {
        velocity: &[[0.0, 2.0, 0.0], [0.0, -1.0, 0.0]],
        ..baseline
    };
    let [old_motion, new_motion] =
        [baseline, changed].map(|input| [0, 1].map(|face| x_motion(&circuit, input, face)));
    assert_eq!([old_motion, new_motion], [[1.0, 0.0], [2.0, -1.0]]);
    let loose = SolveOptions {
        tolerance_amperes: 2.0,
        max_iterations: 0,
    };
    let solves =
        [(baseline, loose), (baseline, EXACT), (changed, EXACT)].map(|(input, options)| {
            circuit
                .solve_potential_with_heat_certificate(input, options)
                .unwrap()
        });
    let [replay, old, reference] = solves.each_ref().map(HeatCheckedSolution::solution);

    // Both drives have mean 1/2 V. The steady potential is their mean because
    // the two inward faces have equal conductance and no ideal port current.
    for (solution, potential, residual) in
        [(replay, 0.0, 2.0), (old, 0.5, 0.0), (reference, 0.5, 0.0)]
    {
        assert!(std::ptr::eq(solution.currents().circuit(), &circuit));
        assert_eq!(solution.cell_potential(), &[potential]);
        assert_eq!(solution.continuity_residual(), &[residual]);
    }
    let [replay_current, old_current, reference_current] =
        [replay, old, reference].map(|solution| {
            let faces: &[FaceState; 2] = solution.currents().faces().try_into().unwrap();
            faces.map(FaceState::current)
        });
    assert_eq!(
        [replay_current, old_current, reference_current],
        [[2.0, 0.0], [1.0, -1.0], [3.0, -3.0]]
    );

    let solve_correction = [0, 1].map(|f| old_current[f] - replay_current[f]);
    let drive_response = [0, 1].map(|f| reference_current[f] - old_current[f]);
    let total_correction = [0, 1].map(|f| reference_current[f] - replay_current[f]);
    assert_eq!(
        total_correction,
        [0, 1].map(|f| solve_correction[f] + drive_response[f])
    );
    let resistance_pair = |a: [f64; 2], b: [f64; 2]| {
        a.into_iter()
            .zip(b)
            .zip(gain)
            .map(|((i, j), g)| i * j / g)
            .sum::<f64>()
    };
    assert_eq!(resistance_pair(solve_correction, drive_response), 0.0);
    let [solve_error, response_error, total_error] =
        [solve_correction, drive_response, total_correction]
            .map(|current| resistance_pair(current, current));
    assert_eq!([solve_error, response_error, total_error], [1.0, 4.0, 5.0]);
    assert_eq!(total_error, solve_error + response_error);

    let motion_energy = |motion: [f64; 2]| {
        motion
            .into_iter()
            .zip(gain)
            .map(|(v, g)| g * v * v)
            .sum::<f64>()
    };
    let drive_change = [0, 1].map(|f| new_motion[f] - old_motion[f]);
    let response_bound = motion_energy(drive_change);
    assert_eq!(response_bound, response_error);
    let heat = solves[0].certificate().unwrap();
    let gap = heat.gap_upper();
    assert!(gap.is_finite() && gap >= solve_error);
    assert!(gap.max(response_bound) < total_error);

    // Compare against gap + response_bound in squared units using exact
    // dyadic differences. The chosen radius bounds its square root.
    let heat_radius: f64 = 5.0 / 2.0;
    assert!(total_error - response_bound <= gap);
    assert!(gap <= heat_radius.powi(2) - response_bound);
    let replay_heat = heat.replay_heat();
    assert_eq!(heat.reported_heat(), 2.0);
    assert_eq!([replay_heat.lower(), replay_heat.upper()], [2.0; 2]);
    assert_eq!(replay.currents().power().ohmic_heat(), heat.reported_heat());
    check_exact_heat(&solves[1], 1.0);
    check_exact_heat(&solves[2], 9.0);
    let replay_norm_upper: f64 = 3.0 / 2.0;
    // The translated lower endpoint clamps to zero with this radius.
    assert!(replay_heat.lower() <= heat_radius.powi(2));
    assert!(replay_heat.upper() <= replay_norm_upper.powi(2));
    let reference_heat = reference.currents().power().ohmic_heat();
    assert!((0.0..=(replay_norm_upper + heat_radius).powi(2)).contains(&reference_heat));

    let work =
        |motion: [f64; 2], current: [f64; 2]| motion[0] * current[0] + motion[1] * current[1];
    let reported = replay.currents().power().mechanical_power();
    let reference_mechanical = reference.currents().power().mechanical_power();
    assert_eq!([reported, reference_mechanical], [-2.0, -9.0]);
    assert_eq!(reference_mechanical, -work(new_motion, reference_current));
    let rounding = reported + work(old_motion, replay_current);
    assert_eq!(rounding, 0.0);
    let solve_work = work(old_motion, solve_correction);
    let direct_work = work(drive_change, old_current);
    let response_work = work(new_motion, drive_response);
    let mechanical_error = reported - reference_mechanical;
    assert_eq!(
        mechanical_error,
        rounding + solve_work + direct_work + response_work
    );

    // These squared checks give outward dyadic watt debits. The old motion
    // energy is 2 W, so division in the gap check is exact.
    let solve_debit: f64 = 17.0 / 8.0;
    let response_debit: f64 = 13.0 / 2.0;
    assert_eq!(
        [motion_energy(old_motion), motion_energy(new_motion)],
        [2.0, 10.0]
    );
    assert!(gap <= solve_debit.powi(2) / motion_energy(old_motion));
    assert!(response_bound * motion_energy(new_motion) <= response_debit.powi(2));
    assert!(
        mechanical_error.abs() <= rounding.abs() + solve_debit + direct_work.abs() + response_debit
    );
}
