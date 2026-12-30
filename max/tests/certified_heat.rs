//! Exact-reference controls for opt-in heat certification.

use max::heat::{HeatCertificateError, HeatCheckedSolution, WattInterval};
use max::{Axis, Circuit, Face, Inputs, Limits, Node, PotentialInputs, SolveOptions};

fn face(tail: Node, head: Node, conductance: f64) -> Face {
    Face {
        tail,
        head,
        axis: Axis::X,
        distance: 1.0,
        area: 1.0,
        conductivity: conductance,
    }
}

fn circuit<const N: usize>(cells: usize, electrodes: usize, faces: [Face; N]) -> Circuit {
    Circuit::new(
        vec![1.0; cells],
        electrodes,
        faces.into(),
        Limits {
            cells,
            electrodes,
            faces: N,
        },
    )
    .unwrap()
}

fn static_inputs<'a, const N: usize>(
    electrode_potential: &'a [f64],
    boundary_inflow: &'a [f64],
) -> PotentialInputs<'a> {
    PotentialInputs {
        electrode_potential,
        boundary_inflow,
        velocity: &[[0.0; 3]; N],
        magnetic_induction: &[[0.0; 3]; N],
    }
}

fn checked<'a>(
    c: &'a Circuit,
    input: PotentialInputs<'_>,
    tolerance_amperes: f64,
    max_iterations: usize,
) -> HeatCheckedSolution<'a> {
    c.solve_potential_with_heat_certificate(
        input,
        SolveOptions {
            tolerance_amperes,
            max_iterations,
        },
    )
    .unwrap()
}

fn port_checked<'a>(
    c: &'a Circuit,
    input: PotentialInputs<'_>,
    tolerance_amperes: f64,
) -> HeatCheckedSolution<'a> {
    c.solve_potential_with_port_heat_certificate(
        input,
        SolveOptions {
            tolerance_amperes,
            max_iterations: 0,
        },
    )
    .unwrap()
}

fn contains(interval: WattInterval, value: f64) {
    assert!(interval.lower().is_finite());
    assert!(interval.upper().is_finite());
    assert!(
        interval.lower() <= value && value <= interval.upper(),
        "{value:.17e} outside {interval:?}"
    );
}

#[test]
fn two_electrodes_require_an_upward_non_dyadic_gap() {
    let c = circuit(
        1,
        2,
        [
            face(Node::Electrode(0), Node::Cell(0), 3.0),
            face(Node::Cell(0), Node::Electrode(1), 1.0),
        ],
    );
    let input = static_inputs::<2>(&[0.0, 1.0], &[0.0]);
    let result = checked(&c, input, 1.0, 0);
    let heat = result.certificate().unwrap();
    assert_eq!(result.solution().cell_potential(), &[0.0]);
    assert_eq!(heat.reported_heat(), 1.0);
    assert_eq!(heat.replay_heat().lower(), 1.0);
    assert_eq!(heat.replay_heat().upper(), 1.0);

    // The tree edge carries 1 A at 3 S. Nearest binary64 1/3 is below the exact gap.
    let upper_gap = (1.0_f64 / 3.0).next_up();
    assert_eq!(heat.gap_upper(), upper_gap);
    assert_eq!(heat.steady_heat().lower(), 1.0 - upper_gap);
    assert_eq!(heat.steady_heat().upper(), 1.0);

    // At the exact 1/4 V cell potential the series current is 3/4 A.
    contains(heat.steady_heat(), 3.0 / 4.0);
    contains(heat.reported_error(), 1.0 / 4.0);
    assert_eq!(heat.reported_error().lower(), 0.0);
    assert_eq!(heat.reported_error().upper(), upper_gap);
}

#[test]
fn weak_link_checks_the_reported_heat_before_and_after_refinement() {
    let c = circuit(
        1,
        1,
        [face(Node::Electrode(0), Node::Cell(0), 2.0_f64.powi(-100))],
    );
    let electrode = [2.0_f64.powi(60)];
    let input = static_inputs::<1>(&electrode, &[0.0]);
    let current = 2.0_f64.powi(-40);
    let loose = checked(&c, input, current, 0);
    assert_eq!(loose.solution().continuity_residual(), &[current]);
    let heat = loose.certificate().unwrap();
    let reported = 2.0_f64.powi(20);
    assert_eq!(heat.reported_heat(), reported);
    assert_eq!(heat.gap_upper(), reported);
    contains(heat.steady_heat(), 0.0);
    contains(heat.reported_error(), reported);

    let tight = checked(&c, input, 0.0, 1);
    assert_eq!(tight.solution().cell_potential(), &electrode);
    assert_eq!(tight.solution().continuity_residual(), &[0.0]);
    let heat = tight.certificate().unwrap();
    assert_eq!(heat.reported_heat(), 0.0);
    assert_eq!(heat.gap_upper(), 0.0);
    assert_eq!(heat.steady_heat().lower(), 0.0);
    assert_eq!(heat.steady_heat().upper(), 0.0);
    assert_eq!(heat.reported_error().lower(), 0.0);
    assert_eq!(heat.reported_error().upper(), 0.0);
}

#[test]
fn balanced_nonzero_ports_refuse_even_when_measured_port_power_is_zero() {
    let c = circuit(2, 0, [face(Node::Cell(0), Node::Cell(1), 1.0)]);
    let with_ports = static_inputs::<1>(&[], &[1.0, -1.0]);
    let (solution, certificate) = checked(&c, with_ports, 1.0, 0).into_parts();
    assert_eq!(solution.iterations(), 0);
    assert_eq!(solution.continuity_residual(), &[1.0, -1.0]);
    assert_eq!(solution.boundary_current_power(), 0.0);
    assert_eq!(
        certificate,
        Err(HeatCertificateError::NonzeroPort { cell: 0 })
    );

    let signed_zero = static_inputs::<1>(&[], &[-0.0, 0.0]);
    let result = checked(&c, signed_zero, 0.0, 0);
    assert_eq!(result.solution().continuity_residual(), &[0.0, 0.0]);
    assert_eq!(result.certificate().unwrap().steady_heat().upper(), 0.0);
}

#[test]
fn balanced_ports_can_make_steady_heat_exceed_replay() {
    let c = circuit(2, 0, [face(Node::Cell(0), Node::Cell(1), 1.0)]);
    let input = PotentialInputs {
        electrode_potential: &[],
        boundary_inflow: &[1.0, -1.0],
        velocity: &[[0.0, 0.5, 0.0]],
        magnetic_induction: &[[0.0, 0.0, 1.0]],
    };
    let result = port_checked(&c, input, 0.5);
    assert_eq!(result.solution().iterations(), 0);
    assert_eq!(result.solution().gauge_cells(), &[0]);
    assert_eq!(result.solution().continuity_residual(), &[0.5, -0.5]);
    assert_eq!(result.solution().boundary_current_power(), 0.0);
    let heat = result.certificate().unwrap();
    assert_eq!(heat.reported_heat(), 0.25);
    assert_eq!(heat.replay_heat().lower(), 0.25);
    assert_eq!(heat.replay_heat().upper(), 0.25);
    assert_eq!(heat.gap_upper(), 0.25);

    // Both rows force the exact steady face current to be 1 A.
    contains(heat.steady_heat(), 1.0);
    assert_eq!(heat.steady_heat().upper(), 1.0);
    contains(heat.reported_error(), -0.75);
    assert_eq!(heat.reported_error().lower(), -0.75);
}

#[test]
fn signed_port_work_raises_the_steady_heat_lower_bound() {
    let parallel = face(Node::Cell(0), Node::Cell(1), 1.0);
    let c = circuit(2, 0, [parallel; 2]);
    let input = PotentialInputs {
        electrode_potential: &[],
        boundary_inflow: &[1.0, -1.0],
        velocity: &[[0.0, 4.0, 0.0], [0.0, -2.0, 0.0]],
        magnetic_induction: &[[0.0, 0.0, 1.0]; 2],
    };
    let result = port_checked(&c, input, 1.0);
    assert_eq!(result.solution().cell_potential(), &[0.0, 0.0]);
    assert_eq!(result.solution().continuity_residual(), &[-1.0, 1.0]);
    let heat = result.certificate().unwrap();
    assert_eq!(heat.reported_heat(), 20.0);
    assert_eq!(heat.replay_heat().lower(), 20.0);
    assert_eq!(heat.replay_heat().upper(), 20.0);
    // The steady currents (3.5, -2.5) A give a squared replay error of 0.5 W.
    assert!((0.5..=1.0).contains(&heat.gap_upper()));
    // Feasible flows (3, -2) A and (1, 0) A give a signed lower bound of 17 W.
    assert!(heat.steady_heat().lower() >= 17.0);
    contains(heat.steady_heat(), 18.5);
    contains(heat.reported_error(), 1.5);
}

#[test]
fn rounded_zero_port_sum_does_not_certify_an_incompatible_floating_path() {
    use Node::Cell as C;
    let c = circuit(3, 0, [face(C(0), C(1), 1.0), face(C(1), C(2), 1.0)]);
    let ports = [1.0, 2.0_f64.powi(-54), -1.0];
    assert_eq!(ports.iter().sum::<f64>(), 0.0);
    let input = static_inputs::<2>(&[], &ports);
    let (solution, certificate) = port_checked(&c, input, 1.0).into_parts();
    assert_eq!(solution.gauge_cells(), &[0]);
    assert_eq!(solution.continuity_residual(), &ports);
    assert_eq!(
        certificate,
        Err(HeatCertificateError::IncompatiblePorts { cell: 0 })
    );
}

#[test]
fn port_balance_is_checked_per_floating_component_including_isolated_roots() {
    use Node::{Cell as C, Electrode as E};
    let c = circuit(4, 1, [face(C(0), C(1), 1.0), face(C(3), E(0), 1.0)]);
    let ports = [1.0, -1.0, 0.25, -0.25];
    let result = port_checked(&c, static_inputs::<2>(&[0.0], &ports), 1.0);
    assert_eq!(result.solution().gauge_cells(), &[0, 2]);
    assert_eq!(
        result.certificate(),
        Err(HeatCertificateError::IncompatiblePorts { cell: 2 })
    );
}

#[test]
fn balanced_path_uses_the_exact_multiword_tree_current() {
    use Node::Cell as C;
    let c = circuit(
        4,
        0,
        [
            face(C(0), C(1), 1.0),
            face(C(1), C(2), 1.0),
            face(C(2), C(3), 1.0),
        ],
    );
    let small = 2.0_f64.powi(-54);
    let ports = [1.0, small, -1.0, -small];
    let result = port_checked(&c, static_inputs::<3>(&[], &ports), 1.0);
    assert_eq!(result.solution().continuity_residual(), &ports);
    let heat = result.certificate().unwrap();

    // The middle edge carries 1 + 2^-54 A. The exact steady heat is
    // 1 + (1 + 2^-54)^2 + (2^-54)^2 W, between adjacent words.
    assert_eq!(heat.reported_heat(), 0.0);
    assert!(heat.gap_upper() >= 2.0_f64.next_up());
    assert!(heat.steady_heat().lower() <= 2.0);
    assert!(heat.steady_heat().upper() >= 2.0_f64.next_up());
    assert!(heat.reported_error().lower() <= -2.0_f64.next_up());
    assert!(heat.reported_error().upper() >= -2.0);
}

#[test]
fn loaded_cycle_uses_a_seeded_feasible_witness() {
    use Node::Cell as C;
    let c = circuit(
        3,
        0,
        [
            face(C(0), C(1), 1.0),
            face(C(1), C(2), 1.0),
            face(C(2), C(0), 1.0),
        ],
    );
    let input = PotentialInputs {
        electrode_potential: &[],
        boundary_inflow: &[1.0, -1.0, 0.0],
        velocity: &[[0.0, 0.5, 0.0], [0.0, 0.25, 0.0], [0.0, -0.5, 0.0]],
        magnetic_induction: &[[0.0, 0.0, 1.0]; 3],
    };
    let result = port_checked(&c, input, 0.75);
    assert_eq!(result.solution().continuity_residual(), &[0.0, -0.75, 0.75]);
    let heat = result.certificate().unwrap();
    assert_eq!(heat.reported_heat(), 9.0 / 16.0);
    assert_eq!(heat.gap_upper(), 9.0 / 8.0);
    // Currents (3/4, -1/4, -1/4) satisfy the load and the total face voltage.
    contains(heat.steady_heat(), 11.0 / 16.0);
    contains(heat.reported_error(), -1.0 / 8.0);
}

#[test]
fn an_electrode_accepts_net_ideal_port_inflow() {
    let c = circuit(1, 1, [face(Node::Electrode(0), Node::Cell(0), 2.0)]);
    let result = port_checked(&c, static_inputs::<1>(&[0.0], &[1.0]), 1.0);
    assert!(result.solution().gauge_cells().is_empty());
    assert_eq!(result.solution().continuity_residual(), &[1.0]);
    let heat = result.certificate().unwrap();
    assert_eq!(heat.gap_upper(), 0.5);
    contains(heat.steady_heat(), 0.5);
    assert_eq!(heat.steady_heat().upper(), 0.5);
    contains(heat.reported_error(), -0.5);
}

#[test]
fn the_port_certificate_keeps_subnormal_heat() {
    let c = circuit(
        2,
        0,
        [face(Node::Cell(0), Node::Cell(1), f64::MIN_POSITIVE)],
    );
    let current = f64::from_bits(1 << 26); // 2^-1048 A
    let ports = [current, -current];
    let result = port_checked(&c, static_inputs::<1>(&[], &ports), current);
    let heat = result.certificate().unwrap();
    let tiny = f64::from_bits(1);
    assert_eq!(heat.reported_heat(), 0.0);
    assert_eq!(heat.gap_upper(), tiny);
    assert_eq!(heat.steady_heat().upper(), tiny);
    assert_eq!(heat.reported_error().lower(), -tiny);
}

#[test]
fn the_port_method_reuses_the_nontrivial_signed_zero_port_certificate() {
    let c = circuit(
        1,
        2,
        [
            face(Node::Electrode(0), Node::Cell(0), 3.0),
            face(Node::Cell(0), Node::Electrode(1), 1.0),
        ],
    );
    let input = static_inputs::<2>(&[0.0, 1.0], &[-0.0]);
    let old = checked(&c, input, 1.0, 0);
    let new = port_checked(&c, input, 1.0);
    assert_eq!(new.certificate().unwrap(), old.certificate().unwrap());
    assert_eq!(
        new.solution().cell_potential(),
        old.solution().cell_potential()
    );
    assert_eq!(
        new.solution().continuity_residual(),
        old.solution().continuity_residual()
    );
}

#[test]
fn a_compatible_but_out_of_range_tree_flow_preserves_the_measured_solution() {
    use Node::Cell as C;
    let c = circuit(
        4,
        0,
        [
            face(C(0), C(1), 1.0),
            face(C(1), C(2), 1.0),
            face(C(2), C(3), 1.0),
        ],
    );
    let max = f64::MAX;
    let ports = [max, max, -max, -max];
    let result = port_checked(&c, static_inputs::<3>(&[], &ports), max);
    assert_eq!(result.solution().continuity_residual(), &ports);
    assert_eq!(
        result.certificate(),
        Err(HeatCertificateError::WitnessRange { cell: 2 })
    );
}

#[test]
fn an_out_of_range_port_enclosure_preserves_the_measured_solution() {
    let c = circuit(2, 0, [face(Node::Cell(0), Node::Cell(1), 1.0)]);
    let current = 2.0_f64.powi(512);
    let ports = [current, -current];
    let result = port_checked(&c, static_inputs::<1>(&[], &ports), current);
    assert_eq!(result.solution().continuity_residual(), &ports);
    assert_eq!(result.solution().currents().power().ohmic_heat(), 0.0);
    assert_eq!(
        result.certificate(),
        Err(HeatCertificateError::EnclosureRange { face: Some(0) })
    );
}

#[test]
fn the_norm_bound_survives_out_of_range_port_tree_energy() {
    let tail = Node::Cell(0);
    let head = Node::Cell(1);
    let c = circuit(
        2,
        0,
        [face(tail, head, f64::from_bits(1)), face(tail, head, 1.0)],
    );
    for extra in [0.0, 2.0_f64.powi(-30)] {
        let load = 1.0 + extra;
        let ports = [load, -load];
        let input = PotentialInputs {
            electrode_potential: &[],
            boundary_inflow: &ports,
            velocity: &[[0.0; 3], [0.0, 1.0, 0.0]],
            magnetic_induction: &[[0.0, 0.0, 1.0]; 2],
        };
        let result = port_checked(&c, input, extra);
        assert_eq!(result.solution().continuity_residual(), &[extra, -extra]);
        let heat = result.certificate().unwrap();
        assert_eq!(heat.reported_heat(), 1.0);
        // The port-only tree would route the full load through the weak face.
        // The feasible witness retains the 1 A strong-face replay current.
        if extra == 0.0 {
            assert_eq!(heat.gap_upper(), 0.0);
            assert_eq!(heat.steady_heat().lower(), 1.0);
            assert_eq!(heat.steady_heat().upper(), 1.0);
            assert_eq!(heat.reported_error().lower(), 0.0);
            assert_eq!(heat.reported_error().upper(), 0.0);
        } else {
            assert_eq!(heat.gap_upper(), 2.0_f64.powi(1014));
            // Exact steady heat is 1 + (load^2 - 1)/(1 + 2^-1074) W, between these words.
            let rounded = 1.0 + 2.0 * extra;
            assert!(heat.steady_heat().lower() <= rounded);
            assert!(heat.steady_heat().upper() >= rounded.next_up());
            contains(heat.reported_error(), -2.0 * extra);
        }
    }
}

#[test]
fn finite_port_work_bounds_an_overflowing_norm_candidate() {
    let c = circuit(2, 0, [face(Node::Cell(0), Node::Cell(1), 1.0)]);
    let motion = 2.0_f64.powi(511);
    let input = PotentialInputs {
        electrode_potential: &[],
        boundary_inflow: &[1.0, -1.0],
        velocity: &[[0.0, motion, 0.0]],
        magnetic_induction: &[[0.0, 0.0, 1.0]],
    };
    let result = port_checked(&c, input, motion);
    let heat = result.certificate().unwrap();
    assert_eq!(result.solution().cell_potential(), &[0.0, 0.0]);
    assert_eq!(heat.replay_heat().upper(), motion * motion);
    let norm_radius = heat.replay_heat().upper().sqrt() + heat.gap_upper().sqrt();
    assert!((norm_radius * norm_radius).is_infinite());
    assert_eq!(heat.steady_heat().upper(), (motion * motion).next_up());
    contains(heat.steady_heat(), 1.0);
    // The exact error lies strictly between these neighboring words.
    contains(heat.reported_error(), (motion * motion).next_down());
    contains(heat.reported_error(), motion * motion);
}

#[test]
fn the_norm_bound_survives_an_unrepresentable_port_tree_current() {
    use Node::Cell as C;
    let conductance = 1.5 * 2.0_f64.powi(1023);
    let c = circuit(
        5,
        0,
        [
            face(C(0), C(1), conductance),
            face(C(0), C(2), conductance),
            face(C(1), C(3), conductance),
            face(C(2), C(4), conductance),
            face(C(1), C(2), conductance),
            face(C(3), C(4), conductance),
        ],
    );
    let drive = 0.75;
    let current = conductance * drive;
    // The tree edge at each branch root would have to carry twice this value.
    assert!((2.0 * current).is_infinite());
    let raised = current.next_up();
    let extra = raised - current;
    let input = PotentialInputs {
        electrode_potential: &[],
        boundary_inflow: &[0.0, raised, -raised, current, -current],
        velocity: &[
            [0.0; 3],
            [0.0; 3],
            [0.0; 3],
            [0.0; 3],
            [0.0, drive, 0.0],
            [0.0, drive, 0.0],
        ],
        magnetic_induction: &[[0.0, 0.0, 1.0]; 6],
    };
    let result = port_checked(&c, input, extra);
    assert_eq!(
        result.solution().continuity_residual(),
        &[0.0, extra, -extra, 0.0, 0.0]
    );
    let heat = result.certificate().unwrap();
    assert!(heat.gap_upper() > 0.0);
    let replay = 2.0 * (current * drive);
    assert_eq!(heat.replay_heat().lower(), replay);
    assert_eq!(heat.replay_heat().upper(), replay);
    // Steady heat adds (12/11) extra + (6/11) extra^2/conductance to replay.
    assert!(heat.steady_heat().lower() <= replay.next_up());
    assert!(heat.steady_heat().upper() >= replay.next_up().next_up());
}

#[test]
fn heterogeneous_floating_cycle_heat_is_enclosed_in_both_orientations() {
    let conductance = [1.0, 2.0, 4.0];
    let motion = [0.5, 1.25, 0.0];
    for order in [[0, 1, 2], [2, 0, 1]] {
        for reversed in [false, true] {
            let faces = order.map(|e| {
                let tail = Node::Cell(e);
                let head = Node::Cell((e + 1) % 3);
                let (tail, head) = if reversed { (head, tail) } else { (tail, head) };
                face(tail, head, conductance[e])
            });
            let sign = if reversed { -1.0 } else { 1.0 };
            let velocity = order.map(|e| [0.0, sign * motion[e], 0.0]);
            let induction = [[0.0, 0.0, 1.0]; 3];
            let c = circuit(3, 0, faces);
            let input = PotentialInputs {
                electrode_potential: &[],
                boundary_inflow: &[0.0; 3],
                velocity: &velocity,
                magnetic_induction: &induction,
            };
            let result = checked(&c, input, 2.5, 0);
            let heat = result.certificate().unwrap();
            assert_eq!(result.solution().gauge_cells(), &[0]);
            assert_eq!(result.solution().continuity_residual(), &[-0.5, -2.0, 2.5]);
            assert_eq!(heat.reported_heat(), 27.0 / 8.0);
            contains(heat.replay_heat(), 27.0 / 8.0);

            // At (0, -1/2, 1/4) V the cycle current has magnitude 1 A.
            let steady = c
                .evaluate(Inputs {
                    cell_potential: &[0.0, -0.5, 0.25],
                    electrode_potential: &[],
                    velocity: &velocity,
                    magnetic_induction: &induction,
                })
                .unwrap();
            steady.check_steady(0.0).unwrap();
            assert_eq!(steady.power().ohmic_heat(), 7.0 / 4.0);
            contains(heat.steady_heat(), 7.0 / 4.0);
            contains(heat.reported_error(), 13.0 / 8.0);
            assert!(heat.gap_upper() >= 13.0 / 8.0);
        }
    }
}

#[test]
fn a_zero_gap_still_has_a_binary64_reporting_floor() {
    let parallel = face(Node::Cell(0), Node::Cell(1), 1.0);
    let c = circuit(2, 0, [parallel; 2]);
    let voltage = 1.0_f64.next_up();
    let input = PotentialInputs {
        electrode_potential: &[],
        boundary_inflow: &[0.0; 2],
        velocity: &[[0.0, voltage, 0.0], [0.0, -voltage, 0.0]],
        magnetic_induction: &[[0.0, 0.0, 1.0]; 2],
    };
    let result = checked(&c, input, 0.0, 0);
    assert_eq!(result.solution().continuity_residual(), &[0.0; 2]);
    let heat = result.certificate().unwrap();
    let rounded_heat = 2.0 + 2.0_f64.powi(-50);
    assert_eq!(heat.reported_heat(), rounded_heat);
    assert_eq!(heat.gap_upper(), 0.0);

    // The exact steady heat is the reported word plus 2^-103 W.
    assert_eq!(heat.steady_heat().lower(), rounded_heat);
    assert_eq!(heat.steady_heat().upper(), rounded_heat.next_up());
    contains(heat.reported_error(), -2.0_f64.powi(-103));
}

#[test]
fn zero_measured_residual_still_encloses_exact_voltage_bias() {
    let link = face(Node::Electrode(0), Node::Cell(0), 1.0);
    let c = circuit(1, 1, [link; 2]);
    let input = PotentialInputs {
        electrode_potential: &[1.0],
        boundary_inflow: &[0.0],
        velocity: &[[0.0, 2.0_f64.powi(-53), 0.0], [0.0, -2.0, 0.0]],
        magnetic_induction: &[[0.0, 0.0, 1.0]; 2],
    };
    let result = checked(&c, input, 0.0, 0);
    let solution = result.solution();
    assert_eq!(solution.cell_potential(), &[0.0]);
    assert_eq!(solution.continuity_residual(), &[0.0]);
    assert_eq!(solution.currents().faces()[0].current(), 1.0);
    assert_eq!(solution.currents().faces()[1].current(), -1.0);

    let heat = result.certificate().unwrap();
    assert_eq!(heat.reported_heat(), 2.0);
    // At the exact 2^-54 V cell potential, steady heat is 2 + 2^-52 + 2^-107 W.
    assert!(heat.steady_heat().lower() <= 2.0);
    assert!(heat.steady_heat().upper() >= 2.0_f64.next_up());
    assert!(heat.reported_error().lower() < -2.0_f64.powi(-52));
    assert!(heat.reported_error().upper() >= -2.0_f64.powi(-52));
    assert!(heat.gap_upper() >= 2.0_f64.powi(-107));
}

#[test]
fn replay_uses_the_evaluator_motional_voltage_word() {
    let factor = 1.0_f64.next_up();
    let link = Face {
        distance: factor,
        area: factor,
        ..face(Node::Electrode(0), Node::Cell(0), 1.0)
    };
    let c = circuit(1, 1, [link]);
    let electrode = [-(1.0 + 2.0_f64.powi(-51))];
    let input = PotentialInputs {
        electrode_potential: &electrode,
        boundary_inflow: &[0.0],
        velocity: &[[0.0, factor, 0.0]],
        magnetic_induction: &[[0.0, 0.0, 1.0]],
    };
    let heat = checked(&c, input, 0.0, 0).certificate().unwrap();
    // The rounded motional voltage cancels the electrode word at p=0.
    // The original-input product has an extra 2^-104 V.
    assert_eq!(heat.reported_heat(), 0.0);
    assert_eq!(heat.replay_heat().lower(), 0.0);
    assert_eq!(heat.replay_heat().upper(), 0.0);
}

#[test]
fn an_out_of_range_gap_preserves_the_accepted_solution() {
    let c = circuit(
        1,
        2,
        [
            face(Node::Electrode(0), Node::Cell(0), f64::MIN_POSITIVE),
            face(Node::Electrode(1), Node::Cell(0), 1.0),
        ],
    );
    let voltage = 2.0_f64.powi(500);
    let electrodes = [0.0, voltage];
    let input = static_inputs::<2>(&electrodes, &[0.0]);
    let result = checked(&c, input, voltage, 0);
    assert_eq!(result.solution().continuity_residual(), &[voltage]);
    assert_eq!(
        result.solution().currents().power().ohmic_heat(),
        voltage * voltage
    );
    assert!(matches!(
        result.certificate(),
        Err(HeatCertificateError::EnclosureRange { .. })
    ));
}
