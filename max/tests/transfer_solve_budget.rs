//! Consume both registered actions with currents from the public steady solve.

use max::heat::HeatCertificate;
use max::mesh::{BoxIndex, BoxTransfer};
use max::{
    Axis, Circuit, Face, Limits, Node, PotentialInputs, PotentialSolution, SolveError, SolveOptions,
};

const VOLTAGE_COUNTS_PER_VOLT: i32 = 8;
const CURRENT_COUNTS_PER_AMP: i32 = 4;
const FIELD_AMPLITUDE: i32 = 2;

fn check_faces(solution: &PotentialSolution<'_>, expected: [(f64, f64, f64); 2]) {
    assert_eq!(solution.currents().faces().len(), expected.len());
    for (face, (current, force_y, heat)) in solution.currents().faces().iter().zip(expected) {
        assert_eq!(face.current(), current);
        assert_eq!(face.lorentz_force(), [0.0, force_y, 0.0]);
        assert_eq!(face.ohmic_heat(), heat);
    }
}

fn check_heat(certificate: HeatCertificate, solution: &PotentialSolution<'_>, steady_heat: f64) {
    let measured_heat = solution.currents().power().ohmic_heat();
    assert_eq!(certificate.reported_heat(), measured_heat);
    assert_eq!(certificate.replay_heat().lower(), measured_heat);
    assert_eq!(certificate.replay_heat().upper(), measured_heat);
    assert!(certificate.steady_heat().lower() <= steady_heat);
    assert!(steady_heat <= certificate.steady_heat().upper());
    assert!(certificate.reported_error().lower() <= measured_heat - steady_heat);
    assert!(measured_heat - steady_heat <= certificate.reported_error().upper());
}

fn check_work(
    transfer: &BoxTransfer,
    edge_counts: &[i32],
    voltage_numerators: &[i128],
    solution: &PotentialSolution<'_>,
    quarter_watts: i128,
) -> f64 {
    // Both positive x faces use the solve's original signed currents. The
    // other registered rows have zero flux. Current encoding is exact here.
    let mut face_counts = [0; 6];
    assert_eq!(solution.currents().faces().len(), 2);
    for (count, state) in face_counts.iter_mut().zip(solution.currents().faces()) {
        let scaled = state.current() * f64::from(CURRENT_COUNTS_PER_AMP);
        *count = scaled as i32;
        assert_eq!(f64::from(*count), scaled);
    }
    let load_numerators = transfer.weak_load(&face_counts).unwrap();
    assert_eq!(load_numerators.len(), transfer.edges().len());
    for (edge, load) in transfer.edges().iter().zip(&load_numerators) {
        // The four x-edge basis functions each have weight 1/8 on each x row.
        let expected = if edge.axis == Axis::X {
            i128::from(face_counts[0] + face_counts[1])
        } else {
            0
        };
        assert_eq!(*load, expected);
    }

    let voltage_work: i128 = face_counts
        .iter()
        .zip(voltage_numerators)
        .map(|(&current, &voltage)| i128::from(current) * voltage)
        .sum();
    let load_work: i128 = edge_counts
        .iter()
        .zip(load_numerators)
        .map(|(&voltage, load)| i128::from(voltage) * load)
        .sum();
    let denominator = i128::from(transfer.denominator())
        * i128::from(VOLTAGE_COUNTS_PER_VOLT)
        * i128::from(CURRENT_COUNTS_PER_AMP);
    let measured_work = -solution.currents().power().mechanical_power();
    let decoded = [voltage_work, load_work].map(|work| {
        assert_eq!(4 * work, quarter_watts * denominator);
        work as f64 / denominator as f64
    });
    assert_eq!(decoded, [measured_work; 2]);
    decoded[0]
}

#[test]
fn retained_transfer_work_uses_the_returned_currents_and_the_certified_gap() {
    // The retained unit cube, with the complementary field 2y e_x.
    let unit: [&[u16]; 3] = [&[0, 1]; 3];
    let transfer = BoxTransfer::new(unit, unit).unwrap();
    assert_eq!(transfer.denominator(), 8);
    assert_eq!(
        &transfer.faces()[..2],
        &[
            BoxIndex {
                axis: Axis::X,
                knots: [0, 0, 0],
            },
            BoxIndex {
                axis: Axis::X,
                knots: [1, 0, 0],
            },
        ]
    );
    let edge_counts: Vec<_> = transfer
        .edges()
        .iter()
        .map(|edge| match edge.axis {
            Axis::X => {
                FIELD_AMPLITUDE * VOLTAGE_COUNTS_PER_VOLT * i32::try_from(edge.knots[1]).unwrap()
            }
            Axis::Y | Axis::Z => 0,
        })
        .collect();
    assert_eq!(edge_counts, [0, 0, 16, 16, 0, 0, 0, 0, 0, 0, 0, 0]);
    let voltage_numerators = transfer.voltage(&edge_counts).unwrap();
    assert_eq!(voltage_numerators.len(), transfer.faces().len());
    assert_eq!(voltage_numerators, [32, 32, 0, 0, 0, 0]);
    let voltage_denominator = transfer.denominator() as f64 * f64::from(VOLTAGE_COUNTS_PER_VOLT);
    let transferred_motion = [0, 1].map(|row| voltage_numerators[row] as f64 / voltage_denominator);

    // The registered x rows become electrode-to-centre and centre-to-electrode
    // half links, with one square metre of cross-section and no ideal ports.
    let faces = [
        Face {
            tail: Node::Electrode(0),
            head: Node::Cell(0),
            axis: Axis::X,
            area: 1.0,
            distance: 0.5,
            conductivity: 1.0,
        },
        Face {
            tail: Node::Cell(0),
            head: Node::Electrode(1),
            axis: Axis::X,
            area: 1.0,
            distance: 0.5,
            conductivity: 2.0,
        },
    ];
    let circuit = Circuit::new(
        vec![1.0],
        2,
        faces.into(),
        Limits {
            cells: 1,
            electrodes: 2,
            faces: 2,
        },
    )
    .unwrap();
    let velocity = [0, 1].map(|face| [0.0, transferred_motion[face] / faces[face].distance, 0.0]);
    let induction = [[0.0, 0.0, 1.0]; 2];
    let electrode = [0.0, 5.0 / 8.0];
    let input = PotentialInputs {
        electrode_potential: &electrode,
        velocity: &velocity,
        magnetic_induction: &induction,
        boundary_inflow: &[0.0],
    };
    let options = SolveOptions {
        tolerance_amperes: 0.0,
        max_iterations: 1,
    };
    let motion = [0, 1].map(|f| velocity[f][1] * induction[f][2] * faces[f].distance);
    let gain = faces.map(|f| f.conductivity * f.area / f.distance);
    assert_eq!(motion, [0.5; 2]);
    assert_eq!(motion, transferred_motion);
    let motion_energy: f64 = gain.iter().zip(motion).map(|(g, v)| g * v * v).sum();
    assert_eq!(motion_energy, 3.0 / 2.0);

    // Equate the independent left and right constitutive currents.
    let p_star = (gain[0] * (electrode[0] + motion[0]) + gain[1] * (electrode[1] - motion[1]))
        / (gain[0] + gain[1]);
    let replay = |p| {
        [
            gain[0] * (electrode[0] - p + motion[0]),
            gain[1] * (p - electrode[1] + motion[1]),
        ]
    };
    let i_star = replay(p_star);
    assert_eq!(p_star, 0.25);
    assert_eq!(i_star, [0.5; 2]);
    let steady_heat = 3.0 / 16.0;

    let accepted = circuit
        .solve_potential_with_heat_certificate(input, options)
        .unwrap();
    let exact = accepted.solution();
    assert_eq!(exact.iterations(), 1);
    assert_eq!(exact.cell_potential(), &[p_star]);
    assert_eq!(exact.continuity_residual(), &[0.0]);
    assert_eq!(exact.currents().charge_rates(), &[0.0]);
    assert_eq!(exact.currents().electrode_supply(), &[0.5, -0.5]);
    check_faces(
        exact,
        [(i_star[0], -0.25, 0.125), (i_star[1], -0.25, 0.0625)],
    );
    assert_eq!(exact.currents().power().ohmic_heat(), steady_heat);
    let exact_certificate = accepted.certificate().unwrap();
    check_heat(exact_certificate, exact, steady_heat);
    assert_eq!(exact_certificate.gap_upper(), 0.0);
    assert_eq!(exact_certificate.steady_heat().lower(), steady_heat);
    assert_eq!(exact_certificate.steady_heat().upper(), steady_heat);
    let exact_work = check_work(&transfer, &edge_counts, &voltage_numerators, exact, 2);

    let zero_iterations = SolveOptions {
        max_iterations: 0,
        ..options
    };
    assert_eq!(
        circuit
            .solve_potential_with_heat_certificate(input, zero_iterations)
            .unwrap_err(),
        SolveError::Nonconvergence {
            iterations: 0,
            residual_amperes: 1.5,
        }
    );
    let accepted_loose = circuit
        .solve_potential_with_heat_certificate(
            input,
            SolveOptions {
                tolerance_amperes: 1.5,
                ..zero_iterations
            },
        )
        .unwrap();
    let loose = accepted_loose.solution();
    assert_eq!(loose.iterations(), 0);
    assert_eq!(loose.cell_potential(), &[0.0]);
    assert_eq!(loose.continuity_residual(), &[1.5]);
    assert_eq!(loose.currents().charge_rates(), &[1.5]);
    assert_eq!(loose.currents().electrode_supply(), &[1.0, 0.5]);
    let i_loose = replay(loose.cell_potential()[0]);
    assert_eq!(i_loose, [1.0, -0.5]);
    check_faces(loose, [(i_loose[0], -0.5, 0.5), (i_loose[1], 0.25, 0.0625)]);
    assert_eq!(loose.currents().power().ohmic_heat(), 9.0 / 16.0);
    let loose_certificate = accepted_loose.certificate().unwrap();
    check_heat(loose_certificate, loose, steady_heat);
    let loose_work = check_work(&transfer, &edge_counts, &voltage_numerators, loose, 1);

    // Extend the exact steady current uniformly across both physical cells
    // and integrate its work with 2y e_x. The retained-cube debit uses only this common
    // x flux, so the unbalanced pair from the loose solve needs a solve debit.
    let full_reference = i_star[0] * f64::from(FIELD_AMPLITUDE);
    assert_eq!(full_reference, 1.0);
    assert_eq!(exact_work - full_reference, -0.5);
    assert_eq!(loose_work - full_reference, -0.75);
    let transfer_debit: f64 = 7.0 / 8.0;
    let current_energy = 2.0 * i_star[0].powi(2);
    let triple_field_graph_energy = 8.0 * f64::from(FIELD_AMPLITUDE).powi(2);
    // The retained-cube estimate bounds the square by (1/8) times both energies. Clear the
    // graph energy denominator of 3 to check the outward debit exactly.
    let triple_transfer_bound_sq = 0.125 * current_energy * triple_field_graph_energy;
    assert_eq!(triple_transfer_bound_sq, 2.0);
    assert!(triple_transfer_bound_sq <= 3.0 * transfer_debit.powi(2));

    // The exact replay currents, their encodings, both decoded pairings and
    // the Lorentz work are small dyadics. The checks above give zero roundoff.
    let rounding_debit = 0.0;
    let exact_solve_debit = (exact_certificate.gap_upper() * motion_energy).sqrt();
    let loose_gap = loose_certificate.gap_upper();
    let replay_error: f64 = [0, 1]
        .into_iter()
        .map(|f| (i_loose[f] - i_star[f]).powi(2) / gain[f])
        .sum();
    assert_eq!(replay_error, 3.0 / 8.0);
    assert!(loose_gap.is_finite() && loose_gap >= replay_error);
    // Round the product up before checking a dyadic upper for its square root.
    let loose_solve_debit: f64 = 21.0 / 16.0;
    assert!((loose_gap * motion_energy).next_up() <= loose_solve_debit.powi(2));

    let budget = 1.0;
    let remaining = budget - transfer_debit - rounding_debit;
    assert!(replay_error * motion_energy > remaining.powi(2));
    assert!(transfer_debit + exact_solve_debit + rounding_debit <= budget);
    assert!(transfer_debit + loose_solve_debit + rounding_debit > budget);
    assert!((loose_work - full_reference).abs() <= budget);
}
