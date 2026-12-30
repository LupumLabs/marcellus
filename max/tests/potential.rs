//! Static-solve manufactured solutions, conservation and admission checks.
use max::{
    Axis, Circuit, CurrentState, Error, Face, Inputs, Limits, Node, PotentialInputs, SolveError,
    SolveOptions, Stage,
};

fn face(a: Node, b: Node, axis: Axis, d: f64, area: f64, sigma: f64) -> Face {
    Face {
        tail: a,
        head: b,
        axis,
        distance: d,
        area,
        conductivity: sigma,
    }
}
fn unit_face(tail: Node, head: Node, axis: Axis, conductance: f64) -> Face {
    face(tail, head, axis, 1.0, 1.0, conductance)
}
fn static_inputs<'a, const FACES: usize>(
    electrode_potential: &'a [f64],
    boundary_inflow: &'a [f64],
) -> PotentialInputs<'a> {
    PotentialInputs {
        electrode_potential,
        velocity: &[[0.0; 3]; FACES],
        magnetic_induction: &[[0.0; 3]; FACES],
        boundary_inflow,
    }
}
fn circuit(n: usize, electrodes: usize, faces: Vec<Face>) -> Circuit {
    Circuit::new(
        vec![1.0; n],
        electrodes,
        faces,
        Limits {
            cells: 10000,
            electrodes: 100,
            faces: 30000,
        },
    )
    .unwrap()
}
fn electrode_star<const N: usize>(links: [(Axis, f64); N]) -> Circuit {
    let faces = links
        .into_iter()
        .enumerate()
        .map(|(e, (axis, g))| unit_face(Node::Electrode(e), Node::Cell(0), axis, g))
        .collect();
    circuit(1, N, faces)
}
fn evaluate_at<'a>(
    c: &'a Circuit,
    input: PotentialInputs<'_>,
    potential: &[f64],
) -> Result<CurrentState<'a>, Error> {
    c.evaluate(Inputs {
        cell_potential: potential,
        electrode_potential: input.electrode_potential,
        velocity: input.velocity,
        magnetic_induction: input.magnetic_induction,
    })
}
fn options() -> SolveOptions {
    solve_options(1e-10, 10000)
}
fn solve_options(tolerance_amperes: f64, max_iterations: usize) -> SolveOptions {
    SolveOptions {
        tolerance_amperes,
        max_iterations,
    }
}
fn nonconvergence(
    circuit: &Circuit,
    input: PotentialInputs<'_>,
    tolerance: f64,
    budget: usize,
) -> f64 {
    let error = circuit
        .solve_potential(input, solve_options(tolerance, budget))
        .unwrap_err();
    let SolveError::Nonconvergence {
        iterations,
        residual_amperes,
    } = error
    else {
        panic!("expected measured nonconvergence, got {error:?}");
    };
    assert_eq!(iterations, budget);
    residual_amperes
}
fn near(a: f64, b: f64, tolerance: f64) {
    assert!(
        (a - b).abs() <= tolerance,
        "{a:.17e} != {b:.17e}; tolerance={tolerance}"
    );
}
fn energy(s: &max::PotentialSolution<'_>) {
    let p = s.currents().power();
    near(p.balance_residual(), 0.0, 1e-9);
    let residual_work: f64 = s
        .cell_potential()
        .iter()
        .zip(s.continuity_residual())
        .map(|(p, r)| p * r)
        .sum();
    near(
        p.electrical_power(),
        s.electrode_power() + s.boundary_current_power() - residual_work,
        1e-9,
    );
    near(s.continuity_residual_power(), residual_work, 1e-14);
    near(s.electrical_balance_residual(), 0.0, 1e-9);
    assert!(p.ohmic_heat() >= 0.0);
}

#[test]
fn manufactured_linear_dirichlet_at_four_resolutions() {
    for n in [1, 4, 16, 64] {
        let dx = 2.0 / n as f64;
        let mut faces = vec![face(
            Node::Electrode(0),
            Node::Cell(0),
            Axis::X,
            dx / 2.0,
            2.0,
            3.0,
        )];
        for c in 0..n - 1 {
            faces.push(face(
                Node::Cell(c),
                Node::Cell(c + 1),
                Axis::X,
                dx,
                2.0,
                3.0,
            ));
        }
        faces.push(face(
            Node::Cell(n - 1),
            Node::Electrode(1),
            Axis::X,
            dx / 2.0,
            2.0,
            3.0,
        ));
        let c = circuit(n, 2, faces);
        let u = vec![[0.0; 3]; n + 1];
        let b = u.clone();
        let q = vec![0.0; n];
        let s = c
            .solve_potential(
                PotentialInputs {
                    electrode_potential: &[4.0, 0.0],
                    velocity: &u,
                    magnetic_induction: &b,
                    boundary_inflow: &q,
                },
                options(),
            )
            .unwrap();
        assert!(s.gauge_cells().is_empty());
        for (i, &p) in s.cell_potential().iter().enumerate() {
            near(p, 4.0 - 2.0 * (i as f64 + 0.5) * dx, 1e-10);
        }
        for f in s.currents().faces() {
            near(f.current(), 12.0, 1e-10);
        }
        near(s.currents().power().ohmic_heat(), 48.0, 1e-9);
        s.currents()
            .check_steady(options().tolerance_amperes)
            .unwrap();
        energy(&s);
        println!(
            "linear n={n} iterations={} residual_A={:.17e}",
            s.iterations(),
            s.max_residual_amperes()
        );
    }
}

#[test]
fn eddy_midpoint_keeps_the_periodic_seam_and_counts_each_link_once() {
    use Node::Cell;
    let c = circuit(
        2,
        0,
        vec![
            unit_face(Cell(0), Cell(1), Axis::X, 2.0),
            unit_face(Cell(1), Cell(0), Axis::X, 1.0),
        ],
    );
    let (dt, inductance) = (0.25, 0.25);
    for sign in [1.0, -1.0] {
        // Source and induction act on the first link, motion on the seam.
        let (source, induced, motion) = (5.0 * sign, -sign, -sign);
        let bias = c.conductances()[0] * (source + induced);
        let input = PotentialInputs {
            electrode_potential: &[],
            velocity: &[[0.0; 3], [0.0, motion, 0.0]],
            magnetic_induction: &[[0.0, 0.0, 1.0]; 2],
            boundary_inflow: &[-bias, bias],
        };
        let refused = c.solve_potential(input, solve_options(0.0, 0));
        assert!(matches!(refused, Err(SolveError::Nonconvergence { .. })));
        let solution = c.solve_potential(input, solve_options(0.0, 1)).unwrap();
        assert_eq!(solution.cell_potential(), &[0.0, 3.0 * sign]);
        assert_eq!(solution.continuity_residual(), &[0.0; 2]);

        // The equivalent ports recover the potential only. Restore the
        // physical current before assigning heat or measuring source work.
        let faces = solution.currents().faces();
        let i = [faces[0].current() + bias, faces[1].current()];
        assert_eq!(i, [2.0 * sign; 2]);
        let heat = [0, 1].map(|e| dt * i[e] * i[e] / c.conductances()[e]);
        assert_eq!(heat, [0.5, 1.0]);
        let joules = heat[0] + heat[1];
        assert_eq!(0.5 * joules, 0.75);

        let (before, after) = (1.5 * sign, 2.5 * sign);
        assert_eq!(i[0], 0.5 * (before + after));
        assert_eq!(inductance * (after - before), -dt * induced);
        let magnetic = 0.5 * inductance * (after * after - before * before);
        let mechanical = dt * faces[1].mechanical_power();
        let supplied = dt * i[0] * source;
        assert_eq!((supplied, magnetic, mechanical), (2.5, 0.5, 0.5));
        assert_eq!(supplied, joules + magnetic + mechanical);
    }
}

#[test]
fn manufactured_variable_conductivity_periodic_2d_with_motion() {
    for [nx, ny] in [[3, 3], [8, 6], [16, 12]] {
        let n = nx * ny;
        let dx = 1.0 / nx as f64;
        let dy = 1.0 / ny as f64;
        let phi: Vec<_> = (0..n)
            .map(|i| {
                let x = (i % nx) as f64 / nx as f64;
                let y = (i / nx) as f64 / ny as f64;
                (std::f64::consts::TAU * x).sin() + 0.4 * (std::f64::consts::TAU * y).sin()
            })
            .collect();
        let mut faces = Vec::new();
        let mut u = Vec::new();
        for i in 0..n {
            for (axis, j, d, area, current) in [
                (Axis::X, (i / nx) * nx + (i % nx + 1) % nx, dx, dy, 0.7),
                (Axis::Y, ((i / nx + 1) % ny) * nx + i % nx, dy, dx, -0.3),
            ] {
                let sigma = 0.5 + (i % 7) as f64 / 4.0;
                let g = sigma * area / d;
                let motion = (phi[j] - phi[i] + current / g) / d;
                u.push(match axis {
                    Axis::X => [0.0, motion / 2.0, 0.0],
                    Axis::Y => [-motion / 2.0, 0.0, 0.0],
                    _ => unreachable!(),
                });
                faces.push(face(Node::Cell(i), Node::Cell(j), axis, d, area, sigma));
            }
        }
        let c = circuit(n, 0, faces);
        let b = vec![[0.0, 0.0, 2.0]; 2 * n];
        let q = vec![0.0; n];
        let s = c
            .solve_potential(
                PotentialInputs {
                    electrode_potential: &[],
                    velocity: &u,
                    magnetic_induction: &b,
                    boundary_inflow: &q,
                },
                options(),
            )
            .unwrap();
        assert_eq!(s.gauge_cells(), &[0]);
        assert_eq!(s.cell_potential()[0], 0.0);
        let error = s
            .cell_potential()
            .iter()
            .zip(&phi)
            .map(|(a, b)| (a - b).abs())
            .fold(0.0_f64, f64::max);
        assert!(error < 2e-10, "error={error}");
        for (i, f) in s.currents().faces().iter().enumerate() {
            near(f.current(), if i % 2 == 0 { 0.7 } else { -0.3 }, 2e-10);
        }
        s.currents()
            .check_steady(options().tolerance_amperes)
            .unwrap();
        energy(&s);
        println!(
            "periodic {nx}x{ny} cells={n} faces={} iterations={} phi_error_V={error:.17e} residual_A={:.17e} heat_W={:.17e} work_W={:.17e} balance_W={:.17e}",
            2 * n,
            s.iterations(),
            s.max_residual_amperes(),
            s.currents().power().ohmic_heat(),
            s.currents().power().mechanical_power(),
            s.currents().power().balance_residual()
        );
    }
}

#[test]
fn compatible_neumann_ports_supply_resistor_power() {
    let c = circuit(
        2,
        0,
        vec![unit_face(Node::Cell(0), Node::Cell(1), Axis::X, 2.0)],
    );
    let s = c
        .solve_potential(static_inputs::<1>(&[], &[3.0, -3.0]), options())
        .unwrap();
    assert_eq!(s.gauge_cells(), &[0]);
    near(s.cell_potential()[1], -1.5, 1e-14);
    near(s.currents().faces()[0].current(), 3.0, 1e-14);
    assert_eq!(s.currents().charge_rates(), &[-3.0, 3.0]);
    assert_eq!(s.continuity_residual(), &[0.0, 0.0]);
    near(s.boundary_current_power(), 4.5, 1e-14);
    near(s.currents().power().ohmic_heat(), 4.5, 1e-14);
    energy(&s);
}

#[test]
fn signed_boundary_and_electrode_powers_retain_small_exchanges() {
    let large = 2.0_f64.powi(52);
    let inflow = [large, 0.25, -large];
    for electrode_count in [1, 2] {
        for order in [[0, 1, 2], [0, 2, 1]] {
            let faces = order
                .into_iter()
                .map(|cell| {
                    let electrode = usize::from(electrode_count == 2 && cell == 2);
                    unit_face(Node::Electrode(electrode), Node::Cell(cell), Axis::X, 1.0)
                })
                .collect();
            let c = circuit(3, electrode_count, faces);
            let s = c
                .solve_potential(
                    PotentialInputs {
                        electrode_potential: &[1.0; 2][..electrode_count],
                        velocity: &order.map(|cell| [0.0, -inflow[cell], 0.0]),
                        magnetic_induction: &[[0.0, 0.0, 1.0]; 3],
                        boundary_inflow: &inflow,
                    },
                    solve_options(0.0, 1),
                )
                .unwrap();
            assert_eq!(s.iterations(), 1);
            assert_eq!(s.cell_potential(), &[1.0; 3]);
            assert_eq!(s.continuity_residual(), &[0.0; 3]);
            if electrode_count == 1 {
                assert_eq!(s.currents().electrode_supply(), &[-0.25]);
            } else {
                assert_eq!(s.currents().electrode_supply(), &[-large, large]);
            }
            assert_eq!(s.electrode_power(), -0.25);
            assert_eq!(s.boundary_current_power(), 0.25);
            assert_eq!(s.electrical_balance_residual(), 0.0);
        }
    }
}

#[test]
fn nested_cancellation_retains_electrode_and_port_work() {
    let large = 2.0_f64.powi(54);
    let small = 2.0_f64.powi(-56);
    let inflow = [-large, -0.5, -small, 0.5, large];
    let faces = [0, 0, 0, 2, 1]
        .into_iter()
        .enumerate()
        .map(|(cell, electrode)| {
            unit_face(Node::Electrode(electrode), Node::Cell(cell), Axis::X, 4.0)
        })
        .collect();
    let c = circuit(5, 3, faces);
    let s = c
        .solve_potential(
            PotentialInputs {
                electrode_potential: &[1.0; 3],
                velocity: &inflow.map(|q| [0.0, -q / 4.0, 0.0]),
                magnetic_induction: &[[0.0, 0.0, 1.0]; 5],
                boundary_inflow: &inflow,
            },
            solve_options(0.0, 1),
        )
        .unwrap();
    assert_eq!(s.cell_potential(), &[1.0; 5]);
    assert_eq!(s.continuity_residual(), &[0.0; 5]);
    assert_eq!(s.currents().electrode_supply(), &[large, -large, -0.5]);
    // At unit voltage all three words of the first supply survive the weighting.
    assert_eq!(s.electrode_power(), small);
    assert_eq!(s.boundary_current_power(), -small);
    assert_eq!(s.electrical_balance_residual(), 0.0);
}

#[test]
fn electrical_balance_uses_the_represented_face_power_remainder() {
    let voltage = 2.0_f64.powi(28);
    let large_power = voltage * voltage;
    let c = circuit(
        2,
        2,
        vec![
            unit_face(Node::Electrode(0), Node::Cell(0), Axis::X, 1.0),
            unit_face(Node::Electrode(1), Node::Cell(1), Axis::X, 1.0),
        ],
    );
    let s = c
        .solve_potential(
            static_inputs::<2>(&[voltage, 0.0], &[-voltage, 1.0]),
            solve_options(0.0, 1),
        )
        .unwrap();
    assert_eq!(s.cell_potential(), &[0.0, 1.0]);
    assert_eq!(s.continuity_residual(), &[0.0; 2]);
    assert_eq!(s.electrode_power(), large_power);
    assert_eq!(s.boundary_current_power(), 1.0);
    assert_eq!(s.continuity_residual_power(), 0.0);
    assert_eq!(s.currents().faces()[1].electrical_power(), 1.0);
    assert_eq!(s.currents().power().electrical_power(), large_power);
    assert_eq!(s.electrical_balance_residual(), 0.0);
}

#[test]
fn electrical_balance_detects_a_difference_hidden_by_equal_power_readouts() {
    let voltage = 2.0_f64.powi(28);
    let large_power = voltage * voltage;
    let series_end = 0.75 + 2.0_f64.powi(-28);
    let c = circuit(
        2,
        3,
        vec![
            unit_face(Node::Electrode(0), Node::Cell(0), Axis::X, 1.0),
            unit_face(Node::Electrode(1), Node::Cell(1), Axis::X, 1.0),
            unit_face(Node::Cell(1), Node::Electrode(2), Axis::X, 1.0),
        ],
    );
    let s = c
        .solve_potential(
            static_inputs::<3>(&[voltage, 1.0, series_end], &[-voltage, 0.0]),
            solve_options(0.0, 1),
        )
        .unwrap();
    assert_eq!(s.cell_potential(), &[0.0, (1.0 + series_end) / 2.0]);
    assert_eq!(s.continuity_residual(), &[0.0; 2]);
    assert_eq!(s.electrode_power(), large_power);
    assert_eq!(s.boundary_current_power(), 0.0);
    assert_eq!(s.continuity_residual_power(), 0.0);
    assert_eq!(s.currents().power().electrical_power(), large_power);
    // In the series circuit the positive end-electrode product rounds up by 2^-57 W.
    assert_eq!(s.electrical_balance_residual(), -2.0_f64.powi(-57));
}

#[test]
fn electrical_balance_cancels_finite_channels_before_rounding() {
    let quarter_ulp = 2.0_f64.powi(969);
    let large = f64::MAX - 4.0 * quarter_ulp;
    let faces = [(0, large), (2, 2.0 * quarter_ulp), (1, 3.0 * quarter_ulp)]
        .into_iter()
        .map(|(i, g)| unit_face(Node::Electrode(i), Node::Cell(i), Axis::X, g))
        .collect();
    let c = circuit(3, 3, faces);
    let s = c
        .solve_potential(
            static_inputs::<3>(
                &[1.0, 1.0, 0.0],
                &[-large, -3.0 * quarter_ulp, 2.0 * quarter_ulp],
            ),
            solve_options(0.0, 1),
        )
        .unwrap();
    assert_eq!(s.cell_potential(), &[0.0, 0.0, 1.0]);
    assert_eq!(s.continuity_residual(), &[0.0; 3]);
    assert_eq!(s.electrode_power(), f64::MAX);
    assert_eq!(s.boundary_current_power(), 2.0 * quarter_ulp);
    assert_eq!(s.continuity_residual_power(), 0.0);
    assert_eq!(s.currents().power().electrical_power(), f64::MAX);
    // The rounded electrode power plus port power overflows before cancellation.
    assert!((s.electrode_power() + s.boundary_current_power()).is_infinite());
    assert_eq!(s.electrical_balance_residual(), 0.0);
}

#[test]
fn port_work_refuses_a_nonfinite_subtotal_before_later_cancellation() {
    let voltage = 2.0_f64.powi(500);
    let quarter_ulp = 2.0_f64.powi(969);
    let motor_conductance = 2.0_f64.powi(28);
    let motor_currents = [f64::MAX, quarter_ulp, quarter_ulp].map(|power| power / voltage);
    for (pairs, overflows) in [
        ([(0, 3), (1, 4), (2, 5)], true),
        ([(0, 1), (2, 3), (4, 5)], false),
    ] {
        let mut faces: Vec<_> = (0..6)
            .map(|cell| {
                unit_face(
                    Node::Electrode(0),
                    Node::Cell(cell),
                    Axis::X,
                    1.0 / motor_conductance,
                )
            })
            .collect();
        let mut velocity = [[0.0; 3]; 9];
        let mut induction = [[0.0; 3]; 9];
        let mut inflow = [0.0; 6];
        for ((tail, head), current) in pairs.into_iter().zip(motor_currents) {
            velocity[faces.len()][1] = current / motor_conductance;
            induction[faces.len()][2] = 1.0;
            inflow[tail] = current;
            inflow[head] = -current;
            faces.push(unit_face(
                Node::Cell(tail),
                Node::Cell(head),
                Axis::X,
                motor_conductance,
            ));
        }
        let c = circuit(6, 1, faces);
        let result = c.solve_potential(
            PotentialInputs {
                electrode_potential: &[voltage],
                velocity: &velocity,
                magnetic_induction: &induction,
                boundary_inflow: &inflow,
            },
            solve_options(0.0, 1),
        );
        if overflows {
            assert_eq!(result.unwrap_err(), SolveError::Arithmetic);
        } else {
            let s = result.unwrap();
            assert_eq!(s.cell_potential(), &[voltage; 6]);
            assert_eq!(s.continuity_residual(), &[0.0; 6]);
            assert_eq!(s.boundary_current_power(), 0.0);
            assert_eq!(s.electrical_balance_residual(), 0.0);
        }
    }
}

#[test]
fn residual_work_keeps_small_terms_hidden_by_rounded_cell_rates() {
    let large = 2.0_f64.powi(52);
    let small = 2.0_f64.powi(-59);
    let c = circuit(
        2,
        3,
        vec![
            unit_face(Node::Electrode(0), Node::Cell(0), Axis::X, large),
            unit_face(Node::Electrode(1), Node::Cell(0), Axis::Y, small / 2.0),
            unit_face(Node::Electrode(2), Node::Cell(1), Axis::X, 1.5 * large),
        ],
    );
    let s = c
        .solve_potential(
            static_inputs::<3>(&[2.0, -1.0, 1.5], &[-large + 0.5, -0.75 * large - 0.5]),
            solve_options(0.5, 1),
        )
        .unwrap();
    assert_eq!(s.cell_potential(), &[1.0; 2]);
    assert_eq!(s.currents().faces()[1].current(), -small);
    assert_eq!(s.continuity_residual(), &[0.5, -0.5]);
    assert_eq!(s.continuity_residual_power(), -small);
    assert_eq!(s.electrical_balance_residual(), 0.0);
}

#[test]
fn residual_work_keeps_the_third_word_of_a_cell_rate() {
    let large = 2.0_f64.powi(52);
    let small = 2.0_f64.powi(-59);
    let tiny = 2.0_f64.powi(-119);
    let c = circuit(
        3,
        3,
        vec![
            unit_face(Node::Electrode(0), Node::Cell(0), Axis::X, large),
            unit_face(Node::Electrode(1), Node::Cell(0), Axis::Y, small / 2.0),
            unit_face(Node::Electrode(1), Node::Cell(0), Axis::Z, tiny / 2.0),
            unit_face(Node::Electrode(2), Node::Cell(1), Axis::X, 1.5 * large),
            unit_face(Node::Electrode(0), Node::Cell(2), Axis::X, 1.0),
            unit_face(Node::Electrode(0), Node::Cell(2), Axis::Y, small),
        ],
    );
    let s = c
        .solve_potential(
            static_inputs::<6>(
                &[2.0, -1.0, 1.5],
                &[-large + 0.5, -0.75 * large - 0.5, -1.0],
            ),
            solve_options(0.5, 1),
        )
        .unwrap();
    assert_eq!(s.cell_potential(), &[1.0; 3]);
    assert_eq!(s.currents().faces()[2].current(), -tiny);
    // Unrounded residuals are 0.5 - small - tiny, -0.5 and small.
    assert_eq!(s.continuity_residual(), &[0.5, -0.5, small]);
    assert_eq!(s.continuity_residual_power(), -tiny);
    assert_eq!(s.electrical_balance_residual(), 0.0);
}

#[test]
fn electrode_power_combines_currents_before_multiplying_by_voltage() {
    let voltage = 2.0_f64.powi(500);
    let current = 2.0_f64.powi(524);
    let boundary_conductance = 2.0_f64.powi(30);
    let interior_conductance = 2.0_f64.powi(60);
    assert!((voltage * current).is_infinite());
    let c = circuit(
        2,
        1,
        vec![
            unit_face(
                Node::Electrode(0),
                Node::Cell(0),
                Axis::X,
                boundary_conductance,
            ),
            unit_face(Node::Cell(0), Node::Cell(1), Axis::X, interior_conductance),
            unit_face(
                Node::Cell(1),
                Node::Electrode(0),
                Axis::X,
                boundary_conductance,
            ),
        ],
    );
    let boundary_motion = [0.0, current / boundary_conductance, 0.0];
    let interior_motion = [0.0, current / interior_conductance, 0.0];
    let s = c
        .solve_potential(
            PotentialInputs {
                electrode_potential: &[voltage],
                velocity: &[boundary_motion, interior_motion, boundary_motion],
                magnetic_induction: &[[0.0, 0.0, 1.0]; 3],
                boundary_inflow: &[0.0; 2],
            },
            solve_options(0.0, 1),
        )
        .unwrap();
    assert_eq!(s.iterations(), 1);
    assert_eq!(s.cell_potential(), &[voltage; 2]);
    assert_eq!(s.continuity_residual(), &[0.0; 2]);
    for face in s.currents().faces() {
        assert_eq!(face.current(), current);
    }
    assert_eq!(s.currents().electrode_supply(), &[0.0]);
    assert_eq!(s.electrode_power(), 0.0);
    energy(&s);
}

#[test]
fn electrode_anchor_absorbs_nonzero_net_boundary_current() {
    let c = circuit(
        1,
        2,
        vec![
            unit_face(Node::Electrode(0), Node::Cell(0), Axis::X, 2.0),
            unit_face(Node::Cell(0), Node::Electrode(1), Axis::X, 3.0),
        ],
    );
    let s = c
        .solve_potential(static_inputs::<2>(&[2.0, -1.0], &[4.0]), options())
        .unwrap();
    near(s.cell_potential()[0], 1.0, 1e-14);
    assert_eq!(s.currents().electrode_supply(), &[2.0, -6.0]);
    near(s.electrode_power(), 10.0, 1e-14);
    near(s.boundary_current_power(), 4.0, 1e-14);
    energy(&s);
}

#[test]
fn anchored_ports_can_exceed_a_finite_component_sum() {
    let conductance = 1.35e308_f64;
    let inflow = conductance * 0.75;
    assert!((inflow + inflow).is_infinite());
    let c = circuit(
        2,
        2,
        vec![
            unit_face(Node::Cell(0), Node::Cell(1), Axis::X, 1.0),
            unit_face(Node::Cell(0), Node::Electrode(0), Axis::Y, conductance),
            unit_face(Node::Cell(1), Node::Electrode(1), Axis::Y, conductance),
        ],
    );
    let s = c
        .solve_potential(
            static_inputs::<3>(&[-0.75; 2], &[inflow; 2]),
            solve_options(0.0, 0),
        )
        .unwrap();
    assert_eq!(s.iterations(), 0);
    assert!(s.gauge_cells().is_empty());
    assert_eq!(s.cell_potential(), &[0.0; 2]);
    assert_eq!(s.continuity_residual(), &[0.0; 2]);
    assert_eq!(s.currents().charge_rates(), &[-inflow; 2]);
    assert_eq!(s.currents().electrode_supply(), &[-inflow; 2]);
    assert_eq!(s.currents().power().ohmic_heat(), (inflow * 0.75) * 2.0);
    energy(&s);
}

#[test]
fn balanced_floating_ports_survive_cell_permutation() {
    let moderate = 1_048_576.0_f64;
    let huge = 1.5 * 2.0_f64.powi(1023);
    let link = |a, b, g| unit_face(Node::Cell(a), Node::Cell(b), Axis::X, g);
    for (conductance, [drive_a, drive_b], tolerance) in [
        (1.0, [moderate, moderate.next_up()], 1e-10),
        (huge, [0.75; 2], 0.0),
    ] {
        let [a, b] = [drive_a, drive_b].map(|drive| conductance * drive);
        for [source_a, source_b, sink_a, sink_b] in [[0, 1, 2, 3], [0, 2, 1, 3]] {
            let faces = vec![
                link(source_a, sink_a, conductance),
                link(source_b, sink_b, conductance),
                link(sink_a, source_b, 1.0),
            ];
            let c = circuit(4, 0, faces);
            let mut inflows = [0.0; 4];
            inflows[source_a] = a;
            inflows[source_b] = b;
            inflows[sink_a] = -a;
            inflows[sink_b] = -b;
            let input = PotentialInputs {
                electrode_potential: &[],
                velocity: &[[0.0, drive_a, 0.0], [0.0, drive_b, 0.0], [0.0; 3]],
                magnetic_induction: &[[0.0, 0.0, 1.0]; 3],
                boundary_inflow: &inflows,
            };
            let s = c
                .solve_potential(input, solve_options(tolerance, 0))
                .unwrap();
            assert_eq!(s.iterations(), 0);
            assert_eq!(s.gauge_cells(), &[0]);
            assert_eq!(s.cell_potential(), &[0.0; 4]);
            assert_eq!(s.continuity_residual(), &[0.0; 4]);
            assert_eq!(s.currents().faces()[0].current(), a);
            assert_eq!(s.currents().faces()[1].current(), b);
            assert_eq!(s.currents().faces()[2].current(), 0.0);
            if conductance == huge {
                // Remove the sink ports. The exact completed net exceeds MAX.
                assert!((a + b).is_infinite());
                let unmatched = PotentialInputs {
                    boundary_inflow: &inflows.map(|q| q.max(0.0)),
                    ..input
                };
                let refused = c.solve_potential(unmatched, solve_options(f64::MAX, 0));
                assert_eq!(refused.unwrap_err(), SolveError::Arithmetic);
            }
        }
    }
}

#[test]
fn nested_cancellation_reveals_incompatible_floating_ports_in_both_orders() {
    let large = 2.0_f64.powi(54);
    let small = 2.0_f64.powi(-56);
    let c = circuit(
        6,
        0,
        (1..6)
            .map(|cell| unit_face(Node::Cell(cell), Node::Cell(0), Axis::X, 1.0))
            .collect(),
    );
    for inflow in [
        [large, 0.5, small, -0.5, -large],
        [large, -large, 0.5, -0.5, small],
    ] {
        let mut boundary_inflow = [0.0; 6];
        boundary_inflow[1..].copy_from_slice(&inflow);
        let input = PotentialInputs {
            electrode_potential: &[],
            velocity: &inflow.map(|current| [0.0, current, 0.0]),
            magnetic_induction: &[[0.0, 0.0, 1.0]; 5],
            boundary_inflow: &boundary_inflow,
        };
        assert_eq!(
            c.solve_potential(input, solve_options(0.0, 0)).unwrap_err(),
            SolveError::IncompatibleBoundary {
                component: 0,
                amperes: small
            }
        );
    }
}

#[test]
fn floating_components_and_isolated_cells_have_independent_gauges() {
    let c = circuit(
        6,
        1,
        vec![
            unit_face(Node::Cell(1), Node::Cell(0), Axis::Z, 1.0),
            unit_face(Node::Cell(3), Node::Cell(2), Axis::X, 2.0),
            unit_face(Node::Cell(4), Node::Electrode(0), Axis::Y, 1.0),
        ],
    );
    let s = c
        .solve_potential(
            static_inputs::<3>(&[7.0], &[1.0, -1.0, 2.0, -2.0, 0.0, 0.0]),
            options(),
        )
        .unwrap();
    assert_eq!(s.gauge_cells(), &[0, 2, 5]);
    assert_eq!(s.cell_potential(), &[0.0, -1.0, 0.0, -1.0, 7.0, 0.0]);
    energy(&s);
    // Globally balanced currents are still incompatible on separate islands.
    assert!(matches!(
        c.solve_potential(
            static_inputs::<3>(&[7.0], &[1.0, 0.0, -1.0, 0.0, 0.0, 0.0]),
            options()
        ),
        Err(SolveError::IncompatibleBoundary {
            component: 0,
            amperes: 1.0
        })
    ));
}

#[test]
fn insulating_motion_is_cancelled_and_gauge_changes_preserve_currents() {
    let c = circuit(
        2,
        0,
        vec![face(Node::Cell(0), Node::Cell(1), Axis::X, 0.5, 2.0, 3.0)],
    );
    let u = [[0.0, 1.0, 0.0]];
    let b = [[0.0, 0.0, 2.0]];
    let s = c
        .solve_potential(
            PotentialInputs {
                electrode_potential: &[],
                velocity: &u,
                magnetic_induction: &b,
                boundary_inflow: &[0.0; 2],
            },
            options(),
        )
        .unwrap();
    assert_eq!(s.cell_potential(), &[0.0, 1.0]);
    assert_eq!(s.currents().faces()[0].current(), 0.0);
    let shifted: Vec<_> = s.cell_potential().iter().map(|p| p + 16.0).collect();
    let shifted = c
        .evaluate(Inputs {
            cell_potential: &shifted,
            electrode_potential: &[],
            velocity: &u,
            magnetic_induction: &b,
        })
        .unwrap();
    assert_eq!(
        shifted.faces()[0].current(),
        s.currents().faces()[0].current()
    );
    energy(&s);
}

#[test]
fn all_insulating_cells_and_zero_budget_already_solved() {
    let c = circuit(3, 0, vec![]);
    let s = c
        .solve_potential(static_inputs::<0>(&[], &[0.0; 3]), solve_options(0.0, 0))
        .unwrap();
    assert_eq!(s.gauge_cells(), &[0, 1, 2]);
    assert_eq!(s.iterations(), 0);
    assert_eq!(s.max_residual_amperes(), 0.0);
}

#[test]
fn invalid_inputs_and_incompatible_boundary_are_refused() {
    let c = circuit(
        2,
        0,
        vec![unit_face(Node::Cell(0), Node::Cell(1), Axis::X, 1.0)],
    );
    let input = static_inputs::<1>(&[], &[0.0; 2]);
    for tol in [-1.0, f64::NAN, f64::INFINITY] {
        assert!(matches!(
            c.solve_potential(
                input,
                SolveOptions {
                    tolerance_amperes: tol,
                    ..options()
                }
            ),
            Err(SolveError::Tolerance)
        ));
    }
    assert!(matches!(
        c.solve_potential(
            PotentialInputs {
                boundary_inflow: &[0.0],
                ..input
            },
            options()
        ),
        Err(SolveError::BoundaryShape {
            expected: 2,
            actual: 1
        })
    ));
    assert!(matches!(
        c.solve_potential(
            PotentialInputs {
                boundary_inflow: &[0.0, f64::NAN],
                ..input
            },
            options()
        ),
        Err(SolveError::BoundaryNonfinite { cell: 1 })
    ));
    assert!(matches!(
        c.solve_potential(
            PotentialInputs {
                boundary_inflow: &[1.0, 0.0],
                ..input
            },
            options()
        ),
        Err(SolveError::IncompatibleBoundary {
            component: 0,
            amperes: 1.0
        })
    ));
    assert!(matches!(
        c.solve_potential(
            PotentialInputs {
                velocity: &[],
                ..input
            },
            options()
        ),
        Err(SolveError::Evaluation(Error::Shape { .. }))
    ));
    assert!(matches!(
        c.solve_potential(
            PotentialInputs {
                magnetic_induction: &[[0.0, 0.0, f64::INFINITY]],
                ..input
            },
            options()
        ),
        Err(SolveError::Evaluation(Error::Nonfinite { .. }))
    ));
}

#[test]
fn iteration_limit_and_unrepresentable_iteration_are_refused() {
    let c = circuit(
        3,
        0,
        vec![
            unit_face(Node::Cell(0), Node::Cell(1), Axis::X, 1.0),
            unit_face(Node::Cell(1), Node::Cell(2), Axis::X, 1.0),
        ],
    );
    let input = static_inputs::<2>(&[], &[1.0, 0.0, -1.0]);
    for budget in [0, 1] {
        nonconvergence(&c, input, options().tolerance_amperes, budget);
    }
    assert!(matches!(
        c.solve_potential(
            PotentialInputs {
                boundary_inflow: &[1e200, 0.0, -1e200],
                ..input
            },
            options()
        ),
        Err(SolveError::Arithmetic)
    ));
    assert!(matches!(
        c.solve_potential(
            PotentialInputs {
                boundary_inflow: &[1e-200, 0.0, -1e-200],
                ..input
            },
            SolveOptions {
                tolerance_amperes: 0.0,
                ..options()
            }
        ),
        Err(SolveError::Breakdown)
    ));
    assert!(matches!(
        c.solve_potential(
            PotentialInputs {
                velocity: &[[0.0, 1e200, 0.0]; 2],
                magnetic_induction: &[[0.0, 0.0, 1e200]; 2],
                ..input
            },
            options()
        ),
        Err(SolveError::Evaluation(Error::Arithmetic { .. }))
    ));
}

#[test]
fn measured_convergence_accepts_the_same_first_iterate_at_larger_budgets() {
    let c = electrode_star([(Axis::X, 0.1)]);
    let input = static_inputs::<1>(&[9.0], &[1.0]);
    for max_iterations in [1, 2] {
        let s = c
            .solve_potential(input, solve_options(1e-16, max_iterations))
            .unwrap();
        assert_eq!(s.iterations(), 1);
        assert_eq!(s.cell_potential(), &[19.0]);
        assert_eq!(s.continuity_residual(), &[0.0]);
        assert_eq!(s.currents().faces()[0].current(), -1.0);
    }
}

#[test]
fn repeated_unchanged_measured_restart_refuses_early() {
    let c = electrode_star([(Axis::X, 20_889.6), (Axis::X, 20_480.0)]);
    let input = static_inputs::<2>(&[-2.0, 0.5], &[52_224.0]);
    let adjacent = evaluate_at(&c, input, &[0.5]).unwrap();
    assert_eq!(adjacent.charge_rates(), &[-input.boundary_inflow[0]]);

    let residual_amperes = 20_480.0 * (0.5_f64.next_up() - 0.5);
    assert_eq!(nonconvergence(&c, input, 1e-12, 2), residual_amperes);
    assert_eq!(
        c.solve_potential(input, solve_options(1e-12, 10000))
            .unwrap_err(),
        SolveError::Stagnation {
            iterations: 2,
            residual_amperes,
        }
    );
}

#[test]
fn alternating_measured_restarts_refuse_without_spending_the_budget() {
    let c = electrode_star([(Axis::X, 512.0), (Axis::X, 256.0)]);
    let input = static_inputs::<2>(&[-11.1, 11.2], &[-49.7]);
    let midpoint = -3.7313802083333334_f64;
    let measured_residual = |potential| {
        let state = evaluate_at(&c, input, &[potential]).unwrap();
        state.charge_rates()[0] + input.boundary_inflow[0]
    };
    let residuals = [midpoint.next_up(), midpoint.next_down()].map(|p| measured_residual(p).abs());
    assert_eq!(
        residuals,
        [2880.0, 3264.0].map(|factor| factor * f64::EPSILON)
    );
    assert_eq!(measured_residual(midpoint), 1216.0 * f64::EPSILON);
    let tolerance = 3e-13;
    for iterations in [1, 2, 3] {
        let residual_amperes = residuals[(iterations - 1) % residuals.len()];
        assert_eq!(
            nonconvergence(&c, input, tolerance, iterations),
            residual_amperes
        );
    }
    for budget in [10_000, 4, usize::MAX] {
        let refused = c.solve_potential(input, solve_options(tolerance, budget));
        assert_eq!(
            refused.unwrap_err(),
            SolveError::Stagnation {
                iterations: 3,
                residual_amperes: residuals[0],
            }
        );
    }
}

#[test]
fn optimistic_recursive_gauge_restarts_from_measured_free_rates() {
    let tolerance = 3e-16;
    // The optional isolated ports each pass, while their combined inflow exceeds tolerance.
    let ports = [-2.875, 1.75, 1.125, tolerance, tolerance];
    for cells in [3, 5] {
        let faces = vec![
            unit_face(Node::Cell(0), Node::Cell(1), Axis::X, 0.3),
            unit_face(Node::Cell(0), Node::Cell(2), Axis::X, 0.7),
        ];
        let c = circuit(cells, 0, faces);
        let input = static_inputs::<2>(&[], &ports[..cells]);
        assert_eq!(nonconvergence(&c, input, tolerance, 2), 2.0 * f64::EPSILON);
        let s = c
            .solve_potential(input, solve_options(tolerance, 3))
            .unwrap();
        assert_eq!(s.iterations(), 3);
        assert_eq!(
            s.continuity_residual()[..3],
            [-f64::EPSILON, f64::EPSILON, 0.0]
        );
        assert_eq!(s.continuity_residual()[3..], ports[3..cells]);
    }
}

#[test]
fn gauge_only_failure_preserves_the_conjugate_direction() {
    let link = |a, b, conductance| unit_face(Node::Cell(a), Node::Cell(b), Axis::X, conductance);
    let mut faces: Vec<_> = (1..5).map(|i| link(0, i, 0.25)).collect();
    faces.extend([link(1, 2, 256.0), link(3, 4, 256.0), link(2, 3, 1.0)]);
    let c = circuit(5, 0, faces);
    let input = static_inputs::<7>(&[], &[6.0, -5.0, -18.0, 18.0, -1.0]);
    let tolerance_amperes = 4.0;
    let residual_amperes = nonconvergence(&c, input, tolerance_amperes, 2);
    near(residual_amperes, 4.774_157_988_689_948, 1e-12);

    for max_iterations in [4, 50] {
        let s = c
            .solve_potential(
                input,
                SolveOptions {
                    tolerance_amperes,
                    max_iterations,
                },
            )
            .unwrap();
        assert_eq!(s.iterations(), 4);
        assert_eq!(s.gauge_cells(), &[0]);
        assert!(s.max_residual_amperes() <= tolerance_amperes);
    }
}

#[test]
fn unused_gauge_diagonal_cannot_overflow_the_reduced_solve() {
    let conductance = 2.0_f64.powi(1023);
    assert!((conductance + conductance).is_infinite());
    let faces = (1..3)
        .map(|cell| unit_face(Node::Cell(cell), Node::Cell(0), Axis::X, conductance))
        .collect();
    let c = circuit(3, 0, faces);
    let s = c
        .solve_potential(
            static_inputs::<2>(&[], &[-4.0, 2.0, 2.0]),
            solve_options(0.0, 1),
        )
        .unwrap();
    assert_eq!(s.iterations(), 1);
    assert_eq!(s.gauge_cells(), &[0]);
    assert_eq!(
        s.cell_potential(),
        &[0.0, f64::MIN_POSITIVE, f64::MIN_POSITIVE]
    );
    assert_eq!(s.continuity_residual(), &[0.0; 3]);
    assert_eq!(s.currents().charge_rates(), &[4.0, -2.0, -2.0]);
    for face in s.currents().faces() {
        assert_eq!(face.current(), 2.0);
    }
    assert_eq!(s.currents().power().ohmic_heat(), 4.0 * f64::MIN_POSITIVE);
    energy(&s);
}

#[test]
fn zero_recursive_direction_can_restart_from_measured_free_residual() {
    let c = circuit(
        2,
        0,
        vec![unit_face(Node::Cell(0), Node::Cell(1), Axis::X, 0.07)],
    );
    let boundary_inflow = [1.2_f64.next_up(), -1.2];
    let input = static_inputs::<1>(&[], &boundary_inflow);
    assert_eq!(
        nonconvergence(&c, input, f64::EPSILON, 1),
        2.0 * f64::EPSILON
    );
    let s = c
        .solve_potential(input, solve_options(f64::EPSILON, 2))
        .unwrap();
    assert_eq!(s.iterations(), 2);
    assert_eq!(s.continuity_residual(), &[0.0, f64::EPSILON]);
}

#[test]
fn balanced_gauge_with_cancelling_face_currents_converges() {
    let a = 1_048_576.0_f64;
    let b = a.next_up();
    let faces = (1..5)
        .map(|i| unit_face(Node::Cell(i), Node::Cell(0), Axis::X, 1.0))
        .collect();
    let c = circuit(5, 0, faces);
    let boundary_inflow = [0.0, a, b, -a, -b];
    let input = static_inputs::<4>(&[], &boundary_inflow);
    for max_iterations in [1, 2] {
        let s = c
            .solve_potential(input, solve_options(1e-10, max_iterations))
            .unwrap();
        assert_eq!(s.iterations(), 1);
        assert_eq!(s.gauge_cells(), &[0]);
        assert_eq!(s.cell_potential(), input.boundary_inflow);
        assert_eq!(s.currents().charge_rates(), &[0.0, -a, -b, a, b]);
        assert_eq!(s.continuity_residual(), &[0.0; 5]);
    }
}

#[test]
fn measured_residual_preserves_a_small_current_in_both_face_orders() {
    let large = 1_048_576.0;
    let small = 2.0_f64.powi(-34);
    let electrode_potential = [large, small, -large];
    let input = static_inputs::<3>(&electrode_potential, &[0.0]);
    for order in [[0, 1, 2], [0, 2, 1]] {
        let faces = order
            .into_iter()
            .map(|e| {
                unit_face(
                    Node::Electrode(e),
                    Node::Cell(0),
                    [Axis::X, Axis::Y, Axis::Z][e],
                    1.0,
                )
            })
            .collect();
        let c = circuit(1, 3, faces);
        assert_eq!(nonconvergence(&c, input, 1e-12, 0), small);
    }
}

#[test]
fn nested_face_cancellation_with_an_ideal_port_preserves_the_cell_residual() {
    let large = 2.0_f64.powi(54);
    let small = 2.0_f64.powi(-56);
    for order in [[0, 1, 2, 3], [0, 3, 1, 2]] {
        let faces = order
            .into_iter()
            .map(|e| unit_face(Node::Electrode(e), Node::Cell(0), Axis::X, 1.0))
            .collect();
        let c = circuit(1, 4, faces);
        let voltages = [large, 0.5, small, -large];
        let input = static_inputs::<4>(&voltages, &[-0.5]);
        assert_eq!(nonconvergence(&c, input, 0.0, 0), small);
        let matched = [large, 0.5, 0.0, -large];
        let s = c
            .solve_potential(static_inputs::<4>(&matched, &[-0.5]), solve_options(0.0, 0))
            .unwrap();
        assert_eq!(s.currents().charge_rates(), &[0.5]);
        assert_eq!(s.continuity_residual(), &[0.0]);
    }
}

#[test]
fn weak_electrode_link_passes_current_tolerance_with_large_heat_error() {
    let c = electrode_star([(Axis::X, 2.0_f64.powi(-100))]);
    let electrode_potential = [2.0_f64.powi(60)];
    let input = static_inputs::<1>(&electrode_potential, &[0.0]);
    let current = 2.0_f64.powi(-40);
    let candidate = c.solve_potential(input, solve_options(current, 0)).unwrap();
    assert_eq!(candidate.iterations(), 0);
    assert_eq!(candidate.cell_potential(), &[0.0]);
    assert_eq!(candidate.continuity_residual(), &[current]);
    assert_eq!(candidate.currents().faces()[0].current(), current);
    assert_eq!(candidate.currents().power().ohmic_heat(), 2.0_f64.powi(20));

    let steady = evaluate_at(&c, input, &electrode_potential).unwrap();
    steady.check_steady(0.0).unwrap();
    assert_eq!(steady.faces()[0].current(), 0.0);
    assert_eq!(steady.power().ohmic_heat(), 0.0);
}

#[test]
fn halfway_residual_is_compared_before_rounding_the_report() {
    let c = electrode_star([(Axis::X, 1.0), (Axis::Y, 1.0)]);
    let voltages = [1.0, 2.0_f64.powi(-53)];
    let input = static_inputs::<2>(&voltages, &[0.0]);
    assert_eq!(nonconvergence(&c, input, 1.0, 0), 1.0);
    let s = c
        .solve_potential(input, solve_options(1.0_f64.next_up(), 0))
        .unwrap();
    assert_eq!(s.continuity_residual(), &[1.0]);
    assert_eq!(s.currents().charge_rates(), &[1.0]);
    assert_eq!(
        s.currents().check_steady(1.0),
        Err(Error::Continuity {
            cell: 0,
            amperes: 1.0
        })
    );
}

#[test]
fn full_residual_adds_ideal_port_before_rounding_face_rates() {
    let large = 1_048_576.0;
    let small = 2.0_f64.powi(-34);
    let c = electrode_star([(Axis::X, 1.0), (Axis::Y, 1.0)]);
    let electrode_potential = [large, small];
    let boundary_inflow = [-large];
    let input = static_inputs::<2>(&electrode_potential, &boundary_inflow);
    assert_eq!(nonconvergence(&c, input, 1e-12, 0), small);
    let s = c.solve_potential(input, solve_options(small, 0)).unwrap();
    assert_eq!(s.iterations(), 0);
    assert_eq!(s.currents().charge_rates(), &[large]);
    assert_eq!(s.continuity_residual(), &[small]);
}

#[test]
fn face_and_ideal_port_overflow_keep_distinct_errors() {
    let current = f64::MAX * 0.75;
    let link = |e, axis| unit_face(Node::Electrode(e), Node::Cell(0), axis, current);
    let options = solve_options(0.0, 0);
    let one_face = circuit(1, 1, vec![link(0, Axis::X)]);
    let port_overflow = one_face.solve_potential(static_inputs::<1>(&[1.0], &[current]), options);
    assert_eq!(port_overflow.unwrap_err(), SolveError::Arithmetic);

    let two_faces = circuit(1, 2, vec![link(0, Axis::X), link(1, Axis::Y)]);
    let face_overflow = two_faces.solve_potential(static_inputs::<2>(&[1.0; 2], &[0.0]), options);
    assert_eq!(
        face_overflow.unwrap_err(),
        SolveError::Evaluation(Error::Arithmetic {
            stage: Stage::Continuity,
            index: 0,
        })
    );
}

#[test]
fn completed_trial_can_recover_after_an_overflowing_face_subtotal() {
    let conductance = 2.0_f64.powi(1022);
    let c = electrode_star([(Axis::X, conductance); 2]);
    let tolerance = 2.5 * conductance;
    assert!((2.0 * tolerance).is_infinite());
    let input = PotentialInputs {
        electrode_potential: &[1.0; 2],
        velocity: &[[0.0, 1.5, 0.0]; 2],
        magnetic_induction: &[[0.0, 0.0, 1.0]; 2],
        boundary_inflow: &[-tolerance],
    };
    let s = c
        .solve_potential(input, solve_options(tolerance, 1))
        .unwrap();
    assert_eq!(s.iterations(), 1);
    assert_eq!(s.cell_potential(), &[1.25]);
    assert_eq!(s.continuity_residual(), &[0.0]);
    assert_eq!(s.currents().charge_rates(), &[tolerance]);
    for face in s.currents().faces() {
        assert_eq!(face.current(), 1.25 * conductance);
    }
    assert_eq!(s.currents().power().ohmic_heat(), 3.125 * conductance);
    assert_eq!(s.currents().power().mechanical_power(), -3.75 * conductance);
    assert_eq!(s.boundary_current_power(), -3.125 * conductance);
    energy(&s);

    assert_eq!(nonconvergence(&c, input, 0.0, 0), tolerance);
    assert_eq!(
        evaluate_at(&c, input, &[0.0]).unwrap_err(),
        force_overflow(0)
    );
    let refused = c.solve_potential(input, solve_options(tolerance, 0));
    assert_eq!(
        refused.unwrap_err(),
        SolveError::Evaluation(force_overflow(0))
    );
}

#[test]
fn full_accounting_checks_face_prefixes_before_later_cancellation() {
    let conductance = 1.5 * 2.0_f64.powi(1023);
    let c = electrode_star([(Axis::X, conductance); 3]);
    let input = PotentialInputs {
        electrode_potential: &[0.0; 3],
        velocity: &[[0.0, 0.75, 0.0], [0.0, 0.75, 0.0], [0.0, -0.25, 0.0]],
        magnetic_induction: &[[0.0, 0.0, 1.0]; 3],
        boundary_inflow: &[-1.25 * conductance],
    };
    let expected = Error::Arithmetic {
        stage: Stage::Continuity,
        index: 0,
    };
    let refused = c.solve_potential(input, solve_options(0.0, 1));
    assert_eq!(evaluate_at(&c, input, &[0.0]).unwrap_err(), expected);
    assert_eq!(refused.unwrap_err(), SolveError::Evaluation(expected));
}

#[test]
fn trial_force_overflow_does_not_block_a_finite_solution() {
    let c = electrode_star([(Axis::X, 1.0)]);
    let input = PotentialInputs {
        electrode_potential: &[2.0],
        velocity: &[[0.0; 3]],
        magnetic_induction: &[[0.0, 0.0, f64::MAX]],
        boundary_inflow: &[0.0],
    };
    assert_eq!(
        evaluate_at(&c, input, &[0.0]).unwrap_err(),
        force_overflow(0)
    );
    assert_eq!(nonconvergence(&c, input, 0.0, 0), 2.0);
    for tolerance in [0.0, 2.0] {
        let s = c
            .solve_potential(input, solve_options(tolerance, 1))
            .unwrap();
        assert_eq!(s.iterations(), 1);
        assert_eq!(s.cell_potential(), &[2.0]);
        assert_eq!(s.continuity_residual(), &[0.0]);
        assert_eq!(s.currents().faces()[0].current(), 0.0);
        assert_eq!(s.currents().faces()[0].lorentz_force(), [0.0; 3]);
        assert_eq!(s.currents().power().ohmic_heat(), 0.0);
        energy(&s);
    }

    let expected = SolveError::Evaluation(force_overflow(0));
    let refused = c.solve_potential(input, solve_options(2.0, 0));
    assert_eq!(refused.unwrap_err(), expected);
    // An exact residual still requires finite accounting and leaves no free correction.
    let exactly_balanced = PotentialInputs {
        boundary_inflow: &[-2.0],
        ..input
    };
    for budget in [0, 1] {
        let refused = c.solve_potential(exactly_balanced, solve_options(0.0, budget));
        assert_eq!(refused.unwrap_err(), expected);
    }
}

#[test]
fn intermediate_accounting_failure_preserves_the_conjugate_direction() {
    let faces = vec![
        unit_face(Node::Electrode(0), Node::Cell(0), Axis::X, 1.0),
        unit_face(Node::Cell(0), Node::Cell(1), Axis::X, 1.0),
    ];
    let c = circuit(2, 1, faces);
    let input = PotentialInputs {
        magnetic_induction: &[[0.0; 3], [0.0, 0.0, f64::MAX]],
        ..static_inputs::<2>(&[0.0], &[4.0, 0.0])
    };
    // The first step reaches [2, 0] V with residual [0, 2] A and overflows on face 1.
    let refused = c.solve_potential(input, solve_options(2.0, 1));
    let first_refusal = SolveError::Evaluation(force_overflow(1));
    assert_eq!(refused.unwrap_err(), first_refusal);
    let s = c.solve_potential(input, solve_options(2.0, 2)).unwrap();
    assert_eq!(s.iterations(), 2);
    assert_eq!(s.cell_potential(), &[4.0; 2]);
    assert_eq!(s.continuity_residual(), &[0.0; 2]);
    energy(&s);

    // With force overflow on face 0 at the second step, report the latest refusal.
    let no_finite_accounting = PotentialInputs {
        magnetic_induction: &[[0.0, 0.0, f64::MAX / 2.0], input.magnetic_induction[1]],
        ..input
    };
    let refused = c.solve_potential(no_finite_accounting, solve_options(2.0, 4));
    let latest_refusal = SolveError::Evaluation(force_overflow(0));
    assert_eq!(refused.unwrap_err(), latest_refusal);
}

#[test]
fn an_overflow_beside_the_row_that_refuses_a_trial_is_reported_only_at_the_end() {
    // A conductance of 2^-1026 S, from factors that are far from subnormal.
    let link = |a, b| {
        face(
            a,
            b,
            Axis::X,
            2.0_f64.powi(26),
            2.0_f64.powi(-500),
            2.0_f64.powi(-500),
        )
    };
    let cells = [Node::Cell(0), Node::Cell(1)];
    let faces = vec![
        link(Node::Electrode(0), cells[0]),
        link(cells[0], cells[1]),
        link(cells[1], Node::Electrode(1)),
    ];
    let c = circuit(2, 2, faces);
    let volts = [-3.882_812_5 * 2.0_f64.powi(1022), 0.0];
    let input = static_inputs::<3>(&volts, &[4.007_812_5 / 16.0, 0.093_75 / 16.0]);
    // The first iterate overflows on one face, but a cell away from it refuses it.
    let refused = c.solve_potential(input, solve_options(1e-10, 1));
    assert!(
        matches!(
            refused,
            Err(SolveError::Evaluation(Error::Arithmetic {
                stage: Stage::Current,
                ..
            }))
        ),
        "{refused:?}"
    );
    let s = c.solve_potential(input, solve_options(1e-10, 2)).unwrap();
    assert_eq!(s.iterations(), 2);
}

/// Unit conductances between `n` cells in a row, and one from the last to ground.
/// A current into the first cell takes one iteration per cell to reach the last.
fn grounded_chain(n: usize, ground: f64) -> Circuit {
    let mut faces: Vec<_> = (1..n)
        .map(|c| unit_face(Node::Cell(c - 1), Node::Cell(c), Axis::X, 1.0))
        .collect();
    faces.push(unit_face(
        Node::Cell(n - 1),
        Node::Electrode(0),
        Axis::X,
        ground,
    ));
    circuit(n, 1, faces)
}

#[test]
fn parallel_faces_are_no_fill_to_the_factor() {
    // Two faces of half the conductance between neighbours, so that 33 iterations are
    // exact with the diagonal and with a factor that has no fill to neglect.
    let link = |c| unit_face(Node::Cell(c - 1), Node::Cell(c), Axis::X, 0.5);
    let mut faces: Vec<_> = (1..33).flat_map(|c| [link(c), link(c)]).collect();
    faces.push(unit_face(Node::Cell(32), Node::Electrode(0), Axis::X, 1.0));
    let c = circuit(33, 1, faces);
    let mut inflow = [0.0; 33];
    inflow[0] = 1.0;
    let input = static_inputs::<65>(&[0.0], &inflow);
    let s = c.solve_potential(input, solve_options(1e-9, 33)).unwrap();
    assert_eq!(s.iterations(), 33);
}

#[test]
fn a_restart_at_the_change_of_preconditioner_already_uses_the_factor() {
    // All 32 cells are reached at the iteration that ends the use of the diagonal.
    let c = grounded_chain(32, 2.0);
    let mut inflow = [0.0; 32];
    inflow[0] = 1.1;
    let input = static_inputs::<32>(&[0.0], &inflow);
    let s = c.solve_potential(input, solve_options(5e-15, 33)).unwrap();
    assert_eq!(s.iterations(), 33);
}

#[test]
fn a_potential_that_repeats_across_the_change_of_preconditioner_is_no_stagnation() {
    let c = grounded_chain(31, 3.0);
    let mut inflow = [0.0; 31];
    inflow[0] = 1.0;
    let input = static_inputs::<31>(&[0.0], &inflow);
    // The potential of iteration 31 returns at iteration 33, and from there the factor
    // finds others before one repeats.
    let refused = c.solve_potential(input, solve_options(5e-16, 1000));
    assert!(
        matches!(refused, Err(SolveError::Stagnation { iterations, .. }) if iterations > 33),
        "{refused:?}"
    );
}

#[test]
fn the_factor_solves_a_plate_within_a_budget_that_the_diagonal_exceeds() {
    // Conductances that change a thousandfold, between two electrodes.
    let n = 32;
    let at = |i: usize, j: usize| Node::Cell(i * n + j);
    let mut faces = Vec::new();
    for i in 0..n {
        for j in 0..n {
            let g = if (i / 4 + j / 4) % 2 == 0 {
                1000.0
            } else {
                1.0
            };
            let ends = [(0, Node::Electrode(0)), (n - 1, Node::Electrode(1))];
            for (_, end) in ends.into_iter().filter(|&(row, _)| row == i) {
                faces.push(unit_face(end, at(i, j), Axis::X, g));
            }
            if i + 1 < n {
                faces.push(unit_face(at(i, j), at(i + 1, j), Axis::X, g));
            }
            if j + 1 < n {
                faces.push(unit_face(at(i, j), at(i, j + 1), Axis::Y, g));
            }
        }
    }
    let still = vec![[0.0; 3]; faces.len()];
    let c = circuit(n * n, 2, faces);
    let input = PotentialInputs {
        electrode_potential: &[1.0, 0.0],
        velocity: &still,
        magnetic_induction: &still,
        boundary_inflow: &vec![0.0; n * n],
    };
    // The diagonal alone takes 295 iterations.
    let s = c.solve_potential(input, solve_options(1e-9, 200)).unwrap();
    assert!(s.max_residual_amperes() <= 1e-9);
}

#[test]
fn accounting_failure_can_restart_when_recursive_residual_is_zero() {
    let cutoff = (f64::MAX / 1.3_f64.next_up()).next_up();
    let input = PotentialInputs {
        magnetic_induction: &[[0.0, 0.0, cutoff]],
        ..static_inputs::<1>(&[0.0], &[1.3])
    };
    // The first recursive residual is zero while measured current causes force overflow.
    check_scalar_accounting_recovery(1.1, input, -1.3_f64.next_down());
}

#[test]
fn accounting_failure_can_continue_when_measured_residual_is_zero() {
    let input = PotentialInputs {
        magnetic_induction: &[[0.0, 0.0, f64::MAX / 1.5]],
        ..static_inputs::<1>(&[-2.4], &[-1.5])
    };
    // The first current is exactly 1.5 A, with zero measured residual and overflowing force.
    check_scalar_accounting_recovery(0.2, input, 1.5_f64.next_down());
}

fn check_scalar_accounting_recovery(conductance: f64, input: PotentialInputs<'_>, current: f64) {
    let c = electrode_star([(Axis::X, conductance)]);
    let tolerance = f64::EPSILON;
    let refused = c.solve_potential(input, solve_options(tolerance, 1));
    let expected = SolveError::Evaluation(force_overflow(0));
    assert_eq!(refused.unwrap_err(), expected);
    let s = c
        .solve_potential(input, solve_options(tolerance, 2))
        .unwrap();
    assert_eq!(s.iterations(), 2);
    assert_eq!(s.max_residual_amperes(), tolerance);
    assert_eq!(
        s.continuity_residual(),
        &[current + input.boundary_inflow[0]]
    );
    assert_eq!(s.currents().faces()[0].current(), current);
    energy(&s);
}

fn force_overflow(index: usize) -> Error {
    Error::Arithmetic {
        stage: Stage::ForceAndPower,
        index,
    }
}

#[test]
fn compatibility_tolerance_never_hides_the_gauge_cell_residual() {
    let c = circuit(
        2,
        0,
        vec![unit_face(Node::Cell(0), Node::Cell(1), Axis::X, 1.0)],
    );
    let tolerance = 1e-8;
    let s = c
        .solve_potential(
            static_inputs::<1>(&[], &[1.0, -1.0 + tolerance / 2.0]),
            SolveOptions {
                tolerance_amperes: tolerance,
                ..options()
            },
        )
        .unwrap();
    assert!(s.continuity_residual()[0].abs() > 0.0);
    assert!(s.max_residual_amperes() <= tolerance);
    energy(&s);
}

#[test]
fn navier_3d_component_block_adapter_preserves_signs_volume_and_seams() {
    // The offered experimental layout: x + nx*(y + ny*z), then X/Y/Z blocks.
    // This tests its plain-data contract without compiling mutable Navier code.
    let shape = [4, 3, 5];
    let lengths = [2.0, 1.5, 0.75];
    let h: [f64; 3] = std::array::from_fn(|k| lengths[k] / shape[k] as f64);
    let volume = h[0] * h[1] * h[2];
    let n = shape.iter().product::<usize>();
    let strides = [1, shape[0], shape[0] * shape[1]];
    let neighbor = |i: usize, k: usize, forward: bool| {
        let coordinate = (i / strides[k]) % shape[k];
        if forward {
            if coordinate + 1 < shape[k] {
                i + strides[k]
            } else {
                i - coordinate * strides[k]
            }
        } else if coordinate > 0 {
            i - strides[k]
        } else {
            i + (shape[k] - 1) * strides[k]
        }
    };
    let phi: Vec<_> = (0..n)
        .map(|i| {
            (0..3)
                .map(|k| {
                    let coordinate = (i / strides[k]) % shape[k];
                    (k + 1) as f64
                        * 0.2
                        * (std::f64::consts::TAU * coordinate as f64 / shape[k] as f64).sin()
                })
                .sum::<f64>()
        })
        .collect();
    let expected_current = [0.7, -0.3, 0.2];
    let mut faces = Vec::new();
    let mut velocity = Vec::new();
    for (k, axis) in [Axis::X, Axis::Y, Axis::Z].into_iter().enumerate() {
        let area = (0..3).filter(|&j| j != k).map(|j| h[j]).product::<f64>();
        near(area * h[k], volume, 1e-15);
        let n_cross_b = match axis {
            Axis::X => [0.0, -1.0, 1.0],
            Axis::Y => [1.0, 0.0, -1.0],
            Axis::Z => [-1.0, 1.0, 0.0],
        };
        for i in 0..n {
            let head = neighbor(i, k, true);
            let sigma = 0.5 + (i % 7) as f64 / 4.0;
            let g = sigma * area / h[k];
            let motion_per_metre = (phi[head] - phi[i] + expected_current[k] / g) / h[k];
            velocity.push(n_cross_b.map(|x| -0.5 * motion_per_metre * x));
            faces.push(face(
                Node::Cell(i),
                Node::Cell(head),
                axis,
                h[k],
                area,
                sigma,
            ));
        }
    }
    let c = Circuit::new(
        vec![volume; n],
        0,
        faces,
        Limits {
            cells: n,
            electrodes: 0,
            faces: 3 * n,
        },
    )
    .unwrap();
    let b = vec![[1.0, 1.0, 1.0]; 3 * n];
    let q = vec![0.0; n];
    let s = c
        .solve_potential(
            PotentialInputs {
                electrode_potential: &[],
                velocity: &velocity,
                magnetic_induction: &b,
                boundary_inflow: &q,
            },
            options(),
        )
        .unwrap();
    assert_eq!(s.gauge_cells(), &[0]);
    let error = s
        .cell_potential()
        .iter()
        .zip(&phi)
        .map(|(a, b)| (a - b).abs())
        .fold(0.0_f64, f64::max);
    assert!(error < 2e-10);
    for (k, &current) in expected_current.iter().enumerate() {
        for i in 0..n {
            near(s.currents().faces()[k * n + i].current(), current, 2e-10);
        }
    }
    // Independently form the offered backward divergence of normal densities.
    for i in 0..n {
        let divergence: f64 = (0..3)
            .map(|k| {
                let j = s.currents().faces()[k * n + i].current_density();
                let previous =
                    s.currents().faces()[k * n + neighbor(i, k, false)].current_density();
                (j - previous) / h[k]
            })
            .sum();
        near(divergence, -s.currents().charge_density_rates()[i], 2e-14);
    }
    s.currents()
        .check_steady(options().tolerance_amperes)
        .unwrap();
    energy(&s);
    println!(
        "Navier3 layout adapter 4x3x5 cells={n} faces={} volume_m3={volume:.17e} iterations={} phi_error_V={error:.17e} residual_A={:.17e} heat_W={:.17e} work_W={:.17e} balance_W={:.17e}",
        3 * n,
        s.iterations(),
        s.max_residual_amperes(),
        s.currents().power().ohmic_heat(),
        s.currents().power().mechanical_power(),
        s.currents().power().balance_residual()
    );
}
