//! Numerical conservation, constitutive-law and refusal regression tests.
use max::{Axis, Circuit, Error, Face, Field, Inputs, Limits, Node, Stage};

fn face(tail: Node, head: Node, axis: Axis, distance: f64, area: f64, conductivity: f64) -> Face {
    Face {
        tail,
        head,
        axis,
        distance,
        area,
        conductivity,
    }
}
fn circuit(volumes: Vec<f64>, electrodes: usize, faces: Vec<Face>) -> Circuit {
    Circuit::new(
        volumes,
        electrodes,
        faces,
        Limits {
            cells: 100,
            electrodes: 10,
            faces: 100,
        },
    )
    .unwrap()
}
fn near(a: f64, b: f64) {
    assert!(
        (a - b).abs() <= 2e-12 * a.abs().max(b.abs()).max(1.0),
        "{a} != {b}"
    );
}

#[test]
fn electrode_series_resistors_and_boundary_power() {
    let c = circuit(
        vec![2.0],
        2,
        vec![
            face(Node::Electrode(0), Node::Cell(0), Axis::X, 0.5, 0.5, 2.0),
            face(Node::Cell(0), Node::Electrode(1), Axis::X, 0.5, 0.5, 2.0),
        ],
    );
    let s = c
        .evaluate(Inputs {
            cell_potential: &[5.0],
            electrode_potential: &[10.0, 0.0],
            velocity: &[[0.0; 3]; 2],
            magnetic_induction: &[[0.0; 3]; 2],
        })
        .unwrap();
    s.check_steady(0.0).unwrap();
    assert_eq!(s.electrode_supply(), &[10.0, -10.0]);
    assert_eq!(s.charge_density_rates(), &[0.0]);
    for f in s.faces() {
        assert_eq!(f.current(), 10.0);
        assert_eq!(f.current_density(), 20.0);
        assert_eq!(f.ohmic_heat(), 50.0);
    }
    assert_eq!(s.power().ohmic_heat(), 100.0);
    assert_eq!(s.power().electrical_power(), 100.0);
    assert_eq!(s.power().balance_residual(), 0.0);
}

#[test]
fn signed_electrode_supply_and_face_power_retain_small_terms_in_both_orders() {
    let large = 2.0_f64.powi(52);
    let small_voltage = 1.0 / large;
    let conductivities = [large * large, 0.5, large * large];
    let velocities = [
        [0.0, -1.0 + small_voltage, 0.0],
        [0.0, -0.5, 0.0],
        [0.0, -1.0 - small_voltage, 0.0],
    ];
    for order in [[0, 1, 2], [0, 2, 1]] {
        let faces = order
            .into_iter()
            .map(|i| {
                face(
                    Node::Electrode(0),
                    Node::Cell(i),
                    Axis::X,
                    1.0,
                    1.0,
                    conductivities[i],
                )
            })
            .collect();
        let c = circuit(vec![1.0; 3], 1, faces);
        let s = c
            .evaluate(Inputs {
                cell_potential: &[0.0; 3],
                electrode_potential: &[1.0],
                velocity: &order.map(|i| velocities[i]),
                magnetic_induction: &[[0.0, 0.0, 1.0]; 3],
            })
            .unwrap();
        // Currents and electric powers are +large, 1/4, and -large.
        // The Lorentz work terms are large - 1, 1/8, and -large - 1.
        assert_eq!(s.charge_rates(), &[large, 0.25, -large]);
        assert_eq!(s.electrode_supply(), &[0.25]);
        assert_eq!(s.power().electrical_power(), 0.25);
        assert_eq!(s.power().mechanical_power(), -1.875);
        assert_eq!(s.power().ohmic_heat(), 2.125);
        assert_eq!(s.power().balance_residual(), 0.0);
    }
}

#[test]
fn nested_cancellation_keeps_the_electrode_supply_and_signed_face_power() {
    let large = 2.0_f64.powi(54);
    let tiny = 2.0_f64.powi(-56);
    let currents = [large, 0.5, tiny, -0.5, -large];
    for order in [[0, 1, 2, 3, 4], [0, 4, 1, 3, 2]] {
        let faces = order
            .map(|i| {
                face(
                    Node::Electrode(0),
                    Node::Cell(i),
                    Axis::X,
                    1.0,
                    1.0,
                    currents[i].abs(),
                )
            })
            .into();
        let c = circuit(vec![1.0; 5], 1, faces);
        let s = c
            .evaluate(Inputs {
                cell_potential: &[0.0; 5],
                electrode_potential: &[1.0],
                velocity: &order.map(|i| [0.0, if currents[i] < 0.0 { -2.0 } else { 0.0 }, 0.0]),
                magnetic_induction: &[[0.0, 0.0, 1.0]; 5],
            })
            .unwrap();
        assert_eq!(s.charge_rates(), &currents);
        assert_eq!(s.electrode_supply(), &[tiny]);
        assert_eq!(s.power().electrical_power(), tiny);
        assert_eq!(s.power().ohmic_heat(), 2.0 * large);
        assert_eq!(s.power().mechanical_power(), -2.0 * large);
        assert_eq!(s.power().balance_residual(), 0.0);
    }
}

#[test]
fn electrode_supply_checks_subtotals_before_later_face_cancellation() {
    let maximum = f64::MAX;
    let quarter_ulp = 2.0_f64.powi(969);
    let conductivities = [
        maximum,
        4.0 * quarter_ulp,
        4.0 * quarter_ulp,
        4.0 * quarter_ulp,
    ];
    let motions = [1.0, 0.25, 0.25, -0.25];
    for order in [[0, 1, 2, 3], [0, 1, 3, 2]] {
        let faces = order.map(|i| {
            face(
                Node::Electrode(1),
                Node::Cell(i),
                Axis::X,
                1.0,
                1.0,
                conductivities[i],
            )
        });
        let c = circuit(vec![1.0; 4], 2, faces.into());
        let result = c.evaluate(Inputs {
            cell_potential: &[0.0; 4],
            electrode_potential: &[0.0; 2],
            velocity: &order.map(|i| [0.0, motions[i], 0.0]),
            magnetic_induction: &[[0.0, 0.0, 1.0]; 4],
        });
        // The third contribution makes the exact prefix round to infinity only
        // when both positive corrections arrive before the negative one.
        if order[2] == 2 {
            assert_eq!(
                result.unwrap_err(),
                Error::Arithmetic {
                    stage: Stage::Continuity,
                    index: 1
                }
            );
        } else {
            let s = result.unwrap();
            assert_eq!(s.electrode_supply(), &[0.0, maximum]);
            assert_eq!(s.power().balance_residual(), 0.0);
        }
    }
}

#[test]
fn signed_face_power_checks_subtotals_before_later_face_cancellation() {
    let maximum = f64::MAX;
    let quarter_ulp = 2.0_f64.powi(969);
    let electric = 2.0_f64.powi(52);
    let face_power = [maximum, quarter_ulp, quarter_ulp, -quarter_ulp];
    for order in [[0, 1, 2, 3], [0, 1, 3, 2]] {
        let faces = order.map(|i| {
            face(
                Node::Cell(2 * i),
                Node::Cell(2 * i + 1),
                Axis::X,
                1.0,
                1.0,
                face_power[i].abs() / electric,
            )
        });
        let c = circuit(vec![1.0; 8], 0, faces.into());
        let result = c.evaluate(Inputs {
            cell_potential: &[electric, 0.0, electric, 0.0, electric, 0.0, electric, 0.0],
            electrode_potential: &[],
            velocity: &order.map(|i| [0.0, face_power[i].signum() - electric, 0.0]),
            magnetic_induction: &[[0.0, 0.0, 1.0]; 4],
        });
        // The face law gives driving voltages of +1 or -1 and the intended
        // electric powers. The independent heat and work prefixes stay finite.
        if order[2] == 2 {
            assert_eq!(
                result.unwrap_err(),
                Error::Arithmetic {
                    stage: Stage::PowerSum,
                    index: 2
                }
            );
        } else {
            let s = result.unwrap();
            for (f, i) in s.faces().iter().zip(order) {
                assert_eq!(f.electrical_power(), face_power[i]);
            }
            assert_eq!(s.power().electrical_power(), maximum);
        }
    }
}

#[test]
fn independent_finite_power_channels_can_cancel_through_an_overlarge_intermediate() {
    let maximum = f64::MAX;
    let quarter_ulp = 2.0_f64.powi(969);
    let conductivities = [maximum - 4.0 * quarter_ulp, 2.0 * quarter_ulp, quarter_ulp];
    let faces = conductivities
        .into_iter()
        .enumerate()
        .map(|(i, conductivity)| {
            face(
                Node::Cell(2 * i),
                Node::Cell(2 * i + 1),
                Axis::X,
                1.0,
                1.0,
                conductivity,
            )
        })
        .collect();
    let c = circuit(vec![1.0; 6], 0, faces);
    let s = c
        .evaluate(Inputs {
            cell_potential: &[1.0, 0.0, 1.0, 0.0, 1.0, 0.0],
            electrode_potential: &[],
            velocity: &[
                [0.0, 2.0 * quarter_ulp / conductivities[0], 0.0],
                [0.0; 3],
                [0.0; 3],
            ],
            magnetic_induction: &[[0.0, 0.0, 1.0]; 3],
        })
        .unwrap();
    for (&conductivity, f) in conductivities.iter().zip(s.faces()) {
        assert_eq!(f.electrical_power(), conductivity);
        assert_eq!(f.ohmic_heat(), conductivity);
    }
    // Both exact large totals are MAX - quarter_ulp, and their cancellation
    // leaves the independently represented mechanical power as the defect.
    assert_eq!(s.power().electrical_power(), maximum);
    assert_eq!(s.power().ohmic_heat(), maximum);
    assert_eq!(s.power().mechanical_power(), -2.0 * quarter_ulp);
    assert_eq!(s.power().balance_residual(), 2.0 * quarter_ulp);
}

#[test]
fn balance_residual_keeps_small_electrical_power_lost_from_the_driving_voltage() {
    let velocity = 2.0_f64.powi(52);
    let c = circuit(
        vec![1.0; 2],
        0,
        vec![face(Node::Cell(0), Node::Cell(1), Axis::X, 1.0, 1.0, 1.0)],
    );
    let s = c
        .evaluate(Inputs {
            cell_potential: &[0.25, 0.0],
            electrode_potential: &[],
            velocity: &[[0.0, velocity, 0.0]],
            magnetic_induction: &[[0.0, 0.0, 1.0]],
        })
        .unwrap();
    // Adding the potential drop to the motional voltage rounds back to velocity.
    // The separately computed electrical power remains visible in the defect.
    assert_eq!(s.faces()[0].current(), velocity);
    assert_eq!(s.power().mechanical_power(), -velocity * velocity);
    assert_eq!(s.power().ohmic_heat(), velocity * velocity);
    assert_eq!(s.power().electrical_power(), velocity / 4.0);
    assert_eq!(s.power().balance_residual(), velocity / 4.0);
}

#[test]
fn balance_residual_uses_low_parts_of_the_independent_power_sums() {
    let voltage = 2.0_f64.powi(28);
    let c = circuit(
        vec![1.0; 4],
        0,
        vec![
            face(Node::Cell(0), Node::Cell(1), Axis::X, 1.0, 1.0, 1.0),
            face(Node::Cell(2), Node::Cell(3), Axis::X, 1.0, 1.0, 2.0),
        ],
    );
    let s = c
        .evaluate(Inputs {
            cell_potential: &[voltage, 0.0, 1.5, 0.0],
            electrode_potential: &[],
            velocity: &[[0.0; 3], [0.0, -0.5, 0.0]],
            magnetic_induction: &[[0.0, 0.0, 1.0]; 2],
        })
        .unwrap();
    // The second face's 3 W electric input and 2 W heat are below the spacing
    // of both public totals. The unrounded channels still account for its 1 W work.
    assert_eq!(s.faces()[1].electrical_power(), 3.0);
    assert_eq!(s.faces()[1].ohmic_heat(), 2.0);
    assert_eq!(s.power().electrical_power(), voltage * voltage);
    assert_eq!(s.power().ohmic_heat(), voltage * voltage);
    assert_eq!(s.power().mechanical_power(), 1.0);
    assert_eq!(s.power().balance_residual(), 0.0);
}

#[test]
fn periodic_insulated_loop_lorentz_work_is_negative_heat() {
    let c = circuit(
        vec![0.125; 3],
        0,
        (0..3)
            .map(|i| {
                face(
                    Node::Cell(i),
                    Node::Cell((i + 1) % 3),
                    Axis::X,
                    0.25,
                    0.5,
                    3.0,
                )
            })
            .collect(),
    );
    let s = c
        .evaluate(Inputs {
            cell_potential: &[0.0; 3],
            electrode_potential: &[],
            velocity: &[[0.0, 1.0, 0.0]; 3],
            magnetic_induction: &[[0.0, 0.0, 2.0]; 3],
        })
        .unwrap();
    s.check_steady(0.0).unwrap();
    for f in s.faces() {
        assert_eq!(f.current(), 3.0);
        assert_eq!(f.lorentz_force(), [0.0, -1.5, 0.0]);
    }
    assert_eq!(s.power().electrical_power(), 0.0);
    assert_eq!(s.power().mechanical_power(), -4.5);
    assert_eq!(s.power().ohmic_heat(), 4.5);
}

#[test]
fn insulating_motion_balanced_by_potential_has_no_current() {
    let c = circuit(
        vec![1.0; 2],
        0,
        vec![face(Node::Cell(0), Node::Cell(1), Axis::X, 0.5, 2.0, 3.0)],
    );
    let s = c
        .evaluate(Inputs {
            cell_potential: &[0.0, 1.0],
            electrode_potential: &[],
            velocity: &[[0.0, 1.0, 0.0]],
            magnetic_induction: &[[0.0, 0.0, 2.0]],
        })
        .unwrap();
    s.check_steady(0.0).unwrap();
    assert_eq!(s.faces()[0].current(), 0.0);
    assert_eq!(s.power().ohmic_heat(), 0.0);
}

#[test]
fn unsteady_charge_scatter_is_conservative_and_volume_scaled() {
    let c = circuit(
        vec![2.0, 4.0],
        0,
        vec![face(Node::Cell(0), Node::Cell(1), Axis::X, 1.0, 2.0, 3.0)],
    );
    let s = c
        .evaluate(Inputs {
            cell_potential: &[5.0, 4.0],
            electrode_potential: &[],
            velocity: &[[0.0; 3]],
            magnetic_induction: &[[0.0; 3]],
        })
        .unwrap();
    assert_eq!(s.charge_rates(), &[-6.0, 6.0]);
    assert_eq!(s.charge_density_rates(), &[-3.0, 1.5]);
    assert_eq!(
        s.check_steady(1.0),
        Err(Error::Continuity {
            cell: 0,
            amperes: -6.0
        })
    );
    s.check_steady(6.0).unwrap();
    assert_eq!(s.check_steady(f64::NAN), Err(Error::Tolerance));
    assert_eq!(s.check_steady(-1.0), Err(Error::Tolerance));
    assert_eq!(s.charge_rates().iter().sum::<f64>(), 0.0);
}

#[test]
fn measured_cell_rates_retain_a_small_current_in_both_face_orders() {
    let large = 1_048_576.0;
    let small = 2.0_f64.powi(-34);
    for order in [[0, 1, 2], [0, 2, 1]] {
        let faces = order
            .into_iter()
            .map(|e| {
                face(
                    Node::Electrode(e),
                    Node::Cell(0),
                    [Axis::X, Axis::Y, Axis::Z][e],
                    1.0,
                    1.0,
                    1.0,
                )
            })
            .collect();
        let c = circuit(vec![2.0], 3, faces);
        let s = c
            .evaluate(Inputs {
                cell_potential: &[0.0],
                electrode_potential: &[large, small, -large],
                velocity: &[[0.0; 3]; 3],
                magnetic_induction: &[[0.0; 3]; 3],
            })
            .unwrap();
        assert_eq!(s.charge_rates(), &[small]);
        assert_eq!(s.charge_density_rates(), &[small / 2.0]);
        assert_eq!(
            s.check_steady(1e-12),
            Err(Error::Continuity {
                cell: 0,
                amperes: small,
            })
        );
    }
}

#[test]
fn nested_current_cancellation_keeps_the_cell_imbalance_in_either_face_order() {
    let large = 2.0_f64.powi(54);
    let tiny = 2.0_f64.powi(-56);
    for order in [[0, 1, 2, 3, 4], [0, 4, 1, 3, 2]] {
        let faces = order
            .into_iter()
            .map(|e| face(Node::Electrode(e), Node::Cell(0), Axis::X, 1.0, 1.0, 1.0))
            .collect();
        let c = circuit(vec![2.0], 5, faces);
        let s = c
            .evaluate(Inputs {
                cell_potential: &[0.0],
                electrode_potential: &[large, 0.5, tiny, -0.5, -large],
                velocity: &[[0.0; 3]; 5],
                magnetic_induction: &[[0.0; 3]; 5],
            })
            .unwrap();
        assert_eq!(s.charge_rates(), &[tiny]);
        assert_eq!(s.charge_density_rates(), &[tiny / 2.0]);
        assert_eq!(
            s.check_steady(0.0),
            Err(Error::Continuity {
                cell: 0,
                amperes: tiny
            })
        );
        s.check_steady(tiny).unwrap();
    }
}

#[test]
fn steady_check_compares_before_a_tie_rounds_to_the_tolerance() {
    let c = circuit(
        vec![1.0],
        2,
        (0..2)
            .map(|e| face(Node::Electrode(e), Node::Cell(0), Axis::X, 1.0, 1.0, 1.0))
            .collect(),
    );
    for sign in [1.0, -1.0] {
        for (correction, expected) in [
            (
                f64::EPSILON / 2.0,
                Err(Error::Continuity {
                    cell: 0,
                    amperes: sign,
                }),
            ),
            (0.0, Ok(())),
            (-f64::EPSILON / 4.0, Ok(())),
        ] {
            let s = c
                .evaluate(Inputs {
                    cell_potential: &[0.0],
                    electrode_potential: &[sign, sign * correction],
                    velocity: &[[0.0; 3]; 2],
                    magnetic_induction: &[[0.0; 3]; 2],
                })
                .unwrap();
            assert_eq!(s.charge_rates(), &[sign]);
            assert_eq!(s.check_steady(1.0), expected);
            s.check_steady(1.0_f64.next_up()).unwrap();
        }
    }
}

#[test]
fn steady_check_includes_gauge_when_face_identity_and_free_rows_pass() {
    let c = circuit(
        vec![1.0; 3],
        0,
        (0..3)
            .map(|i| {
                face(
                    Node::Cell(i),
                    Node::Cell((i + 1) % 3),
                    Axis::X,
                    1.0,
                    1.0,
                    1.0,
                )
            })
            .collect(),
    );
    let s = c
        .evaluate(Inputs {
            cell_potential: &[0.0, 3.0 / 8.0, 3.0 / 8.0],
            electrode_potential: &[],
            velocity: &[[0.0; 3]; 3],
            magnetic_induction: &[[0.0; 3]; 3],
        })
        .unwrap();
    assert_eq!(
        s.faces().iter().map(|f| f.current()).collect::<Vec<_>>(),
        [-0.375, 0.0, 0.375]
    );
    assert_eq!(s.power().balance_residual(), 0.0);
    assert_eq!(s.charge_rates(), &[0.75, -0.375, -0.375]);
    let tolerance = 0.5;
    // The floating component's gauge is cell 0.
    assert!(
        s.charge_rates()[1..]
            .iter()
            .all(|rate| rate.abs() <= tolerance)
    );
    assert_eq!(
        s.check_steady(tolerance),
        Err(Error::Continuity {
            cell: 0,
            amperes: 0.75,
        })
    );
}

#[test]
fn steady_check_reports_first_failing_cell_in_original_order() {
    let c = circuit(
        vec![1.0; 3],
        0,
        [2, 0, 1]
            .into_iter()
            .map(|i| {
                face(
                    Node::Cell(i),
                    Node::Cell((i + 1) % 3),
                    Axis::X,
                    1.0,
                    1.0,
                    1.0,
                )
            })
            .collect(),
    );
    let s = c
        .evaluate(Inputs {
            cell_potential: &[0.0, 0.875, -1.125],
            electrode_potential: &[],
            velocity: &[[0.0; 3]; 3],
            magnetic_induction: &[[0.0; 3]; 3],
        })
        .unwrap();
    assert_eq!(s.charge_rates(), &[-0.25, -2.875, 3.125]);
    assert_eq!(
        s.check_steady(0.5),
        Err(Error::Continuity {
            cell: 1,
            amperes: -2.875,
        })
    );
}

#[test]
fn steady_check_reports_wide_tie_at_first_failing_cell() {
    let tolerance = 1.0_f64;
    let half_ulp = f64::EPSILON / 2.0;
    let large = 2.0_f64.powi(54);
    // In cell 1, -1 becomes the low word while the high word is -large.
    // Adding -half_ulp leaves a residual in the low word's addition, forcing
    // promotion to the wide accumulator before the large terms cancel.
    let cell_currents = [
        (2, 2.0),
        (0, -tolerance),
        (1, -large),
        (1, -tolerance),
        (1, -half_ulp),
        (1, large),
    ];
    let c = circuit(
        vec![1.0; 3],
        cell_currents.len(),
        cell_currents
            .iter()
            .enumerate()
            .map(|(e, &(cell, _))| {
                face(Node::Electrode(e), Node::Cell(cell), Axis::X, 1.0, 1.0, 1.0)
            })
            .collect(),
    );
    let currents = cell_currents.map(|(_, current)| current);
    let s = c
        .evaluate(Inputs {
            cell_potential: &[0.0; 3],
            electrode_potential: &currents,
            velocity: &[[0.0; 3]; 6],
            magnetic_induction: &[[0.0; 3]; 6],
        })
        .unwrap();
    assert_eq!(
        s.faces().iter().map(|f| f.current()).collect::<Vec<_>>(),
        currents
    );
    assert_eq!(s.charge_rates(), &[-tolerance, -tolerance, 2.0]);
    let error = s.check_steady(tolerance).unwrap_err();
    let Error::Continuity { cell, amperes } = error else {
        panic!("expected a continuity error, got {error:?}");
    };
    assert_eq!(cell, 1);
    assert_eq!(amperes.to_bits(), (-tolerance).to_bits());
    assert_eq!(
        s.check_steady(tolerance.next_up()),
        Err(Error::Continuity {
            cell: 2,
            amperes: 2.0,
        })
    );
}

#[test]
fn steady_check_validates_signed_zero_and_subnormal_tolerances() {
    let c = circuit(
        vec![1.0; 2],
        0,
        vec![face(Node::Cell(0), Node::Cell(1), Axis::X, 1.0, 1.0, 1.0)],
    );
    let evaluate = |cell_potential| {
        c.evaluate(Inputs {
            cell_potential,
            electrode_potential: &[],
            velocity: &[[0.0; 3]],
            magnetic_induction: &[[0.0; 3]],
        })
        .unwrap()
    };
    let zero = evaluate(&[0.0; 2]);
    let tiny = f64::from_bits(1);
    let subnormal = evaluate(&[tiny, 0.0]);
    assert_eq!(subnormal.charge_rates(), &[-tiny, tiny]);
    for tolerance in [0.0, -0.0] {
        zero.check_steady(tolerance).unwrap();
        assert_eq!(
            subnormal.check_steady(tolerance),
            Err(Error::Continuity {
                cell: 0,
                amperes: -tiny,
            })
        );
    }
    subnormal.check_steady(tiny).unwrap();
    for tolerance in [-tiny, f64::NAN, f64::NEG_INFINITY, f64::INFINITY] {
        assert_eq!(subnormal.check_steady(tolerance), Err(Error::Tolerance));
    }
}

#[test]
fn gauge_shifts_and_current_reversal() {
    let c = circuit(
        vec![1.0; 2],
        0,
        vec![face(Node::Cell(0), Node::Cell(1), Axis::Z, 2.0, 3.0, 4.0)],
    );
    let get = |p: &[f64]| {
        c.evaluate(Inputs {
            cell_potential: p,
            electrode_potential: &[],
            velocity: &[[0.0; 3]],
            magnetic_induction: &[[1.0, 2.0, 3.0]],
        })
        .unwrap()
    };
    let a = get(&[3.0, 1.0]);
    let b = get(&[23.0, 21.0]);
    let r = get(&[1.0, 3.0]);
    assert_eq!(a.faces()[0].current(), b.faces()[0].current());
    assert_eq!(a.faces()[0].current(), -r.faces()[0].current());
    assert_eq!(a.faces()[0].ohmic_heat(), r.faces()[0].ohmic_heat());
    for k in 0..3 {
        assert_eq!(
            a.faces()[0].lorentz_force()[k],
            -r.faces()[0].lorentz_force()[k]
        );
    }
}

#[test]
fn all_axes_match_vector_ohm_law_and_power_identity() {
    for (k, axis) in [Axis::X, Axis::Y, Axis::Z].into_iter().enumerate() {
        for i in 1..40 {
            let t = i as f64 / 7.0;
            let u = [1.1 * t, -0.3 * t, 0.9];
            let b = [0.7, 0.4 * t, -1.3];
            let cross = [
                u[1] * b[2] - u[2] * b[1],
                u[2] * b[0] - u[0] * b[2],
                u[0] * b[1] - u[1] * b[0],
            ];
            let d = 0.2 + t / 9.0;
            let area = 0.3 + t / 11.0;
            let sigma = 2.0 + t;
            let c = circuit(
                vec![1.0; 2],
                0,
                vec![face(Node::Cell(0), Node::Cell(1), axis, d, area, sigma)],
            );
            let s = c
                .evaluate(Inputs {
                    cell_potential: &[0.3 * t, -0.8],
                    electrode_potential: &[],
                    velocity: &[u],
                    magnetic_induction: &[b],
                })
                .unwrap();
            let j = sigma * ((0.3 * t + 0.8) / d + cross[k]);
            let f = s.faces()[0];
            near(f.current_density(), j);
            near(f.ohmic_heat(), j * j / sigma * area * d);
            near(f.electrical_power() - f.mechanical_power(), f.ohmic_heat());
            near(s.power().balance_residual(), 0.0);
            assert!(f.ohmic_heat() >= 0.0);
        }
    }
}

#[test]
fn zero_face_insulator_accepts_no_electromagnetic_exchange() {
    let c = circuit(vec![1.0], 0, vec![]);
    let s = c
        .evaluate(Inputs {
            cell_potential: &[7.0],
            electrode_potential: &[],
            velocity: &[],
            magnetic_induction: &[],
        })
        .unwrap();
    s.check_steady(0.0).unwrap();
    assert_eq!(s.charge_rates(), &[0.0]);
    assert_eq!(s.power().ohmic_heat(), 0.0);
}

#[test]
fn electrode_supply_equals_cell_accumulation_even_when_unsteady() {
    let c = circuit(
        vec![1.0, 3.0],
        1,
        vec![
            face(Node::Electrode(0), Node::Cell(0), Axis::Y, 1.0, 1.0, 2.0),
            face(Node::Cell(0), Node::Cell(1), Axis::Y, 1.0, 1.0, 2.0),
        ],
    );
    let s = c
        .evaluate(Inputs {
            cell_potential: &[4.0, 3.0],
            electrode_potential: &[6.0],
            velocity: &[[0.0; 3]; 2],
            magnetic_induction: &[[0.0; 3]; 2],
        })
        .unwrap();
    assert_eq!(s.charge_rates(), &[2.0, 2.0]);
    assert_eq!(s.electrode_supply(), &[4.0]);
    assert_eq!(
        s.charge_rates().iter().sum::<f64>(),
        s.electrode_supply().iter().sum::<f64>()
    );
    near(
        s.power().electrical_power(),
        6.0 * 4.0 - 4.0 * 2.0 - 3.0 * 2.0,
    );
}

#[test]
fn topology_geometry_capacity_and_material_are_checked() {
    let make = |v, e, f| {
        Circuit::new(
            v,
            e,
            f,
            Limits {
                cells: 2,
                electrodes: 2,
                faces: 2,
            },
        )
    };
    assert!(matches!(make(vec![], 0, vec![]), Err(Error::Capacity)));
    assert!(matches!(
        make(vec![1.0; 3], 0, vec![]),
        Err(Error::Capacity)
    ));
    for v in [0.0, -1.0, f64::NAN, f64::INFINITY, f64::from_bits(1)] {
        assert!(matches!(
            make(vec![v], 0, vec![]),
            Err(Error::Volume { cell: 0 })
        ));
    }
    let good = face(Node::Cell(0), Node::Cell(1), Axis::X, 1.0, 1.0, 1.0);
    for bad in [
        Face {
            head: Node::Cell(2),
            ..good
        },
        Face {
            head: Node::Cell(0),
            ..good
        },
        Face {
            tail: Node::Electrode(0),
            head: Node::Electrode(1),
            ..good
        },
    ] {
        assert!(matches!(
            make(vec![1.0; 2], 2, vec![bad]),
            Err(Error::Topology { face: 0 })
        ));
    }
    for bad in [
        Face {
            conductivity: 0.0,
            ..good
        },
        Face {
            distance: f64::INFINITY,
            ..good
        },
        Face { area: -1.0, ..good },
        Face {
            conductivity: f64::MAX,
            area: 2.0,
            ..good
        },
        Face {
            distance: 1e-200,
            area: 1e-200,
            ..good
        },
    ] {
        assert!(matches!(
            make(vec![1.0; 2], 0, vec![bad]),
            Err(Error::Material { face: 0 })
        ));
    }
}

#[test]
fn shape_and_nonfinite_inputs_never_return_partial_state() {
    let c = circuit(
        vec![1.0; 2],
        0,
        vec![face(Node::Cell(0), Node::Cell(1), Axis::X, 1.0, 1.0, 1.0)],
    );
    let good = Inputs {
        cell_potential: &[0.0; 2],
        electrode_potential: &[],
        velocity: &[[0.0; 3]],
        magnetic_induction: &[[0.0; 3]],
    };
    assert!(matches!(
        c.evaluate(Inputs {
            cell_potential: &[0.0],
            ..good
        }),
        Err(Error::Shape {
            field: Field::CellPotential,
            ..
        })
    ));
    assert!(matches!(
        c.evaluate(Inputs {
            electrode_potential: &[0.0],
            ..good
        }),
        Err(Error::Shape {
            field: Field::ElectrodePotential,
            ..
        })
    ));
    assert!(matches!(
        c.evaluate(Inputs {
            velocity: &[],
            ..good
        }),
        Err(Error::Shape {
            field: Field::Velocity,
            ..
        })
    ));
    assert!(matches!(
        c.evaluate(Inputs {
            magnetic_induction: &[],
            ..good
        }),
        Err(Error::Shape {
            field: Field::MagneticInduction,
            ..
        })
    ));
    assert!(matches!(
        c.evaluate(Inputs {
            cell_potential: &[f64::NAN, 0.0],
            ..good
        }),
        Err(Error::Nonfinite {
            field: Field::CellPotential,
            index: 0
        })
    ));
    assert!(matches!(
        c.evaluate(Inputs {
            velocity: &[[0.0, f64::INFINITY, 0.0]],
            ..good
        }),
        Err(Error::Nonfinite {
            field: Field::Velocity,
            index: 0
        })
    ));
    assert!(matches!(
        c.evaluate(Inputs {
            magnetic_induction: &[[f64::NAN, 0.0, 0.0]],
            ..good
        }),
        Err(Error::Nonfinite {
            field: Field::MagneticInduction,
            index: 0
        })
    ));
}

#[test]
fn nonfinite_computed_current_and_power_are_refused() {
    let c = circuit(
        vec![1.0; 2],
        0,
        vec![face(Node::Cell(0), Node::Cell(1), Axis::X, 1.0, 1.0, 1.0)],
    );
    let good = Inputs {
        cell_potential: &[0.0; 2],
        electrode_potential: &[],
        velocity: &[[0.0; 3]],
        magnetic_induction: &[[0.0; 3]],
    };
    assert!(matches!(
        c.evaluate(Inputs {
            cell_potential: &[f64::MAX, -f64::MAX],
            ..good
        }),
        Err(Error::Arithmetic {
            stage: Stage::Current,
            ..
        })
    ));
    assert!(matches!(
        c.evaluate(Inputs {
            cell_potential: &[1e200, 0.0],
            ..good
        }),
        Err(Error::Arithmetic {
            stage: Stage::ForceAndPower,
            ..
        })
    ));
    assert!(matches!(
        c.evaluate(Inputs {
            velocity: &[[0.0, 1e200, 0.0]],
            magnetic_induction: &[[0.0, 0.0, 1e200]],
            ..good
        }),
        Err(Error::Arithmetic {
            stage: Stage::Current,
            ..
        })
    ));
}

#[test]
fn accumulated_power_current_and_density_overflow_are_refused() {
    let f = face(Node::Cell(0), Node::Cell(1), Axis::X, 1.0, 1.0, 1.0);
    let c = circuit(vec![1.0; 2], 0, vec![f; 2]);
    assert!(matches!(
        c.evaluate(Inputs {
            cell_potential: &[1e154, 0.0],
            electrode_potential: &[],
            velocity: &[[0.0; 3]; 2],
            magnetic_induction: &[[0.0; 3]; 2],
        }),
        Err(Error::Arithmetic {
            stage: Stage::PowerSum,
            ..
        })
    ));
    let c = circuit(
        vec![1.0; 2],
        0,
        vec![
            Face {
                conductivity: 1e308,
                ..f
            };
            4
        ],
    );
    assert!(matches!(
        c.evaluate(Inputs {
            cell_potential: &[0.5, 0.0],
            electrode_potential: &[],
            velocity: &[[0.0; 3]; 4],
            magnetic_induction: &[[0.0; 3]; 4],
        }),
        Err(Error::Arithmetic {
            stage: Stage::Continuity,
            ..
        })
    ));
    let c = circuit(
        vec![1e-200, 1.0],
        0,
        vec![Face {
            conductivity: 1e150,
            ..f
        }],
    );
    assert!(matches!(
        c.evaluate(Inputs {
            cell_potential: &[1.0, 0.0],
            electrode_potential: &[],
            velocity: &[[0.0; 3]],
            magnetic_induction: &[[0.0; 3]],
        }),
        Err(Error::Arithmetic {
            stage: Stage::Continuity,
            ..
        })
    ));
    let c = circuit(
        vec![1.0; 4],
        2,
        (0..4)
            .map(|cell| {
                face(
                    Node::Electrode(1),
                    Node::Cell(cell),
                    Axis::X,
                    1.0,
                    1.0,
                    1e308,
                )
            })
            .collect(),
    );
    // Each cell current and total power is finite while the electrode sum overflows.
    assert_eq!(
        c.evaluate(Inputs {
            cell_potential: &[0.0; 4],
            electrode_potential: &[0.0, 0.5],
            velocity: &[[0.0; 3]; 4],
            magnetic_induction: &[[0.0; 3]; 4],
        })
        .unwrap_err(),
        Error::Arithmetic {
            stage: Stage::Continuity,
            index: 1,
        }
    );
}
