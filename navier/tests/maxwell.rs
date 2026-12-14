//! Numerical conservation, constitutive-law and refusal regression tests.
use navier::maxwell::{Axis, Circuit, Error, Face, Field, Inputs, Limits, Node, Stage};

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
}

#[cfg(feature = "simulation")]
#[test]
fn grid2_periodic_damping() -> Result<(), Box<dyn std::error::Error>> {
    use navier::cartesian::{Axis as GridAxis, Boundary, Grid2, GridLimits};

    let grid = Grid2::new(
        [3, 2],
        [0.75, 1.0],
        [Boundary::Periodic, Boundary::Insulated],
        GridLimits {
            cells: 6,
            faces: 20,
        },
    )?;
    let depth = 1.0;
    let [dx, dy] = grid.spacing();
    let faces = grid
        .faces()
        .map(|face| {
            let (axis, distance, area) = match face.axis() {
                GridAxis::X => (Axis::X, dx, dy * depth),
                GridAxis::Y => (Axis::Y, dy, dx * depth),
            };
            Face {
                tail: Node::Cell(face.tail()),
                head: Node::Cell(face.head()),
                axis,
                distance,
                area,
                conductivity: 3.0,
            }
        })
        .collect();
    let circuit = Circuit::new(
        vec![grid.cell_area() * depth; grid.cells()],
        0,
        faces,
        Limits {
            cells: 6,
            electrodes: 0,
            faces: 20,
        },
    )?;
    let state = circuit.evaluate(Inputs {
        cell_potential: &vec![0.0; grid.cells()],
        electrode_potential: &[],
        velocity: &vec![[0.0, 1.0, 0.0]; grid.face_count()],
        magnetic_induction: &vec![[0.0, 0.0, 2.0]; grid.face_count()],
    })?;
    state.check_steady(1e-12)?;
    assert_eq!(state.faces().len(), grid.face_count());
    for (source, result) in grid.faces().zip(state.faces()) {
        match source.axis() {
            GridAxis::X => {
                assert_eq!(result.current(), 3.0);
                assert_eq!(result.lorentz_force(), [0.0, -1.5, 0.0]);
            }
            GridAxis::Y => assert_eq!(result.current(), 0.0),
        }
    }
    assert_eq!(state.power().electrical_power(), 0.0);
    assert_eq!(state.power().ohmic_heat(), 9.0);
    assert_eq!(state.power().mechanical_power(), -9.0);
    Ok(())
}
