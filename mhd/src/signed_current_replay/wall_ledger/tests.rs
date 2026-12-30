use super::*;

const SCALES: Scales = Scales {
    current_exponent: -4,
    resistance_exponent: 2,
};
const LIMITS: Limits = Limits { cells: 6, faces: 4 };
const EXACT: Tolerances = Tolerances {
    charge: 0,
    interface: 0,
    ohm: 0,
    work: 0,
};

fn cell(material: Material, injection: i64) -> Cell {
    Cell {
        material,
        injection,
    }
}

fn face(tail: usize, head: usize, tail_resistance: i128, head_resistance: i128) -> Face {
    Face::new(
        tail,
        head,
        Interval::exact(tail_resistance),
        Interval::exact(head_resistance),
    )
    .unwrap()
}

fn sample(current: i128, emf: i128) -> Sample {
    Sample {
        current: Interval::exact(current),
        emf: Interval::exact(emf),
    }
}

#[test]
fn terminal_work_is_invariant_under_an_independent_gauge_on_each_component() {
    let cells = [
        cell(Material::Fluid, 3),
        cell(Material::Wall, -3),
        cell(Material::Wall, 2),
        cell(Material::Fluid, -2),
        cell(Material::Wall, 0),
    ];
    let faces = [face(0, 1, 1, 2), face(2, 3, 2, 1)];
    let current = [sample(3, 0), sample(2, 0)];
    let ledger = Ledger::new(&cells, &faces, SCALES, LIMITS).unwrap();
    let verify = |potential: [i128; 5]| {
        ledger
            .verify(
                Witness {
                    potentials: &potential.map(Interval::exact),
                    faces: &current,
                },
                EXACT,
            )
            .unwrap()
    };
    let accounting = verify([18, 9, 13, 7, 42]);
    assert_eq!(verify([1018, 1009, -86, -92, -37]), accounting);
    let large_shift = 1i128 << 126;
    assert_eq!(
        verify([
            large_shift + 18,
            large_shift + 9,
            13 - large_shift,
            7 - large_shift,
            i128::MAX
        ]),
        accounting
    );
    assert_eq!(accounting.component_count(), 3);
    assert_eq!(accounting.scales().voltage_exponent(), -2);
    assert_eq!(accounting.scales().power_exponent(), -6);
    assert_eq!(accounting.fluid_power(), Interval::exact(13));
    assert_eq!(accounting.wall_power(), Interval::exact(26));
    assert_eq!(accounting.terminal_power(), Interval::exact(39));
    assert_eq!(accounting.motional_power(), ZERO);
    assert_eq!(accounting.work_residual(), ZERO);
    assert_eq!(
        accounting.interface(),
        InterfaceFlow {
            fluid_to_wall: Interval::exact(3),
            wall_to_fluid: Interval::exact(2),
            net_to_wall: Interval::exact(1),
        }
    );
}

#[test]
fn globally_balanced_terminals_can_fail_closure_on_a_component() {
    let cells = [
        cell(Material::Fluid, 1),
        cell(Material::Wall, 0),
        cell(Material::Wall, -1),
    ];
    let faces = [face(1, 0, 1, 1)];
    let result = Ledger::new(&cells, &faces, SCALES, LIMITS);
    assert_eq!(
        result.unwrap_err(),
        Error::TerminalClosure {
            representative: 0,
            injection: 1,
        }
    );
}

#[test]
fn interface_exchange_is_checked_on_each_component_even_when_the_total_cancels() {
    let cells = [
        cell(Material::Fluid, 0),
        cell(Material::Wall, 0),
        cell(Material::Fluid, 0),
        cell(Material::Wall, 0),
    ];
    let faces = [face(0, 1, 1, 1), face(2, 3, 1, 1)];
    let ledger = Ledger::new(&cells, &faces, SCALES, LIMITS).unwrap();
    let samples = [sample(1, 2), sample(-1, -2)];
    let witness = Witness {
        potentials: &[ZERO; 4],
        faces: &samples,
    };
    let result = ledger.verify(witness, Tolerances { charge: 1, ..EXACT });
    assert_eq!(
        result.unwrap_err(),
        Error::Interface {
            representative: 0,
            residual: Interval::exact(1),
        }
    );
    let accepted = ledger
        .verify(
            witness,
            Tolerances {
                charge: 1,
                interface: 1,
                ..EXACT
            },
        )
        .unwrap();
    assert_eq!(accepted.interface().net_to_wall, ZERO);
    assert_eq!(accepted.max_interface_residual(), 1);
    assert_eq!(accepted.motional_power(), Interval::exact(4));
}

#[test]
fn reversing_a_face_keeps_material_power_and_interface_orientation() {
    let cells = [cell(Material::Fluid, -2), cell(Material::Wall, 2)];
    let forward = [face(0, 1, 2, 3)];
    let reversed = [face(1, 0, 3, 2)];
    let potential = [Interval::exact(3), Interval::exact(10)];
    let verify = |faces: &[Face], signed: Sample| {
        Ledger::new(&cells, faces, SCALES, LIMITS)
            .unwrap()
            .verify(
                Witness {
                    potentials: &potential,
                    faces: &[signed],
                },
                EXACT,
            )
            .unwrap()
    };
    let outcome = verify(&forward, sample(-2, -3));
    assert_eq!(verify(&reversed, sample(2, 3)), outcome);
    assert_eq!(outcome.fluid_power(), Interval::exact(8));
    assert_eq!(outcome.wall_power(), Interval::exact(12));
    assert_eq!(outcome.terminal_power(), Interval::exact(14));
    assert_eq!(outcome.motional_power(), Interval::exact(6));
    assert_eq!(outcome.interface().net_to_wall, Interval::exact(-2));
}

#[test]
fn a_residual_enclosure_that_contains_zero_can_exceed_tolerance() {
    let cells = [cell(Material::Fluid, 0), cell(Material::Wall, 0)];
    let faces = [face(0, 1, 1, 1)];
    let ledger = Ledger::new(&cells, &faces, SCALES, LIMITS).unwrap();
    let sample = Sample {
        current: Interval::new(-1, 1).unwrap(),
        emf: ZERO,
    };
    let witness = Witness {
        potentials: &[ZERO; 2],
        faces: &[sample],
    };
    let tolerances = Tolerances {
        charge: 1,
        interface: 1,
        ohm: 2,
        work: 2,
    };
    let outcome = ledger.verify(witness, tolerances).unwrap();
    assert_eq!(outcome.fluid_power(), Interval::new(0, 1).unwrap());
    assert_eq!(outcome.wall_power(), Interval::new(0, 1).unwrap());
    assert_eq!(
        outcome.interface().fluid_to_wall,
        Interval::new(0, 1).unwrap()
    );
    assert_eq!(
        outcome.interface().wall_to_fluid,
        Interval::new(0, 1).unwrap()
    );
    assert_eq!(outcome.interface().net_to_wall, sample.current);
    assert_eq!(outcome.max_charge_residual(), 1);
    assert_eq!(outcome.max_ohm_residual(), 2);
    assert_eq!(
        ledger
            .verify(
                witness,
                Tolerances {
                    charge: 0,
                    ..tolerances
                }
            )
            .unwrap_err(),
        Error::Charge {
            cell: 0,
            residual: sample.current,
        }
    );
    assert_eq!(
        ledger
            .verify(
                witness,
                Tolerances {
                    ohm: 1,
                    ..tolerances
                }
            )
            .unwrap_err(),
        Error::Ohm {
            face: 0,
            residual: Interval::new(-2, 2).unwrap(),
        }
    );
    assert_eq!(
        ledger
            .verify(
                witness,
                Tolerances {
                    interface: 0,
                    ..tolerances
                }
            )
            .unwrap_err(),
        Error::Interface {
            representative: 0,
            residual: sample.current,
        }
    );
    assert_eq!(
        ledger
            .verify(
                witness,
                Tolerances {
                    work: 1,
                    ..tolerances
                }
            )
            .unwrap_err(),
        Error::Work(Interval::new(0, 2).unwrap())
    );
}

#[test]
fn a_face_voltage_allowance_does_not_waive_the_power_check() {
    let cells = [cell(Material::Fluid, 1), cell(Material::Wall, -1)];
    let faces = [face(0, 1, 1, 1)];
    let ledger = Ledger::new(&cells, &faces, SCALES, LIMITS).unwrap();
    for (emf, residual) in [(1, 1), (3, -1)] {
        let outcome = ledger.verify(
            Witness {
                potentials: &[ZERO; 2],
                faces: &[sample(1, emf)],
            },
            Tolerances { ohm: 1, ..EXACT },
        );
        assert_eq!(outcome.unwrap_err(), Error::Work(Interval::exact(residual)));
    }
}

#[test]
fn a_closed_wall_loop_cannot_supply_its_own_motional_power() {
    let cells = [cell(Material::Wall, 0); 3];
    let faces = [face(0, 1, 1, 1), face(1, 2, 1, 1), face(2, 0, 1, 1)];
    let ledger = Ledger::new(&cells, &faces, SCALES, LIMITS).unwrap();
    let result = ledger.verify(
        Witness {
            potentials: &[ZERO; 3],
            faces: &[sample(1, 2); 3],
        },
        EXACT,
    );
    assert_eq!(result.unwrap_err(), Error::WallEmf(0));
}

#[test]
fn capacity_failure_is_distinct_from_a_defect_outside_tolerance() {
    let cells = [cell(Material::Fluid, 0), cell(Material::Wall, 0)];
    let faces = [face(0, 1, 1, 1)];
    let ledger = Ledger::new(&cells, &faces, SCALES, LIMITS).unwrap();
    let current = 1i128 << 64;
    let outcome = ledger.verify(
        Witness {
            potentials: &[ZERO; 2],
            faces: &[sample(current, 2 * current)],
        },
        EXACT,
    );
    assert_eq!(outcome.unwrap_err(), Error::Arithmetic(Stage::Face(0)));
}

#[test]
fn graph_and_witness_shapes_are_checked_before_replay() {
    let cells = [cell(Material::Fluid, 0), cell(Material::Wall, 0)];
    let faces = [face(0, 1, 1, 1)];
    assert!(Face::new(0, 0, Interval::exact(1), Interval::exact(1)).is_none());
    assert!(Face::new(0, 1, Interval::exact(1), ZERO).is_none());
    let miss = [face(0, 2, 1, 1)];
    assert_eq!(
        Ledger::new(&cells, &miss, SCALES, LIMITS).unwrap_err(),
        Error::Endpoint { face: 0, cell: 2 }
    );
    assert_eq!(
        Ledger::new(&cells, &faces, SCALES, Limits { cells: 1, faces: 1 }).unwrap_err(),
        Error::Limit {
            dimension: ReplayDimension::Cells,
            count: 2,
            limit: 1,
        }
    );
    let ledger = Ledger::new(&cells, &faces, SCALES, LIMITS).unwrap();
    assert_eq!(
        ledger
            .verify(
                Witness {
                    potentials: &[ZERO; 2],
                    faces: &[]
                },
                EXACT
            )
            .unwrap_err(),
        Error::Count {
            dimension: ReplayDimension::Faces,
            expected: 1,
            actual: 0,
        }
    );
}

#[test]
fn interval_products_and_squares_cover_all_sign_cases() {
    for lower in -3..=3 {
        for upper in lower..=3 {
            let interval = Interval::new(lower, upper).unwrap();
            let squares = (lower..=upper).map(|value| value * value);
            assert_eq!(
                interval.checked_square().unwrap().bounds(),
                (squares.clone().min().unwrap(), squares.max().unwrap())
            );
            for other_lower in -3..=3 {
                for other_upper in other_lower..=3 {
                    let other = Interval::new(other_lower, other_upper).unwrap();
                    let products = (lower..=upper).flat_map(|value| {
                        (other_lower..=other_upper).map(move |other| value * other)
                    });
                    assert_eq!(
                        interval.checked_mul(other).unwrap().bounds(),
                        (products.clone().min().unwrap(), products.max().unwrap())
                    );
                }
            }
        }
    }
    assert_eq!(Interval::exact(i128::MIN).magnitude(), 1 << 127);
}
