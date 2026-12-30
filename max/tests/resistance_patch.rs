//! Exact public controls for simultaneous resistance changes on an admitted circuit.

use max::cert::circuit::{
    ExactResistanceValue, ResistanceEdit, ResistancePatchError as Rejection,
    ResistancePatchWitness, ResistanceReplayLoad, ResistanceUnitResponses,
};
use max::{Axis, Circuit, Face, Limits, Node};

fn face(tail: Node, head: Node, conductivity: f64) -> Face {
    Face {
        tail,
        head,
        axis: Axis::X,
        distance: 1.0,
        area: 1.0,
        conductivity,
    }
}

fn circuit(cells: usize, electrodes: usize, faces: Vec<Face>) -> Circuit {
    let limits = Limits {
        cells,
        electrodes,
        faces: faces.len(),
    };
    Circuit::new(vec![1.0; cells], electrodes, faces, limits).unwrap()
}

fn parallel_circuit(conductances: &[f64]) -> Circuit {
    let faces = conductances
        .iter()
        .map(|&g| face(Node::Cell(0), Node::Electrode(0), g))
        .collect();
    circuit(1, 1, faces)
}

fn parallel_load<'a>(
    conductance_numerators: &'a [u32],
    motional_voltage: &'a [i32],
    voltage_denominator: u32,
) -> ResistanceReplayLoad<'a> {
    ResistanceReplayLoad {
        conductance_fraction_bits: 0,
        conductance_numerators,
        voltage_denominator,
        base_potential: &[0],
        electrode_potential: &[0],
        motional_voltage,
        port_inflow: &[0],
    }
}

fn responses<'a>(
    face_ids: &'a [usize],
    potential_deltas: &'a [i32],
) -> ResistanceUnitResponses<'a> {
    ResistanceUnitResponses {
        face_ids,
        potential_deltas,
    }
}

fn counts(value: ExactResistanceValue) -> (i128, u128) {
    (value.numerator(), value.denominator())
}

#[test]
fn mixed_edits_change_an_unedited_parallel_face_and_reuse_preparation() {
    let old = parallel_circuit(&[1.0; 3]);
    let load = parallel_load(&[1; 3], &[3, -3, 0], 3);
    let prepared = old
        .prepare_resistance_patch(load, responses(&[2, 0], &[-1, -1]))
        .unwrap();
    let edits = [
        ResistanceEdit {
            face: 2,
            resistance_delta: -1,
            current: 2,
        },
        ResistanceEdit {
            face: 0,
            resistance_delta: 2,
            current: 4,
        },
    ];
    let witness = ResistancePatchWitness {
        edits: &edits,
        resistance_denominator: 2,
        current_denominator: 7,
    };
    let verified = prepared.verify(witness).unwrap();

    // The resistances in original face order are 2, 1, and 1/2 ohms.
    // Continuity sets the potential to 1/7 V and the currents to 4/7, -6/7, and 2/7 A.
    assert_eq!(
        [0, 1, 2].map(|f| counts(verified.current(f).unwrap())),
        [(24, 42), (-36, 42), (12, 42)],
    );
    assert_eq!(counts(verified.potential(0).unwrap()), (6, 42));
    assert_eq!(verified.current(3), Err(Rejection::OutputFace { face: 3 }));
    assert_eq!(
        verified.potential(1),
        Err(Rejection::OutputCell { cell: 1 })
    );

    let swapped_currents = [
        ResistanceEdit {
            current: edits[1].current,
            ..edits[0]
        },
        ResistanceEdit {
            current: edits[0].current,
            ..edits[1]
        },
    ];
    // The first equation is homogeneous, so halving both currents still passes it.
    let first_row_only = edits.map(|edit| ResistanceEdit {
        current: edit.current / 2,
        ..edit
    });
    for (candidate, error) in [
        (swapped_currents, Rejection::Coupling { slot: 0 }),
        ([edits[1], edits[0]], Rejection::EditFace { slot: 0 }),
        (first_row_only, Rejection::Coupling { slot: 1 }),
    ] {
        assert_eq!(
            prepared
                .verify(ResistancePatchWitness {
                    edits: &candidate,
                    ..witness
                })
                .unwrap_err(),
            error,
        );
    }

    let unchanged = [
        ResistanceEdit {
            resistance_delta: 0,
            current: 0,
            ..edits[0]
        },
        ResistanceEdit {
            resistance_delta: 0,
            current: 1,
            ..edits[1]
        },
    ];
    let replay = prepared
        .verify(ResistancePatchWitness {
            edits: &unchanged,
            resistance_denominator: 1,
            current_denominator: 1,
        })
        .unwrap();
    assert_eq!(
        [0, 1, 2].map(|f| counts(replay.current(f).unwrap())),
        [(3, 3), (-3, 3), (0, 3)],
    );
    assert_eq!(counts(replay.potential(0).unwrap()), (0, 3));
    assert_eq!(counts(verified.current(1).unwrap()), (-36, 42));
}

#[test]
fn interacting_decreases_reject_the_sum_of_independent_current_updates() {
    let old = parallel_circuit(&[1.0; 2]);
    let load = parallel_load(&[1; 2], &[2, -2], 2);
    let edits = [
        ResistanceEdit {
            face: 0,
            resistance_delta: -3,
            current: 4,
        },
        ResistanceEdit {
            face: 1,
            resistance_delta: -3,
            current: -4,
        },
    ];
    let witness = ResistancePatchWitness {
        edits: &edits,
        resistance_denominator: 4,
        current_denominator: 1,
    };
    for edit in edits {
        let face_ids = [edit.face];
        let solo = old
            .prepare_resistance_patch(load, responses(&face_ids, &[-1]))
            .unwrap();
        let solo_edits = [ResistanceEdit {
            current: 2 * edit.current,
            ..edit
        }];
        let verified = solo
            .verify(ResistancePatchWitness {
                edits: &solo_edits,
                current_denominator: 5,
                ..witness
            })
            .unwrap();
        assert_eq!(counts(verified.current(0).unwrap()), (64, 40));
        assert_eq!(counts(verified.current(1).unwrap()), (-64, 40));
    }

    // Each edit alone raises the current on face 0 from 1 to 8/5 A.
    // Adding both independent increases would predict 11/5 A.
    let independent = edits.map(|edit| ResistanceEdit {
        current: 11 * edit.current.signum(),
        ..edit
    });
    let combined = old
        .prepare_resistance_patch(load, responses(&[0, 1], &[-1, -1]))
        .unwrap();
    assert_eq!(
        combined
            .verify(ResistancePatchWitness {
                edits: &independent,
                current_denominator: 5,
                ..witness
            })
            .unwrap_err(),
        Rejection::Coupling { slot: 0 },
    );
    let verified = combined.verify(witness).unwrap();
    assert_eq!(
        [0, 1].map(|f| counts(verified.current(f).unwrap())),
        [(32, 8), (-32, 8)],
    );
    assert_eq!(counts(verified.potential(0).unwrap()), (0, 8));
}

#[test]
fn coupled_edits_on_a_multicell_cycle_use_the_off_diagonal_responses() {
    let old = circuit(
        2,
        1,
        vec![
            face(Node::Cell(0), Node::Cell(1), 1.0),
            face(Node::Cell(0), Node::Electrode(0), 1.0),
            face(Node::Cell(1), Node::Electrode(0), 1.0),
        ],
    );
    let load = ResistanceReplayLoad {
        conductance_fraction_bits: 0,
        conductance_numerators: &[1; 3],
        voltage_denominator: 3,
        base_potential: &[0; 2],
        electrode_potential: &[0],
        motional_voltage: &[3, -3, 3],
        port_inflow: &[0; 2],
    };
    let prepared = old
        .prepare_resistance_patch(load, responses(&[1, 0], &[-2, -1, -1, 1]))
        .unwrap();
    let edits = [
        ResistanceEdit {
            face: 1,
            resistance_delta: -1,
            current: -6,
        },
        ResistanceEdit {
            face: 0,
            resistance_delta: 2,
            current: 6,
        },
    ];
    let witness = ResistancePatchWitness {
        edits: &edits,
        resistance_denominator: 2,
        current_denominator: 7,
    };
    let verified = prepared.verify(witness).unwrap();

    // The 3 V cycle drive sees 7/2 ohms. The unedited face still carries the cycle current.
    assert_eq!(
        [0, 1, 2].map(|face| counts(verified.current(face).unwrap())),
        [(36, 42), (-36, 42), (36, 42)],
    );
    assert_eq!(
        [0, 1].map(|cell| counts(verified.potential(cell).unwrap())),
        [(24, 42), (-6, 42)],
    );

    // Standalone edits give -6/5 and 3/4 A. Their combined witness ignores both cross terms.
    let independent = [
        ResistanceEdit {
            current: -24,
            ..edits[0]
        },
        ResistanceEdit {
            current: 15,
            ..edits[1]
        },
    ];
    assert_eq!(
        prepared
            .verify(ResistancePatchWitness {
                edits: &independent,
                current_denominator: 20,
                ..witness
            })
            .unwrap_err(),
        Rejection::Coupling { slot: 0 },
    );
}

#[test]
fn original_face_ids_and_response_table_shape_are_checked() {
    let old = parallel_circuit(&[1.0; 3]);
    let load = parallel_load(&[1; 3], &[0; 3], 3);
    for (units, error) in [
        (
            responses(&[2, 3], &[-1; 2]),
            Rejection::UnitFace { slot: 1 },
        ),
        (
            responses(&[2, 2], &[-1; 2]),
            Rejection::DuplicateUnitFace { slot: 1 },
        ),
        (responses(&[2, 0], &[-1]), Rejection::UnitShape),
    ] {
        assert_eq!(
            old.prepare_resistance_patch(load, units).unwrap_err(),
            error
        );
    }
    let prepared = old
        .prepare_resistance_patch(load, responses(&[2], &[-1]))
        .unwrap();
    let edits = [ResistanceEdit {
        face: 2,
        resistance_delta: 0,
        current: 0,
    }];
    let witness = ResistancePatchWitness {
        edits: &edits,
        resistance_denominator: 1,
        current_denominator: 1,
    };
    assert_eq!(
        prepared
            .verify(ResistancePatchWitness {
                edits: &[],
                ..witness
            })
            .unwrap_err(),
        Rejection::WitnessShape,
    );
    assert_eq!(
        prepared
            .verify(ResistancePatchWitness {
                current_denominator: 0,
                ..witness
            })
            .unwrap_err(),
        Rejection::WitnessScale,
    );
}

#[test]
fn conductance_words_bind_the_original_binary64_bits() {
    let old = parallel_circuit(&[1.0, 0.5]);
    let load = ResistanceReplayLoad {
        conductance_fraction_bits: 1,
        ..parallel_load(&[2, 1], &[0; 2], 1)
    };
    let no_units = responses(&[], &[]);
    old.prepare_resistance_patch(load, no_units).unwrap();
    old.prepare_resistance_patch(
        ResistanceReplayLoad {
            conductance_fraction_bits: 2,
            conductance_numerators: &[4, 2],
            ..load
        },
        no_units,
    )
    .unwrap();

    let neighboring_word = parallel_circuit(&[1.0, 0.5_f64.next_up()]);
    assert_eq!(
        neighboring_word
            .prepare_resistance_patch(load, no_units)
            .unwrap_err(),
        Rejection::Conductance { face: 1 },
    );
    for (load, error) in [
        (
            ResistanceReplayLoad {
                conductance_numerators: &[2, 0],
                ..load
            },
            Rejection::Conductance { face: 1 },
        ),
        (
            ResistanceReplayLoad {
                conductance_numerators: &[2],
                ..load
            },
            Rejection::LoadShape,
        ),
        (
            ResistanceReplayLoad {
                voltage_denominator: 0,
                ..load
            },
            Rejection::LoadScale,
        ),
        (
            ResistanceReplayLoad {
                conductance_fraction_bits: 32,
                ..load
            },
            Rejection::LoadScale,
        ),
    ] {
        assert_eq!(
            old.prepare_resistance_patch(load, no_units).unwrap_err(),
            error
        );
    }
}

#[test]
fn reversing_an_original_face_invalidates_its_stale_unit_response() {
    let old = parallel_circuit(&[1.0]);
    let reversed = circuit(1, 1, vec![face(Node::Electrode(0), Node::Cell(0), 1.0)]);
    let load = parallel_load(&[1], &[0], 1);
    let stale = responses(&[0], &[-1]);
    old.prepare_resistance_patch(load, stale).unwrap();
    assert_eq!(
        reversed.prepare_resistance_patch(load, stale).unwrap_err(),
        Rejection::UnitRow { slot: 0, cell: 0 },
    );
    reversed
        .prepare_resistance_patch(load, responses(&[0], &[1]))
        .unwrap();
}

#[test]
fn dyadic_port_replay_uses_the_original_electrode_to_cell_sign() {
    let old = circuit(
        2,
        1,
        vec![
            face(Node::Electrode(0), Node::Cell(0), 0.5),
            face(Node::Cell(1), Node::Electrode(0), 1.0),
        ],
    );
    let load = ResistanceReplayLoad {
        conductance_fraction_bits: 1,
        conductance_numerators: &[1, 2],
        voltage_denominator: 2,
        base_potential: &[5, 3],
        electrode_potential: &[2],
        motional_voltage: &[-1, 0],
        port_inflow: &[4, 2],
    };
    let ids = &[1, 0];
    let units = responses(ids, &[0, -2, 2, 0]);
    let prepared = old.prepare_resistance_patch(load, units).unwrap();
    let verified = prepared
        .verify(ResistancePatchWitness {
            edits: &[
                ResistanceEdit {
                    face: 1,
                    resistance_delta: 3,
                    current: 1,
                },
                ResistanceEdit {
                    face: 0,
                    resistance_delta: -1,
                    current: -2,
                },
            ],
            resistance_denominator: 3,
            current_denominator: 2,
        })
        .unwrap();
    assert_eq!(
        [0, 1].map(|f| counts(verified.current(f).unwrap())),
        [(-24, 24), (12, 24)],
    );
    assert_eq!(
        [0, 1].map(|cell| counts(verified.potential(cell).unwrap())),
        [(26, 12), (24, 12)],
    );
    assert_eq!(
        old.prepare_resistance_patch(load, responses(ids, &[0, 2, -2, 0]))
            .unwrap_err(),
        Rejection::UnitRow { slot: 0, cell: 1 },
    );
    assert_eq!(
        old.prepare_resistance_patch(
            ResistanceReplayLoad {
                port_inflow: &[-4, 2],
                ..load
            },
            units,
        )
        .unwrap_err(),
        Rejection::BaseRow { cell: 0 },
    );
}

#[test]
fn floating_gauge_shifts_preserve_current_and_isolated_ports_still_balance() {
    let old = circuit(3, 0, vec![face(Node::Cell(0), Node::Cell(1), 1.0)]);
    let load = ResistanceReplayLoad {
        conductance_fraction_bits: 0,
        conductance_numerators: &[1],
        voltage_denominator: 1,
        base_potential: &[1, 0, 8],
        electrode_potential: &[],
        motional_voltage: &[0],
        port_inflow: &[1, -1, 0],
    };
    let witness = ResistancePatchWitness {
        edits: &[ResistanceEdit {
            face: 0,
            resistance_delta: 1,
            current: 1,
        }],
        resistance_denominator: 1,
        current_denominator: 1,
    };
    for (base, deltas, edited_potentials) in [
        (&[1, 0, 8], &[3, 4, -2], [-2, -4, 10]),
        (&[8, 7, -3], &[-1, 0, 0], [9, 7, -3]),
    ] {
        let prepared = old
            .prepare_resistance_patch(
                ResistanceReplayLoad {
                    base_potential: base,
                    ..load
                },
                responses(&[0], deltas),
            )
            .unwrap();
        let verified = prepared.verify(witness).unwrap();
        assert_eq!(counts(verified.current(0).unwrap()), (1, 1));
        assert_eq!(
            [0, 1, 2].map(|cell| counts(verified.potential(cell).unwrap())),
            edited_potentials.map(|potential| (potential, 1)),
        );
    }

    assert_eq!(
        old.prepare_resistance_patch(
            ResistanceReplayLoad {
                port_inflow: &[1, -1, 1],
                ..load
            },
            responses(&[], &[]),
        )
        .unwrap_err(),
        Rejection::BaseRow { cell: 2 },
    );
}

#[test]
fn zero_current_does_not_excuse_a_nonpositive_resistance() {
    let old = parallel_circuit(&[1.0]);
    let load = parallel_load(&[1], &[0], 1);
    let prepared = old
        .prepare_resistance_patch(load, responses(&[0], &[-1]))
        .unwrap();
    for resistance_delta in [-1, -2] {
        assert_eq!(
            prepared
                .verify(ResistancePatchWitness {
                    edits: &[ResistanceEdit {
                        face: 0,
                        resistance_delta,
                        current: 0
                    }],
                    resistance_denominator: 1,
                    current_denominator: 1,
                })
                .unwrap_err(),
            Rejection::NonpositiveResistance { slot: 0 },
        );
    }
}

#[test]
fn sixty_four_mutually_coupled_responses_stay_exact_at_wide_scales() {
    const SLOTS: usize = 64;
    const V: u32 = u32::MAX - 511;
    const D: u32 = 1 << 31;
    const X: u32 = V;
    const DRIVE: i32 = 255 * (V / 512) as i32;
    let old = parallel_circuit(&[1.0 / 256.0; SLOTS]);
    let face_ids: [_; SLOTS] = std::array::from_fn(|slot| SLOTS - 1 - slot);
    let potential_deltas = [-((V / SLOTS as u32) as i32); SLOTS];
    let drive_words: [_; SLOTS] =
        std::array::from_fn(|f| if f.is_multiple_of(2) { DRIVE } else { -DRIVE });
    let load = ResistanceReplayLoad {
        conductance_fraction_bits: 31,
        ..parallel_load(&[1 << 23; SLOTS], &drive_words, V)
    };
    let prepared = old
        .prepare_resistance_patch(load, responses(&face_ids, &potential_deltas))
        .unwrap();

    // Each edit decreases 256 to 255 ohms, so alternating +/-255/512 V
    // drives give alternating +/-1/512 A while the cell potential stays zero.
    let edits = face_ids.map(|face| ResistanceEdit {
        face,
        resistance_delta: i32::MIN,
        current: drive_words[face].signum() * (X / 512) as i32,
    });
    let witness = ResistancePatchWitness {
        edits: &edits,
        resistance_denominator: D,
        current_denominator: X,
    };
    let verified = prepared.verify(witness).unwrap();
    let potential_denominator = u128::from(V) * u128::from(D) * u128::from(X);
    let current_denominator = (1_u128 << 31) * potential_denominator;
    let numerator = i128::try_from(current_denominator / 512).unwrap();
    for (face, drive) in drive_words.into_iter().enumerate() {
        assert_eq!(
            counts(verified.current(face).unwrap()),
            (i128::from(drive.signum()) * numerator, current_denominator),
        );
    }
    assert_eq!(
        counts(verified.potential(0).unwrap()),
        (0, potential_denominator)
    );

    let saturated = edits.map(|edit| ResistanceEdit {
        resistance_delta: i32::MAX,
        current: i32::MIN,
        ..edit
    });
    assert_eq!(
        prepared
            .verify(ResistancePatchWitness {
                edits: &saturated,
                resistance_denominator: u32::MAX,
                current_denominator: u32::MAX,
            })
            .unwrap_err(),
        Rejection::Coupling { slot: 0 },
    );
    assert_eq!(
        old.prepare_resistance_patch(load, responses(&[0; SLOTS + 1], &[0; SLOTS + 1]))
            .unwrap_err(),
        Rejection::UnitCount,
    );
}
