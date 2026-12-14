use navier_tunnel::{
    Domain, EdgeJunctionContact, EdgeJunctionError, Face, FirstGateCell, FirstGateEpisode,
    FirstGateField, Grid, LOCAL_VELOCITY_SCALE, TransferFailure, TransferHold, TransferTraceCell,
    VelocityComponent, certify_edge_junction,
};

fn traces<const N: usize>(cells: [[usize; 3]; N]) -> [TransferTraceCell<'static>; N] {
    cells.map(|cell| TransferTraceCell {
        cell,
        witness: FirstGateCell {
            radii: [0; 3],
            impedances: [None; 3],
        },
    })
}

fn open_outlet_field(cell_size_m: f64) -> (Domain, [i64; 16]) {
    let grid = Grid::new([0.0; 3], [4, 2, 2], cell_size_m).unwrap();
    let mut solid = vec![false; grid.cell_count()];
    solid[grid.index([2, 0, 0]).unwrap()] = true;
    solid[grid.index([2, 1, 1]).unwrap()] = true;
    let domain = Domain::new(grid, solid).unwrap();
    // One fully open outlet layer beyond the two solid cells. These exact
    // correction numerators over 12 solve the grounded native graph.
    let layers = [
        [-29, -28, -28, -29],
        [-31, -26, -26, -31],
        [0, -14, -14, 0],
        [2, -2, -2, 2],
    ];
    let words =
        core::array::from_fn(|i| layers[i % 4][i / 4] * (i64::from(LOCAL_VELOCITY_SCALE) / 12));
    (domain, words)
}

#[test]
fn two_outgoing_cells_in_an_exact_tunnel_with_positive_width_bounds() {
    let (domain, words) = open_outlet_field(1.0);
    let primal = domain
        .prepare_local_velocity()
        .unwrap()
        .prepare_primal(&words)
        .unwrap();
    let cells = traces([[1, 0, 0], [1, 0, 1], [1, 1, 0], [1, 1, 1]]);
    let field = FirstGateField {
        domain: &domain,
        primal: &primal,
        cells: &cells,
    };
    let episode = FirstGateEpisode {
        start_m: [9.0 / 8.0, 3.0 / 4.0, 3.0 / 4.0],
        finish_x_m: 7.0 / 4.0,
        horizon_s: 1.0,
        inlet_speed_m_s: 1.0,
        corridor_m: [[17.0 / 16.0, 15.0 / 8.0], [0.5, 1.5], [0.5, 1.5]],
        holds: &[TransferHold {
            until_s: 1.0,
            lateral_velocity_m_s: 0.0,
        }],
    };
    // At t = (12/5) log(4/3), the exact contact is (193/128, 1, 1).
    // These dyadic brackets contain that exact point and the Lean time bounds.
    let contact = EdgeJunctionContact {
        lower_cell: [1, 0, 0],
        along: VelocityComponent::X,
        along_m: [385.0 / 256.0, 387.0 / 256.0],
        time_s: [1.0 / 2.0, 7.0 / 8.0],
    };
    let checked = certify_edge_junction(episode, field, contact).unwrap();
    assert_eq!(checked.contact_m(), [contact.along_m, [1.0; 2], [1.0; 2]]);
    assert_eq!(checked.time_s(), contact.time_s);
    assert_eq!(checked.outgoing_hold(), 0);
    assert!(checked.axial_speed_lower_m_s() > 0.4);
    assert_eq!(
        checked.sectors().map(|sector| sector.cell),
        [[1, 0, 0], [1, 1, 0], [1, 0, 1], [1, 1, 1],]
    );
    assert_eq!(
        checked.sectors().map(|sector| sector.enters),
        [false, true, true, false]
    );
    let [y_south, y_north, z_west, z_east] = *checked.normals();
    for (normal, lower_cell, upper_cell, face, rate) in [
        (y_south, [1, 0, 0], [1, 1, 0], Face::YMax, 5.0 / 12.0),
        (y_north, [1, 0, 1], [1, 1, 1], Face::YMax, -5.0 / 12.0),
        (z_west, [1, 0, 0], [1, 0, 1], Face::ZMax, 5.0 / 12.0),
        (z_east, [1, 1, 0], [1, 1, 1], Face::ZMax, -5.0 / 12.0),
    ] {
        assert_eq!(
            (normal.lower_cell, normal.upper_cell, normal.positive_face),
            (lower_cell, upper_cell, face)
        );
        let [lower, upper] = normal.rate_m_s;
        assert!(lower < upper && lower <= rate && rate <= upper);
    }

    let incomplete = FirstGateField {
        cells: &cells[..3],
        ..field
    };
    assert_eq!(
        certify_edge_junction(episode, incomplete, contact),
        Err(EdgeJunctionError::Evidence(TransferFailure::MissingTrace {
            cell: [1, 1, 1]
        }))
    );
    assert_eq!(
        certify_edge_junction(
            episode,
            field,
            EdgeJunctionContact {
                lower_cell: [2, 0, 0],
                ..contact
            },
        ),
        Err(EdgeJunctionError::InactiveSector { cell: [2, 0, 0] })
    );
}

#[test]
fn y_parallel_edge_uses_x_z_normals_under_either_tangential_command() {
    let (domain, words) = open_outlet_field(45.0);
    let primal = domain
        .prepare_local_velocity()
        .unwrap()
        .prepare_primal(&words)
        .unwrap();
    let cells = traces([[0, 0, 0], [0, 0, 1], [1, 0, 0], [1, 0, 1]]);
    let field = FirstGateField {
        domain: &domain,
        primal: &primal,
        cells: &cells,
    };
    // In cell units, x'=1-x/6 and z'=z/12 at the incoming trace.
    // The start (14/45, 1/2, 15/16) reaches x=z=1 at t=12 log(16/15).
    // The two commands give contact Y coordinates 24 +/- 4/5 metres.
    let contact = EdgeJunctionContact {
        lower_cell: [0; 3],
        along: VelocityComponent::Y,
        along_m: [23.0, 25.0],
        time_s: [3.0 / 4.0, 13.0 / 16.0],
    };
    let run = |field, command| {
        certify_edge_junction(
            FirstGateEpisode {
                start_m: [14.0, 22.5, 675.0 / 16.0],
                finish_x_m: 70.0,
                horizon_s: 1.0,
                inlet_speed_m_s: 45.0,
                corridor_m: [[12.0, 80.0], [20.0, 30.0], [40.0, 55.0]],
                holds: &[TransferHold {
                    until_s: 1.0,
                    lateral_velocity_m_s: command,
                }],
            },
            field,
            contact,
        )
    };
    let forward = run(field, 1.0).unwrap();
    let reverse = run(field, -1.0).unwrap();
    assert_eq!(forward.contact_m(), [[45.0; 2], contact.along_m, [45.0; 2]]);
    assert_eq!(forward.sectors(), reverse.sectors());
    assert_eq!(forward.normals(), reverse.normals());
    assert_eq!(
        forward.sectors().map(|sector| (sector.cell, sector.enters)),
        [
            ([0, 0, 0], false),
            ([1, 0, 0], false),
            ([0, 0, 1], false),
            ([1, 0, 1], true),
        ]
    );
    let expected = [
        ([0, 0, 0], [1, 0, 0], Face::XMax, 37.5),
        ([0, 0, 1], [1, 0, 1], Face::XMax, 52.5),
        ([0, 0, 0], [0, 0, 1], Face::ZMax, 3.75),
        ([1, 0, 0], [1, 0, 1], Face::ZMax, 18.75),
    ];
    for (normal, (low, high, face, rate)) in forward.normals().iter().zip(expected) {
        assert_eq!(
            (normal.lower_cell, normal.upper_cell, normal.positive_face),
            (low, high, face)
        );
        let [lower, upper] = normal.rate_m_s;
        assert!(0.0 < lower && lower <= rate && rate <= upper);
    }

    let duplicate = [cells[0], cells[1], cells[2], cells[2], cells[3]];
    assert_eq!(
        run(
            FirstGateField {
                cells: &duplicate,
                ..field
            },
            1.0
        ),
        Err(EdgeJunctionError::Evidence(
            TransferFailure::InvalidTraceInventory
        ))
    );
}

#[test]
fn exact_tick_selects_the_outgoing_hold_and_weak_signs_refuse() {
    let grid = Grid::new([0.0; 3], [2, 2, 1], 1.0).unwrap();
    let domain = Domain::new(grid, vec![false; grid.cell_count()]).unwrap();
    let words = [0; 4];
    let primal = domain
        .prepare_local_velocity()
        .unwrap()
        .prepare_primal(&words)
        .unwrap();
    let cells = traces([[0, 0, 0], [0, 1, 0], [1, 0, 0], [1, 1, 0]]);
    let field = FirstGateField {
        domain: &domain,
        primal: &primal,
        cells: &cells,
    };
    // The old command and uniform axial flow reach (1, 1, 1/2) at the tick.
    let holds = [
        TransferHold {
            until_s: 0.5,
            lateral_velocity_m_s: 1.0,
        },
        TransferHold {
            until_s: 1.0,
            lateral_velocity_m_s: -1.0,
        },
    ];
    let episode = FirstGateEpisode {
        start_m: [0.5; 3],
        finish_x_m: 1.5,
        horizon_s: 1.0,
        inlet_speed_m_s: 1.0,
        corridor_m: [[0.25, 1.75], [0.25, 1.75], [0.25, 0.75]],
        holds: &holds,
    };
    let contact = EdgeJunctionContact {
        lower_cell: [0; 3],
        along: VelocityComponent::Z,
        along_m: [0.5; 2],
        time_s: [0.5; 2],
    };
    let checked = certify_edge_junction(episode, field, contact).unwrap();
    assert_eq!(checked.outgoing_hold(), 1);
    assert_eq!(
        checked.sectors().map(|sector| sector.enters),
        [false, true, false, false]
    );
    assert_eq!(checked.sectors()[1].cell, [1, 0, 0]);

    let uncertain = EdgeJunctionContact {
        time_s: [0.49, 0.5],
        ..contact
    };
    assert_eq!(
        certify_edge_junction(episode, field, uncertain),
        Err(EdgeJunctionError::UnresolvedClock)
    );
    let terminal = FirstGateEpisode {
        finish_x_m: 1.0,
        ..episode
    };
    assert_eq!(
        certify_edge_junction(terminal, field, contact),
        Err(EdgeJunctionError::InvalidContact)
    );
    let corner_or_wall = EdgeJunctionContact {
        along_m: [0.5, 1.0],
        ..contact
    };
    assert_eq!(
        certify_edge_junction(episode, field, corner_or_wall),
        Err(EdgeJunctionError::InvalidContact)
    );

    let zero = [
        holds[0],
        TransferHold {
            lateral_velocity_m_s: 0.0,
            ..holds[1]
        },
    ];
    let stationary = FirstGateEpisode {
        holds: &zero,
        ..episode
    };
    assert_eq!(
        certify_edge_junction(stationary, field, contact),
        Err(EdgeJunctionError::UnresolvedNormals {
            rate_bounds_m_s: [[1.0; 2], [1.0; 2], [0.0; 2], [0.0; 2]]
        }),
    );

    // A nonzero primal residual leaves genuine uncertainty about the same face.
    let perturbed = [1, 0, 0, 0];
    let uncertain_primal = domain
        .prepare_local_velocity()
        .unwrap()
        .prepare_primal(&perturbed)
        .unwrap();
    let widened = cells.map(|mut trace| {
        trace.witness.radii = [16; 3];
        trace
    });
    let uncertain_field = FirstGateField {
        cells: &widened,
        primal: &uncertain_primal,
        ..field
    };
    let Err(EdgeJunctionError::UnresolvedNormals { rate_bounds_m_s }) =
        certify_edge_junction(stationary, uncertain_field, contact)
    else {
        panic!("the lateral normal intervals should straddle zero");
    };
    for [lower, upper] in &rate_bounds_m_s[2..] {
        assert!(*lower < 0.0 && 0.0 < *upper);
    }
}
