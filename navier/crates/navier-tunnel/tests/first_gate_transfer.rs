use navier_tunnel::Face::{XMax, YMax, YMin};
use navier_tunnel::TransferGuard::{Finish, FluidFace, Hold};
use navier_tunnel::{
    Domain, Face, FirstGateCell, FirstGateEpisode, FirstGateField, FirstGateTransfer,
    FirstGateTransferError, Flow, GateDecision, GateFinishBounds, Grid, LOCAL_VELOCITY_SCALE,
    SolverOptions, TransferFailure, TransferGuard, TransferHold, TransferPath, TransferSide,
    TransferTraceCell, certify_first_gate_transfer, solve,
};

const D: f64 = 1.0 / 1024.0;
const SIGMA: f64 = 1.0 / 1024.0;
const BASE_RADIUS: u32 = 512;
const BROAD: [f64; 2] = [59.0 * D / 16.0, 65.0 * D / 16.0];
const NARROW: [f64; 2] = [31.0 * D / 8.0, 33.0 * D / 8.0];
const HOLDS: [TransferHold; 4] = [
    TransferHold {
        until_s: 3.0 * SIGMA,
        lateral_velocity_m_s: 3.0 / 8.0,
    },
    TransferHold {
        until_s: 6.0 * SIGMA,
        lateral_velocity_m_s: 1.0 / 4.0,
    },
    TransferHold {
        until_s: 9.0 * SIGMA,
        lateral_velocity_m_s: -1.0 / 8.0,
    },
    TransferHold {
        until_s: 12.0 * SIGMA,
        lateral_velocity_m_s: 1.0 / 8.0,
    },
];
const EPISODE: FirstGateEpisode<'static> = FirstGateEpisode {
    start_m: [1.5 * D, 2.25 * D, 1.5 * D],
    finish_x_m: 22.5 * D,
    horizon_s: 12.0 * SIGMA,
    inlet_speed_m_s: 2.0,
    corridor_m: [[D, 23.0 * D], [2.0 * D, 4.5 * D], [D, 2.0 * D]],
    holds: &HOLDS,
};

type OracleArc = ([usize; 3], usize, TransferGuard, [f64; 2]);

// Outward decimal brackets from the independent rational graph and directed
// trajectory oracle.
// The oracle's time, lateral position and effort are in units of sigma, d and d.
#[rustfmt::skip]
const COARSE_ARCS: [OracleArc; 11] = [
    ([0, 0, 0], 0, FluidFace(XMax), [1.223871389336, 1.223871389337]),
    ([1, 0, 0], 0, Hold, [3.0, 3.0]),
    ([1, 0, 0], 1, FluidFace(XMax), [3.096099729941, 3.096099729942]),
    ([2, 0, 0], 1, FluidFace(XMax), [4.903741858863, 4.903741858864]),
    ([3, 0, 0], 1, FluidFace(YMax), [5.770024026751, 5.770024026752]),
    ([3, 1, 0], 1, Hold, [6.0, 6.0]),
    ([3, 1, 0], 2, FluidFace(XMax), [6.782283655114, 6.782283655115]),
    ([4, 1, 0], 2, FluidFace(YMin), [7.102514715933, 7.102514715934]),
    ([4, 0, 0], 2, FluidFace(XMax), [8.748792745867, 8.748792745868]),
    ([5, 0, 0], 2, Hold, [9.0, 9.0]),
    ([5, 0, 0], 3, Finish, [9.989941001197, 9.989941001198]),
];

#[rustfmt::skip]
const FINE_ARCS: [OracleArc; 12] = [
    ([0, 0, 0], 0, FluidFace(XMax), [0.732306337564, 0.732306337565]),
    ([1, 0, 0], 0, FluidFace(XMax), [2.134396533567, 2.134396533568]),
    ([2, 0, 0], 0, FluidFace(YMax), [2.447281375761, 2.447281375762]),
    ([2, 1, 0], 0, Hold, [3.0, 3.0]),
    ([2, 1, 0], 1, FluidFace(XMax), [3.369771991769, 3.369771991770]),
    ([3, 1, 0], 1, FluidFace(XMax), [4.471573724782, 4.471573724783]),
    ([4, 1, 0], 1, FluidFace(XMax), [5.715872814466, 5.715872814467]),
    ([5, 1, 0], 1, Hold, [6.0, 6.0]),
    ([5, 1, 0], 2, FluidFace(XMax), [7.163591560721, 7.163591560722]),
    ([6, 1, 0], 2, FluidFace(XMax), [8.654265073828, 8.654265073829]),
    ([7, 1, 0], 2, Hold, [9.0, 9.0]),
    ([7, 1, 0], 3, Finish, [9.403092635392, 9.403092635393]),
];

fn obstacle_flow(step: usize) -> Flow {
    let dimensions = [24, 12, 12].map(|extent| extent / step);
    let grid = Grid::new([0.0; 3], dimensions, step as f64 * D).unwrap();
    let obstacle = [[9, 11], [5, 7], [5, 7]];
    let [nx, ny, nz] = dimensions;
    let mut solid = Vec::with_capacity(grid.cell_count());
    for z in 0..nz {
        for y in 0..ny {
            for x in 0..nx {
                let overlaps =
                    [x, y, z]
                        .into_iter()
                        .zip(obstacle)
                        .all(|(index, [lower, upper])| {
                            index * step < upper && lower < (index + 1) * step
                        });
                solid.push(overlaps);
            }
        }
    }
    solve(
        Domain::new(grid, solid).unwrap(),
        2.0,
        SolverOptions::default(),
    )
    .unwrap()
}

fn traces([nx, ny, nz]: [usize; 3], radius: u32) -> Vec<TransferTraceCell<'static>> {
    let witness = FirstGateCell {
        radii: [radius; 3],
        impedances: [None; 3],
    };
    let mut cells = Vec::new();
    for x in 0..nx {
        for y in 0..ny {
            for z in 0..nz {
                cells.push(TransferTraceCell {
                    cell: [x, y, z],
                    witness,
                });
            }
        }
    }
    cells
}

fn encloses(actual: [f64; 2], oracle: [f64; 2], unit: f64) {
    assert!(
        actual[0] <= oracle[0] * unit && oracle[1] * unit <= actual[1],
        "actual {:?} in oracle units must enclose {oracle:?}",
        actual.map(|endpoint| endpoint / unit),
    );
}

fn check_arcs(path: &TransferPath, oracle: &[OracleArc], step: f64, clock_x: [[f64; 2]; 3]) {
    assert_eq!(path.panels.len(), oracle.len());
    assert_eq!(path.work.attempted_panels, oracle.len());
    assert_eq!(path.work.accepted_panels, oracle.len());
    assert_eq!(path.work.max_pending_alternatives, 1);
    for (panel, &(cell, hold, guard, time)) in path.panels.iter().zip(oracle) {
        assert_eq!(
            (panel.cell, panel.hold, panel.first.guard),
            (cell, hold, guard)
        );
        encloses(panel.end_time_s, time, SIGMA);
        assert!(panel.axial_speed_lower_m_s > 1.99);
        for (swept, corridor) in panel.swept_m.into_iter().zip(EPISODE.corridor_m) {
            assert!(corridor[0] < swept[0] && swept[1] < corridor[1]);
        }
        for other in &panel.competitors {
            assert!(panel.first.duration_s[1] < other.duration_s[0]);
        }
        match guard {
            Hold => {
                assert_eq!(panel.end_time_s, [HOLDS[hold].until_s; 2]);
                encloses(panel.swept_m[0], clock_x[hold], D);
            }
            FluidFace(Face::YMax) => assert_eq!(panel.swept_m[1][1], (cell[1] + 1) as f64 * step),
            FluidFace(Face::YMin) => assert_eq!(panel.swept_m[1][0], cell[1] as f64 * step),
            _ => {}
        }
    }
}

fn check_finish(receipt: &FirstGateTransfer) {
    let coarse = receipt.coarse().finish;
    let fine = receipt.fine().finish;
    let signed = receipt.fine_minus_coarse();
    encloses(coarse.time_s, [9.989941001197, 9.989941001198], SIGMA);
    encloses(fine.time_s, [9.403092635392, 9.403092635393], SIGMA);
    encloses(coarse.y_m, [3.931695648501, 3.931695648502], D);
    encloses(fine.y_m, [3.746768195996, 3.746768195997], D);
    encloses(coarse.effort_m, [2.373742625149, 2.373742625150], D);
    encloses(fine.effort_m, [2.300386579424, 2.300386579425], D);
    assert!(fine.time_s[1] < coarse.time_s[0]);
    encloses(signed.time_s, [-0.586848365806, -0.586848365805], SIGMA);
    encloses(signed.y_m, [-0.184927452506, -0.184927452505], D);
    encloses(signed.effort_m, [-0.073356045726, -0.073356045725], D);
    assert!(signed.time_s[1] < 0.0 && signed.y_m[1] < 0.0 && signed.effort_m[1] < 0.0);
    assert!(coarse.time_s[1] < EPISODE.horizon_s);
}

#[test]
fn obstacle_transfer_checks_both_native_itineraries_and_reuses_one_receipt() {
    use GateDecision::{Hit, MissBelow, Unresolved};

    let coarse = obstacle_flow(4);
    let fine = obstacle_flow(3);
    let coarse_words = coarse.quantized_correction().unwrap();
    let fine_words = fine.quantized_correction().unwrap();
    assert!(coarse_words.iter().any(|&word| word != 0));
    assert!(fine_words.iter().any(|&word| word != 0));
    let coarse_primal = coarse
        .domain()
        .prepare_local_velocity()
        .unwrap()
        .prepare_primal(&coarse_words)
        .unwrap();
    let fine_primal = fine
        .domain()
        .prepare_local_velocity()
        .unwrap()
        .prepare_primal(&fine_words)
        .unwrap();
    let coarse_cells = traces([6, 2, 1], BASE_RADIUS);
    let coarse_field = FirstGateField {
        domain: coarse.domain(),
        primal: &coarse_primal,
        cells: &coarse_cells,
    };
    let fine_cells = traces([8, 2, 1], BASE_RADIUS);
    let fine_field = FirstGateField {
        domain: fine.domain(),
        primal: &fine_primal,
        cells: &fine_cells,
    };
    for padding in [0, LOCAL_VELOCITY_SCALE >> 12] {
        let cells = traces([8, 2, 1], BASE_RADIUS + padding);
        let receipt = certify_first_gate_transfer(
            EPISODE,
            coarse_field,
            FirstGateField {
                cells: &cells,
                ..fine_field
            },
        )
        .unwrap();
        check_arcs(
            receipt.coarse(),
            &COARSE_ARCS,
            4.0 * D,
            [
                [7.787758093226, 7.787758093227],
                [14.379781835620, 14.379781835621],
                [20.506607751079, 20.506607751080],
            ],
        );
        check_arcs(
            receipt.fine(),
            &FINE_ARCS,
            3.0 * D,
            [
                [8.029421608304, 8.029421608305],
                [15.600562031274, 15.600562031275],
                [21.692669045208, 21.692669045209],
            ],
        );
        check_finish(&receipt);
        assert_eq!(receipt.classify(BROAD), Some([Hit, Hit]));
        assert_eq!(receipt.classify(NARROW), Some([Hit, MissBelow]));
    }

    let moderate = traces([8, 2, 1], BASE_RADIUS + (LOCAL_VELOCITY_SCALE >> 9));
    let receipt = certify_first_gate_transfer(
        EPISODE,
        coarse_field,
        FirstGateField {
            cells: &moderate,
            ..fine_field
        },
    )
    .unwrap();
    check_finish(&receipt);
    assert_eq!(receipt.classify(BROAD), Some([Hit, Unresolved]));
    assert_eq!(receipt.classify(NARROW), Some([Hit, MissBelow]));

    let wide = traces([8, 2, 1], BASE_RADIUS + (LOCAL_VELOCITY_SCALE >> 6));
    let failure = certify_first_gate_transfer(
        EPISODE,
        coarse_field,
        FirstGateField {
            cells: &wide,
            ..fine_field
        },
    )
    .unwrap_err();
    let FirstGateTransferError::Path {
        side: TransferSide::Fine,
        cell: [1, 0, 0],
        hold: 0,
        reason: TransferFailure::AmbiguousGuard { first, other },
        work,
    } = failure
    else {
        panic!("expected fine X/Y ordering refusal, got {failure:?}")
    };
    assert_eq!(
        [first.guard, other.guard],
        [FluidFace(XMax), FluidFace(YMax)]
    );
    assert!(first.duration_s[1] >= other.duration_s[0]);
    assert!(other.duration_s[1] >= first.duration_s[0]);
    assert_eq!((work.attempted_panels, work.accepted_panels), (2, 1));
    assert!(work.max_pending_alternatives <= 64);

    let mut cells = fine_cells.clone();
    cells.retain(|trace| trace.cell != [2, 1, 0]);
    let failure = certify_first_gate_transfer(
        EPISODE,
        coarse_field,
        FirstGateField {
            cells: &cells,
            ..fine_field
        },
    )
    .unwrap_err();
    assert!(
        matches!(
            failure,
            FirstGateTransferError::Path {
                side: TransferSide::Fine,
                cell: [2, 0, 0],
                hold: 0,
                reason: TransferFailure::MissingTrace { cell: [2, 1, 0] },
                ..
            }
        ),
        "{failure:?}"
    );

    let foreign = obstacle_flow(4);
    let failure = certify_first_gate_transfer(
        EPISODE,
        FirstGateField {
            domain: foreign.domain(),
            ..coarse_field
        },
        fine_field,
    )
    .unwrap_err();
    assert!(
        matches!(
            failure,
            FirstGateTransferError::Path {
                side: TransferSide::Coarse,
                reason: TransferFailure::PrimalDomainMismatch,
                ..
            }
        ),
        "{failure:?}"
    );
}

#[test]
fn signed_effort_accounts_for_a_switch_between_finishes() {
    let flows = [obstacle_flow(4), obstacle_flow(3)];
    let words = flows
        .each_ref()
        .map(|flow| flow.quantized_correction().unwrap());
    let [coarse_primal, fine_primal] = std::array::from_fn(|i| {
        flows[i]
            .domain()
            .prepare_local_velocity()
            .unwrap()
            .prepare_primal(&words[i])
            .unwrap()
    });
    let [coarse_cells, fine_cells] = [6, 8].map(|nx| traces([nx, 2, 1], BASE_RADIUS));
    let switch = 9.625;
    let holds = [
        HOLDS[0],
        HOLDS[1],
        HOLDS[2],
        TransferHold {
            until_s: switch * SIGMA,
            ..HOLDS[3]
        },
        TransferHold {
            lateral_velocity_m_s: -0.25,
            ..HOLDS[3]
        },
    ];
    let receipt = certify_first_gate_transfer(
        FirstGateEpisode {
            holds: &holds,
            ..EPISODE
        },
        FirstGateField {
            domain: flows[0].domain(),
            primal: &coarse_primal,
            cells: &coarse_cells,
        },
        FirstGateField {
            domain: flows[1].domain(),
            primal: &fine_primal,
            cells: &fine_cells,
        },
    )
    .unwrap();
    let [coarse_switch, coarse_finish] = receipt.coarse().panels.last_chunk::<2>().unwrap();
    let fine_finish = receipt.fine().panels.last().unwrap();
    assert_eq!(
        (
            coarse_switch.cell,
            coarse_switch.hold,
            coarse_switch.first.guard
        ),
        ([5, 0, 0], 3, Hold)
    );
    assert_eq!(
        (
            coarse_finish.cell,
            coarse_finish.hold,
            coarse_finish.first.guard
        ),
        ([5, 0, 0], 4, Finish)
    );
    assert_eq!(
        (fine_finish.cell, fine_finish.hold, fine_finish.first.guard),
        ([7, 1, 0], 3, Finish)
    );
    assert_eq!(coarse_switch.end_time_s, [switch * SIGMA; 2]);
    assert!(fine_finish.end_time_s[1] < switch * SIGMA);
    assert!(switch * SIGMA < coarse_finish.end_time_s[0]);

    // The coarse path stays in its final voxel through the switch, so the
    // changed Y command leaves its axial evolution and oracle finish time intact.
    let coarse_time = COARSE_ARCS.last().unwrap().3;
    let fine_time = FINE_ARCS.last().unwrap().3;
    encloses(coarse_finish.end_time_s, coarse_time, SIGMA);
    encloses(fine_finish.end_time_s, fine_time, SIGMA);
    let before = holds[3].lateral_velocity_m_s.abs();
    let after = holds[4].lateral_velocity_m_s.abs();
    // The common prefix cancels through the fine finish. Subtract the
    // coarse effort between that finish and the switch, then after the switch.
    let difference = |fine, coarse| before * (fine - switch) + after * (switch - coarse);
    let signed = receipt.fine_minus_coarse();
    encloses(
        signed.effort_m,
        [
            difference(fine_time[0], coarse_time[1]).next_down(),
            difference(fine_time[1], coarse_time[0]).next_up(),
        ],
        D,
    );
    assert!(signed.effort_m[1] < 0.0);
    assert!(after * signed.time_s[1] < signed.effort_m[0]);
    assert!(signed.effort_m[1] < before * signed.time_s[0]);
}

#[test]
fn the_two_paths_spend_one_shared_panel_budget() {
    let grid = Grid::new([0.0; 3], [520, 1, 1], 1.0).unwrap();
    let domain = Domain::new(grid, vec![false; grid.cell_count()]).unwrap();
    let words = vec![0; grid.cell_count()];
    let primal = domain
        .prepare_local_velocity()
        .unwrap()
        .prepare_primal(&words)
        .unwrap();
    let cells = traces([520, 1, 1], 0);
    let field = FirstGateField {
        domain: &domain,
        primal: &primal,
        cells: &cells,
    };

    let holds = [TransferHold {
        until_s: 600.0,
        lateral_velocity_m_s: 0.0,
    }];
    let episode = FirstGateEpisode {
        start_m: [0.5; 3],
        finish_x_m: 511.75,
        horizon_s: 600.0,
        inlet_speed_m_s: 1.0,
        corridor_m: [[0.25, 513.0], [0.25, 0.75], [0.25, 0.75]],
        holds: &holds,
    };
    let receipt = certify_first_gate_transfer(episode, field, field).unwrap();
    assert_eq!(receipt.coarse().work.attempted_panels, 512);
    assert_eq!(receipt.fine().work.attempted_panels, 512);
    let expected = GateFinishBounds {
        time_s: [511.25; 2],
        y_m: [0.5; 2],
        effort_m: [0.0; 2],
    };
    assert_eq!(receipt.coarse().finish, expected);
    assert_eq!(receipt.fine().finish, expected);

    let failure = certify_first_gate_transfer(
        FirstGateEpisode {
            finish_x_m: 512.25,
            ..episode
        },
        field,
        field,
    )
    .unwrap_err();
    let FirstGateTransferError::Path {
        side: TransferSide::Fine,
        reason: TransferFailure::PanelLimit,
        work,
        ..
    } = failure
    else {
        panic!("expected shared panel limit, got {failure:?}")
    };
    assert_eq!((work.attempted_panels, work.accepted_panels), (511, 511));
}

#[test]
fn unused_later_horizon_does_not_widen_the_first_hold_map() {
    let grid = Grid::new([0.0; 3], [3, 2, 1], 1.0).unwrap();
    let mut solid = vec![false; grid.cell_count()];
    solid[grid.index([1, 1, 0]).unwrap()] = true;
    let domain = Domain::new(grid, solid).unwrap();
    // Exact correction of the blocked lane. In [0, 0, 0] it gives
    // x' = 1 + x and y' = -y at unit inlet speed and zero command.
    let words = [-9, -5, -1, -13, 0, 1].map(|n| n * i64::from(LOCAL_VELOCITY_SCALE) / 4);
    let primal = domain
        .prepare_local_velocity()
        .unwrap()
        .prepare_primal(&words)
        .unwrap();
    let cells = traces([1, 1, 1], 0);
    let field = FirstGateField {
        domain: &domain,
        primal: &primal,
        cells: &cells,
    };

    let run = |holds: &[TransferHold]| {
        certify_first_gate_transfer(
            FirstGateEpisode {
                start_m: [0.25, 0.5, 0.5],
                finish_x_m: 0.5,
                horizon_s: holds.last().unwrap().until_s,
                inlet_speed_m_s: 1.0,
                corridor_m: [[0.125, 0.875]; 3],
                holds,
            },
            field,
            field,
        )
    };
    let first = TransferHold {
        until_s: 0.25,
        lateral_velocity_m_s: 0.0,
    };
    let split = |until_s| {
        [
            first,
            TransferHold {
                until_s,
                lateral_velocity_m_s: 1.0,
            },
        ]
    };
    let short = run(&split(0.5)).expect("the first hold admits the short episode's finish");
    let long = run(&split(10.0)).expect("extending an unused hold must preserve the early finish");
    assert_eq!(long.coarse().finish, short.coarse().finish);
    assert_eq!(long.fine().finish, short.fine().finish);
    let check = |receipt: &FirstGateTransfer, horizon_s| {
        assert_eq!(
            receipt.classify([3.0 / 8.0, 1.0 / 2.0]),
            Some([GateDecision::Hit; 2])
        );
        for path in [receipt.coarse(), receipt.fine()] {
            let [panel] = path.panels.as_slice() else {
                panic!("expected a single first-hold panel");
            };
            assert_eq!((panel.hold, panel.first.guard), (0, Finish));
            assert!(panel.competitors.iter().any(|guard| {
                guard.guard == TransferGuard::Deadline && guard.duration_s == [horizon_s; 2]
            }));
            encloses(
                path.finish.time_s,
                [0.18232155679395, 0.18232155679396],
                1.0,
            );
            assert!(path.finish.time_s[1] < 0.25);
            let y = 5.0_f64 / 12.0;
            encloses(path.finish.y_m, [y.next_down(), y.next_up()], 1.0);
            assert_eq!(path.finish.effort_m, [0.0; 2]);
        }
    };
    check(&long, 10.0);
    for until_s in [first.until_s, 10.0, f64::MAX] {
        let single = run(&[TransferHold { until_s, ..first }])
            .expect("extending the current hold must preserve the early finish");
        check(&single, until_s);
    }
}
