use super::*;
use crate::{
    FirstGateCell, GateDecision, Grid, TransferHold, TransferTraceCell, certify_first_gate_transfer,
};

fn singleton(guard: TransferGuard, time: f64) -> TransferWindow {
    TransferWindow {
        guard,
        duration_s: [time; 2],
    }
}

#[test]
fn exact_wall_finish_and_deadline_use_priority() {
    let deadline = singleton(TransferGuard::Deadline, 1.0);
    let finish = singleton(TransferGuard::Finish, 1.0);
    let wall = singleton(TransferGuard::Wall(Face::YMin), 1.0);
    let mut work = TransferWork::default();
    assert_eq!(
        select_guard(&mut vec![deadline, finish, wall], &mut work),
        Ok(wall)
    );
    assert_eq!(
        select_guard(&mut vec![deadline, finish], &mut work),
        Ok(finish)
    );

    let nearby_wall = TransferWindow {
        duration_s: [1.0_f64.next_down(), 1.0],
        ..wall
    };
    assert_eq!(
        select_guard(&mut vec![finish, nearby_wall], &mut work),
        Err(TransferFailure::AmbiguousGuard {
            first: nearby_wall,
            other: finish
        }),
    );
}

#[test]
fn wall_priority_and_inclusive_gate_at_deadline_reach_public_path() {
    let grid = Grid::new([0.0; 3], [2, 1, 1], 4.0).unwrap();
    let domain = Domain::new(grid, vec![false; grid.cell_count()]).unwrap();
    let words = [0; 2];
    let primal = domain
        .prepare_local_velocity()
        .unwrap()
        .prepare_primal(&words)
        .unwrap();
    let cells = [TransferTraceCell {
        cell: [0; 3],
        witness: FirstGateCell {
            radii: [0; 3],
            impedances: [None; 3],
        },
    }];
    let field = FirstGateField {
        domain: &domain,
        primal: &primal,
        cells: &cells,
    };
    let holds = [TransferHold {
        until_s: 1.0,
        lateral_velocity_m_s: -1.0,
    }];
    let run = |start_y, corridor_lower_y| {
        certify_first_gate_transfer(
            FirstGateEpisode {
                start_m: [1.0, start_y, 1.0],
                finish_x_m: 2.0,
                horizon_s: 1.0,
                inlet_speed_m_s: 1.0,
                corridor_m: [[0.5, 2.5], [corridor_lower_y, 2.0], [0.5, 1.5]],
                holds: &holds,
            },
            field,
            field,
        )
    };

    for y in [1.0, 15.0 / 16.0] {
        assert!(matches!(
            run(y, 1.0 / 32.0),
            Err(FirstGateTransferError::Path {
                reason: TransferFailure::CompetingTerminal {
                    guard: TransferGuard::Wall(Face::YMin)
                },
                ..
            }),
        ));
    }

    let y = 17.0 / 16.0;
    let finish = run(y, 1.0 / 32.0).unwrap();
    assert_eq!(finish.coarse().finish.time_s, [1.0; 2]);
    assert_eq!(finish.coarse().finish.y_m, [1.0 / 16.0; 2]);
    assert_eq!(
        finish.classify([1.0 / 16.0, 1.0 / 8.0]),
        Some([GateDecision::Hit; 2])
    );
    assert!(matches!(
        run(y, 1.0 / 16.0),
        Err(FirstGateTransferError::Path {
            reason: TransferFailure::SweptClearance { axis: 1, .. },
            ..
        }),
    ));
}

#[test]
fn conditional_and_inverted_windows_cannot_win() {
    let conditional = TransferWindow {
        guard: TransferGuard::Finish,
        duration_s: [0.5, f64::INFINITY],
    };
    let inverted = TransferWindow {
        guard: TransferGuard::Finish,
        duration_s: [2.0, 1.0],
    };
    let mut work = TransferWork::default();
    assert_eq!(
        select_guard(&mut vec![conditional], &mut work),
        Err(TransferFailure::UnprovedGuard {
            window: conditional
        }),
    );
    let deadline = singleton(TransferGuard::Deadline, 3.0);
    assert_eq!(
        select_guard(&mut vec![deadline, inverted], &mut work),
        Err(TransferFailure::ArithmeticRange)
    );
}

#[test]
fn a_late_possible_guard_can_lose_but_cannot_win() {
    let start = Interval::point(1.0 / 1024.0);
    let exact = AxisFlow::new([0.0, 1.0], [Interval::point(0.0), Interval::point(1.0)]).unwrap();
    let late = TransferWindow {
        guard: TransferGuard::FluidFace(Face::YMax),
        duration_s: exact.first_root(start, 1.0, true, 10.0).unwrap().unwrap(),
    };
    assert_eq!(late.duration_s, [4.0, f64::INFINITY]);
    let early = singleton(TransferGuard::Finish, 0.75);
    let deadline = singleton(TransferGuard::Deadline, 10.0);
    let mut work = TransferWork::default();
    assert_eq!(
        select_guard(&mut vec![late, early, deadline], &mut work),
        Ok(early)
    );

    // The fast envelope reaches the face before the trial ends. The slow
    // envelope can reach it only beyond the trial, so arrival is unproved.
    let uncertain = AxisFlow::new(
        [0.0, 1.0],
        [
            Interval::new(0.0, 1.0).unwrap(),
            Interval::new(1.0, 2.0).unwrap(),
        ],
    )
    .unwrap();
    let first = TransferWindow {
        duration_s: uncertain
            .first_root(start, 1.0, true, 10.0)
            .unwrap()
            .unwrap(),
        ..late
    };
    assert!(first.duration_s[0] < early.duration_s[0]);
    assert_eq!(first.duration_s[1], f64::INFINITY);
    assert_eq!(
        select_guard(&mut vec![early, first, deadline], &mut work),
        Err(TransferFailure::AmbiguousGuard {
            first,
            other: early
        }),
    );
}

#[test]
fn a_hold_cut_keeps_exact_ties_and_conditional_contacts() {
    let grid = Grid::new([0.0; 3], [2, 1, 1], 1.0).unwrap();
    let domain = Domain::new(grid, vec![false; grid.cell_count()]).unwrap();
    let words = [0; 2];
    let primal = domain
        .prepare_local_velocity()
        .unwrap()
        .prepare_primal(&words)
        .unwrap();
    let cells = [TransferTraceCell {
        cell: [0; 3],
        witness: FirstGateCell {
            radii: [0; 3],
            impedances: [None; 3],
        },
    }];
    let field = FirstGateField {
        domain: &domain,
        primal: &primal,
        cells: &cells,
    };
    let run = |inlet_speed_m_s, cut| {
        let holds = [
            TransferHold {
                until_s: cut,
                lateral_velocity_m_s: 0.0,
            },
            TransferHold {
                until_s: 10.0,
                lateral_velocity_m_s: 1.0,
            },
        ];
        certify_first_gate_transfer(
            FirstGateEpisode {
                start_m: [0.25, 0.5, 0.5],
                finish_x_m: 0.5,
                horizon_s: 10.0,
                inlet_speed_m_s,
                corridor_m: [[0.125, 0.875]; 3],
                holds: &holds,
            },
            field,
            field,
        )
    };

    let exact = run(1.0, 0.25).unwrap();
    assert_eq!(
        exact.coarse().panels[0].first,
        singleton(TransferGuard::Finish, 0.25)
    );
    assert!(
        exact.coarse().panels[0]
            .competitors
            .contains(&singleton(TransferGuard::Hold, 0.25))
    );

    // The first representable bracket for the geometric root 1/12 starts
    // at the physical switch. Keep that candidate when order is inconclusive.
    let cut = f64::from_bits(0x3fb5_5555_5555_5555);
    let FirstGateTransferError::Path {
        reason: TransferFailure::AmbiguousGuard { first, .. },
        work,
        ..
    } = run(3.0, cut).unwrap_err()
    else {
        panic!("expected an ambiguous finish at the hold cut");
    };
    assert_eq!(first.guard, TransferGuard::Finish);
    assert_eq!(first.duration_s, [cut, f64::INFINITY]);
    assert_eq!(work.max_pending_alternatives, 3);
}

#[test]
fn physical_hold_wins_at_its_own_section_and_reference_switch_gives_false_miss() {
    // The packet's kinematic control, beginning just after Y=0 was crossed
    // at (x,t)=(1/2,1/2). The test has u_x=2 above and u_x=1 below Y=0.
    let grid = Grid::new([0.0, -4.0, 0.0], [2, 2, 1], 4.0).unwrap();
    let domain = Domain::new(grid, vec![false; grid.cell_count()]).unwrap();
    let geometry = Geometry::new(grid).unwrap();
    let incoming = State {
        cell: [0, 1, 0],
        hold: 0,
        clock: Interval::point(0.5),
        position: [0.5, 0.0, 1.0].map(Interval::point),
    };
    let episode = |holds| FirstGateEpisode {
        start_m: [0.0, -0.5, 1.0],
        finish_x_m: 1.75,
        horizon_s: 2.0,
        inlet_speed_m_s: 1.0,
        corridor_m: [[0.0, 4.0], [-1.0, 1.0], [0.5, 1.5]],
        holds,
    };
    let finish_hold = TransferHold {
        until_s: 2.0,
        lateral_velocity_m_s: -1.0,
    };
    let proper_switch = TransferHold {
        until_s: 1.0,
        lateral_velocity_m_s: 1.0,
    };
    let wrong_switch = TransferHold {
        until_s: 0.75,
        ..proper_switch
    };
    let proper_holds = [proper_switch, finish_hold];
    let wrong_holds = [wrong_switch, finish_hold];
    let advance = |episode: FirstGateEpisode<'_>, state: State| {
        let bounds = geometry.cell_bounds(state.cell);
        let ux = if state.cell[1] == 0 { 1.0 } else { 2.0 };
        let rates = [ux, episode.holds[state.hold].lateral_velocity_m_s, 0.0];
        let axes = core::array::from_fn(|i| {
            AxisFlow::new(bounds[i], [Interval::point(rates[i]); 2]).unwrap()
        });
        let mut guards = candidates(episode, geometry, &domain, state, bounds, axes).unwrap();
        let hit = select_guard(&mut guards, &mut TransferWork::default()).unwrap();
        let [lo, hi] = hit.duration_s;
        let mut next = panel_end(
            episode,
            state,
            bounds,
            axes,
            hit.guard,
            Interval::new(lo, hi).unwrap(),
        )
        .unwrap();
        match hit.guard {
            TransferGuard::Hold => next.hold += 1,
            TransferGuard::FluidFace(Face::YMin) => next.cell[1] -= 1,
            TransferGuard::Finish => {}
            event => panic!("unexpected guard {event:?}"),
        }
        (next, hit.guard)
    };

    let proper = episode(&proper_holds);
    let (at_switch, guard) = advance(proper, incoming);
    assert_eq!(guard, TransferGuard::Hold);
    assert_eq!(at_switch.position[0].endpoints(), [1.5; 2]);
    let (legitimate, guard) = advance(proper, at_switch);
    assert_eq!(guard, TransferGuard::Finish);
    assert_eq!(legitimate.clock.endpoints(), [9.0 / 8.0; 2]);
    assert_eq!(legitimate.position[1].endpoints(), [3.0 / 8.0; 2]);

    // Using the reference's switch section X=1 on this path changes the
    // physical switch to t=3/4, causes a Y return and produces a false miss.
    let wrong = episode(&wrong_holds);
    let (at_switch, guard) = advance(wrong, incoming);
    assert_eq!(guard, TransferGuard::Hold);
    assert_eq!(at_switch.position[0].endpoints(), [1.0; 2]);
    let (at_return, guard) = advance(wrong, at_switch);
    assert_eq!(guard, TransferGuard::FluidFace(Face::YMin));
    let (false_miss, guard) = advance(wrong, at_return);
    assert_eq!(guard, TransferGuard::Finish);
    assert_eq!(false_miss.clock.endpoints(), [5.0 / 4.0; 2]);
    assert_eq!(false_miss.position[1].endpoints(), [-1.0 / 4.0; 2]);
}
