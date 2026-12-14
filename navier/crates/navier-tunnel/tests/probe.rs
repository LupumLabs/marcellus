use navier_tunnel::{
    Domain, Face, Flow, Grid, Probe, ProbeConfig, ProbeError, ProbeTerminal, SolverOptions, solve,
};

const CONFIG: ProbeConfig = ProbeConfig {
    start_m: [0.0625, 0.1875, 0.125],
    finish_x_m: 0.6875,
    target_y_m: 0.1875,
    gate_half_width_m: 0.03125,
    max_lateral_velocity_m_s: 0.25,
    tick_s: 0.25,
    horizon_s: 1.0,
};

fn flow(dimensions: [usize; 3], solids: &[[usize; 3]], speed_m_s: f64) -> Flow {
    let grid = Grid::new([0.0; 3], dimensions, 0.25).unwrap();
    let mut occupied = vec![false; grid.cell_count()];
    for &cell in solids {
        occupied[grid.index(cell).unwrap()] = true;
    }
    solve(
        Domain::new(grid, occupied).unwrap(),
        speed_m_s,
        SolverOptions::default(),
    )
    .unwrap()
}

fn close(actual: f64, expected: f64) {
    assert!(
        (actual - expected).abs() <= 1.0e-12,
        "expected {expected:.16e}, got {actual:.16e}"
    );
}

#[test]
fn empty_held_schedules_match_the_exact_oracle() {
    let uniform = flow([3, 2, 1], &[], 1.0);
    let mut probe = Probe::new(&uniform, CONFIG).unwrap();
    let actions = [
        -CONFIG.max_lateral_velocity_m_s,
        0.0,
        CONFIG.max_lateral_velocity_m_s,
    ];
    // All 27 paths stay between the lateral walls. The finish cuts the last
    // command in half and the lattice includes both exact gate edges.
    for first in actions {
        for second in actions {
            for third in actions {
                let mut observed = probe.reset();
                let mut elapsed_s = 0.0;
                let mut y_m = CONFIG.start_m[1];
                let mut effort_m = 0.0;
                for (action, duration_s) in [(first, 0.25), (second, 0.25), (third, 0.125)] {
                    assert!(observed.outcome.is_none());
                    elapsed_s += duration_s;
                    y_m += action * duration_s;
                    effort_m += action.abs() * duration_s;
                    observed = probe.step(action).unwrap();
                    close(observed.elapsed_s, elapsed_s);
                    close(observed.position_m[0], CONFIG.start_m[0] + elapsed_s);
                    close(observed.position_m[1], y_m);
                    close(observed.position_m[2], CONFIG.start_m[2]);
                    close(observed.effort_m, effort_m);
                    assert_eq!(observed.ambient_velocity_m_s, [1.0, 0.0, 0.0]);
                }

                let outcome = observed.outcome.unwrap();
                let error_m = (y_m - CONFIG.target_y_m).abs();
                let gate_hit = error_m <= CONFIG.gate_half_width_m;
                let expected_score = if gate_hit {
                    let accuracy = 1.0 - error_m / CONFIG.gate_half_width_m;
                    let economy =
                        1.0 - effort_m / (CONFIG.horizon_s * CONFIG.max_lateral_velocity_m_s);
                    1.0 + 0.5 * accuracy + 0.5 * economy
                } else {
                    0.5 * (1.0 - error_m / 0.5)
                };
                assert_eq!(outcome.terminal, ProbeTerminal::Finished { gate_hit });
                close(outcome.target_error_m, error_m);
                close(outcome.score, expected_score);
                assert!((0.0..=2.0).contains(&outcome.score));
            }
        }
    }
}

#[test]
fn earliest_event_controls_the_terminal_sample() {
    let uniform = flow([3, 2, 1], &[], 1.0);
    let wall = ProbeTerminal::Wall { face: Face::YMin };
    for (finish_x_m, horizon_s, expected_time_s, expected_terminal, expected_score) in [
        (0.5, 0.5, 0.125, wall, 0.0),
        // Contact wins a simultaneous finish and deadline.
        (0.1875, 0.125, 0.125, wall, 0.0),
        (0.1875, 0.0625, 0.0625, ProbeTerminal::TimedOut, 0.0),
        (
            0.125,
            0.25,
            0.0625,
            ProbeTerminal::Finished { gate_hit: false },
            0.375,
        ),
    ] {
        let config = ProbeConfig {
            start_m: [0.0625, 0.125, 0.125],
            finish_x_m,
            horizon_s,
            tick_s: 1.0,
            max_lateral_velocity_m_s: 1.0,
            ..CONFIG
        };
        let mut probe = Probe::new(&uniform, config).unwrap();
        let state = probe.step(-1.0).unwrap();
        let outcome = state.outcome.unwrap();
        assert_eq!(outcome.terminal, expected_terminal);
        close(outcome.score, expected_score);
        close(state.elapsed_s, expected_time_s);
        close(state.position_m[0], config.start_m[0] + expected_time_s);
        close(state.position_m[1], config.start_m[1] - expected_time_s);
        close(state.effort_m, expected_time_s);
    }
}

#[test]
fn a_nearby_internal_face_does_not_snap_the_finish_sample() {
    let uniform = flow([3, 2, 1], &[], 1.0);
    let seam_finish_x_m = 0.1875_f64;
    for phase in [-2, 0, 2] {
        let finish_x_m =
            f64::from_bits(seam_finish_x_m.to_bits().checked_add_signed(phase).unwrap());
        let duration_s = finish_x_m - 0.0625;
        let y_m = 0.125 + duration_s;
        for target_y_m in [0.1875, 0.3125] {
            let mut probe = Probe::new(
                &uniform,
                ProbeConfig {
                    start_m: [0.0625, 0.125, 0.125],
                    finish_x_m,
                    target_y_m,
                    gate_half_width_m: 0.0625,
                    max_lateral_velocity_m_s: 1.0,
                    ..CONFIG
                },
            )
            .unwrap();
            let finished = probe.step(1.0).unwrap();
            assert_eq!(finished.position_m, [finish_x_m, y_m, 0.125]);
            assert_eq!(finished.cell, [0, usize::from(phase > 0), 0]);
            assert_eq!(finished.elapsed_s, duration_s);
            assert_eq!(finished.effort_m, duration_s);
            let outcome = finished.outcome.unwrap();
            let target_error_m = (y_m - target_y_m).abs();
            assert_eq!(outcome.target_error_m, target_error_m);
            assert_eq!(
                outcome.terminal,
                ProbeTerminal::Finished {
                    gate_hit: target_error_m <= 0.0625,
                }
            );
        }
    }
}

#[test]
fn translated_tiny_start_bits_order_a_crossing_and_finish_with_the_same_estimate() {
    for (start_x_m, origin_y_m, direction) in [(0.1, -0.1, 1.0), (0.125, -1.875, -1.0)] {
        let grid = Grid::new([0.0, origin_y_m, 0.0], [2, 2, 1], 1.0).unwrap();
        for rate in [0.5, 1.0, 2.0] {
            let uniform = solve(
                Domain::new(grid, vec![false; grid.cell_count()]).unwrap(),
                rate,
                SolverOptions::default(),
            )
            .unwrap();
            for exponent in [-56, -200, -700, -1073] {
                let tiny_m = if exponent < -1022 {
                    f64::from_bits(1 << (exponent + 1074))
                } else {
                    2.0_f64.powi(exponent)
                };
                for phase in [-1.0, 0.0, 1.0] {
                    let start_y_m = direction * phase * tiny_m;
                    let inlet_row = usize::from(direction < 0.0);
                    let row = if phase > 0.0 {
                        1 - inlet_row
                    } else {
                        inlet_row
                    };
                    let mut probe = Probe::new(
                        &uniform,
                        ProbeConfig {
                            start_m: [start_x_m, start_y_m, 0.5],
                            finish_x_m: 1.0,
                            target_y_m: origin_y_m + 1.0,
                            gate_half_width_m: 0.25,
                            max_lateral_velocity_m_s: rate,
                            tick_s: 2.0,
                            horizon_s: 4.0,
                        },
                    )
                    .unwrap();
                    let observed = probe.step(direction * rate).unwrap();
                    assert_eq!(
                        observed.cell,
                        [0, row, 0],
                        "{direction} {rate} {exponent} {phase}"
                    );
                    assert_eq!(observed.elapsed_s, (1.0 - start_x_m) / rate);
                    assert_eq!(observed.effort_m, 1.0 - start_x_m);
                    assert_eq!(
                        observed.outcome.unwrap().terminal,
                        ProbeTerminal::Finished { gate_hit: true }
                    );
                }
            }
        }
    }
}

#[test]
fn a_finish_between_two_ordered_internal_crossings_uses_the_intermediate_voxel() {
    let uniform = flow([3, 2, 1], &[], 1.0);
    let q = 2.0_f64.powi(-55);
    // X reaches its seam, the finish and then the Y seam would be reached
    // at the following exact hold times. Both seams initially fit the tie window.
    for (lead, row) in [(1.0, 1), (2.0, 0), (3.0, 0)] {
        let config = ProbeConfig {
            start_m: [0.125, 0.125 - lead * q, 0.125],
            finish_x_m: 0.25 + 2.0 * q,
            target_y_m: 0.25,
            max_lateral_velocity_m_s: 1.0,
            ..CONFIG
        };
        let mut probe = Probe::new(&uniform, config).unwrap();
        let observed = probe.step(1.0).unwrap();
        assert_eq!(observed.cell, [1, row, 0]);
        assert_eq!(
            observed.position_m,
            [config.finish_x_m, 0.25 + (2.0 - lead) * q, 0.125]
        );
        assert_eq!(observed.elapsed_s, 0.125 + 2.0 * q);
        assert_eq!(observed.effort_m, observed.elapsed_s);
        assert_eq!(
            observed.outcome.unwrap().terminal,
            ProbeTerminal::Finished { gate_hit: true }
        );
    }
}

#[test]
fn a_fast_hold_preserves_the_finer_offset_for_the_next_command() {
    let grid = Grid::new([0.0; 3], [2, 1, 1], 1.0).unwrap();
    let domain = Domain::new(grid, vec![false; grid.cell_count()]).unwrap();
    let flow = solve(domain, 1.0, SolverOptions::default()).unwrap();
    let tick_s = 2.0_f64.powi(-984);
    let limit_m_s = 2.0_f64.powi(980);
    for direction in [-1.0, 1.0] {
        let mut probe = Probe::new(
            &flow,
            ProbeConfig {
                start_m: [0.125, 0.25, 0.5],
                finish_x_m: 0.5,
                target_y_m: 0.25,
                gate_half_width_m: 0.125,
                max_lateral_velocity_m_s: limit_m_s,
                tick_s,
                horizon_s: 3.0 * tick_s,
            },
        )
        .unwrap();
        let first = probe.step(direction * 2.0_f64.powi(-100)).unwrap();
        assert!(first.outcome.is_none());
        let second = probe.step(direction * limit_m_s).unwrap();
        assert_eq!(second.position_m, [0.125, 0.25 + direction * 0.0625, 0.5]);
        assert_eq!(second.effort_m, 0.0625);
        assert!(second.outcome.is_none());
        let timeout = probe.step(0.0).unwrap();
        assert_eq!(timeout.cell, [0, 0, 0]);
        assert_eq!(timeout.position_m, second.position_m);
        assert_eq!(timeout.elapsed_s, 3.0 * tick_s);
        assert_eq!(timeout.effort_m, 0.0625);
        assert_eq!(timeout.outcome.unwrap().terminal, ProbeTerminal::TimedOut);
    }
}

#[test]
fn two_certified_late_internal_crossings_leave_a_timeout() {
    let tick_s = 2.0_f64.powi(-20).next_up();
    let edge_m = (3.0 * tick_s).next_up();
    let grid = Grid::new([0.0; 3], [3, 2, 1], edge_m).unwrap();
    let domain = Domain::new(grid, vec![false; grid.cell_count()]).unwrap();
    let flow = solve(domain, 1.0, SolverOptions::default()).unwrap();
    let mut probe = Probe::new(
        &flow,
        ProbeConfig {
            start_m: [tick_s, 2.0 * tick_s, tick_s],
            finish_x_m: 2.0 * edge_m,
            target_y_m: 0.5 * edge_m,
            gate_half_width_m: 0.25 * edge_m,
            max_lateral_velocity_m_s: 1.0,
            tick_s,
            horizon_s: 2.0 * tick_s,
        },
    )
    .unwrap();
    // The fractional lateral increment leaves uncertainty in the next
    // ordering. Both faces are still known to lie beyond the cutoff.
    let decision = probe.step(f64::from_bits(1)).unwrap();
    assert_eq!(decision.cell, [0, 0, 0]);
    assert!(decision.outcome.is_none());
    let timeout = probe.step(1.0).unwrap();
    assert_eq!(timeout.cell, [0, 0, 0]);
    assert_eq!(timeout.elapsed_s, 2.0 * tick_s);
    assert_eq!(timeout.effort_m, tick_s);
    assert_eq!(timeout.position_m, [3.0 * tick_s, 3.0 * tick_s, tick_s]);
    assert_eq!(timeout.outcome.unwrap().terminal, ProbeTerminal::TimedOut);
}

#[test]
fn a_horizon_finish_checks_the_low_word_at_the_fourth_value() {
    let grid = Grid::new([0.0; 3], [2, 1, 1], 2.0).unwrap();
    let uniform = solve(
        Domain::new(grid, vec![false; grid.cell_count()]).unwrap(),
        1.0,
        SolverOptions::default(),
    )
    .unwrap();
    let horizon_s = 1.5;
    let q = 2.0_f64.powi(-52);
    for (offset, terminal) in [
        (0.75, ProbeTerminal::TimedOut),
        (1.0, ProbeTerminal::Finished { gate_hit: true }),
        (1.25, ProbeTerminal::Finished { gate_hit: true }),
    ] {
        let mut probe = Probe::new(
            &uniform,
            ProbeConfig {
                start_m: [offset * q, 1.0, 1.0],
                finish_x_m: horizon_s + 5.0 * q,
                target_y_m: 1.0,
                tick_s: horizon_s,
                horizon_s,
                ..CONFIG
            },
        )
        .unwrap();
        let observed = probe.step(0.0).unwrap();
        assert_eq!(observed.elapsed_s, horizon_s);
        assert_eq!(observed.outcome.unwrap().terminal, terminal);
    }
}

#[test]
fn the_absolute_horizon_window_survives_equal_commands_across_partitions() {
    for (dimensions, edge_m, start_m) in [
        ([2, 1, 1], 2.0, [0.5, 0.5, 0.5]),
        ([7, 3, 1], 0.25, [0.125, 0.125, 0.125]),
    ] {
        let grid = Grid::new([0.0; 3], dimensions, edge_m).unwrap();
        let flow = solve(
            Domain::new(grid, vec![false; grid.cell_count()]).unwrap(),
            1.0,
            SolverOptions::default(),
        )
        .unwrap();
        let x_at_horizon_m: f64 = start_m[0] + 1.0;
        for offset in [1, 4, 5] {
            let finish_x_m = f64::from_bits(x_at_horizon_m.to_bits() + offset);
            let config = ProbeConfig {
                start_m,
                finish_x_m,
                target_y_m: start_m[1] + 0.25,
                gate_half_width_m: 0.0625,
                horizon_s: 1.0,
                ..CONFIG
            };
            let mut baseline = None;
            for tick_s in [1.0, 0.875, 0.625, 0.25, 0.1] {
                let mut probe = Probe::new(&flow, ProbeConfig { tick_s, ..config }).unwrap();
                let terminal = loop {
                    let sample = probe.step(0.25).unwrap();
                    if sample.outcome.is_some() {
                        break sample;
                    }
                };
                assert_eq!(terminal.elapsed_s, 1.0);
                assert_eq!(terminal.effort_m, 0.25);
                assert_eq!(
                    terminal.outcome.unwrap().terminal,
                    if offset <= 4 {
                        ProbeTerminal::Finished { gate_hit: true }
                    } else {
                        ProbeTerminal::TimedOut
                    }
                );
                if let Some(expected) = baseline {
                    assert_eq!(terminal, expected);
                }
                baseline = Some(terminal);
            }
        }
    }
}

#[test]
fn a_rounded_down_outer_wall_coordinate_remains_inside_the_grid() {
    let grid = Grid::new([0.0; 3], [8, 5, 1], 0.1).unwrap();
    let uniform = solve(
        Domain::new(grid, vec![false; grid.cell_count()]).unwrap(),
        1.0,
        SolverOptions::default(),
    )
    .unwrap();
    let config = ProbeConfig {
        start_m: [0.125, 0.25, 0.05],
        finish_x_m: 0.625,
        max_lateral_velocity_m_s: 1.0,
        ..CONFIG
    };
    let mut probe = Probe::new(&uniform, config).unwrap();
    let arrived = probe.step(1.0).unwrap();
    // Five binary64 widths of 0.1 m put the wall 2^-55 m above 0.5 m.
    let displayed_wall_m = 0.5_f64;
    assert_eq!(grid.upper_m()[1], displayed_wall_m);
    assert_eq!(arrived.position_m, [0.375, displayed_wall_m, 0.05]);
    assert_eq!(arrived.cell, [3, 4, 0]);
    assert!(arrived.outcome.is_none());
    assert_eq!(grid.cell_at_m(arrived.position_m), Some(arrived.cell));
    assert_eq!(
        uniform.sample_velocity_m_s(arrived.position_m),
        Some(arrived.ambient_velocity_m_s)
    );
    assert!(
        uniform
            .domain()
            .segment_is_fluid(config.start_m, arrived.position_m)
    );

    let restarted = ProbeConfig {
        start_m: arrived.position_m,
        ..config
    };
    let initial = Probe::new(&uniform, restarted).unwrap().observe();
    assert_eq!(initial.position_m, arrived.position_m);
    assert_eq!(initial.cell, arrived.cell);

    let outside_m = [0.375, displayed_wall_m.next_up(), 0.05];
    assert_eq!(grid.cell_at_m(outside_m), None);
    assert_eq!(uniform.sample_velocity_m_s(outside_m), None);
    assert_eq!(
        Probe::new(
            &uniform,
            ProbeConfig {
                start_m: outside_m,
                ..restarted
            }
        )
        .unwrap_err(),
        ProbeError::InvalidStart
    );
}

#[test]
fn an_outlet_finish_at_the_deadline_is_a_finish() {
    let uniform = flow([3, 2, 1], &[], 1.0);
    let mut probe = Probe::new(
        &uniform,
        ProbeConfig {
            finish_x_m: 0.75,
            tick_s: 1.0,
            horizon_s: 0.6875,
            ..CONFIG
        },
    )
    .unwrap();
    let state = probe.step(0.0).unwrap();
    assert_eq!(
        state.position_m,
        [0.75, CONFIG.target_y_m, CONFIG.start_m[2]]
    );
    assert_eq!(state.elapsed_s, 0.6875);
    let outcome = state.outcome.unwrap();
    assert_eq!(outcome.terminal, ProbeTerminal::Finished { gate_hit: true });
    assert_eq!(outcome.score, 2.0);
}

#[test]
fn a_probe_can_slide_along_and_reverse_off_an_internal_face() {
    let uniform = flow([3, 2, 1], &[], 1.0);
    let mut probe = Probe::new(
        &uniform,
        ProbeConfig {
            start_m: [0.0625, 0.125, 0.125],
            max_lateral_velocity_m_s: 0.5,
            ..CONFIG
        },
    )
    .unwrap();
    let reached_face = probe.step(0.5).unwrap();
    assert!(reached_face.outcome.is_none());
    assert_eq!(reached_face.position_m, [0.3125, 0.25, 0.125]);
    assert_eq!(reached_face.cell, [1, 1, 0]);

    let slid = probe.step(0.0).unwrap();
    assert!(slid.outcome.is_none());
    assert_eq!(slid.position_m, [0.5625, 0.25, 0.125]);
    assert_eq!(slid.cell, [2, 1, 0]);

    let reversed = probe.step(-0.5).unwrap();
    assert_eq!(reversed.position_m, [0.6875, 0.1875, 0.125]);
    assert_eq!(reversed.cell, [2, 0, 0]);
    assert_eq!(
        reversed.outcome.unwrap().terminal,
        ProbeTerminal::Finished { gate_hit: true }
    );
}

#[test]
fn blocked_lane_applies_the_new_tangential_trace_at_an_internal_face() {
    let blocked = flow([3, 2, 1], &[[1, 1, 0]], 1.0);
    let mut probe = Probe::new(
        &blocked,
        ProbeConfig {
            start_m: [0.375, 0.125, 0.125],
            tick_s: 0.125,
            ..CONFIG
        },
    )
    .unwrap();
    let start = probe.observe();
    assert_eq!(start.cell, [1, 0, 0]);
    close(start.ambient_velocity_m_s[0], 2.0);
    close(start.ambient_velocity_m_s[1], 0.0);

    // X reaches 0.5 at t = 1/16 with speed 2. In the outlet cell the exact
    // face solution gives x' = 2 - 2(x - 0.5), y' = 2y, and z' = 0.
    let after_crossing_s: f64 = 0.0625;
    let state = probe.step(0.0).unwrap();
    assert!(state.outcome.is_none());
    assert_eq!(state.cell, [2, 0, 0]);
    close(state.elapsed_s, 0.125);
    close(
        state.position_m[0],
        0.5 - (-2.0 * after_crossing_s).exp_m1(),
    );
    close(state.position_m[1], 0.125 * (2.0 * after_crossing_s).exp());
    close(state.position_m[2], 0.125);
    close(
        state.ambient_velocity_m_s[0],
        2.0 - 2.0 * (state.position_m[0] - 0.5),
    );
    close(state.ambient_velocity_m_s[1], 2.0 * state.position_m[1]);
    assert_eq!(state.effort_m, 0.0);
}

#[test]
fn first_contact_is_detected_across_a_voxel_with_fluid_endpoints() {
    let blocked = flow([3, 3, 1], &[[1, 1, 0]], 0.5);
    let config = ProbeConfig {
        start_m: [0.375, 0.125, 0.125],
        tick_s: 0.125,
        max_lateral_velocity_m_s: 4.0,
        ..CONFIG
    };
    let mut probe = Probe::new(&blocked, config).unwrap();
    let command_m_s = 4.0;
    let start = probe.observe();
    close(start.ambient_velocity_m_s[0], 0.75);
    assert_eq!(start.ambient_velocity_m_s[1], 0.0);
    // Continuing this cell's constant velocities for a whole tick would
    // sample active fluid beyond the obstacle.
    let endpoint = [
        config.start_m[0] + start.ambient_velocity_m_s[0] * config.tick_s,
        config.start_m[1] + command_m_s * config.tick_s,
        config.start_m[2],
    ];
    assert_eq!(blocked.grid().cell_at_m(endpoint), Some([1, 2, 0]));
    assert!(blocked.sample_velocity_m_s(endpoint).is_some());

    let state = probe.step(command_m_s).unwrap();
    let outcome = state.outcome.unwrap();
    assert_eq!(outcome.terminal, ProbeTerminal::Solid { cell: [1, 1, 0] });
    close(state.elapsed_s, 0.03125);
    close(state.position_m[0], 0.375 + 0.75 * 0.03125);
    assert_eq!(state.position_m[1], 0.25);
    close(state.effort_m, 0.125);
    assert_eq!(outcome.score, 0.0);
}

#[test]
fn invalid_inputs_are_rejected_without_advancing() {
    let blocked = flow([3, 2, 1], &[[1, 1, 0]], 1.0);
    for (invalid, expected) in [
        (
            ProbeConfig {
                start_m: [0.375, 0.375, 0.125],
                ..CONFIG
            },
            ProbeError::InvalidStart,
        ),
        (
            ProbeConfig {
                start_m: [0.25, 0.125, 0.125],
                ..CONFIG
            },
            ProbeError::InvalidStart,
        ),
        (
            ProbeConfig {
                finish_x_m: CONFIG.start_m[0],
                ..CONFIG
            },
            ProbeError::InvalidFinishPlane,
        ),
        (
            ProbeConfig {
                finish_x_m: f64::NAN,
                ..CONFIG
            },
            ProbeError::InvalidFinishPlane,
        ),
        (
            ProbeConfig {
                target_y_m: 0.0,
                ..CONFIG
            },
            ProbeError::InvalidGate,
        ),
        (
            ProbeConfig {
                gate_half_width_m: 0.0,
                ..CONFIG
            },
            ProbeError::InvalidGate,
        ),
        (
            ProbeConfig {
                max_lateral_velocity_m_s: 0.0,
                ..CONFIG
            },
            ProbeError::InvalidActionLimit,
        ),
        (
            ProbeConfig {
                tick_s: 0.0,
                ..CONFIG
            },
            ProbeError::InvalidTiming,
        ),
        (
            ProbeConfig {
                horizon_s: f64::INFINITY,
                ..CONFIG
            },
            ProbeError::InvalidTiming,
        ),
        (
            ProbeConfig {
                max_lateral_velocity_m_s: f64::MAX,
                horizon_s: 2.0,
                ..CONFIG
            },
            ProbeError::UnrepresentableEffort,
        ),
    ] {
        assert_eq!(Probe::new(&blocked, invalid).err(), Some(expected));
    }

    let mut probe = Probe::new(&blocked, CONFIG).unwrap();
    let initial = probe.observe();
    for action in [f64::NAN, f64::INFINITY, f64::NEG_INFINITY, 0.5, -0.5] {
        assert_eq!(probe.step(action), Err(ProbeError::InvalidAction));
        assert_eq!(probe.observe(), initial);
    }
}

#[test]
fn terminal_state_holds_and_reset_reproduces_the_disturbed_trajectory() {
    let blocked = flow([3, 2, 1], &[[1, 1, 0]], 1.0);
    let mut probe = Probe::new(
        &blocked,
        ProbeConfig {
            start_m: [0.375, 0.125, 0.125],
            tick_s: 0.125,
            ..CONFIG
        },
    )
    .unwrap();
    let initial = probe.observe();
    let running = probe.step(0.0).unwrap();
    assert!(running.outcome.is_none());
    let terminal = probe.step(-0.125).unwrap();
    assert!(matches!(
        terminal.outcome.unwrap().terminal,
        ProbeTerminal::Finished { .. }
    ));
    assert_eq!(probe.step(0.0), Err(ProbeError::EpisodeTerminated));
    assert_eq!(probe.observe(), terminal);
    assert_eq!(probe.reset(), initial);
    assert_eq!(probe.step(0.0).unwrap(), running);
    assert_eq!(probe.step(-0.125).unwrap(), terminal);
}

#[test]
fn solid_edge_contact_wins_a_simultaneous_finish() {
    let blocked = flow([3, 2, 1], &[[1, 1, 0]], 1.0);
    let config = ProbeConfig {
        start_m: [0.4375, 0.1875, 0.125],
        finish_x_m: 0.5,
        max_lateral_velocity_m_s: 3.0,
        ..CONFIG
    };
    let mut probe = Probe::new(&blocked, config).unwrap();
    let start = probe.observe();
    let vx_start = start.ambient_velocity_m_s[0];
    let vx_end = blocked
        .face_normal_velocity_m_s(start.cell, Face::XMax)
        .unwrap();
    // Match the two face arrival times using the affine X flow. The lateral
    // wind in this cell is zero. Both the current and diagonal cells are fluid.
    let change = (vx_end - vx_start) / vx_start;
    let correction = if change == 0.0 {
        1.0
    } else {
        change.ln_1p() / change
    };
    let face_time_s = correction * (config.finish_x_m - config.start_m[0]) / vx_start;
    let command_m_s = (0.25 - config.start_m[1]) / face_time_s;
    let edge = probe.step(command_m_s).unwrap();
    assert_eq!(edge.position_m, [0.5, 0.25, 0.125]);
    assert_eq!(
        edge.outcome.unwrap().terminal,
        ProbeTerminal::Solid { cell: [1, 1, 0] }
    );

    probe.reset();
    let clear = probe.step(command_m_s * 0.99).unwrap();
    assert!(clear.position_m[1] < 0.25);
    assert!(matches!(
        clear.outcome.unwrap().terminal,
        ProbeTerminal::Finished { .. }
    ));
}

#[test]
fn a_crossing_into_the_clear_column_precedes_the_nearby_solid() {
    let blocked = flow([3, 2, 1], &[[1, 1, 0]], 1.0);
    let command_m_s = blocked
        .face_normal_velocity_m_s([1, 0, 0], Face::XMax)
        .unwrap();
    let config = ProbeConfig {
        start_m: [0.375, 0.125_f64.next_down(), 0.125],
        tick_s: 0.125,
        max_lateral_velocity_m_s: command_m_s,
        ..CONFIG
    };

    // The incoming X and commanded Y speeds are equal. The X face is
    // therefore first when Y starts just below its midpoint.
    let mut clear = Probe::new(&blocked, config).unwrap();
    let crossed = clear.step(command_m_s).unwrap();
    assert_eq!(crossed.cell, [2, 1, 0]);
    assert_eq!(crossed.elapsed_s, config.tick_s);
    assert!(crossed.ambient_velocity_m_s[0] > 0.0);
    assert!(crossed.outcome.is_none());
    let wall = clear.step(command_m_s).unwrap().outcome.unwrap();
    assert_eq!(wall.terminal, ProbeTerminal::Wall { face: Face::YMax });

    for (y_m, lateral_m_s) in [
        (0.125, command_m_s),
        (0.125_f64.next_up(), command_m_s),
        (0.1875, 0.5 * command_m_s),
    ] {
        let mut hitting = Probe::new(
            &blocked,
            ProbeConfig {
                start_m: [config.start_m[0], y_m, config.start_m[2]],
                ..config
            },
        )
        .unwrap();
        let hit = hitting.step(lateral_m_s).unwrap().outcome.unwrap();
        assert_eq!(hit.terminal, ProbeTerminal::Solid { cell: [1, 1, 0] });
    }
}

#[test]
fn a_face_budget_refusal_preserves_the_episode() {
    let long_tunnel = flow([5000, 1, 1], &[], 1.0);
    let mut probe = Probe::new(
        &long_tunnel,
        ProbeConfig {
            finish_x_m: 1249.0,
            tick_s: 1500.0,
            horizon_s: 1500.0,
            ..CONFIG
        },
    )
    .unwrap();
    let initial = probe.observe();
    // The flight would otherwise finish. Traversing more than the allowed
    // number of faces is a step error with no partial position or clock update.
    for _ in 0..2 {
        assert_eq!(probe.step(0.0), Err(ProbeError::FaceEventLimit));
        assert_eq!(probe.observe(), initial);
    }
}

#[test]
fn a_command_can_reverse_at_the_last_decision_before_wall_contact() {
    let uniform = flow([3, 1, 1], &[], 1.0);
    let config = ProbeConfig {
        start_m: [0.0625, 0.125, 0.125],
        target_y_m: 0.125,
        max_lateral_velocity_m_s: 1.0,
        tick_s: 0.125_f64.next_down(),
        horizon_s: 0.5,
        ..CONFIG
    };
    let mut probe = Probe::new(&uniform, config).unwrap();
    let first = probe.step(-1.0).unwrap();
    assert!(first.outcome.is_none());
    assert_eq!(first.elapsed_s, config.tick_s);
    assert_eq!(first.position_m[1], 2.0_f64.powi(-56));
    let reversed = probe.step(1.0).unwrap();
    assert!(reversed.outcome.is_none());
    assert_eq!(reversed.position_m[1], config.start_m[1]);
    assert_eq!(reversed.cell, [1, 0, 0]);

    probe.reset();
    assert_eq!(probe.step(-1.0).unwrap(), first);
    let continued = probe.step(-1.0).unwrap();
    let expected_contact = ProbeTerminal::Wall { face: Face::YMin };
    assert_eq!(continued.outcome.unwrap().terminal, expected_contact);
    assert_eq!(continued.elapsed_s, 0.125);
    assert_eq!(continued.effort_m, 0.125);

    for (tick_s, horizon_s, elapsed_s) in [
        (0.125, 0.5, 0.125),
        (config.tick_s, config.tick_s, config.tick_s),
    ] {
        let mut probe = Probe::new(
            &uniform,
            ProbeConfig {
                tick_s,
                horizon_s,
                ..config
            },
        )
        .unwrap();
        let state = probe.step(-1.0).unwrap();
        assert_eq!(state.outcome.unwrap().terminal, expected_contact);
        assert_eq!(state.elapsed_s, elapsed_s);
        assert_eq!(state.position_m[1], 0.0);
    }
}

#[test]
fn a_command_scale_cannot_erase_wind_that_delays_an_ordinary_wall_contact() {
    let grid = Grid::new([0.0; 3], [3, 2, 1], 1.0).unwrap();
    let field = |inlet_m_s, blocked| {
        let mut solid = vec![false; grid.cell_count()];
        solid[grid.index([1, 1, 0]).unwrap()] = blocked;
        solve(
            Domain::new(grid, solid).unwrap(),
            inlet_m_s,
            SolverOptions {
                tolerance: 0.75,
                ..SolverOptions::default()
            },
        )
        .unwrap()
    };
    let coefficient = field(1.0, true)
        .face_normal_velocity_m_s([2, 0, 0], Face::YMax)
        .unwrap();
    assert!(0.0 < coefficient && coefficient < 0.5);
    let inlet_m_s = f64::from_bits(1);
    let windy = field(inlet_m_s, true);
    assert_eq!(
        windy.face_normal_velocity_m_s([2, 0, 0], Face::YMax),
        Some(0.0)
    );
    let config = ProbeConfig {
        start_m: [2.5, 0.5, 0.5],
        finish_x_m: 2.75,
        target_y_m: 0.5,
        max_lateral_velocity_m_s: 1.0,
        tick_s: 0.5,
        ..CONFIG
    };
    let wall = ProbeTerminal::Wall { face: Face::YMin };
    let mut probe = Probe::new(&windy, config).unwrap();
    let initial = probe.observe();
    // The affine wind opposes the command everywhere before the wall, so
    // the exact arrival lies just after the decision. Its residual is too
    // small to certify using the flight time enclosure.
    for _ in 0..2 {
        assert_eq!(
            probe.step(-1.0),
            Err(ProbeError::UnrepresentableMotion { cell: initial.cell })
        );
        assert_eq!(probe.observe(), initial);
    }
    let retried = probe.step(-0.5).unwrap();
    assert_eq!(retried.elapsed_s, 0.5);
    assert_eq!(retried.effort_m, 0.25);
    assert!(retried.outcome.is_none());

    for (tick_s, terminal) in [(0.49, None), (0.51, Some(wall))] {
        let mut sided = Probe::new(&windy, ProbeConfig { tick_s, ..config }).unwrap();
        let reached = sided.step(-1.0).unwrap();
        assert_eq!(reached.outcome.map(|outcome| outcome.terminal), terminal);
    }

    let uniform = field(inlet_m_s, false);
    let mut at_wall = Probe::new(&uniform, config).unwrap();
    let stopped = at_wall.step(-1.0).unwrap();
    assert_eq!(stopped.elapsed_s, 0.5);
    assert_eq!(stopped.effort_m, 0.5);
    assert_eq!(stopped.outcome.unwrap().terminal, wall);
}

#[test]
fn a_probe_keeps_a_positive_gap_to_a_blocked_face_through_the_horizon() {
    let blocked = flow([3, 2, 1], &[[1, 1, 0]], 1.0);
    let config = ProbeConfig {
        start_m: [0.125, 0.375, 0.125],
        target_y_m: 0.375,
        max_lateral_velocity_m_s: 1.0,
        tick_s: 10.0,
        horizon_s: 10.0,
        ..CONFIG
    };
    for steps in [1, 2] {
        let mut probe = Probe::new(
            &blocked,
            ProbeConfig {
                horizon_s: steps as f64 * config.tick_s,
                ..config
            },
        )
        .unwrap();
        let initial = probe.observe();
        let cancel_y_m_s = -initial.ambient_velocity_m_s[1];
        assert_eq!(initial.ambient_velocity_m_s[0], 0.5);
        for step in 1..=steps {
            let state = probe.step(cancel_y_m_s).unwrap();
            assert_eq!(
                state.position_m,
                [0.25, config.start_m[1], config.start_m[2]]
            );
            assert_eq!(state.cell, [0, 1, 0]);
            let elapsed_s = step as f64 * config.tick_s;
            assert_eq!(state.elapsed_s, elapsed_s);
            assert_eq!(state.effort_m, elapsed_s * cancel_y_m_s.abs());
            // X dot = 1 - 4 X. The rounded public position is on the
            // face, but the strictly positive speed measures the gap.
            let expected_x_speed = 0.5 * (-4.0 * elapsed_s).exp();
            assert!(
                (state.ambient_velocity_m_s[0] / expected_x_speed - 1.0).abs()
                    < 32.0 * f64::EPSILON
            );
            assert_eq!(
                state.outcome.map(|outcome| outcome.terminal),
                (step == steps).then_some(ProbeTerminal::TimedOut)
            );
        }
    }

    let mut probe = Probe::new(
        &blocked,
        ProbeConfig {
            tick_s: 200.0,
            horizon_s: 200.0,
            ..config
        },
    )
    .unwrap();
    let initial = probe.observe();
    // The gap after 200 seconds is smaller than a positive binary64 value.
    assert_eq!(
        probe.step(-initial.ambient_velocity_m_s[1]),
        Err(ProbeError::UnrepresentableMotion { cell: initial.cell })
    );
    assert_eq!(probe.observe(), initial);
}

#[test]
fn commands_preserve_both_signs_near_a_translated_unstable_equilibrium() {
    for sign in [-1.0_f64, 1.0] {
        let origin_y_m = if sign > 0.0 { -0.375 } else { -0.125 };
        let blocked_y = usize::from(sign > 0.0);
        let grid = Grid::new([0.0, origin_y_m, 0.0], [3, 2, 1], 0.25).unwrap();
        for (inlet_m_s, seed_m, decisions_to_contact) in [
            (1.0, 2.0_f64.powi(-58), 1),
            (1.0, 2.0_f64.powi(-58), 8),
            (1.0, 2.0_f64.powi(-200), 8),
            (2.0_f64.powi(-602), 2.0_f64.powi(-500), 8),
        ] {
            let mut occupied = vec![false; grid.cell_count()];
            occupied[grid.index([1, blocked_y, 0]).unwrap()] = true;
            let flow = solve(
                Domain::new(grid, occupied).unwrap(),
                inlet_m_s,
                SolverOptions::default(),
            )
            .unwrap();
            let growth_s_inv = 4.0 * inlet_m_s;
            let contact_s = (0.125 / seed_m).ln() / growth_s_inv;
            let config = ProbeConfig {
                start_m: [0.125, sign * seed_m, 0.125],
                target_y_m: 0.0,
                gate_half_width_m: 0.0625,
                max_lateral_velocity_m_s: inlet_m_s,
                tick_s: 1.0625 * contact_s / decisions_to_contact as f64,
                horizon_s: 1.0625 * contact_s,
                ..CONFIG
            };
            let command_m_s = sign * 0.5 * inlet_m_s;
            let mut probe = Probe::new(&flow, config).unwrap();
            assert_eq!(probe.observe().ambient_velocity_m_s[1], -command_m_s);
            let tolerance = 128.0 * f64::EPSILON * (1.0 + growth_s_inv * contact_s);
            for _ in 1..decisions_to_contact {
                let state = probe.step(command_m_s).unwrap();
                assert_eq!(state.cell, [0, blocked_y, 0]);
                assert!(state.outcome.is_none());
                let y_m = sign * seed_m * (growth_s_inv * state.elapsed_s).exp();
                assert!((state.position_m[1] / y_m - 1.0).abs() <= tolerance);
            }
            let arrived = probe.step(command_m_s).unwrap();
            let face = if sign > 0.0 { Face::YMax } else { Face::YMin };
            assert_eq!(
                arrived.outcome.unwrap().terminal,
                ProbeTerminal::Wall { face }
            );
            assert_eq!(arrived.position_m[1], sign * 0.125);
            assert!((arrived.elapsed_s / contact_s - 1.0).abs() <= tolerance);
            assert_eq!(arrived.cell, [0, blocked_y, 0]);
            // At contact the X gap is the original Y offset. On the slow
            // fixture the ambient SI speed rounds to zero even at that gap.
            let expected_x_speed = growth_s_inv * seed_m;
            if expected_x_speed == 0.0 {
                assert_eq!(arrived.ambient_velocity_m_s[0], 0.0);
            } else {
                assert!(
                    (arrived.ambient_velocity_m_s[0] / expected_x_speed - 1.0).abs() <= tolerance
                );
            }

            let mut at_equilibrium = Probe::new(
                &flow,
                ProbeConfig {
                    start_m: [0.125, 0.0, 0.125],
                    tick_s: config.horizon_s,
                    ..config
                },
            )
            .unwrap();
            let stationary_y = at_equilibrium.step(command_m_s).unwrap();
            assert_eq!(stationary_y.position_m[1], 0.0);
            assert_eq!(
                stationary_y.outcome.unwrap().terminal,
                ProbeTerminal::TimedOut
            );
        }
    }
}

#[test]
fn a_command_can_cancel_the_published_normal_trace_on_a_shared_face() {
    let grid = Grid::new([0.0, -0.5, 0.0], [3, 3, 1], 0.25).unwrap();
    let mut occupied = vec![false; grid.cell_count()];
    occupied[grid.index([1, 0, 0]).unwrap()] = true;
    let flow = solve(
        Domain::new(grid, occupied).unwrap(),
        1.1,
        SolverOptions::default(),
    )
    .unwrap();
    let incoming_cell = [0, 2, 0];
    let command_m_s = flow
        .face_normal_velocity_m_s(incoming_cell, Face::YMin)
        .unwrap();
    assert!(command_m_s < 0.0);
    let start_y_m = 2.0_f64.powi(-70);
    let config = ProbeConfig {
        start_m: [0.125, start_y_m, 0.125],
        finish_x_m: 0.21875,
        target_y_m: 0.125,
        max_lateral_velocity_m_s: 1.0,
        tick_s: 0.03125,
        horizon_s: 0.03125,
        ..CONFIG
    };
    let mut probe = Probe::new(&flow, config).unwrap();
    let state = probe.step(command_m_s).unwrap();
    let expected_y_m = start_y_m * (4.0 * command_m_s * config.horizon_s).exp();
    assert_eq!(state.cell, incoming_cell);
    assert_eq!(state.outcome.unwrap().terminal, ProbeTerminal::TimedOut);
    assert!(state.position_m[1] > 0.0 && state.position_m[1] < start_y_m);
    assert!((state.position_m[1] / expected_y_m - 1.0).abs() <= 8.0 * f64::EPSILON);
}

#[test]
fn subnormal_motion_rounds_only_after_applying_the_physical_speed() {
    let grid = Grid::new([-0.125, 0.0, 0.0], [2, 1, 1], 0.25).unwrap();
    let speed_m_s = 1.75 * f64::MIN_POSITIVE;
    let min_subnormal_m = f64::from_bits(1);
    let flow = solve(
        Domain::new(grid, vec![false; grid.cell_count()]).unwrap(),
        speed_m_s,
        SolverOptions::default(),
    )
    .unwrap();
    let config = ProbeConfig {
        start_m: [-10.0 * min_subnormal_m, 0.125, 0.125],
        finish_x_m: -2.0 * min_subnormal_m,
        target_y_m: 0.125,
        ..CONFIG
    };
    for fraction in [0.375, 0.75] {
        let horizon_s = fraction * 2.0_f64.powi(-52);
        let mut probe = Probe::new(
            &flow,
            ProbeConfig {
                tick_s: horizon_s,
                horizon_s,
                ..config
            },
        )
        .unwrap();
        let arrived = probe.step(0.0).unwrap();
        assert_eq!(arrived.position_m[0], -9.0 * min_subnormal_m);
        assert_eq!(arrived.outcome.unwrap().terminal, ProbeTerminal::TimedOut);
        assert_eq!(arrived.elapsed_s, horizon_s);
    }

    let finish_x_m = -9.0 * min_subnormal_m;
    let horizon_s = 0.625 * 2.0_f64.powi(-52);
    let mut probe = Probe::new(
        &flow,
        ProbeConfig {
            finish_x_m,
            tick_s: horizon_s,
            horizon_s,
            ..config
        },
    )
    .unwrap();
    let arrived = probe.step(0.0).unwrap();
    assert_eq!(arrived.elapsed_s, min_subnormal_m / speed_m_s);
    assert_eq!(arrived.position_m[0], finish_x_m);
    assert_eq!(
        arrived.outcome.unwrap().terminal,
        ProbeTerminal::Finished { gate_hit: true }
    );
}

#[test]
fn affine_finishes_do_not_jump_an_unresolved_ordinary_decision() {
    let blocked = flow([3, 2, 1], &[[1, 1, 0]], 1.0);
    for (start_m, finish_x_m, near_tick_s, finish_is_earlier) in [
        (
            [1.0 / 128.0, 0.375, 0.125],
            1.0 / 32.0,
            0.02544567357748558,
            false,
        ),
        (
            [1.0 / 128.0, 0.125, 0.125],
            0.25390625,
            0.1675470054732979,
            true,
        ),
    ] {
        for delta_s in [-2.0e-14, 0.0, 2.0e-14] {
            let mut probe = Probe::new(
                &blocked,
                ProbeConfig {
                    start_m,
                    finish_x_m,
                    tick_s: near_tick_s + delta_s,
                    horizon_s: 0.5,
                    max_lateral_velocity_m_s: 1.0,
                    ..CONFIG
                },
            )
            .unwrap();
            let initial = probe.observe();
            let result = probe.step(0.5);
            if delta_s == 0.0 && matches!(result, Err(ProbeError::UnrepresentableMotion { .. })) {
                assert_eq!(probe.observe(), initial);
                continue;
            }
            let arrived = result.unwrap();
            assert_eq!(
                arrived.outcome.is_some(),
                delta_s > 0.0 || (delta_s == 0.0 && finish_is_earlier)
            );
        }
    }
}

#[test]
fn nonuniform_subnormal_inlet_retains_the_normalized_face_shape() {
    let inlet_m_s = f64::from_bits(1);
    let horizon_s = 2.0_f64.powi(1023);
    for sign in [-1.0_f64, 1.0] {
        let lower_lane = usize::from(sign < 0.0);
        let origin_y_m = if sign > 0.0 { -0.5 } else { -1.5 };
        let grid = Grid::new([0.0, origin_y_m, 0.0], [3, 2, 1], 1.0).unwrap();
        let mut occupied = vec![false; grid.cell_count()];
        occupied[grid.index([1, 1 - lower_lane, 0]).unwrap()] = true;
        let flow = solve(
            Domain::new(grid, occupied).unwrap(),
            inlet_m_s,
            SolverOptions::default(),
        )
        .unwrap();
        let config = ProbeConfig {
            start_m: [2.5, 0.0, 0.5],
            finish_x_m: 2.75,
            target_y_m: 0.0,
            gate_half_width_m: 0.125,
            max_lateral_velocity_m_s: inlet_m_s,
            tick_s: horizon_s,
            horizon_s,
        };
        let mut probe = Probe::new(&flow, config).unwrap();
        assert_eq!(probe.observe().ambient_velocity_m_s[1], 0.0);
        let arrived = probe.step(0.0).unwrap();
        assert_eq!(arrived.cell, [2, lower_lane, 0]);
        assert_eq!(arrived.outcome.unwrap().terminal, ProbeTerminal::TimedOut);
        let expected_y_m = sign * 0.5 * (0.5 * inlet_m_s.mul_add(horizon_s, 0.0)).exp_m1();
        assert!((arrived.position_m[1] / expected_y_m - 1.0).abs() <= 64.0 * f64::EPSILON);
    }
}

#[test]
fn seam_uncertainty_cannot_award_a_finish_pending_a_wall_contact() {
    let blocked = flow([3, 2, 1], &[[1, 1, 0]], 1.0);
    for tick_s in [0.25, 0.0625] {
        for y_offset_m in [-1.0e-12, 0.0, 1.0e-12] {
            let config = ProbeConfig {
                start_m: [0.06396484375, 0.09301757812500085 + y_offset_m, 0.125],
                finish_x_m: 0.2500000000000018,
                tick_s,
                horizon_s: 0.25,
                max_lateral_velocity_m_s: 1.0,
                ..CONFIG
            };
            let mut probe = Probe::new(&blocked, config).unwrap();
            let mut result = None;
            for _ in 0..4 {
                let previous = probe.observe();
                match probe.step(-0.6279296875) {
                    Ok(observed) if observed.outcome.is_none() => continue,
                    Ok(observed) => result = observed.outcome.map(|outcome| outcome.terminal),
                    Err(ProbeError::UnrepresentableMotion { .. }) if y_offset_m == 0.0 => {
                        assert_eq!(probe.observe(), previous);
                        result = Some(ProbeTerminal::Wall { face: Face::YMin });
                    }
                    Err(error) => panic!("tick {tick_s}, offset {y_offset_m}: {error}"),
                }
                break;
            }
            let expected = if y_offset_m > 0.0 {
                ProbeTerminal::Finished { gate_hit: false }
            } else {
                ProbeTerminal::Wall { face: Face::YMin }
            };
            assert_eq!(result, Some(expected), "tick {tick_s}, offset {y_offset_m}");
        }
    }
}

#[test]
fn fractional_subnormal_motion_accumulates_before_triggering_a_finish() {
    let min_subnormal_m = f64::from_bits(1);
    let grid = Grid::new([-0.125, 0.0, 0.0], [2, 1, 1], 0.25).unwrap();
    let uniform = solve(
        Domain::new(grid, vec![false; grid.cell_count()]).unwrap(),
        f64::MIN_POSITIVE,
        SolverOptions::default(),
    )
    .unwrap();
    // The quarter-quantum update used to stall, while the three-quarter-
    // quantum update rounded up on every hold and finished a tick early.
    for (start_units, tick_s, ticks) in [
        (-2.0, 2.0_f64.powi(-54), 4),
        (-4.0, 3.0 * 2.0_f64.powi(-54), 4),
        (-2.0, 2.0_f64.powi(-52), 1),
    ] {
        let config = ProbeConfig {
            start_m: [start_units * min_subnormal_m, 0.125, 0.125],
            finish_x_m: -min_subnormal_m,
            target_y_m: 0.125,
            tick_s,
            horizon_s: 8.0 * tick_s,
            ..CONFIG
        };
        let mut probe = Probe::new(&uniform, config).unwrap();
        for tick in 1..=ticks {
            let observed = probe.step(0.0).unwrap();
            let units = start_units + (tick as f64 * tick_s) * 2.0_f64.powi(52);
            assert_eq!(
                observed.position_m[0],
                units.round_ties_even() * min_subnormal_m
            );
            assert_eq!(observed.elapsed_s, tick as f64 * tick_s);
            assert_eq!(
                observed.outcome.map(|outcome| outcome.terminal),
                (tick == ticks).then_some(ProbeTerminal::Finished { gate_hit: true })
            );
        }
    }
}

#[test]
fn a_large_grid_offset_cannot_discard_every_held_increment() {
    let edge_m = 2.0_f64.powi(40);
    let x_m = 2.0_f64.powi(-20);
    let grid = Grid::new([-edge_m, 0.0, 0.0], [2, 1, 1], edge_m).unwrap();
    let uniform = solve(
        Domain::new(grid, vec![false; grid.cell_count()]).unwrap(),
        1.0,
        SolverOptions::default(),
    )
    .unwrap();
    let tick_s = 2.0_f64.powi(-80);
    let mut probe = Probe::new(
        &uniform,
        ProbeConfig {
            start_m: [x_m, edge_m / 2.0, edge_m / 2.0],
            finish_x_m: x_m.next_up(),
            target_y_m: edge_m / 2.0,
            gate_half_width_m: edge_m / 4.0,
            tick_s,
            horizon_s: 512.0 * tick_s,
            ..CONFIG
        },
    )
    .unwrap();
    // Each increment fits in the widened tail even while the two-word
    // offset stays fixed. It takes 256 increments to reach the finish.
    for tick in 1..=256 {
        let observed = probe.step(0.0).unwrap();
        assert_eq!(observed.elapsed_s, f64::from(tick) * tick_s);
        assert_eq!(
            observed.position_m[0],
            if tick <= 128 { x_m } else { x_m.next_up() }
        );
        assert_eq!(
            observed.outcome.map(|outcome| outcome.terminal),
            (tick == 256).then_some(ProbeTerminal::Finished { gate_hit: true })
        );
    }
}

#[test]
fn a_constant_second_hold_preserves_affine_crossing_uncertainty() {
    let blocked = flow([3, 2, 1], &[[1, 1, 0]], 1.0);
    let mut probe = Probe::new(
        &blocked,
        ProbeConfig {
            start_m: [0.06396484375, 0.09301757812545472, 0.125],
            finish_x_m: 0.2500000000009095,
            tick_s: 0.11633177034068579,
            horizon_s: 0.5,
            max_lateral_velocity_m_s: 1.0,
            ..CONFIG
        },
    )
    .unwrap();
    let command_m_s = -0.6279296875;
    let first = probe.step(command_m_s).unwrap();
    assert_eq!(first.cell, [1, 0, 0]);
    assert!(first.outcome.is_none());
    match probe.step(command_m_s) {
        Ok(observed) => assert_eq!(
            observed.outcome.unwrap().terminal,
            ProbeTerminal::Wall { face: Face::YMin }
        ),
        Err(ProbeError::UnrepresentableMotion { .. }) => assert_eq!(probe.observe(), first),
        Err(error) => panic!("unexpected second-hold failure: {error}"),
    }
    probe.reset();
    assert_eq!(probe.step(command_m_s).unwrap(), first);
}

#[test]
fn a_fractional_subnormal_offset_updates_the_published_gate_error() {
    let grid = Grid::new([-0.125, -0.125, 0.0], [2, 1, 1], 0.25).unwrap();
    let flow = solve(
        Domain::new(grid, vec![false; grid.cell_count()]).unwrap(),
        0.5,
        SolverOptions::default(),
    )
    .unwrap();
    let min_subnormal_m = f64::from_bits(1);
    let horizon_s = 2.0_f64.powi(-53);
    let mut probe = Probe::new(
        &flow,
        ProbeConfig {
            start_m: [-2.0_f64.powi(-55), min_subnormal_m, 0.125],
            finish_x_m: 2.0_f64.powi(-55),
            target_y_m: 0.0,
            gate_half_width_m: min_subnormal_m,
            max_lateral_velocity_m_s: 8.0 * f64::MIN_POSITIVE,
            tick_s: horizon_s,
            horizon_s,
        },
    )
    .unwrap();
    let state = probe.step(f64::MIN_POSITIVE).unwrap();
    let outcome = state.outcome.unwrap();
    // The endpoint is 1.5 units above the center. The even publication is 2.
    assert_eq!(state.position_m[1], 2.0 * min_subnormal_m);
    assert_eq!(outcome.target_error_m, 2.0 * min_subnormal_m);
    assert_eq!(
        outcome.terminal,
        ProbeTerminal::Finished { gate_hit: false }
    );
}

#[test]
fn a_constant_arc_survives_an_unrelated_tiny_voxel_split() {
    let command_m_s = f64::from_bits(1);
    for origin_x_m in [-0.015625, -0.0078125] {
        let grid = Grid::new([origin_x_m, 0.0, 0.0], [16, 1, 1], 0.0625).unwrap();
        let flow = solve(
            Domain::new(grid, vec![false; grid.cell_count()]).unwrap(),
            0.25,
            SolverOptions::default(),
        )
        .unwrap();
        for direction in [-1.0, 1.0] {
            let config = ProbeConfig {
                start_m: [direction * 2.0_f64.powi(-100), 0.03125, 0.03125],
                finish_x_m: 0.125,
                target_y_m: 0.03125,
                gate_half_width_m: 0.015625,
                max_lateral_velocity_m_s: command_m_s,
                tick_s: 0.1875,
                horizon_s: 1.0,
            };
            let mut probe = Probe::new(&flow, config).unwrap();
            for index in 1..=2 {
                let observation = probe.step(command_m_s).unwrap();
                assert_eq!(observation.elapsed_s, f64::from(index) * config.tick_s);
                assert!(observation.outcome.is_none());
            }
            let finish = probe.step(command_m_s).unwrap();
            assert_eq!(finish.elapsed_s, 0.5);
            let effort_m = if direction < 0.0 { command_m_s } else { 0.0 };
            assert_eq!(finish.effort_m, effort_m);
            assert_eq!(
                finish.outcome.unwrap().terminal,
                ProbeTerminal::Finished { gate_hit: true }
            );
        }
    }
}

#[test]
fn a_representable_affine_subnormal_step_can_cross_a_decision() {
    let q = f64::from_bits(1);
    for (sign, origin_y_m, blocked_y, active_y, face) in [
        (1.0, -0.5, 0, 2, Face::YMin),
        (-1.0, -0.25, 2, 0, Face::YMax),
    ] {
        let grid = Grid::new([0.0, origin_y_m, 0.0], [3, 3, 1], 0.25).unwrap();
        let mut solid = vec![false; grid.cell_count()];
        solid[grid.index([1, blocked_y, 0]).unwrap()] = true;
        let flow = solve(
            Domain::new(grid, solid).unwrap(),
            1.0,
            SolverOptions::default(),
        )
        .unwrap();
        let source = [0, active_y, 0];
        let command = sign * flow.face_normal_velocity_m_s(source, face).unwrap();
        let config = ProbeConfig {
            start_m: [0.125, sign * 64.0 * q, 0.125],
            finish_x_m: 0.21875,
            target_y_m: 0.0,
            max_lateral_velocity_m_s: 1.0,
            tick_s: 0.0078125,
            horizon_s: 0.03125,
            ..CONFIG
        };
        let mut probe = Probe::new(&flow, config).unwrap();
        for index in 1..=4 {
            let state = probe.step(command).unwrap();
            let expected_y = sign * 64.0 * (-4.0 * command.abs() * state.elapsed_s).exp() * q;
            assert!((state.position_m[1] - expected_y).abs() <= f64::from(index) * q);
            assert_eq!(state.cell, source);
            assert_eq!(
                state.outcome.map(|outcome| outcome.terminal),
                (index == 4).then_some(ProbeTerminal::TimedOut)
            );
        }
    }
}

#[test]
fn a_constant_seam_quotient_cannot_advance_a_finish_past_an_ordinary_decision() {
    let grid = Grid::new([-0.125, 0.0, 0.0], [8, 1, 1], 0.25).unwrap();
    let uniform = solve(
        Domain::new(grid, vec![false; grid.cell_count()]).unwrap(),
        3.0,
        SolverOptions::default(),
    )
    .unwrap();
    for start_x_m in [
        -2.0_f64.powi(-160),
        -2.0_f64.powi(-90),
        0.0,
        2.0_f64.powi(-90),
    ] {
        let mut probe = Probe::new(
            &uniform,
            ProbeConfig {
                start_m: [start_x_m, 0.125, 0.125],
                finish_x_m: 0.375,
                tick_s: 0.125,
                horizon_s: 1.0,
                ..CONFIG
            },
        )
        .unwrap();
        // The exact arrival time is (0.375 - start_x_m) / 3.
        let observed = probe.step(0.0).unwrap();
        assert_eq!(observed.outcome.is_some(), start_x_m >= 0.0);
    }
}

#[test]
fn an_ordinary_decision_precedes_a_finish_with_the_same_rounded_time() {
    let q = f64::from_bits(1);
    let grid = Grid::new([-0.125, 0.0, 0.0], [2, 1, 1], 1.0).unwrap();
    let flow = solve(
        Domain::new(grid, vec![false; grid.cell_count()]).unwrap(),
        3.0,
        SolverOptions::default(),
    )
    .unwrap();
    let config = ProbeConfig {
        start_m: [-q, 0.5, 0.5],
        finish_x_m: 0.375,
        target_y_m: 0.5,
        tick_s: 0.125,
        horizon_s: 1.0,
        ..CONFIG
    };
    let mut probe = Probe::new(&flow, config).unwrap();
    // The finish is q/3 seconds later than the ordinary decision.
    let decision = probe.step(0.0).unwrap();
    assert_eq!(decision.elapsed_s, 0.125);
    assert_eq!(decision.position_m, [config.finish_x_m, 0.5, 0.5]);
    assert_eq!(decision.cell, [0; 3]);
    assert_eq!(decision.effort_m, 0.0);
    assert!(decision.outcome.is_none());
    assert_eq!(
        probe.step(0.0),
        Err(ProbeError::UnrepresentableMotion {
            cell: decision.cell
        })
    );
    assert_eq!(probe.observe(), decision);

    let mut simultaneous = Probe::new(
        &flow,
        ProbeConfig {
            start_m: [0.0, 0.5, 0.5],
            ..config
        },
    )
    .unwrap();
    let finish = simultaneous.step(0.0).unwrap();
    assert_eq!(finish.elapsed_s, decision.elapsed_s);
    assert_eq!(finish.position_m, decision.position_m);
    assert_eq!(
        finish.outcome.unwrap().terminal,
        ProbeTerminal::Finished { gate_hit: true }
    );
}

#[test]
fn a_finish_projects_its_retained_phase_on_the_incoming_side_of_a_face() {
    let q = f64::from_bits(1);
    let flow = flow([2, 2, 1], &[], 2.0);
    // The finish precedes the Y face by q/2 seconds in both directions.
    for (start_y_m, command_m_s, source_y) in [(0.1875, 1.0, 0), (0.3125, -1.0, 1)] {
        let mut probe = Probe::new(
            &flow,
            ProbeConfig {
                start_m: [q, start_y_m, 0.125],
                finish_x_m: 0.125,
                target_y_m: 0.25,
                gate_half_width_m: q,
                max_lateral_velocity_m_s: 1.0,
                tick_s: 0.25,
                horizon_s: 0.25,
            },
        )
        .unwrap();
        let finish = probe.step(command_m_s).unwrap();
        assert_eq!(finish.elapsed_s, 0.0625);
        assert_eq!(finish.position_m, [0.125, 0.25, 0.125]);
        assert_eq!(finish.cell, [0, source_y, 0]);
        assert_eq!(finish.effort_m, 0.0625);
        let outcome = finish.outcome.unwrap();
        assert_eq!(outcome.target_error_m, 0.0);
        assert_eq!(outcome.terminal, ProbeTerminal::Finished { gate_hit: true });
    }
}

#[test]
fn a_nondyadic_finish_rounds_its_exact_gate_projection() {
    for sign in [-1.0, 1.0] {
        let grid = Grid::new(
            [0.0, if sign > 0.0 { 0.0 } else { -2.0 }, 0.0],
            [2, 2, 1],
            1.0,
        )
        .unwrap();
        let flow = solve(
            Domain::new(grid, vec![false; grid.cell_count()]).unwrap(),
            3.0,
            SolverOptions::default(),
        )
        .unwrap();
        for (start_y_m, target_y_m, half_width_m, error_m) in [
            (0.125 - 2.0_f64.powi(-54), 1.125, 0.5, 0.5),
            (0.125, 0.625, 2.0_f64.powi(-110), 0.0),
        ] {
            let mut probe = Probe::new(
                &flow,
                ProbeConfig {
                    start_m: [0.125, sign * start_y_m, 0.5],
                    finish_x_m: 0.625,
                    target_y_m: sign * target_y_m,
                    gate_half_width_m: half_width_m,
                    max_lateral_velocity_m_s: 3.0,
                    tick_s: 0.25,
                    horizon_s: 1.0,
                },
            )
            .unwrap();
            // The phase 1/6 is non-dyadic, but the lateral displacement is exactly 0.5 m.
            let finish = probe.step(sign * 3.0).unwrap();
            assert_eq!(finish.position_m, [0.625, sign * 0.625, 0.5]);
            assert_eq!(finish.cell, [0, usize::from(sign < 0.0), 0]);
            assert_eq!(finish.elapsed_s, 1.0 / 6.0);
            assert_eq!(finish.effort_m, 0.5);
            let outcome = finish.outcome.unwrap();
            assert_eq!(outcome.target_error_m, error_m);
            assert_eq!(outcome.terminal, ProbeTerminal::Finished { gate_hit: true });
            assert_eq!(
                outcome.score,
                1.0 + 0.5 * ((1.0 - error_m / half_width_m) + (1.0 - 1.0 / 6.0))
            );
        }
    }
}

#[test]
fn a_nondyadic_terminal_charge_preserves_the_previous_held_effort() {
    let grid = Grid::new([0.0; 3], [2, 1, 1], 1.0).unwrap();
    let flow = solve(
        Domain::new(grid, vec![false; grid.cell_count()]).unwrap(),
        3.0,
        SolverOptions::default(),
    )
    .unwrap();
    let error_m = 11.0 / 96.0;
    let mut probe = Probe::new(
        &flow,
        ProbeConfig {
            start_m: [0.125, 0.5, 0.5],
            finish_x_m: 0.625,
            target_y_m: 0.5,
            gate_half_width_m: error_m,
            max_lateral_velocity_m_s: 2.0,
            tick_s: 0.125,
            horizon_s: 1.0,
        },
    )
    .unwrap();
    let decision = probe.step(0.25).unwrap();
    assert!(decision.outcome.is_none());
    assert_eq!(decision.effort_m, 1.0 / 32.0);
    let finish = probe.step(2.0).unwrap();
    assert_eq!(finish.position_m, [0.625, 59.0 / 96.0, 0.5]);
    assert_eq!(finish.elapsed_s, 1.0 / 6.0);
    assert_eq!(finish.effort_m, error_m);
    let outcome = finish.outcome.unwrap();
    assert_eq!(outcome.target_error_m, error_m);
    assert_eq!(outcome.terminal, ProbeTerminal::Finished { gate_hit: true });
    assert_eq!(outcome.score, 1.0 + 0.5 * (1.0 - 11.0 / 192.0));
}

fn translated_blocked_lane(origin_m: [f64; 3], edge_m: f64, inlet_m_s: f64, mirror: bool) -> Flow {
    let grid = Grid::new(origin_m, [3, 2, 1], edge_m).unwrap();
    let mut solid = vec![false; grid.cell_count()];
    solid[grid.index([1, usize::from(!mirror), 0]).unwrap()] = true;
    solve(
        Domain::new(grid, solid).unwrap(),
        inlet_m_s,
        SolverOptions::default(),
    )
    .unwrap()
}

fn converging_inlet(speed_m_s: f64) -> Flow {
    let grid = Grid::new([0.0, -0.5625, 0.0], [3, 3, 1], 0.375).unwrap();
    let mut solid = vec![false; grid.cell_count()];
    for cell in [[1, 0, 0], [1, 2, 0]] {
        solid[grid.index(cell).unwrap()] = true;
    }
    let flow = solve(
        Domain::new(grid, solid).unwrap(),
        speed_m_s,
        SolverOptions::default(),
    )
    .unwrap();
    let cell = [0, 1, 0];
    assert_eq!(
        flow.face_normal_velocity_m_s(cell, Face::YMin),
        Some(-speed_m_s)
    );
    assert_eq!(
        flow.face_normal_velocity_m_s(cell, Face::YMax),
        Some(-speed_m_s)
    );
    flow
}

#[test]
fn a_tiny_command_at_ambient_equilibrium_can_miss_the_gate() {
    let flow = converging_inlet(1.3);
    let limit_m_s = 2.0_f64.powi(-120);
    let config = ProbeConfig {
        start_m: [0.125, 0.0, 0.125],
        finish_x_m: 0.140625,
        target_y_m: 0.0,
        gate_half_width_m: 2.0_f64.powi(-130),
        max_lateral_velocity_m_s: limit_m_s,
        tick_s: 1.0 / 64.0,
        horizon_s: 1.0 / 64.0,
    };
    for command_m_s in [-limit_m_s, limit_m_s] {
        let mut probe = Probe::new(&flow, config).unwrap();
        let observed = probe.step(command_m_s).unwrap();
        let outcome = observed.outcome.unwrap();
        assert_eq!(
            outcome.terminal,
            ProbeTerminal::Finished { gate_hit: false }
        );
        let slope_s_inv = -2.6 / 0.375;
        let expected_y_m = command_m_s / slope_s_inv * (slope_s_inv * observed.elapsed_s).exp_m1();
        assert!((observed.position_m[1] / expected_y_m - 1.0).abs() < 16.0 * f64::EPSILON);
        assert_eq!(outcome.target_error_m, observed.position_m[1].abs());
        assert_eq!(observed.effort_m, limit_m_s * observed.elapsed_s);
        assert_eq!(observed.cell, [0, 1, 0]);
    }
}

#[test]
fn stable_decay_from_ambient_equilibrium_keeps_the_tiny_command_in_the_gate() {
    let flow = converging_inlet(1.0);
    let limit_m_s = 2.0_f64.powi(-150);
    let config = ProbeConfig {
        start_m: [0.0625, 0.0, 0.125],
        finish_x_m: 0.25,
        target_y_m: 0.0,
        gate_half_width_m: 2.0_f64.powi(-130),
        max_lateral_velocity_m_s: limit_m_s,
        tick_s: 0.25,
        horizon_s: 0.25,
    };
    for command_m_s in [-limit_m_s, limit_m_s] {
        let mut probe = Probe::new(&flow, config).unwrap();
        let observed = probe.step(command_m_s).unwrap();
        let outcome = observed.outcome.unwrap();
        assert_eq!(outcome.terminal, ProbeTerminal::Finished { gate_hit: true });
        let slope_s_inv = -2.0 / 0.375;
        let exponent = slope_s_inv * observed.elapsed_s;
        assert!(exponent < -0.5);
        let expected_y_m = command_m_s / slope_s_inv * exponent.exp_m1();
        assert!((observed.position_m[1] / expected_y_m - 1.0).abs() < 16.0 * f64::EPSILON);
        assert_eq!(outcome.target_error_m, observed.position_m[1].abs());
    }
}

#[test]
fn sampling_and_observation_retain_wind_on_both_sides_of_equilibrium() {
    let flow = converging_inlet(1.3);
    let gap_m = 2.0_f64.powi(-70);
    for y_m in [-gap_m, 0.0, gap_m] {
        let config = ProbeConfig {
            start_m: [0.125, y_m, 0.125],
            finish_x_m: 0.140625,
            target_y_m: 0.0,
            ..CONFIG
        };
        let probe = Probe::new(&flow, config).unwrap();
        let expected = -2.6 * y_m / 0.375;
        assert_eq!(
            flow.sample_velocity_m_s(config.start_m).unwrap()[1],
            expected
        );
        assert_eq!(probe.observe().ambient_velocity_m_s[1], expected);
    }
}

#[test]
fn a_commanded_hold_preserves_a_tiny_gradient_across_a_wide_cell() {
    let q = f64::from_bits(1);
    for (mirror, start_y_m, command_m_s, face) in [
        (false, 4.0, 1.0, Face::YMax),
        (true, 12.0, -1.0, Face::YMin),
    ] {
        let flow = translated_blocked_lane([0.0; 3], 8.0, 6.0 * q, mirror);
        let cell = [2, usize::from(mirror), 0];
        assert_eq!(flow.face_normal_velocity_m_s(cell, face), Some(3.0 * q));
        let mut probe = Probe::new(
            &flow,
            ProbeConfig {
                start_m: [20.0, start_y_m, 4.0],
                finish_x_m: 22.0,
                target_y_m: start_y_m,
                gate_half_width_m: 1.0,
                max_lateral_velocity_m_s: 1.0,
                tick_s: 0.25,
                horizon_s: 0.5,
            },
        )
        .unwrap();
        for elapsed_s in [0.25, 0.5] {
            let observed = probe.step(command_m_s).unwrap();
            assert_eq!(
                observed.position_m,
                [20.0, start_y_m + command_m_s * elapsed_s, 4.0]
            );
            assert_eq!(observed.cell, cell);
            assert_eq!(observed.elapsed_s, elapsed_s);
            assert_eq!(observed.effort_m, elapsed_s);
            assert_eq!(
                observed.outcome.map(|outcome| outcome.terminal),
                (elapsed_s == 0.5).then_some(ProbeTerminal::TimedOut)
            );
        }
    }
}

#[test]
fn a_subnormal_axial_speed_is_not_rounded_before_clipping_the_hold() {
    let q = f64::from_bits(1);
    let flow = translated_blocked_lane([-2.5, 0.0, 0.0], 1.0, q, false);
    let expected_time_s = 4.0 / 7.0;
    let command_m_s = 0.125;
    let expected_effort_m = command_m_s * expected_time_s;
    let expected_y_m = 0.5 + expected_effort_m;
    for (horizon_s, target_y_m, expected) in [
        (0.75, 0.5625, ProbeTerminal::Finished { gate_hit: false }),
        (0.55, 0.5625, ProbeTerminal::TimedOut),
        (
            0.75,
            expected_y_m,
            ProbeTerminal::Finished { gate_hit: true },
        ),
    ] {
        let config = ProbeConfig {
            start_m: [0.0, 0.5, 0.5],
            finish_x_m: q,
            target_y_m,
            gate_half_width_m: 1.0 / 256.0,
            tick_s: horizon_s,
            horizon_s,
            ..CONFIG
        };
        let mut probe = Probe::new(&flow, config).unwrap();
        let arrived = probe.step(command_m_s).unwrap();
        let outcome = arrived.outcome.unwrap();
        assert_eq!(outcome.terminal, expected);
        let duration_s = expected_time_s.min(horizon_s);
        // The unit-inlet face solve places the midpoint speed within a few
        // binary64 spacings of 7/4. The change across one q is negligible.
        let tolerance = 16.0 * f64::EPSILON;
        assert!((arrived.elapsed_s - duration_s).abs() <= tolerance);
        assert!((arrived.effort_m - command_m_s * duration_s).abs() <= tolerance);
        assert!((arrived.position_m[1] - (0.5 + command_m_s * duration_s)).abs() <= tolerance);
        assert!(
            (outcome.target_error_m - (arrived.position_m[1] - target_y_m).abs()).abs()
                <= tolerance
        );
        let expected_score = match expected {
            ProbeTerminal::Finished { gate_hit: true } => {
                let debit = arrived.effort_m / (config.horizon_s * config.max_lateral_velocity_m_s);
                2.0 - 0.5 * (outcome.target_error_m / config.gate_half_width_m + debit)
            }
            ProbeTerminal::Finished { gate_hit: false } => {
                0.5 * (1.0 - outcome.target_error_m / 2.0)
            }
            _ => 0.0,
        };
        assert!((outcome.score - expected_score).abs() <= tolerance);
    }
}

#[test]
fn an_axial_subnormal_gradient_keeps_the_finish_after_the_decision() {
    let grid = Grid::new([0.0; 3], [8, 4, 1], 1.0).unwrap();
    let mut solid = vec![false; grid.cell_count()];
    solid[grid.index([2, 2, 0]).unwrap()] = true;
    let inlet_m_s = f64::from_bits(0x0005_b5f6_e452_99fa);
    let flow = solve(
        Domain::new(grid, solid).unwrap(),
        inlet_m_s,
        SolverOptions::default(),
    )
    .unwrap();
    let tick_s = f64::from_bits(0x7fd4_22ea_9fa0_cce2);
    let config = ProbeConfig {
        start_m: [2.125, 3.5, 0.5],
        finish_x_m: 2.76171875,
        target_y_m: 3.5,
        gate_half_width_m: 0.25,
        tick_s,
        horizon_s: 2.0 * tick_s,
        ..CONFIG
    };
    let mut probe = Probe::new(&flow, config).unwrap();
    let decision = probe.step(0.0).unwrap();
    assert!(decision.outcome.is_none());
    assert_eq!(decision.elapsed_s, tick_s);
    assert_eq!(decision.position_m, [2.76171875, 3.5, 0.5]);
    assert_eq!(decision.cell, [2, 3, 0]);
    assert_eq!(decision.effort_m, 0.0);
    // The positive phase between the decision and finish is too small
    // to advance the already-published binary64 clock.
    assert_eq!(
        probe.step(0.0),
        Err(ProbeError::UnrepresentableMotion { cell: [2, 3, 0] })
    );
    assert_eq!(probe.observe(), decision);

    let mut earlier_finish = Probe::new(
        &flow,
        ProbeConfig {
            tick_s: tick_s.next_up(),
            ..config
        },
    )
    .unwrap();
    let finished = earlier_finish.step(0.0).unwrap();
    assert_eq!(finished.elapsed_s, tick_s);
    assert_eq!(
        finished.outcome.unwrap().terminal,
        ProbeTerminal::Finished { gate_hit: true }
    );
}

#[test]
fn a_short_affine_hold_rounds_the_displacement_once() {
    let q = f64::from_bits(1);
    let threshold_s = 2.0_f64 / 3.0;
    for (mirror, origin_y_m, sign) in [(false, -0.375, 1.0), (true, -1.625, -1.0)] {
        let flow = translated_blocked_lane([-2.5, origin_y_m, 0.0], 1.0, 4.0 * q, mirror);
        // The initial velocity is signed 3q/4. Its change is negligible
        // relative to the difference between adjacent holds at 2/3 s.
        for (horizon_s, expected_m) in [
            (0.625, 0.0),
            (threshold_s, 0.0),
            (threshold_s.next_up(), q),
            (0.75, q),
        ] {
            let mut probe = Probe::new(
                &flow,
                ProbeConfig {
                    start_m: [0.0, 0.0, 0.5],
                    finish_x_m: 0.25,
                    target_y_m: 0.0,
                    tick_s: horizon_s,
                    horizon_s,
                    ..CONFIG
                },
            )
            .unwrap();
            let arrived = probe.step(0.0).unwrap();
            assert_eq!(arrived.position_m[1], sign * expected_m);
            assert_eq!(arrived.effort_m, 0.0);
            let outcome = arrived.outcome.unwrap();
            assert_eq!(outcome.terminal, ProbeTerminal::TimedOut);
            assert_eq!(outcome.target_error_m, expected_m);
        }
    }
}

#[test]
fn a_short_affine_midpoint_uses_the_direction_of_curvature() {
    let q = f64::from_bits(1);
    for (mirror, origin_y_m, sign) in [(false, -0.25, 1.0), (true, -1.75, -1.0)] {
        let flow = translated_blocked_lane([-2.5, origin_y_m, 0.0], 1.0, 4.0 * q, mirror);
        // At one second the linear displacement has magnitude q/2. The
        // positive gradient makes the exponential displacement larger.
        for (horizon_s, expected) in [(1.0_f64.next_down(), 0.0), (1.0, q), (1.0_f64.next_up(), q)]
        {
            let mut probe = Probe::new(
                &flow,
                ProbeConfig {
                    start_m: [0.0, 0.0, 0.5],
                    finish_x_m: 0.25,
                    target_y_m: 0.0,
                    tick_s: horizon_s,
                    horizon_s,
                    ..CONFIG
                },
            )
            .unwrap();
            let arrived = probe.step(0.0).unwrap();
            assert_eq!(arrived.position_m[1], sign * expected);
            assert_eq!(arrived.outcome.unwrap().target_error_m, expected);
        }
    }
}

#[test]
fn two_short_affine_holds_share_fractional_subnormal_displacement() {
    let q = f64::from_bits(1);
    let flow = translated_blocked_lane([-2.5, -0.375, 0.0], 1.0, 4.0 * q, false);
    let mut probe = Probe::new(
        &flow,
        ProbeConfig {
            start_m: [0.0, 0.0, 0.5],
            finish_x_m: 0.25,
            target_y_m: 0.0,
            tick_s: 0.4,
            horizon_s: 0.8,
            ..CONFIG
        },
    )
    .unwrap();
    let first = probe.step(0.0).unwrap();
    assert_eq!(first.position_m[1], 0.0);
    assert!(first.outcome.is_none());
    let second = probe.step(0.0).unwrap();
    assert_eq!(second.position_m[1], q);
    assert_eq!(second.outcome.unwrap().terminal, ProbeTerminal::TimedOut);
}

#[test]
fn a_translated_short_hold_crosses_a_normal_rounding_midpoint() {
    let q = f64::from_bits(1);
    for (mirror, origin_y_m, sign) in [(false, -0.5, 1.0), (true, -1.5, -1.0)] {
        let flow = translated_blocked_lane([0.0, origin_y_m, 0.0], 1.0, 4.0 * q, mirror);
        for (start_y_m, midpoint_s) in [
            (2.0 * f64::MIN_POSITIVE, 1.0_f64),
            (4.0 * f64::MIN_POSITIVE, 2.0),
        ] {
            for horizon_s in [midpoint_s.next_down(), midpoint_s, midpoint_s.next_up()] {
                let mut probe = Probe::new(
                    &flow,
                    ProbeConfig {
                        start_m: [2.5, sign * start_y_m, 0.5],
                        finish_x_m: 2.75,
                        target_y_m: 0.0,
                        tick_s: horizon_s,
                        horizon_s,
                        ..CONFIG
                    },
                )
                .unwrap();
                let arrived = probe.step(0.0).unwrap();
                // The local velocity starts just above q in magnitude,
                // and the positive slope increases its magnitude further.
                let expected = if horizon_s < midpoint_s {
                    start_y_m
                } else {
                    start_y_m.next_up()
                };
                assert_eq!(arrived.position_m[1], sign * expected);
                assert_eq!(arrived.outcome.unwrap().target_error_m, expected);
            }
        }
    }
}

#[test]
fn a_translated_short_hold_keeps_the_rate_beyond_the_leading_midpoint() {
    let q = f64::from_bits(1);
    for (mirror, origin_y_m, sign) in [(false, -0.5, 1.0), (true, -1.5, -1.0)] {
        let flow = translated_blocked_lane([0.0, origin_y_m, 0.0], 1.0, 4.0 * q, mirror);
        for (horizon_s, expected_m) in [
            (0.5_f64.next_down(), -q),
            (0.5, -q),
            (0.5_f64.next_up(), 0.0),
        ] {
            let mut probe = Probe::new(
                &flow,
                ProbeConfig {
                    start_m: [2.5, -sign * q, 0.5],
                    finish_x_m: 2.75,
                    target_y_m: 0.0,
                    tick_s: horizon_s,
                    horizon_s,
                    ..CONFIG
                },
            )
            .unwrap();
            let timeout = probe.step(0.0).unwrap();
            assert_eq!(timeout.elapsed_s, horizon_s);
            assert_eq!(timeout.position_m[1], sign * expected_m);
            let outcome = timeout.outcome.unwrap();
            assert_eq!(outcome.terminal, ProbeTerminal::TimedOut);
            assert_eq!(outcome.target_error_m, expected_m.abs());
        }
    }
}

#[test]
fn an_interior_decay_preserves_both_sides_of_a_subnormal_equilibrium() {
    let q = f64::from_bits(1);
    for (mirror, origin_y_m, sign) in [(false, -2.0, 1.0), (true, 0.0, -1.0)] {
        let flow = translated_blocked_lane([-2.0, origin_y_m, 0.0], 1.0, 4.0, mirror);
        let cell = [2, usize::from(!mirror), 0];
        // In the unmirrored lane y(t) = -1.5q + (y(0) + 1.5q)*exp(-2t).
        // The position rounds the same way at both times, while the wind differs.
        for (horizon_s, wind_quanta) in [(20.0, [3.0, 3.0]), (0.25, [5.0, 2.0])] {
            for ((start_m, expected_m, error_m), wind) in [(-3.0 * q, -2.0 * q, q), (-q, -q, 0.0)]
                .into_iter()
                .zip(wind_quanta)
            {
                for tick_s in [horizon_s, 0.5 * horizon_s] {
                    let mut probe = Probe::new(
                        &flow,
                        ProbeConfig {
                            start_m: [2.0_f64.powi(-500), sign * start_m, 0.5],
                            finish_x_m: 0.25,
                            target_y_m: -sign * q,
                            gate_half_width_m: q,
                            tick_s,
                            horizon_s,
                            ..CONFIG
                        },
                    )
                    .unwrap();
                    let command = -sign * 3.0 * q;
                    let first = probe.step(command).unwrap();
                    let timeout = if tick_s < horizon_s {
                        assert!(first.outcome.is_none());
                        probe.step(command).unwrap()
                    } else {
                        first
                    };
                    assert_eq!(timeout.position_m[1], sign * expected_m);
                    assert_eq!(timeout.ambient_velocity_m_s[1], sign * wind * q);
                    assert_eq!(timeout.cell, cell);
                    assert_eq!(timeout.elapsed_s, horizon_s);
                    assert_eq!(timeout.effort_m, command.abs() * horizon_s);
                    let outcome = timeout.outcome.unwrap();
                    assert_eq!(outcome.terminal, ProbeTerminal::TimedOut);
                    assert_eq!(outcome.target_error_m, error_m);
                }
            }
        }
    }
}

#[test]
fn a_stable_follow_on_hold_rescales_a_retained_subnormal_rate() {
    let q = f64::from_bits(1);
    let flow = translated_blocked_lane([-32.0, -32.0, 0.0], 16.0, 8.0, false);
    let mut probe = Probe::new(
        &flow,
        ProbeConfig {
            start_m: [2.0_f64.powi(-496), -4.0 * q, 8.0],
            finish_x_m: 4.0,
            target_y_m: -q,
            gate_half_width_m: q,
            tick_s: 256.0,
            horizon_s: 512.0,
            ..CONFIG
        },
    )
    .unwrap();
    let decision = probe.step(-3.0 * q).unwrap();
    assert!(decision.outcome.is_none());
    // The equilibrium is -12q. The first hold leaves a nonzero rate
    // proportional to exp(-64), below one quantum in ordinary rate units.
    let timeout = probe.step(-3.0 * q).unwrap();
    assert_eq!(timeout.position_m[1], -12.0 * q);
    assert_eq!(timeout.ambient_velocity_m_s[1], 3.0 * q);
    assert_eq!(timeout.elapsed_s, 512.0);
    assert_eq!(timeout.effort_m, 1536.0 * q);
    let outcome = timeout.outcome.unwrap();
    assert_eq!(outcome.target_error_m, 11.0 * q);
    assert_eq!(outcome.terminal, ProbeTerminal::TimedOut);
}

#[test]
fn split_decay_resolves_the_ambient_midpoint_or_leaves_the_decision_intact() {
    let q = f64::from_bits(1);
    let flow = translated_blocked_lane([-2.0, -2.0, 0.0], 1.0, 6.0, false);
    // The ambient rate 3q + 6q*exp(-3t) reaches 6.5q at ln(12/7)/3.
    for (bits, wind, near_midpoint) in [
        (0x3fc6_ff47_73e2_5c1c, 7.0, false),
        (0x3fc6_ff47_73e2_5c58, 7.0, true),
        (0x3fc6_ff47_73e2_5c9c, 6.0, false),
    ] {
        let horizon_s = f64::from_bits(bits);
        let mut probe = Probe::new(
            &flow,
            ProbeConfig {
                start_m: [2.0_f64.powi(-500), -3.0 * q, 0.5],
                finish_x_m: 0.25,
                target_y_m: -q,
                gate_half_width_m: q,
                tick_s: 0.5 * horizon_s,
                horizon_s,
                ..CONFIG
            },
        )
        .unwrap();
        let decision = probe.step(-3.0 * q).unwrap();
        match probe.step(-3.0 * q) {
            Ok(timeout) => {
                assert_eq!(timeout.position_m[1], -2.0 * q);
                assert_eq!(timeout.ambient_velocity_m_s[1], wind * q);
                assert_eq!(timeout.outcome.unwrap().terminal, ProbeTerminal::TimedOut);
            }
            Err(ProbeError::UnrepresentableMotion { cell: [2, 1, 0] }) if near_midpoint => {
                assert_eq!(probe.observe(), decision);
            }
            Err(error) => panic!("unexpected decay refusal {error:?}"),
        }
    }
}

#[test]
fn a_short_hold_with_a_large_command_keeps_the_ambient_face_speed() {
    let tick_s = f64::from_bits(1 << 24); // 2^-1050 s
    let gap_m = 2.0_f64.powi(-20);
    for (blocked_row, start_y_m, command_m_s, face) in [
        (1, gap_m, f64::MAX, Face::YMax),
        (0, 0.5 - gap_m, -f64::MAX, Face::YMin),
    ] {
        let flow = flow([3, 2, 1], &[[1, blocked_row, 0]], 2.0_f64.powi(980));
        let cell = [2, 1 - blocked_row, 0];
        let ambient_m_s = flow.face_normal_velocity_m_s(cell, face).unwrap();
        assert!(ambient_m_s.is_finite() && (command_m_s.abs() + ambient_m_s).is_infinite());
        for ticks in [1, 2] {
            let mut probe = Probe::new(
                &flow,
                ProbeConfig {
                    start_m: [0.625, start_y_m, 0.125],
                    max_lateral_velocity_m_s: f64::MAX,
                    tick_s,
                    horizon_s: f64::from(ticks) * tick_s,
                    ..CONFIG
                },
            )
            .unwrap();
            for step in 1..=ticks {
                let observed = probe.step(command_m_s).unwrap();
                let elapsed_s = f64::from(step) * tick_s;
                // The ambient displacement stays below the rounding
                // threshold of the published position during both holds.
                let y_m = start_y_m + command_m_s * elapsed_s;
                assert_eq!(observed.position_m, [0.625, y_m, 0.125]);
                assert_eq!(observed.cell, cell);
                assert_eq!(observed.elapsed_s, elapsed_s);
                assert_eq!(observed.effort_m, command_m_s.abs() * elapsed_s);
                assert_eq!(
                    observed.outcome.map(|outcome| outcome.terminal),
                    (step == ticks).then_some(ProbeTerminal::TimedOut)
                );
            }
        }
    }
}

#[test]
fn a_zero_rounded_constant_seam_time_keeps_the_later_finish() {
    let q = f64::from_bits(1);
    let grid = Grid::new([-1.0, 0.0, 0.0], [3, 1, 1], 1.0).unwrap();
    let flow = solve(
        Domain::new(grid, vec![false; grid.cell_count()]).unwrap(),
        4.0,
        SolverOptions::default(),
    )
    .unwrap();
    let config = ProbeConfig {
        start_m: [-q, 0.5, 0.5],
        finish_x_m: 0.5,
        target_y_m: 0.5,
        gate_half_width_m: 0.25,
        max_lateral_velocity_m_s: 1.0,
        tick_s: 0.25,
        horizon_s: 0.25,
    };
    let mut probe = Probe::new(&flow, config).unwrap();
    let observed = probe.step(0.0).unwrap();
    assert_eq!(observed.elapsed_s, 0.125);
    assert_eq!(observed.position_m, [0.5; 3]);
    assert_eq!(observed.cell, [1, 0, 0]);
    assert_eq!(observed.effort_m, 0.0);
    assert_eq!(
        observed.outcome.unwrap().terminal,
        ProbeTerminal::Finished { gate_hit: true }
    );

    let mut crossing = Probe::new(
        &flow,
        ProbeConfig {
            tick_s: 0.0625,
            ..config
        },
    )
    .unwrap();
    let first = crossing.step(0.0).unwrap();
    assert_eq!(first.elapsed_s, 0.0625);
    assert_eq!(first.position_m, [0.25, 0.5, 0.5]);
    assert_eq!(first.cell, [1, 0, 0]);
    assert!(first.outcome.is_none());

    let mut one_quantum = Probe::new(
        &flow,
        ProbeConfig {
            tick_s: q,
            horizon_s: q,
            ..config
        },
    )
    .unwrap();
    let timeout = one_quantum.step(0.0).unwrap();
    assert_eq!(timeout.elapsed_s, q);
    assert_eq!(timeout.position_m, [3.0 * q, 0.5, 0.5]);
    assert_eq!(timeout.cell, [1, 0, 0]);
    assert_eq!(timeout.outcome.unwrap().terminal, ProbeTerminal::TimedOut);

    let mut terminal = Probe::new(
        &flow,
        ProbeConfig {
            finish_x_m: 0.0,
            ..config
        },
    )
    .unwrap();
    let initial = terminal.observe();
    for _ in 0..2 {
        assert_eq!(
            terminal.step(0.0),
            Err(ProbeError::UnrepresentableMotion { cell: initial.cell })
        );
        assert_eq!(terminal.observe(), initial);
    }
}

#[test]
fn a_finish_at_three_quarters_of_the_smallest_horizon_publishes_its_time() {
    let q = f64::from_bits(1);
    let grid = Grid::new([0.0; 3], [2, 1, 1], 1.0).unwrap();
    let flow = solve(
        Domain::new(grid, vec![false; grid.cell_count()]).unwrap(),
        2.0_f64.powi(1023),
        SolverOptions::default(),
    )
    .unwrap();
    let finish_m = 2.0_f64.powi(-51);
    let mut probe = Probe::new(
        &flow,
        ProbeConfig {
            start_m: [2.0_f64.powi(-53), 0.5, 0.5],
            finish_x_m: finish_m,
            target_y_m: 0.5,
            gate_half_width_m: 0.25,
            max_lateral_velocity_m_s: 1.0,
            tick_s: q,
            horizon_s: q,
        },
    )
    .unwrap();
    let observed = probe.step(0.0).unwrap();
    assert_eq!(observed.elapsed_s, q);
    assert_eq!(observed.position_m, [finish_m, 0.5, 0.5]);
    assert_eq!(observed.cell, [0; 3]);
    assert_eq!(observed.effort_m, 0.0);
    let finished = observed.outcome.unwrap();
    assert_eq!(
        finished.terminal,
        ProbeTerminal::Finished { gate_hit: true }
    );
    assert_eq!(finished.score, 2.0);
}

#[test]
fn a_subnormal_finish_projects_the_gate_and_effort_before_rounding_time() {
    let q = f64::from_bits(1);
    let rate_m_s = 2.0_f64.powi(1023);
    let grid = Grid::new([0.0; 3], [2, 1, 1], 1.0).unwrap();
    let flow = solve(
        Domain::new(grid, vec![false; grid.cell_count()]).unwrap(),
        rate_m_s,
        SolverOptions::default(),
    )
    .unwrap();
    let effort_m = 3.0 * 2.0_f64.powi(-53);
    for sign in [-1.0, 1.0] {
        let config = ProbeConfig {
            start_m: [2.0_f64.powi(-53), 0.5, 0.5],
            finish_x_m: 2.0_f64.powi(-51),
            target_y_m: 0.5 + sign * effort_m,
            gate_half_width_m: 2.0_f64.powi(-54),
            max_lateral_velocity_m_s: rate_m_s,
            tick_s: 8.0 * q,
            horizon_s: 16.0 * q,
        };
        let mut probe = Probe::new(&flow, config).unwrap();
        let observed = probe.step(sign * rate_m_s).unwrap();
        assert_eq!(observed.elapsed_s, q);
        assert_eq!(
            observed.position_m,
            [config.finish_x_m, config.target_y_m, 0.5]
        );
        assert_eq!(observed.effort_m, effort_m);
        assert_eq!(observed.cell, [0; 3]);
        let finish = observed.outcome.unwrap();
        assert_eq!(finish.terminal, ProbeTerminal::Finished { gate_hit: true });
        assert_eq!(finish.target_error_m, 0.0);
        assert_eq!(finish.score, 2.0 - 0.5 * (0.75 / 16.0));
    }

    let mut wall = Probe::new(
        &flow,
        ProbeConfig {
            start_m: [2.0_f64.powi(-53), 1.0 - 2.0_f64.powi(-51), 0.5],
            finish_x_m: 2.0_f64.powi(-51),
            target_y_m: 0.75,
            gate_half_width_m: 0.25,
            max_lateral_velocity_m_s: rate_m_s,
            tick_s: 8.0 * q,
            horizon_s: 16.0 * q,
        },
    )
    .unwrap();
    let tied = wall.step(rate_m_s).unwrap();
    assert_eq!(tied.elapsed_s, q);
    assert_eq!(tied.effort_m, effort_m);
    assert_eq!(tied.position_m, [2.0_f64.powi(-51), 1.0, 0.5]);
    assert_eq!(
        tied.outcome.unwrap().terminal,
        ProbeTerminal::Wall { face: Face::YMax }
    );
}

#[test]
fn a_normal_finish_keeps_a_fractional_quotient_before_publication() {
    let q = f64::from_bits(1);
    let normal = f64::MIN_POSITIVE;
    let flow = flow([2, 1, 1], &[], 4.0);
    // The exact phase is n + q/2 or n + 3q/2. The displayed time
    // rounds in opposite directions, while the exact gate error is q/2.
    for (finish_delta, target_delta, elapsed_delta, effort_delta) in
        [(4.0, 4.0, 0.0, 2.0), (8.0, 6.0, 2.0, 4.0)]
    {
        let config = ProbeConfig {
            start_m: [2.0 * q, 2.0 * q, 0.125],
            finish_x_m: 4.0 * normal + finish_delta * q,
            target_y_m: 3.0 * normal + target_delta * q,
            gate_half_width_m: q,
            max_lateral_velocity_m_s: 3.0,
            tick_s: 0.03125,
            horizon_s: 0.03125,
        };
        let mut probe = Probe::new(&flow, config).unwrap();
        let arrived = probe.step(3.0).unwrap();
        assert_eq!(
            arrived.position_m,
            [config.finish_x_m, config.target_y_m, 0.125]
        );
        assert_eq!(arrived.elapsed_s, normal + elapsed_delta * q);
        assert_eq!(arrived.effort_m, 3.0 * normal + effort_delta * q);
        assert_eq!(arrived.cell, [0; 3]);
        let outcome = arrived.outcome.unwrap();
        assert_eq!(outcome.target_error_m, 0.0);
        assert_eq!(outcome.terminal, ProbeTerminal::Finished { gate_hit: true });
        assert_eq!(outcome.score, 2.0);
    }

    // With a much larger normal leading word, the quotient still has a
    // -q/2 correction. It selects the side of a position and effort midpoint.
    let phase_s = 2.0_f64.powi(-900);
    let spacing_s = phase_s.next_up() - phase_s;
    let rounded_lower_m = 3.0 * phase_s + 2.0 * spacing_s;
    let config = ProbeConfig {
        start_m: [2.0 * q, q, 0.125],
        finish_x_m: 4.0 * phase_s.next_up(),
        target_y_m: rounded_lower_m,
        gate_half_width_m: spacing_s,
        max_lateral_velocity_m_s: 3.0,
        tick_s: 0.03125,
        horizon_s: 0.03125,
    };
    let mut probe = Probe::new(&flow, config).unwrap();
    let arrived = probe.step(3.0).unwrap();
    assert_eq!(arrived.elapsed_s, phase_s.next_up());
    assert_eq!(
        arrived.position_m,
        [config.finish_x_m, rounded_lower_m, 0.125]
    );
    assert_eq!(arrived.effort_m, rounded_lower_m);
    let outcome = arrived.outcome.unwrap();
    assert_eq!(outcome.target_error_m, spacing_s);
    assert_eq!(outcome.terminal, ProbeTerminal::Finished { gate_hit: true });
}

#[test]
fn a_normal_exact_quotient_keeps_all_terms_of_the_terminal_displacement() {
    let q = f64::from_bits(1);
    let flow = flow([2, 1, 1], &[], 2.0);
    let phase_s = 2.0_f64.powi(-900);
    let spacing_s = phase_s.next_up() - phase_s;
    let lower_m = 1.5 * phase_s + spacing_s;
    let config = ProbeConfig {
        start_m: [4.0 * q, q, 0.125],
        finish_x_m: 2.0 * phase_s.next_up(),
        target_y_m: lower_m.next_up(),
        gate_half_width_m: 0.5 * spacing_s,
        max_lateral_velocity_m_s: 1.5,
        tick_s: 0.03125,
        horizon_s: 0.03125,
    };
    let mut probe = Probe::new(&flow, config).unwrap();
    let arrived = probe.step(1.5).unwrap();
    // The exact binary64 pair for the phase has a -2q residual.
    // Its contribution to Y puts the position below a rounding midpoint.
    assert_eq!(arrived.elapsed_s, phase_s.next_up());
    assert_eq!(arrived.position_m, [config.finish_x_m, lower_m, 0.125]);
    assert_eq!(arrived.effort_m, lower_m);
    let outcome = arrived.outcome.unwrap();
    assert_eq!(outcome.target_error_m, config.gate_half_width_m);
    assert_eq!(outcome.terminal, ProbeTerminal::Finished { gate_hit: true });
}

#[test]
fn an_unretained_fractional_remainder_of_a_normal_finish_is_atomic() {
    let q = f64::from_bits(1);
    let normal = f64::MIN_POSITIVE;
    let flow = flow([2, 1, 1], &[], 3.0);
    let mut probe = Probe::new(
        &flow,
        ProbeConfig {
            start_m: [3.0 * q, 3.0 * q, 0.125],
            // The normal arrival n + 5q/3 cannot be held by widened words.
            finish_x_m: 3.0 * normal + 8.0 * q,
            target_y_m: normal + 5.0 * q,
            gate_half_width_m: q,
            max_lateral_velocity_m_s: 1.0,
            tick_s: 0.03125,
            horizon_s: 0.03125,
        },
    )
    .unwrap();
    let initial = probe.observe();
    for _ in 0..2 {
        assert_eq!(
            probe.step(1.0),
            Err(ProbeError::UnrepresentableMotion { cell: initial.cell })
        );
        assert_eq!(probe.observe(), initial);
    }
}

#[test]
fn a_fractional_time_quantum_after_a_decision_preserves_position_and_effort() {
    let q = f64::from_bits(1);
    let unit_m = 2.0_f64.powi(-53);
    let speed_m_s = 2.0_f64.powi(1023);
    let grid = Grid::new([0.0; 3], [2, 1, 1], 1.0).unwrap();
    let flow = solve(
        Domain::new(grid, vec![false; grid.cell_count()]).unwrap(),
        speed_m_s,
        SolverOptions::default(),
    )
    .unwrap();
    let mut probe = Probe::new(
        &flow,
        ProbeConfig {
            start_m: [unit_m, 0.5, 0.5],
            finish_x_m: 8.0 * unit_m,
            target_y_m: 0.5 + unit_m,
            gate_half_width_m: 0.5 * unit_m,
            max_lateral_velocity_m_s: speed_m_s,
            tick_s: q,
            horizon_s: 16.0 * q,
        },
    )
    .unwrap();
    let first = probe.step(speed_m_s).unwrap();
    assert_eq!(first.elapsed_s, q);
    assert_eq!(first.effort_m, 4.0 * unit_m);
    assert_eq!(first.position_m, [5.0 * unit_m, 0.5 + 4.0 * unit_m, 0.5]);
    assert!(first.outcome.is_none());

    let last = probe.step(-speed_m_s).unwrap();
    assert_eq!(last.elapsed_s, 2.0 * q);
    assert_eq!(last.effort_m, 7.0 * unit_m);
    assert_eq!(last.position_m, [8.0 * unit_m, 0.5 + unit_m, 0.5]);
    let finish = last.outcome.unwrap();
    assert_eq!(finish.terminal, ProbeTerminal::Finished { gate_hit: true });
    assert_eq!(finish.target_error_m, 0.0);
    assert_eq!(finish.score, 2.0 - 0.5 * (1.75 / 16.0));
}

#[test]
fn an_unretained_fractional_time_quantum_refuses_the_terminal_atomically() {
    let q = f64::from_bits(1);
    let unit_m = 2.0_f64.powi(-53);
    let speed_m_s = 1.5 * 2.0_f64.powi(1023);
    let grid = Grid::new([0.0; 3], [2, 1, 1], 1.0).unwrap();
    let flow = solve(
        Domain::new(grid, vec![false; grid.cell_count()]).unwrap(),
        speed_m_s,
        SolverOptions::default(),
    )
    .unwrap();
    let mut probe = Probe::new(
        &flow,
        ProbeConfig {
            start_m: [unit_m, 0.5, 0.5],
            // The time 5q/6 has a factor of three in its denominator.
            finish_x_m: 6.0 * unit_m,
            target_y_m: 0.5,
            gate_half_width_m: 0.25,
            max_lateral_velocity_m_s: speed_m_s,
            tick_s: 8.0 * q,
            horizon_s: 16.0 * q,
        },
    )
    .unwrap();
    let initial = probe.observe();
    for _ in 0..2 {
        assert_eq!(
            probe.step(speed_m_s),
            Err(ProbeError::UnrepresentableMotion { cell: initial.cell })
        );
        assert_eq!(probe.observe(), initial);
    }
}

#[test]
fn a_subnormal_hold_keeps_fractional_displacement_at_a_normal_speed() {
    let q = f64::from_bits(1);
    let start_y_m = 2.0 * f64::MIN_POSITIVE;
    let flow = translated_blocked_lane([0.0, -0.625, 0.0], 1.0, 4.0, false);
    let mut probe = Probe::new(
        &flow,
        ProbeConfig {
            start_m: [2.5, start_y_m, 0.5],
            finish_x_m: 2.75,
            target_y_m: 0.0,
            max_lateral_velocity_m_s: 1.0,
            tick_s: q,
            horizon_s: q,
            ..CONFIG
        },
    )
    .unwrap();
    let arrived = probe.step(0.0).unwrap();
    // At 1.25 m/s a hold of q seconds moves beyond the q-metre midpoint.
    assert_eq!(arrived.position_m[1], start_y_m.next_up());
    assert_eq!(arrived.outcome.unwrap().target_error_m, start_y_m.next_up());
}

#[test]
fn a_subnormal_affine_time_scale_preserves_normal_displacement() {
    let q = f64::from_bits(1);
    let inlet = translated_blocked_lane([0.0, -0.25, 0.0], 1.0, q, false);
    let limit_m_s = 2.0_f64.powi(100);
    for sign in [-1.0, 1.0] {
        let midpoint_limit_m_s = limit_m_s.next_up();
        let midpoint_effort_m = 3.0 * q * midpoint_limit_m_s;
        // The linear command is exactly halfway. The positive ambient
        // rate increases Y even when the command is negative.
        let midpoint_y_m = if sign < 0.0 {
            -midpoint_effort_m.next_down()
        } else {
            midpoint_effort_m
        };
        for (limit_m_s, tick_s, expected_y_m) in [
            (limit_m_s, q, sign * q * limit_m_s),
            (limit_m_s, 3.0 * q, sign * 3.0 * q * limit_m_s),
            (limit_m_s, 5.0 * q, sign * 5.0 * q * limit_m_s),
            (midpoint_limit_m_s, 3.0 * q, midpoint_y_m),
        ] {
            let mut probe = Probe::new(
                &inlet,
                ProbeConfig {
                    start_m: [2.25, 0.0, 0.5],
                    finish_x_m: 2.75,
                    target_y_m: 0.0,
                    gate_half_width_m: 0.125,
                    max_lateral_velocity_m_s: limit_m_s,
                    tick_s,
                    horizon_s: tick_s,
                },
            )
            .unwrap();
            let displacement_m = tick_s * limit_m_s;
            let timeout = probe.step(sign * limit_m_s).unwrap();
            assert_eq!(timeout.position_m, [2.25, expected_y_m, 0.5]);
            assert_eq!(timeout.elapsed_s, tick_s);
            assert_eq!(timeout.effort_m, displacement_m);
            assert_eq!(timeout.cell, [2, 0, 0]);
            let outcome = timeout.outcome.unwrap();
            assert_eq!(outcome.target_error_m, expected_y_m.abs());
            assert_eq!(outcome.terminal, ProbeTerminal::TimedOut);
        }
    }
}

#[test]
fn a_solved_affine_equilibrium_can_block_the_finish_until_timeout() {
    let grid = Grid::new([0.0; 3], [4, 3, 2], 1.0).unwrap();
    let mut solid = vec![false; grid.cell_count()];
    for cell in [[1, 1, 0], [1, 1, 1], [2, 0, 0], [2, 0, 1], [2, 2, 1]] {
        solid[grid.index(cell).unwrap()] = true;
    }
    let flow = solve(
        Domain::new(grid, solid).unwrap(),
        1.0,
        SolverOptions::default(),
    )
    .unwrap();
    let cell = [0; 3];
    let lower_m_s = -flow.face_normal_velocity_m_s(cell, Face::XMin).unwrap();
    let upper_m_s = flow.face_normal_velocity_m_s(cell, Face::XMax).unwrap();
    let slope_s_inv = upper_m_s - lower_m_s;
    let equilibrium_m = -lower_m_s / slope_s_inv;
    assert!((0.98..0.99).contains(&equilibrium_m));
    let config = ProbeConfig {
        start_m: [0.74, 0.5, 0.5],
        finish_x_m: 0.99,
        target_y_m: 0.5,
        gate_half_width_m: 0.5,
        max_lateral_velocity_m_s: 1.0,
        tick_s: 0.3,
        horizon_s: 0.3,
    };
    let mut probe = Probe::new(&flow, config).unwrap();
    let timeout = probe.step(0.0).unwrap();
    let expected_x_m = equilibrium_m
        + (config.start_m[0] - equilibrium_m) * (slope_s_inv * config.horizon_s).exp();
    assert!((0.8044..0.8046).contains(&expected_x_m));
    close(timeout.position_m[0], expected_x_m);
    assert_eq!(timeout.elapsed_s, 0.3);
    assert_eq!(timeout.effort_m, 0.0);
    assert_eq!(timeout.cell, cell);
    let outcome = timeout.outcome.unwrap();
    assert_eq!(outcome.terminal, ProbeTerminal::TimedOut);
    assert_eq!(outcome.score, 0.0);

    let mut reachable = Probe::new(
        &flow,
        ProbeConfig {
            finish_x_m: 0.8,
            ..config
        },
    )
    .unwrap();
    let finish = reachable.step(0.0).unwrap();
    assert_eq!(finish.position_m[0], 0.8);
    assert!(finish.elapsed_s < 0.3);
    assert_eq!(finish.cell, cell);
    assert!(matches!(
        finish.outcome.unwrap().terminal,
        ProbeTerminal::Finished { .. }
    ));
}

#[test]
fn a_retained_affine_face_gap_survives_a_second_hold() {
    let edge_m = 0.25_f64.next_up();
    let origin_x_m = -3.0 * edge_m;
    let grid = Grid::new([origin_x_m, -edge_m, 0.0], [5, 3, 1], edge_m).unwrap();
    let mut solid = vec![false; grid.cell_count()];
    solid[grid.index([3, 1, 0]).unwrap()] = true;
    let build = |speed_m_s| {
        solve(
            Domain::new(grid, solid.clone()).unwrap(),
            speed_m_s,
            SolverOptions::default(),
        )
        .unwrap()
    };
    let unit_flow = build(1.0);
    let cell = [2, 1, 0];
    let lower = -unit_flow
        .face_normal_velocity_m_s(cell, Face::XMin)
        .unwrap();
    let flow = build(edge_m / lower);
    assert_eq!(
        flow.face_normal_velocity_m_s(cell, Face::XMin),
        Some(-edge_m)
    );
    assert_eq!(flow.face_normal_velocity_m_s(cell, Face::XMax), Some(0.0));

    let face_x_m = 3.0_f64.mul_add(edge_m, origin_x_m);
    assert_ne!(face_x_m, 0.0);
    let half_edge_m = 0.5 * edge_m;
    for (horizon_s, expected_speed_m_s) in [
        (710.25, 4.3576690222594e-310),
        (711.0, 2.058417094031e-310),
        // The remaining gap at 744 s is positive but smaller than half
        // a binary64 quantum. It still fits in the widened position tail.
        (744.0, 0.0),
    ] {
        let config = ProbeConfig {
            start_m: [-half_edge_m, half_edge_m, half_edge_m],
            finish_x_m: 1.5 * edge_m,
            target_y_m: half_edge_m,
            gate_half_width_m: 0.25 * edge_m,
            max_lateral_velocity_m_s: 1.0,
            tick_s: 710.0,
            horizon_s,
        };
        let mut split = Probe::new(&flow, config).unwrap();
        let decision = split.step(0.0).unwrap();
        assert_eq!(decision.elapsed_s, 710.0);
        assert_eq!(decision.cell, cell);
        assert_eq!(decision.position_m, [face_x_m, half_edge_m, half_edge_m]);
        assert_eq!(
            decision.ambient_velocity_m_s,
            [5.5953577820939e-310, 0.0, 0.0]
        );
        assert!(decision.outcome.is_none());

        let timeout = split.step(0.0).unwrap();
        assert_eq!(timeout.elapsed_s, horizon_s);
        assert_eq!(timeout.cell, cell);
        assert_eq!(timeout.position_m, decision.position_m);
        // The signed gap equals the axial speed for x' = face_x - x.
        assert_eq!(timeout.ambient_velocity_m_s, [expected_speed_m_s, 0.0, 0.0]);
        assert_eq!(timeout.effort_m, 0.0);
        assert_eq!(timeout.outcome.unwrap().terminal, ProbeTerminal::TimedOut);
        let mut continuous = Probe::new(
            &flow,
            ProbeConfig {
                tick_s: horizon_s,
                ..config
            },
        )
        .unwrap();
        assert_eq!(timeout, continuous.step(0.0).unwrap());
    }
}

#[test]
fn a_translated_outlet_keeps_the_third_gap_word_through_terminal_publication() {
    let edge_m = 0.25_f64.next_up();
    let grid = Grid::new([-0.25, 0.0, 0.0], [3, 6, 1], edge_m).unwrap();
    let flow = solve(
        Domain::new(grid, vec![false; grid.cell_count()]).unwrap(),
        1.0,
        SolverOptions::default(),
    )
    .unwrap();
    let elapsed_s = 0.5_f64.next_up();
    let mut probe = Probe::new(
        &flow,
        ProbeConfig {
            start_m: [2.0_f64.powi(-110), 0.75, 0.125],
            finish_x_m: grid.upper_m()[0],
            target_y_m: 0.75,
            gate_half_width_m: elapsed_s,
            max_lateral_velocity_m_s: 1.0,
            tick_s: 1.0,
            horizon_s: 1.0,
        },
    )
    .unwrap();
    let observed = probe.step(1.0).unwrap();
    let outcome = observed.outcome.unwrap();
    assert_eq!(outcome.terminal, ProbeTerminal::Finished { gate_hit: true });
    assert_eq!(outcome.target_error_m, elapsed_s);
    assert_eq!(observed.elapsed_s, elapsed_s);
    assert_eq!(observed.effort_m, elapsed_s);
    assert_eq!(
        observed.position_m,
        [grid.upper_m()[0], 1.25_f64.next_up(), 0.125]
    );
    assert_eq!(observed.cell, [2, 4, 0]);
}

#[test]
fn the_inclusive_gate_rounds_the_complete_signed_centre_difference() {
    let unit_s = 2.0_f64.powi(-55);
    let shortly_after_s = unit_s.next_up();
    let speed = 1.0 - f64::EPSILON;
    let start_y_m = 0.125 + 3.0 * unit_s;
    for (sign, origin_y_m) in [(1.0, 0.0), (-1.0, -2.0)] {
        let grid = Grid::new([0.0, origin_y_m, 0.0], [2, 2, 1], 1.0).unwrap();
        let flow = solve(
            Domain::new(grid, vec![false; grid.cell_count()]).unwrap(),
            1.0,
            SolverOptions::default(),
        )
        .unwrap();
        for (target_y_m, above) in [(0.75, 0.625_f64), (0.75_f64.next_up(), 0.625_f64.next_up())] {
            let below = above.next_down();
            let midpoint = if above.to_bits() & 1 == 0 {
                above
            } else {
                below
            };
            // For the first case the exact error is a midpoint minus 2^-159.
            // The other two holds reach the midpoint and then its upper side.
            for (time_s, speed_m_s, expected_error_m) in [
                (shortly_after_s, speed, below),
                (unit_s, 1.0, midpoint),
                (shortly_after_s.next_up(), speed, above),
            ] {
                let mut probe = Probe::new(
                    &flow,
                    ProbeConfig {
                        start_m: [time_s, sign * start_y_m, 0.5],
                        finish_x_m: 2.0 * time_s,
                        target_y_m: sign * target_y_m,
                        gate_half_width_m: below,
                        max_lateral_velocity_m_s: 1.0,
                        tick_s: time_s,
                        horizon_s: time_s,
                    },
                )
                .unwrap();
                let state = probe.step(-sign * speed_m_s).unwrap();
                let outcome = state.outcome.unwrap();
                let gate_hit = expected_error_m == below;
                assert_eq!(state.elapsed_s, time_s);
                assert_eq!(state.effort_m, speed_m_s * time_s);
                assert_eq!(state.position_m[1], sign * (0.125 + 2.0 * unit_s));
                assert_eq!(outcome.target_error_m, expected_error_m);
                assert_eq!(outcome.terminal, ProbeTerminal::Finished { gate_hit });
                let expected_score = if gate_hit {
                    1.0
                } else {
                    0.5 * (1.0 - expected_error_m / 2.0)
                };
                assert_eq!(outcome.score, expected_score);
            }
        }
    }
}

#[test]
fn a_translated_position_rounds_after_adding_the_grid_origin() {
    let midpoint_s = 2.0_f64.powi(-54);
    let above = 0.625_f64.next_up();
    let speed = 1.0 - f64::EPSILON;
    for (sign, origin_y_m) in [(1.0, 0.5), (-1.0, -2.5)] {
        let grid = Grid::new([0.0, origin_y_m, 0.0], [2, 2, 1], 1.0).unwrap();
        let flow = solve(
            Domain::new(grid, vec![false; grid.cell_count()]).unwrap(),
            1.0,
            SolverOptions::default(),
        )
        .unwrap();
        for (time_s, speed_m_s, expected_y_m) in [
            (midpoint_s.next_up(), speed, above),
            (midpoint_s, 1.0, 0.625),
            (midpoint_s.next_up().next_up(), speed, 0.625),
        ] {
            let mut probe = Probe::new(
                &flow,
                ProbeConfig {
                    start_m: [time_s, sign * above, 0.5],
                    finish_x_m: 2.0 * time_s,
                    target_y_m: sign * 0.75,
                    gate_half_width_m: 0.03125,
                    max_lateral_velocity_m_s: 1.0,
                    tick_s: time_s,
                    horizon_s: time_s,
                },
            )
            .unwrap();
            assert_eq!(
                probe.step(-sign * speed_m_s).unwrap().position_m[1],
                sign * expected_y_m
            );
        }
    }
}

#[test]
fn the_moving_face_contributes_across_a_subnormal_gap() {
    let q = f64::from_bits(1);
    for (edge_m, inlet_m_s) in [(2.0, 16.0), (2.0_f64.powi(100), 2.0_f64.powi(200))] {
        for (mirror, y_fraction) in [(false, 1.5), (true, 0.5)] {
            let y_m = y_fraction * edge_m;
            let flow = translated_blocked_lane([-edge_m, 0.0, 0.0], edge_m, inlet_m_s, mirror);
            let cell = [0, usize::from(!mirror), 0];
            assert_eq!(flow.face_normal_velocity_m_s(cell, Face::XMax), Some(0.0));
            assert_eq!(
                flow.face_normal_velocity_m_s(cell, Face::XMin),
                Some(-inlet_m_s)
            );
            for units in [1.0, 2.0, 3.0] {
                let start_m = [-units * q, y_m, 0.5 * edge_m];
                let sampled = flow.sample_velocity_m_s(start_m).unwrap();
                assert_eq!(sampled[0], (inlet_m_s / edge_m) * units * q);
                let probe = Probe::new(
                    &flow,
                    ProbeConfig {
                        start_m,
                        finish_x_m: 0.5 * edge_m,
                        target_y_m: y_m,
                        ..CONFIG
                    },
                )
                .unwrap();
                assert_eq!(probe.observe().cell, cell);
                assert_eq!(probe.observe().ambient_velocity_m_s, sampled);
            }
        }
    }
}
