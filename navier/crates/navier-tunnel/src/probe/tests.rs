use crate::{
    Domain, Face, Flow, Grid, Probe, ProbeConfig, ProbeError, ProbeTerminal, SolverOptions, solve,
};

fn empty(origin_m: [f64; 3], dimensions: [usize; 3], edge_m: f64, speed_m_s: f64) -> Flow {
    let grid = Grid::new(origin_m, dimensions, edge_m).unwrap();
    let domain = Domain::new(grid, vec![false; grid.cell_count()]).unwrap();
    solve(domain, speed_m_s, SolverOptions::default()).unwrap()
}

#[test]
fn exact_tick_deadlines_order_finishes_before_clock_publication() {
    let flow = empty([0.0; 3], [2, 1, 1], 0.5, 1.0);
    let rounded_boundary_s = 0.30000000000000004;
    let finish_x_m = 0.42500000000000004_f64;
    let phase_s = 2.0_f64.powi(-55);
    // The third exact deadline is one phase before its published value.
    // Shift the arrival on either side of that deadline and onto it.
    for (start_x, finish_x, phase) in [
        (0.125, finish_x_m.next_down(), -1),
        (0.125_f64.next_up(), finish_x_m, 0),
        (0.125, finish_x_m, 1),
        (0.125, finish_x_m.next_up(), 3),
    ] {
        let config = ProbeConfig {
            start_m: [start_x, 0.125, 0.125],
            finish_x_m: finish_x,
            target_y_m: 0.125,
            gate_half_width_m: 0.0625,
            max_lateral_velocity_m_s: 1.0,
            tick_s: 0.1,
            horizon_s: 1.0,
        };
        let mut probe = Probe::new(&flow, config).unwrap();
        let initial = probe.observe();
        for _ in 0..2 {
            assert!(probe.step(0.0).unwrap().outcome.is_none());
        }
        let third = probe.step(0.0).unwrap();
        if phase <= 0 {
            assert_eq!(
                third.outcome.unwrap().terminal,
                ProbeTerminal::Finished { gate_hit: true }
            );
            assert_eq!(third.elapsed_s, finish_x - start_x);
            continue;
        }
        assert_eq!(third.elapsed_s, rounded_boundary_s);
        assert!(third.outcome.is_none());
        if phase == 1 {
            // The remaining physical time rounds away on the episode clock.
            // A refused fourth command cannot charge or consume the hold.
            for command in [1.0, -1.0] {
                assert_eq!(
                    probe.step(command),
                    Err(ProbeError::UnrepresentableMotion { cell: third.cell })
                );
                assert_eq!(probe.observe(), third);
                assert_eq!(probe.effort.metres(), third.effort_m);
            }
        } else {
            let finish = probe.step(1.0).unwrap();
            assert_eq!(finish.elapsed_s, rounded_boundary_s.next_up());
            assert_eq!(finish.effort_m, 3.0 * phase_s);
            assert_eq!(finish.position_m[1], config.start_m[1] + 3.0 * phase_s);
            assert_eq!(
                finish.outcome.unwrap().terminal,
                ProbeTerminal::Finished { gate_hit: true }
            );
        }
        assert_eq!(probe.reset(), initial);
        for _ in 0..2 {
            probe.step(0.0).unwrap();
        }
        assert_eq!(probe.step(0.0).unwrap(), third);
    }
}

#[test]
fn exact_tick_deadlines_select_the_sided_cell_at_a_rounded_face() {
    let edge_m = 0.42500000000000004;
    let flow = empty([0.0; 3], [2, 1, 1], edge_m, 1.0);
    for (start_x_m, cell_x) in [(0.125, 0), (0.125_f64.next_up(), 1)] {
        let mut probe = Probe::new(
            &flow,
            ProbeConfig {
                start_m: [start_x_m, 0.125, 0.125],
                finish_x_m: 0.75,
                target_y_m: 0.125,
                gate_half_width_m: 0.0625,
                max_lateral_velocity_m_s: 1.0,
                tick_s: 0.1,
                horizon_s: 1.0,
            },
        )
        .unwrap();
        for _ in 0..2 {
            assert_eq!(probe.step(0.0).unwrap().cell, [0, 0, 0]);
        }
        let third = probe.step(0.0).unwrap();
        assert_eq!(third.position_m[0], edge_m);
        assert_eq!(third.cell, [cell_x, 0, 0]);
        assert!(third.outcome.is_none());
        assert_eq!(probe.step(0.0).unwrap().cell, [1, 0, 0]);
    }
}

#[test]
fn a_clipped_hold_uses_both_signs_of_the_exact_start_clock_residual() {
    let flow = empty([0.0; 3], [2, 1, 1], 0.5, 1.0);
    let published_start_s = 0.30000000000000004_f64;
    let horizon_s = published_start_s.next_up();
    let q = 2.0_f64.powi(-56);
    for (tick_s, hold_s) in [(0.1, 6.0 * q), (0.1_f64.next_up(), 3.0 * q)] {
        let mut probe = Probe::new(
            &flow,
            ProbeConfig {
                start_m: [0.125; 3],
                finish_x_m: 0.75,
                target_y_m: 0.125,
                gate_half_width_m: 0.0625,
                max_lateral_velocity_m_s: 1.0,
                tick_s,
                horizon_s,
            },
        )
        .unwrap();
        for _ in 0..2 {
            assert!(probe.step(0.0).unwrap().outcome.is_none());
        }
        let third = probe.step(0.0).unwrap();
        assert_eq!(third.elapsed_s, published_start_s);
        assert!(third.outcome.is_none());
        let timeout = probe.step(1.0).unwrap();
        assert_eq!(timeout.elapsed_s, horizon_s);
        assert_eq!(timeout.position_m[1], 0.125 + hold_s);
        assert_eq!(timeout.effort_m, hold_s);
        assert_eq!(timeout.outcome.unwrap().terminal, ProbeTerminal::TimedOut);
    }
}

#[test]
fn constant_products_keep_fractional_residuals_around_the_smallest_normal() {
    let q = f64::from_bits(1);
    let m = f64::MIN_POSITIVE;
    for (sign, origin_y) in [(1.0, 0.0), (-1.0, -1.0)] {
        let flow = empty([0.0, origin_y, 0.0], [2, 1, 1], 1.0, 0.5);
        for (offset, error_units) in [(-2, 1.0), (-1, 2.0), (0, 2.0), (1, 3.0), (2, 4.0), (3, 5.0)]
        {
            let speed = f64::from_bits(m.to_bits().checked_add_signed(offset).unwrap());
            let mut probe = Probe::new(
                &flow,
                ProbeConfig {
                    start_m: [2.0_f64.powi(-54), sign * q, 0.5],
                    finish_x_m: 0.5,
                    target_y_m: sign * (m - 2.0 * q),
                    gate_half_width_m: 2.0 * q,
                    max_lateral_velocity_m_s: m.next_up().next_up().next_up(),
                    tick_s: 1.0,
                    horizon_s: 1.0,
                },
            )
            .unwrap();
            let finish = probe.step(sign * speed).unwrap();
            assert_eq!(finish.elapsed_s, 1.0_f64.next_down());
            assert_eq!(finish.position_m[1], sign * (m + (error_units - 2.0) * q));
            let outcome = finish.outcome.unwrap();
            // At speed m, the movement is m - q/2 and the centre
            // error is exactly 2.5q. Its even publication is 2q.
            assert_eq!(outcome.target_error_m, error_units * q);
            assert_eq!(
                outcome.terminal,
                ProbeTerminal::Finished {
                    gate_hit: error_units <= 2.0,
                }
            );
        }
    }
}

#[test]
fn a_remote_product_bit_selects_the_correct_subnormal_midpoint_side() {
    let q = f64::from_bits(1);
    let flow = empty([-0.125, 0.0, 0.0], [2, 1, 1], 0.5, 0.25);
    let tiny_x_m = 2.0_f64.powi(-102);
    for (start_x_m, world_units, error_units) in
        [(-tiny_x_m, 2.0, 0.0), (0.0, 2.0, 0.0), (tiny_x_m, 1.0, 1.0)]
    {
        let mut probe = Probe::new(
            &flow,
            ProbeConfig {
                start_m: [start_x_m, q, 0.125],
                finish_x_m: 0.125,
                target_y_m: 2.0 * q,
                gate_half_width_m: q,
                max_lateral_velocity_m_s: q,
                tick_s: 0.75,
                horizon_s: 1.0,
            },
        )
        .unwrap();
        // The clock publishes 0.5 s in all three cases, but q times
        // the 2^-100 s flight residual can break either coordinate tie.
        let finish = probe.step(q).unwrap();
        assert_eq!(finish.elapsed_s, 0.5);
        assert_eq!(finish.position_m[1], world_units * q);
        assert_eq!(finish.outcome.unwrap().target_error_m, error_units * q);
    }
}

#[test]
fn retained_fine_displacement_can_select_either_side_of_a_world_midpoint() {
    let q = f64::from_bits(1);
    let coarse_command = 2.0_f64.powi(-53);
    for (sign, origin_y) in [(1.0, 0.0), (-1.0, -1.0)] {
        let flow = empty([0.0, origin_y, 0.0], [2, 1, 1], 1.0, 1.0);
        for units in [-5.0, -4.0, -1.0, 0.0, 1.0, 4.0, 5.0] {
            let config = ProbeConfig {
                start_m: [0.125, sign * 0.25, 0.5],
                finish_x_m: 0.875,
                target_y_m: sign * 0.25,
                gate_half_width_m: 2.0_f64.powi(-55),
                max_lateral_velocity_m_s: coarse_command,
                tick_s: 0.25,
                horizon_s: 1.0,
            };
            let mut probe = Probe::new(&flow, config).unwrap();
            let first = probe.step(sign * coarse_command).unwrap();
            assert_eq!(first.position_m[1], config.start_m[1]);
            assert!(first.outcome.is_none());
            let second = probe.step(sign * units * q).unwrap();
            let magnitude = if units > 0.0 {
                0.25_f64.next_up()
            } else {
                0.25
            };
            assert_eq!(second.position_m[1], sign * magnitude);
            assert_eq!(second.elapsed_s, 0.5);
            assert_eq!(second.effort_m, first.effort_m);
            assert!(second.outcome.is_none());
            let finish = probe.step(-sign * units * q).unwrap();
            assert_eq!(finish.position_m[1], config.start_m[1]);
            assert_eq!(
                finish.outcome.unwrap().terminal,
                ProbeTerminal::Finished { gate_hit: true }
            );
            assert_eq!(
                finish.outcome.unwrap().target_error_m,
                config.gate_half_width_m
            );
        }
    }
}

#[test]
fn a_hold_smaller_than_the_retained_displacement_is_refused_atomically() {
    let q = f64::from_bits(1);
    let tiny_s = 2.0_f64.powi(-100);
    let flow = empty([0.0, -1.0, 0.0], [2, 2, 1], 1.0, 1.0);
    let mut probe = Probe::new(
        &flow,
        ProbeConfig {
            start_m: [0.125, 2.0_f64.powi(-60), 0.5],
            finish_x_m: 0.875,
            target_y_m: 0.25,
            gate_half_width_m: 0.125,
            max_lateral_velocity_m_s: q,
            tick_s: tiny_s,
            horizon_s: 1.0,
        },
    )
    .unwrap();
    let initial = probe.observe();
    // The increment is q * 2^-100, below even the widened position lattice.
    for command in [q, -q] {
        assert_eq!(
            probe.step(command),
            Err(ProbeError::UnrepresentableMotion { cell: initial.cell })
        );
        assert_eq!(probe.observe(), initial);
    }
    let retried = probe.step(0.0).unwrap();
    assert_eq!(retried.elapsed_s, tiny_s);
    assert_eq!(retried.effort_m, 0.0);
    assert!(retried.outcome.is_none());
}

#[test]
fn a_near_tie_cannot_bypass_an_intermediate_voxels_trace() {
    let mut flow = empty([0.0; 3], [3, 2, 1], 1.0, 0.5);
    // Prescribe traces independently of solver rounding. X reaches its face
    // at 1 s. The Y rate at its face is 0.5 m/s in column 0 and 0.25 m/s in
    // column 1, so that second face is still ahead at its old arrival time.
    let diagonal = flow.grid().index([1, 1, 0]).unwrap();
    flow.correction[diagonal] = -0.5;
    for ends_at_horizon in [false, true] {
        for (arrival_ulps, cutoff_ulps, expected_cell) in [
            (0, 1, [1, 1, 0]),
            (1, 0, [1, 0, 0]),
            (1, 1, [1, 0, 0]),
            (4, 4, [1, 0, 0]),
            (5, 5, [1, 0, 0]),
        ] {
            let start_y_m = f64::from_bits(0.5_f64.to_bits() - 2 * arrival_ulps);
            let tick_s = f64::from_bits(1.0_f64.to_bits() + cutoff_ulps);
            let config = ProbeConfig {
                start_m: [0.5, start_y_m, 0.5],
                finish_x_m: 2.5,
                target_y_m: 0.5,
                gate_half_width_m: 0.25,
                max_lateral_velocity_m_s: 0.5,
                tick_s,
                horizon_s: if ends_at_horizon { tick_s } else { 2.0 },
            };
            let mut probe = Probe::new(&flow, config).unwrap();
            let result = probe.step(0.5).unwrap();
            assert_eq!(result.cell, expected_cell);
            assert_eq!(result.elapsed_s, tick_s);
            assert_eq!(result.effort_m, 0.5 * tick_s);
            assert_eq!(
                result.outcome.map(|outcome| outcome.terminal),
                ends_at_horizon.then_some(ProbeTerminal::TimedOut)
            );
        }
    }
}

#[test]
fn subnormal_effort_accumulates_across_holds_and_clears_on_reset() {
    let flow = empty([0.0; 3], [5, 1, 1], 0.25, 1.0);
    let min_m_s = f64::from_bits(1);
    let config = ProbeConfig {
        start_m: [0.125; 3],
        finish_x_m: 1.125,
        target_y_m: 0.125,
        gate_half_width_m: 0.0625,
        max_lateral_velocity_m_s: min_m_s,
        tick_s: 0.25,
        horizon_s: 1.0,
    };
    let mut probe = Probe::new(&flow, config).unwrap();
    let initial = probe.observe();
    let first = probe.step(min_m_s).unwrap();
    assert_eq!(first.effort_m, 0.0);
    assert_eq!(probe.reset(), initial);
    assert_eq!(probe.step(min_m_s).unwrap(), first);
    assert_eq!(probe.step(2.0 * min_m_s), Err(ProbeError::InvalidAction));
    assert_eq!(probe.observe(), first);
    // Half the smallest subnormal rounds to zero. Any hidden charge from
    // the rejected step would round it up.
    assert_eq!(probe.step(-min_m_s).unwrap().effort_m, 0.0);
    let third = probe.step(min_m_s).unwrap();
    assert_eq!(third.elapsed_s, 0.75);
    assert_eq!(third.effort_m, min_m_s);
    let finish = probe.step(-min_m_s).unwrap();
    assert_eq!(finish.elapsed_s, 1.0);
    assert_eq!(finish.effort_m, min_m_s);
    let outcome = finish.outcome.unwrap();
    assert_eq!(outcome.terminal, ProbeTerminal::Finished { gate_hit: true });
    assert_eq!(outcome.target_error_m, 0.0);
    assert_eq!(outcome.score, 1.5);
}

#[test]
fn early_finish_scores_against_the_unrounded_subnormal_budget() {
    let flow = empty([0.0; 3], [5, 1, 1], 0.25, 1.0);
    let min_m_s = f64::from_bits(1);
    for (finish_time_s, horizon_s, effort_m, score) in
        [(0.5, 0.75, 0.0, 5.0 / 3.0), (1.0, 1.25, min_m_s, 1.6)]
    {
        let config = ProbeConfig {
            start_m: [0.125; 3],
            finish_x_m: 0.125 + finish_time_s,
            target_y_m: 0.125,
            gate_half_width_m: 0.0625,
            max_lateral_velocity_m_s: min_m_s,
            tick_s: horizon_s,
            horizon_s,
        };
        let mut probe = Probe::new(&flow, config).unwrap();
        let finish = probe.step(min_m_s).unwrap();
        assert_eq!(finish.elapsed_s, finish_time_s);
        assert_eq!(finish.effort_m, effort_m);
        let outcome = finish.outcome.unwrap();
        assert_eq!(outcome.terminal, ProbeTerminal::Finished { gate_hit: true });
        assert_eq!(outcome.score, score);
    }
}

#[test]
fn clipped_finish_preserves_both_signs_of_the_duration_residual() {
    let flow = empty([-0.25, 0.0, 0.0], [2, 1, 1], 0.5, 0.25);
    let min_m_s = f64::from_bits(1);
    let tiny_offset_m = 2.0_f64.powi(-62);
    let half_s = 0.5_f64;
    // The tiny X offsets vary the exact 0.5 s duration by 2^-60 s.
    // Multiplying by one or three minimum commands tests both rounding ties.
    for (start_x_m, command_m_s, effort_bits, elapsed_s) in [
        (-tiny_offset_m, min_m_s, 1, half_s),
        (0.0, min_m_s, 0, half_s),
        (tiny_offset_m, min_m_s, 0, half_s),
        (-tiny_offset_m, -3.0 * min_m_s, 2, half_s),
        (0.0, -3.0 * min_m_s, 2, half_s),
        (tiny_offset_m, -3.0 * min_m_s, 1, half_s),
        // After a 0.375 s decision, rounding the final hold before adding it
        // to the clock would land exactly on the midpoint above 0.5 s.
        (
            -2.0_f64.powi(-56) - tiny_offset_m,
            min_m_s,
            1,
            half_s.next_up(),
        ),
    ] {
        for tick_s in [0.75, 0.375] {
            let config = ProbeConfig {
                start_m: [start_x_m, 0.125, 0.125],
                finish_x_m: 0.125,
                target_y_m: 0.125,
                gate_half_width_m: 0.0625,
                max_lateral_velocity_m_s: command_m_s.abs(),
                tick_s,
                horizon_s: 1.0,
            };
            let mut probe = Probe::new(&flow, config).unwrap();
            if tick_s == 0.375 {
                let decision = probe.step(-command_m_s).unwrap();
                assert_eq!(decision.elapsed_s, tick_s);
                assert!(decision.outcome.is_none());
            }
            let finish = probe.step(command_m_s).unwrap();
            assert_eq!(finish.elapsed_s, elapsed_s);
            assert_eq!(finish.effort_m.to_bits(), effort_bits);
            let outcome = finish.outcome.unwrap();
            assert_eq!(outcome.terminal, ProbeTerminal::Finished { gate_hit: true });
            assert_eq!(outcome.score, 1.75);
        }
    }
}

#[test]
fn clipped_wall_hold_charges_the_distance_to_the_wall() {
    let flow = empty([0.0; 3], [2, 1, 1], 0.25, 0.25);
    let start_y_m = 1.0 / 1024.0;
    let command_m_s = -49.0 / 1024.0;
    let mut probe = Probe::new(
        &flow,
        ProbeConfig {
            start_m: [0.125, start_y_m, 0.125],
            finish_x_m: 0.1875,
            target_y_m: 0.125,
            gate_half_width_m: 0.0625,
            max_lateral_velocity_m_s: 1.0,
            tick_s: 0.125,
            horizon_s: 0.5,
        },
    )
    .unwrap();
    let contact = probe.step(command_m_s).unwrap();
    assert_eq!(contact.elapsed_s, 1.0 / 49.0);
    assert_eq!(contact.effort_m, start_y_m);
    assert_eq!(
        contact.outcome.unwrap().terminal,
        ProbeTerminal::Wall { face: Face::YMin }
    );
}

#[test]
fn clipped_elapsed_keeps_the_residual_at_the_clock_midpoint() {
    let flow = empty(
        [-2.0_f64.powi(-56), 0.0, 0.0],
        [2, 1, 1],
        0.0625_f64.next_up(),
        0.25,
    );
    let half_s = 0.5_f64;
    let min_m = f64::from_bits(1);
    // The nominal outlet is at 0.125 + 2^-56 m. Starting at zero puts the
    // elapsed time exactly at the 0.5 + 2^-54 s rounding midpoint.
    for (start_x_m, expected_s) in [(-min_m, half_s.next_up()), (0.0, half_s), (min_m, half_s)] {
        let config = ProbeConfig {
            start_m: [start_x_m, 0.03125, 0.03125],
            finish_x_m: flow.grid().upper_m()[0],
            target_y_m: 0.03125,
            gate_half_width_m: 0.015625,
            max_lateral_velocity_m_s: 1.0,
            tick_s: 0.375,
            horizon_s: 1.0,
        };
        let mut probe = Probe::new(&flow, config).unwrap();
        let decision = probe.step(0.0).unwrap();
        assert_eq!(decision.elapsed_s, config.tick_s);
        assert!(decision.outcome.is_none());
        let finish = probe.step(0.0).unwrap();
        assert_eq!(finish.elapsed_s, expected_s);
        assert_eq!(
            finish.outcome.unwrap().terminal,
            ProbeTerminal::Finished { gate_hit: true }
        );
    }
}

#[test]
fn unrepresentable_elapsed_progress_preserves_the_pending_charge() {
    let flow = empty([-0.25, 0.0, 0.0], [2, 1, 1], 0.5, 0.25);
    let min_m_s = f64::from_bits(1);
    let mut probe = Probe::new(
        &flow,
        ProbeConfig {
            start_m: [-2.0_f64.powi(-62), 0.125, 0.125],
            finish_x_m: 0.125,
            target_y_m: 0.125,
            gate_half_width_m: 0.0625,
            max_lateral_velocity_m_s: min_m_s,
            tick_s: 0.5,
            horizon_s: 1.0,
        },
    )
    .unwrap();
    let decision = probe.step(min_m_s).unwrap();
    assert_eq!(decision.elapsed_s, 0.5);
    assert_eq!(decision.effort_m, 0.0);
    assert!(decision.outcome.is_none());

    // The remaining 2^-60 s round away on the episode clock. If those
    // seconds were charged, the accumulator would round up to one subnormal.
    for _ in 0..2 {
        assert_eq!(
            probe.step(-min_m_s),
            Err(ProbeError::UnrepresentableMotion {
                cell: decision.cell,
            })
        );
        assert_eq!(probe.observe(), decision);
        assert_eq!(probe.effort.metres(), decision.effort_m);
    }
}

#[test]
fn effort_in_metres_survives_a_budget_fraction_that_underflows() {
    for (inlet_exponent, limit_exponent, command_exponent, horizon_exponent) in
        [(-500, 500, -1000, 497), (677, 600, 600, 400)]
    {
        let inlet_m_s = 2.0_f64.powi(inlet_exponent);
        let flow = empty([0.0; 3], [2, 1, 1], 0.25, inlet_m_s);
        let horizon_s = 2.0_f64.powi(horizon_exponent);
        let config = ProbeConfig {
            start_m: [0.125; 3],
            finish_x_m: 0.25,
            target_y_m: 0.125,
            gate_half_width_m: 0.0625,
            max_lateral_velocity_m_s: 2.0_f64.powi(limit_exponent),
            tick_s: horizon_s,
            horizon_s,
        };
        let command_m_s = 2.0_f64.powi(command_exponent);
        let mut probe = Probe::new(&flow, config).unwrap();
        let finish = probe.step(command_m_s).unwrap();
        let elapsed_s = 0.125 / inlet_m_s;
        assert_eq!(finish.elapsed_s, elapsed_s);
        assert_eq!(finish.effort_m, command_m_s * elapsed_s);
        assert_eq!(
            finish.outcome.unwrap().terminal,
            ProbeTerminal::Finished { gate_hit: true }
        );
    }
}

#[test]
fn repeated_small_holds_can_round_normal_effort_up() {
    let flow = empty([0.0; 3], [5, 1, 1], 0.25, 1.0);
    let mut probe = Probe::new(
        &flow,
        ProbeConfig {
            start_m: [0.125; 3],
            finish_x_m: 1.125,
            target_y_m: 0.15625,
            gate_half_width_m: 0.0625,
            max_lateral_velocity_m_s: 0.125,
            tick_s: 0.25,
            horizon_s: 1.0,
        },
    )
    .unwrap();
    let first_effort_m = 0.03125_f64;
    assert_eq!(probe.step(0.125).unwrap().effort_m, first_effort_m);
    let small_command_m_s = 2.0_f64.powi(-57);
    assert_eq!(
        probe.step(small_command_m_s).unwrap().effort_m,
        first_effort_m
    );
    assert_eq!(
        probe.step(small_command_m_s).unwrap().effort_m,
        first_effort_m
    );
    let finish = probe.step(small_command_m_s).unwrap();
    assert_eq!(finish.effort_m, first_effort_m.next_up());
}

#[test]
fn sub_ulp_ticks_accumulate_across_a_translated_tunnel() {
    let origin_m = 2.0_f64.powi(40);
    let flow = empty([origin_m, 0.0, 0.0], [4, 1, 1], 0.25, 1.0);
    let tick_s = 1.0 / 16_384.0;
    let config = ProbeConfig {
        start_m: [origin_m + 0.125, 0.125, 0.125],
        finish_x_m: origin_m + 0.5,
        target_y_m: 0.125,
        gate_half_width_m: 0.0625,
        max_lateral_velocity_m_s: 1.0,
        tick_s,
        horizon_s: 0.5,
    };
    let mut probe = Probe::new(&flow, config).unwrap();
    let mut observed = probe.step(0.0).unwrap();
    assert_eq!(observed.position_m, config.start_m);
    for _ in 1..6_144 {
        assert!(observed.outcome.is_none());
        observed = probe.step(0.0).unwrap();
    }
    assert_eq!(observed.position_m[0], config.finish_x_m);
    assert_eq!(observed.elapsed_s, 0.375);
    assert_eq!(
        observed.outcome.unwrap().terminal,
        ProbeTerminal::Finished { gate_hit: true },
    );
}

#[test]
fn wall_wins_a_finish_tie_across_unaligned_ticks() {
    let flow = empty([0.0; 3], [16, 16, 1], 0.25, 1.0);
    for tick_s in [0.11433970868936448, 0.3310687442392035] {
        let mut probe = Probe::new(
            &flow,
            ProbeConfig {
                start_m: [0.125, 0.9375, 0.125],
                finish_x_m: 3.875,
                target_y_m: 2.0,
                gate_half_width_m: 0.5,
                max_lateral_velocity_m_s: 0.25,
                tick_s,
                horizon_s: 4.0,
            },
        )
        .unwrap();
        loop {
            let observed = probe.step(-0.25).unwrap();
            if let Some(outcome) = observed.outcome {
                assert_eq!(outcome.terminal, ProbeTerminal::Wall { face: Face::YMin });
                assert_eq!(observed.position_m, [3.875, 0.0, 0.125]);
                assert_eq!(observed.elapsed_s, 3.75);
                break;
            }
        }
    }
}

#[test]
fn empty_tunnel_finish_and_gate_match_the_speed_envelope() {
    let flow = empty([-0.2, -0.16, -0.03], [24, 16, 4], 0.02, 2.0);
    for (target_y_m, gate_hit) in [(0.092, true), (0.112, false)] {
        let config = ProbeConfig {
            start_m: [-0.154, 0.003, -0.007],
            finish_x_m: 0.202,
            target_y_m,
            gate_half_width_m: 0.002,
            max_lateral_velocity_m_s: 0.5,
            tick_s: 0.1,
            horizon_s: 0.3,
        };
        let mut probe = Probe::new(&flow, config).unwrap();
        let first = probe.step(0.5).unwrap();
        assert!(first.outcome.is_none());
        let observed = probe.step(0.5).unwrap();
        assert_eq!(observed.position_m[0], config.finish_x_m);
        // The constant path crosses fewer than 24 voxel faces. Allow 64
        // machine epsilons at its time and displacement scales for rounding.
        let time_tolerance_s = 64.0 * f64::EPSILON * 0.178;
        let displacement_tolerance_m = 64.0 * f64::EPSILON * 0.089;
        assert!((observed.elapsed_s - 0.178).abs() <= time_tolerance_s);
        assert!(
            (observed.position_m[1] - config.start_m[1] - 0.089).abs() <= displacement_tolerance_m
        );
        assert!((observed.effort_m - 0.089).abs() <= displacement_tolerance_m);
        assert_eq!(
            observed.outcome.unwrap().terminal,
            ProbeTerminal::Finished { gate_hit }
        );
    }
}

#[test]
fn wall_finish_priority_survives_two_inexact_crossing_times() {
    let flow = empty([0.0; 3], [3, 1, 1], 0.25, 0.75);
    let wall_x_m = 0.515625;
    let separation_m = 2.0_f64.powi(-44);
    for (finish_x_m, terminal) in [
        (wall_x_m, ProbeTerminal::Wall { face: Face::YMax }),
        (
            wall_x_m - separation_m,
            ProbeTerminal::Finished { gate_hit: false },
        ),
        (
            wall_x_m + separation_m,
            ProbeTerminal::Wall { face: Face::YMax },
        ),
    ] {
        let mut probe = Probe::new(
            &flow,
            ProbeConfig {
                start_m: [0.1875, 0.1953125, 0.125],
                finish_x_m,
                target_y_m: 0.125,
                gate_half_width_m: 0.0625,
                max_lateral_velocity_m_s: 0.125,
                tick_s: 0.5,
                horizon_s: 0.5,
            },
        )
        .unwrap();
        let observed = probe.step(0.125).unwrap();
        let outcome = observed.outcome.unwrap();
        assert_eq!(outcome.terminal, terminal, "finish at {finish_x_m:.17}");
        if terminal == (ProbeTerminal::Wall { face: Face::YMax }) {
            assert_eq!(observed.position_m, [wall_x_m, 0.25, 0.125]);
            assert_eq!(observed.elapsed_s, 0.4375);
            assert_eq!(observed.effort_m, 0.0546875);
            assert_eq!(outcome.score, 0.0);
        } else {
            assert_eq!(observed.position_m[0], finish_x_m);
            assert!(observed.position_m[1] < 0.25);
            assert!(observed.elapsed_s < 0.4375);
        }
    }
}

#[test]
fn translated_nonuniform_flow_uses_the_nominal_cell_span() {
    let edge_m = 9.0 * 2.0_f64.powi(-14);
    let start_x_offset_m = 2.0_f64.powi(-12);
    let initial_x_speed = 13.0 / 9.0;
    let crossing_s = edge_m * (2.0_f64 / initial_x_speed).ln();
    // The logarithmic crossing time is rounded. Give the last tick a small
    // positive margin to establish the outgoing trace on either grid.
    let before_crossing_s = crossing_s * (1.0 - 64.0 * f64::EPSILON);
    let after_crossing_s = crossing_s * (1.0 + 64.0 * f64::EPSILON);
    for origin_x_m in [2.0_f64.powi(40), 0.0] {
        let grid = Grid::new([origin_x_m, 0.0, 0.0], [3, 2, 1], edge_m).unwrap();
        let mut solid = vec![false; grid.cell_count()];
        solid[grid.index([1, 1, 0]).unwrap()] = true;
        let flow = solve(
            Domain::new(grid, solid).unwrap(),
            1.0,
            SolverOptions::default(),
        )
        .unwrap();
        let config = ProbeConfig {
            start_m: [origin_x_m + start_x_offset_m, edge_m * 0.5, edge_m * 0.5],
            finish_x_m: grid.upper_m()[0],
            target_y_m: edge_m * 0.5,
            gate_half_width_m: edge_m * 0.25,
            max_lateral_velocity_m_s: 1.0,
            tick_s: after_crossing_s * 0.5,
            horizon_s: 4.0 * edge_m,
        };
        let mut probe = Probe::new(&flow, config).unwrap();
        let sampled = flow.sample_velocity_m_s(config.start_m).unwrap();
        let observed = probe.observe();
        let velocity_tolerance = 32.0 * f64::EPSILON * 2.0;
        assert!((sampled[0] - initial_x_speed).abs() < velocity_tolerance);
        assert!((observed.ambient_velocity_m_s[0] - sampled[0]).abs() < velocity_tolerance);
        let before_face = probe.step(0.0).unwrap();
        assert_eq!(before_face.cell, [0, 0, 0]);
        let midpoint_speed = initial_x_speed * (before_face.elapsed_s / edge_m).exp();
        assert!((before_face.ambient_velocity_m_s[0] - midpoint_speed).abs() < velocity_tolerance);

        let mut incoming_probe = Probe::new(
            &flow,
            ProbeConfig {
                tick_s: before_crossing_s,
                ..config
            },
        )
        .unwrap();
        let incoming = incoming_probe.step(0.0).unwrap();
        assert_eq!(incoming.cell, [0, 0, 0]);
        assert!((incoming.ambient_velocity_m_s[0] - 2.0).abs() < 2.0 * velocity_tolerance);
        let incoming_y_speed = -0.5 * (-incoming.elapsed_s / edge_m).exp();
        assert!((incoming.ambient_velocity_m_s[1] - incoming_y_speed).abs() < velocity_tolerance);

        // X is continuous at the plane. The downstream Y trace is zero.
        let across_face = probe.step(0.0).unwrap();
        assert_eq!(across_face.cell, [1, 0, 0]);
        let x_m = origin_x_m + (edge_m + 2.0 * (across_face.elapsed_s - crossing_s));
        let position_tolerance_m = 64.0 * f64::EPSILON * edge_m;
        assert!((across_face.position_m[0] - x_m).abs() <= position_tolerance_m);
        assert!((across_face.ambient_velocity_m_s[0] - 2.0).abs() < velocity_tolerance);
        assert_eq!(across_face.ambient_velocity_m_s[1], 0.0);
    }
}

#[test]
fn validates_either_side_of_the_zero_plane_without_offset_rounding() {
    let flow = empty([0.0, -0.25, 0.0], [3, 2, 1], 0.25, 1.0);
    let distance_m = 2.0_f64.powi(-57);
    let make_config = |y| ProbeConfig {
        start_m: [0.125, y, 0.125],
        finish_x_m: 0.625,
        target_y_m: 0.0,
        gate_half_width_m: 0.125,
        max_lateral_velocity_m_s: 1.0,
        tick_s: 0.25,
        horizon_s: 1.0,
    };
    for (y, y_cell) in [(-distance_m, 0), (distance_m, 1)] {
        let config = make_config(y);
        let probe = Probe::new(&flow, config).unwrap();
        assert_eq!(probe.observe().position_m, config.start_m);
        assert_eq!(probe.observe().cell, [0, y_cell, 0]);
        assert_eq!(flow.grid().cell_at_m(config.start_m), Some([0, y_cell, 0]));
    }
    let on_face = make_config(0.0);
    assert_eq!(flow.grid().cell_at_m(on_face.start_m), Some([0, 1, 0]));
    assert_eq!(
        Probe::new(&flow, on_face).unwrap_err(),
        crate::ProbeError::InvalidStart
    );
}

#[test]
fn translated_outlet_uses_the_nominal_plane_and_reports_the_public_bound() {
    let origin_x_m = 2.0_f64.powi(40);
    let edge_m = 9.0 * 2.0_f64.powi(-14);
    let start_x_offset_m = 2.0_f64.powi(-12);
    // The published bound rounds above the plane for 3 cells and below it for 5.
    for nx in [3, 5] {
        let flow = empty([origin_x_m, 0.0, 0.0], [nx, 1, 1], edge_m, 1.0);
        let grid = flow.grid();
        let outlet_m = grid.upper_m()[0];
        let before_outlet_m = outlet_m.next_down();
        let start_m = [origin_x_m + start_x_offset_m, edge_m * 0.5, edge_m * 0.5];
        assert_eq!(
            grid.cell_at_m([outlet_m, start_m[1], start_m[2]]),
            (nx == 5).then_some([nx - 1, 0, 0])
        );
        if nx == 5 {
            let mut restart = Probe::new(
                &flow,
                ProbeConfig {
                    start_m: [outlet_m, start_m[1], start_m[2]],
                    finish_x_m: outlet_m,
                    target_y_m: start_m[1],
                    gate_half_width_m: edge_m * 0.25,
                    max_lateral_velocity_m_s: 1.0,
                    tick_s: edge_m,
                    horizon_s: edge_m,
                },
            )
            .unwrap();
            let observed = restart.step(0.0).unwrap();
            assert_eq!(observed.position_m[0], outlet_m);
            assert_eq!(
                observed.elapsed_s,
                nx as f64 * edge_m - (outlet_m - origin_x_m)
            );
            assert_eq!(
                observed.outcome.unwrap().terminal,
                ProbeTerminal::Finished { gate_hit: true }
            );
        }
        for (finish_x_m, finish_x_offset_m) in [
            (outlet_m, nx as f64 * edge_m),
            (before_outlet_m, before_outlet_m - origin_x_m),
        ] {
            let mut probe = Probe::new(
                &flow,
                ProbeConfig {
                    start_m,
                    finish_x_m,
                    target_y_m: start_m[1],
                    gate_half_width_m: edge_m * 0.25,
                    max_lateral_velocity_m_s: 1.0,
                    tick_s: 8.0 * edge_m,
                    horizon_s: 8.0 * edge_m,
                },
            )
            .unwrap();
            let observed = probe.step(0.0).unwrap();
            assert_eq!(observed.position_m[0], finish_x_m);
            assert_eq!(observed.elapsed_s, finish_x_offset_m - start_x_offset_m);
            assert_eq!(
                observed.outcome.unwrap().terminal,
                ProbeTerminal::Finished { gate_hit: true }
            );
        }
    }
}

#[test]
fn finish_at_horizon_just_beyond_an_internal_face() {
    let flow = empty([0.0; 3], [3, 1, 1], 0.25, 1.0);
    let face_m = 0.25_f64;
    let start_m = [0.125, 0.125, 0.125];
    let beyond_m = face_m.next_up();
    let config = ProbeConfig {
        start_m,
        finish_x_m: beyond_m,
        target_y_m: 0.125,
        gate_half_width_m: 0.0625,
        max_lateral_velocity_m_s: 1.0,
        tick_s: 0.5,
        horizon_s: beyond_m - start_m[0],
    };
    let mut probe = Probe::new(&flow, config).unwrap();
    let observed = probe.step(0.0).unwrap();
    assert_eq!(
        observed.outcome.unwrap().terminal,
        ProbeTerminal::Finished { gate_hit: true }
    );
    assert_eq!(observed.position_m[0], beyond_m);
    assert_eq!(observed.elapsed_s, config.horizon_s);

    let face_time_s = face_m - start_m[0];
    for (horizon_s, x_cell, ties_finish) in [
        (face_time_s.next_down(), 0, false),
        (face_time_s, 1, true),
        (config.horizon_s.next_down(), 1, true),
    ] {
        for tick_s in [config.tick_s, 0.0625, 0.1] {
            let mut probe = Probe::new(
                &flow,
                ProbeConfig {
                    tick_s,
                    horizon_s,
                    ..config
                },
            )
            .unwrap();
            let observed = loop {
                let sample = probe.step(0.0).unwrap();
                if sample.outcome.is_some() {
                    break sample;
                }
            };
            let terminal = if ties_finish {
                assert_eq!(observed.position_m[0], beyond_m);
                ProbeTerminal::Finished { gate_hit: true }
            } else {
                ProbeTerminal::TimedOut
            };
            assert_eq!(observed.outcome.unwrap().terminal, terminal);
            assert_eq!(observed.cell[0], x_cell);
            assert_eq!(observed.elapsed_s, horizon_s);
        }
    }
    for (finish_x_m, horizon_s) in [
        (face_m.next_down(), face_m.next_down() - start_m[0]),
        (face_m, face_time_s),
        (beyond_m, config.horizon_s.next_up()),
    ] {
        let mut probe = Probe::new(
            &flow,
            ProbeConfig {
                finish_x_m,
                horizon_s,
                ..config
            },
        )
        .unwrap();
        let observed = probe.step(0.0).unwrap();
        assert_eq!(
            observed.outcome.unwrap().terminal,
            ProbeTerminal::Finished { gate_hit: true }
        );
        assert_eq!(observed.position_m[0], finish_x_m);
        assert_eq!(observed.elapsed_s, finish_x_m - start_m[0]);
    }
}

#[test]
fn later_internal_faces_stay_pending_at_the_decision_boundary() {
    let flow = empty([0.0; 3], [3, 2, 1], 0.25, 1.0);
    let config = ProbeConfig {
        start_m: [0.125, 0.125, 0.125],
        finish_x_m: 0.625,
        target_y_m: 0.125,
        gate_half_width_m: 0.0625,
        max_lateral_velocity_m_s: 1.0,
        tick_s: 0.125_f64.next_down(),
        horizon_s: 0.75,
    };
    let mut probe = Probe::new(&flow, config).unwrap();
    let first = probe.step(1.0).unwrap();
    // Both displayed coordinates round to the shared planes. The probe is
    // still in the incoming voxel when the next action becomes due.
    assert_eq!(first.position_m, [0.25, 0.25, 0.125]);
    assert_eq!(first.cell, [0, 0, 0]);
    assert!(first.outcome.is_none());
    let second = probe.step(-1.0).unwrap();
    assert_eq!(second.position_m[1], 0.125);
    assert_eq!(second.cell, [1, 0, 0]);
    assert!(second.outcome.is_none());
    probe.reset();
    assert_eq!(probe.step(1.0).unwrap(), first);
    assert_eq!(probe.step(-1.0).unwrap(), second);
}

#[test]
fn inclusive_gate_edges_use_the_reported_error_after_an_inexact_time() {
    let flow = empty([0.0; 3], [2, 1, 1], 0.125, 3.0);
    let upper_edge_center_m = 53.0_f64 / 2048.0;
    let lower_edge_center_m = 85.0_f64 / 2048.0;
    let gate_half_width_m = 1.0 / 128.0;
    // The finish time is 5/768 s. The exact finish Y is 69/2048 m.
    for (target_y_m, gate_hit) in [
        (upper_edge_center_m, true),
        (lower_edge_center_m, true),
        (upper_edge_center_m.next_down(), false),
        (lower_edge_center_m.next_up(), false),
    ] {
        let mut probe = Probe::new(
            &flow,
            ProbeConfig {
                start_m: [1.0 / 256.0, 1.0 / 32.0, 1.0 / 16.0],
                finish_x_m: 6.0 / 256.0,
                target_y_m,
                gate_half_width_m,
                max_lateral_velocity_m_s: 3.0 / 8.0,
                tick_s: 0.125,
                horizon_s: 0.125,
            },
        )
        .unwrap();
        let observed = probe.step(3.0 / 8.0).unwrap();
        let outcome = observed.outcome.unwrap();
        assert_eq!(observed.position_m[1], 69.0 / 2048.0);
        assert_eq!(observed.elapsed_s, 5.0 / 768.0);
        assert_eq!(outcome.terminal, ProbeTerminal::Finished { gate_hit });
        if gate_hit {
            assert_eq!(outcome.target_error_m, gate_half_width_m);
            assert!(outcome.score >= 1.0);
        } else {
            assert!(outcome.target_error_m > gate_half_width_m);
            assert!(outcome.score <= 0.5);
        }
    }
}

#[test]
fn nominal_upper_planes_agree_with_published_bounds_across_zero() {
    let negative_origin_m = -0.30000000000000004_f64;
    let delta_m = 2.0_f64.powi(-55);
    for (origin_x_m, outlet_m) in [
        (negative_origin_m, -delta_m),
        (negative_origin_m.next_up(), delta_m),
    ] {
        let flow = empty([origin_x_m, 0.0, 0.0], [3, 1, 1], 0.1, 1.0);
        let grid = flow.grid();
        let start_m = grid.cell_center_m([2, 0, 0]).unwrap();
        let point = |x| [x, start_m[1], start_m[2]];
        assert_eq!(grid.upper_m()[0], outlet_m);
        let inside_m = outlet_m.next_down();
        for x_m in [outlet_m, outlet_m.next_up()] {
            assert_eq!(grid.cell_at_m(point(x_m)), None);
            assert_eq!(flow.sample_velocity_m_s(point(x_m)), None);
            assert!(!flow.domain().segment_is_fluid(start_m, point(x_m)));
        }
        let between_zero_and_outlet_m = outlet_m * 0.5;
        let inside = outlet_m > 0.0;
        let p = point(between_zero_and_outlet_m);
        assert_eq!(grid.cell_at_m(p), inside.then_some([2, 0, 0]));
        assert_eq!(flow.sample_velocity_m_s(p).is_some(), inside);
        assert_eq!(flow.domain().segment_is_fluid(start_m, p), inside);
        assert_eq!(grid.cell_at_m(point(inside_m)), Some([2, 0, 0]));
        assert_eq!(
            flow.sample_velocity_m_s(point(inside_m)),
            Some([1.0, 0.0, 0.0])
        );
        assert!(flow.domain().segment_is_fluid(start_m, point(inside_m)));
        for finish_x_m in [inside_m, outlet_m] {
            let mut probe = Probe::new(
                &flow,
                ProbeConfig {
                    start_m,
                    finish_x_m,
                    target_y_m: start_m[1],
                    gate_half_width_m: 0.025,
                    max_lateral_velocity_m_s: 1.0,
                    tick_s: 0.5,
                    horizon_s: 0.5,
                },
            )
            .unwrap();
            let observed = probe.step(0.0).unwrap();
            assert_eq!(
                observed.outcome.unwrap().terminal,
                ProbeTerminal::Finished { gate_hit: true }
            );
            assert_eq!(observed.position_m[0], finish_x_m);
            assert_eq!(observed.elapsed_s, finish_x_m - start_m[0]);
        }
    }
}
