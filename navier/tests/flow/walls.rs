use std::num::NonZeroUsize;

use navier::flow::{
    Boundary, Ends, LayoutError, LayoutMismatch, PointProbe, Side, Wall,
    initial::{couette, poiseuille},
};

use super::*;

const HEIGHT: f64 = 2.0;

/// Runs until the slowest shear mode, `exp(-nu pi² t / H²)`, is below rounding.
fn settle<const D: usize>(flow: &mut Flow<D>) {
    let rate = flow.viscosity().get() * (std::f64::consts::PI / HEIGHT).powi(2);
    let end = flow.time() + 40.0 / rate;
    flow.run_until(end, TimeStep::Cfl(1.0), |_, _| {}).unwrap();
}

#[test]
fn walls_stand_where_the_constructors_say() {
    let walls = |speed| Ends::Walls {
        lower: [0.0; 3],
        upper: [speed, 0.0, 0.0],
    };
    let (still, free, lengths) = (walls(0.0), Ends::Periodic, [1.0, 2.0, 3.0]);
    let ends = |domain: Result<Domain<3>, FlowError>| domain.unwrap().ends();
    assert_eq!(ends(Domain::periodic(lengths)), [free; 3]);
    assert_eq!(ends(Domain::channel(lengths)), [free, still, free]);
    let couette = Domain::couette(lengths, speed(2.0));
    assert_eq!(ends(couette), [free, walls(2.0), free]);
    let cavity = Domain::cavity(lengths, speed(2.0));
    assert_eq!(ends(cavity), [still, walls(2.0), still]);
}

#[test]
fn couette_flow_settles_on_the_linear_profile_and_stays() {
    let (wall, nu) = (speed(-1.5), viscosity(0.7));
    let domain = Domain::couette([3.0, HEIGHT], wall).unwrap();
    let mut flow = Flow::at_rest(domain, [4, 12], nu).unwrap();
    settle(&mut flow);
    let bound = 32.0 * f64::EPSILON * wall.get().abs();
    let off = largest(errors(&flow, couette(length(HEIGHT), wall)));
    assert!(off < bound, "{off:e}");

    let domain = Domain::couette([3.0, HEIGHT, 1.0], wall).unwrap();
    let mut flow = Flow::new(domain, [4, 12, 3], nu, couette(length(HEIGHT), wall)).unwrap();
    for _ in 0..200 {
        let report = flow.step(TimeStep::Cfl(1.0)).unwrap();
        let energy = report.energy;
        // The wall feeds what viscosity takes: `nu (w / H)²` over the volume.
        let expected = nu.get() * (wall.get() / HEIGHT).powi(2) * 6.0 * report.dt;
        for work in [energy.wall_work, energy.dissipated] {
            assert!(
                (work / expected - 1.0).abs() < 1e-13,
                "{energy:?} {expected}"
            );
        }
    }
    let off = largest(errors(&flow, couette(length(HEIGHT), wall)));
    assert!(off < bound, "{off:e}");
}

/// The ghosts put the wall half a cell out, which shifts the discrete solution
/// from the parabola by `f h² / 8 nu`, the same at every height.
#[test]
fn forced_channel_settles_a_fixed_shift_above_the_parabola() {
    let (force, nu) = (0.3, viscosity(0.5));
    let parabola = || poiseuille(length(HEIGHT), force, nu);
    for n in [6, 12] {
        let domain = Domain::channel([1.0, HEIGHT]).unwrap();
        let rest = Flow::at_rest(domain, [3, n], nu).unwrap();
        let start = Flow::new(domain, [3, n], nu, parabola()).unwrap();
        let shift = force * (HEIGHT / n as f64).powi(2) / (8.0 * nu.get());
        for flow in [rest, start] {
            let mut flow = flow.with_force([force, 0.0]).unwrap();
            settle(&mut flow);
            let off = largest(errors(&flow, |axis, at| {
                parabola()(axis, at) + if axis == 0 { shift } else { 0.0 }
            }));
            assert!(off < 32.0 * f64::EPSILON, "n {n}: {off:e}");
        }
    }
}

/// In a closed box the pressure balances the force and nothing moves.
#[test]
fn a_force_on_a_closed_box_is_held_by_a_linear_pressure() {
    let domain = Domain::cavity([1.0, 2.0, 1.5], speed(0.0)).unwrap();
    let force = [0.4, -9.81, 0.0];
    let flow = Flow::at_rest(domain, [5, 8, 6], viscosity(0.1)).unwrap();
    let mut flow = flow.with_force(force).unwrap();
    for _ in 0..20 {
        flow.step(TimeStep::Cfl(1.0)).unwrap();
    }
    assert!(values(&flow).iter().all(|u| *u == 0.0));
    let pressure = flow.pressure().unwrap();
    let layout = pressure.layout();
    for (cell, pressure) in pressure.values().iter().enumerate() {
        let [x, y, _] = layout.cell_position([cell / 48, cell / 6 % 8, cell % 6]);
        let off = pressure - (force[0] * (x - 0.5) + force[1] * (y - 1.0));
        assert!(off.abs() < 1e-13, "{off:e}");
    }
}

/// Gravity across a channel is far larger than this flow, and a wall holds it.
#[test]
fn a_force_between_walls_changes_no_bit_of_the_flow() {
    let domain = Domain::channel([1.0, 2.0]).unwrap();
    let start = Flow::new(domain, [6, 5], viscosity(1e-3), |a, x| {
        2.0_f64.powi(-60) * [x[1], x[0]][a].sin()
    });
    let [mut free, held] = [(); 2].map(|()| start.clone().unwrap());
    let mut held = held.with_force([0.0, -9.81]).unwrap();
    for _ in 0..10 {
        let [one, other] = [&mut free, &mut held].map(|f| f.step(TimeStep::Cfl(1.0)).unwrap());
        assert_eq!(one, other);
    }
    assert_eq!(bits(&free), bits(&held));
}

/// On a long channel, where the solver alone would lose the digits of both.
#[test]
fn a_force_hides_nothing_of_the_pressure_of_a_slow_flow() {
    let domain = Domain::channel([1e6, 1.0]).unwrap();
    let mut noise = noise(4);
    let slow = Flow::new(domain, [4, 6], Viscosity::ZERO, |a, x| 1e-8 * noise(a, x)).unwrap();
    let under = |force| {
        let flow = slow.clone().with_force(force).unwrap();
        flow.pressure().unwrap().values().to_vec()
    };
    let free = under([0.0; 2]);
    assert!(largest(free.iter().copied()) > 0.0);
    assert_eq!(under([9.81, 0.0]), free);
    for (cell, (p, free)) in under([0.0, -9.81]).iter().zip(&free).enumerate() {
        let y = ((cell % 6) as f64 + 0.5) / 6.0;
        let off = p - free + 9.81 * (y - 0.5);
        assert!(off.abs() < 9.81 * 2.0 * f64::EPSILON, "{off:e}");
    }
}

/// The acceleration lies below the normal range here, where its divergence would
/// vanish. The scales are powers of two, so they change no digit.
#[test]
fn a_tiny_acceleration_hides_nothing_of_the_pressure() {
    let under_lid = |spacing: f64, nu: f64| {
        let domain = Domain::cavity([4.0 * spacing; 2], speed(1.0)).unwrap();
        let flow = Flow::at_rest(domain, [4; 2], viscosity(nu)).unwrap();
        flow.pressure().unwrap().values().to_vec()
    };
    let unit = under_lid(1.0, 1.0);
    assert!(largest(unit.iter().copied()) > 0.1);
    let [spacing, nu] = [100, -830].map(|power| 2.0_f64.powi(power));
    let scaled: Vec<_> = unit.iter().map(|p| p * (nu / spacing)).collect();
    assert_eq!(under_lid(spacing, nu), scaled);
}

/// Without viscosity nothing feels a wall that slides, however fast.
#[test]
fn a_fast_wall_hides_nothing_of_the_pressure_of_a_slow_flow() {
    let [still, fast] = [0.0, 1e130].map(|wall| {
        let domain = Domain::couette([1.0; 2], speed(wall)).unwrap();
        let mut noise = noise(4);
        let slow = Flow::new(domain, [4, 6], Viscosity::ZERO, |a, x| 1e-100 * noise(a, x));
        slow.unwrap().pressure().unwrap().values().to_vec()
    });
    assert!(largest(still.iter().copied()) > 1e-202);
    assert_eq!(still, fast);
}

/// Without walls the viscous force has no divergence.
#[test]
fn viscosity_hides_nothing_of_the_pressure_of_a_periodic_flow() {
    let domain = Domain::periodic([1.0; 2]).unwrap();
    let [none, thick] = [0.0, 1e40].map(|nu| {
        let flow = Flow::new(domain, [4, 6], viscosity(nu), noise(5)).unwrap();
        flow.pressure().unwrap().values().to_vec()
    });
    assert!(largest(none.iter().copied()) > 1e-2);
    assert_eq!(none, thick);
}

/// Next to a wall the viscous force has a divergence, which takes a pressure in
/// proportion to the viscosity.
#[test]
fn pressure_between_walls_grows_with_viscosity() {
    let domain = Domain::cavity([1.0; 2], speed(0.0)).unwrap();
    let [none, once, twice] = [0.0, 1.0, 2.0].map(|nu| {
        let flow = Flow::new(domain, [8; 2], viscosity(nu), noise(2)).unwrap();
        flow.pressure().unwrap().values().to_vec()
    });
    let growth = |i: usize| [once[i] - none[i], twice[i] - once[i]];
    let size = largest((0..64).map(|i| growth(i)[0]));
    assert!(size > largest(none.iter().copied()));
    let off = largest((0..64).map(|i| growth(i)[1] - growth(i)[0]));
    assert!(off < 1e-13 * size, "{off:e} {size:e}");
}

/// Free-slip and half-channel domains construct the expected mixed boundaries, preserve
/// zero shear on stress-free walls, and a forced half-channel settles onto the exact
/// symmetric Poiseuille half-parabola `u_x(y) = (f / 2nu) y (2H - y) + f h² / 8nu`.
#[test]
fn free_slip_and_half_channel_match_analytical_shear_and_poiseuille() {
    let free = Domain::free_slip_channel([1.0, HEIGHT]).unwrap();
    assert_eq!(
        free.ends(),
        [
            Ends::Periodic,
            Ends::Mixed {
                lower: Boundary::FreeSlip,
                upper: Boundary::FreeSlip,
            },
        ]
    );
    let mut free_flow = Flow::new(free, [4, 6], viscosity(0.2), |axis, [_, y]| {
        if axis == 0 {
            1.0 + 0.5 * (std::f64::consts::PI * y / HEIGHT).cos()
        } else {
            0.0
        }
    })
    .unwrap();
    for wall in [Wall::Lower, Wall::Upper] {
        assert_eq!(free_flow.wall_shear(1, wall), Some([0.0, 0.0]));
    }
    let dt = 1e-3 * free_flow.step_limit();
    let rep = free_flow.step(TimeStep::Fixed(dt)).unwrap();
    assert_eq!(rep.energy.wall_work, 0.0);
    assert!(
        rep.energy.residual().abs() < 1e-8 * rep.energy.dissipated,
        "free-slip residual {:?}",
        rep.energy
    );

    // Symmetry half-channel: no-slip lower wall, free-slip upper symmetry plane at y = H.
    let (force, nu) = (0.3, viscosity(0.5));
    let half = Domain::half_channel([1.0, HEIGHT]).unwrap();
    let mut flow = Flow::at_rest(half, [4, 12], nu)
        .unwrap()
        .with_force([force, 0.0])
        .unwrap();
    // Slowest mode of a half-channel of height H has wavelength 4H: exp(-nu (pi / 2H)^2 t).
    let rate = nu.get() * (std::f64::consts::PI / (2.0 * HEIGHT)).powi(2);
    flow.run_until(40.0 / rate, TimeStep::Cfl(1.0), |_, _| {})
        .unwrap();
    assert_eq!(flow.wall_shear(1, Wall::Upper), Some([0.0, 0.0]));
    let lower_shear = flow.wall_shear(1, Wall::Lower).unwrap()[0];
    // Total wall drag balances body force `force * HEIGHT`.
    assert!(
        (lower_shear + force * HEIGHT).abs() < 1e-11,
        "lower_shear={lower_shear}"
    );
    let h = HEIGHT / 12.0;
    let shift = force * h * h / (8.0 * nu.get());
    let expected = |axis: usize, at: [f64; 2]| {
        if axis == 0 {
            (force / (2.0 * nu.get())) * at[1] * (2.0 * HEIGHT - at[1]) + shift
        } else {
            0.0
        }
    };
    let off = largest(errors(&flow, expected));
    assert!(off < 128.0 * f64::EPSILON, "half-channel error {off:e}");
}

/// Step-boundary `set_force` and `set_wall_velocity` update ghosts, diagnostics, and pooled
/// multi-threaded flows bit-for-bit identically while refusing invalid arguments fail-closed.
#[test]
fn step_boundary_mutators_match_across_threads_and_fail_closed() {
    let domain = Domain::couette([2.0, 1.0], speed(0.5)).unwrap();
    let sides = |_, wall| Side::Held(if wall == Wall::Lower { 1.0 } else { 0.0 });
    let make = || {
        Flow::at_rest(domain, [8, 6], viscosity(0.05))
            .unwrap()
            .with_drag(
                |axis, [x, _]| if axis == 0 && x < 0.5 { 2.0 } else { 0.0 },
                |_, _| 0.0,
            )
            .unwrap()
            .with_scalar(0.05, sides, |[_, y]| 1.0 - y)
            .unwrap()
            .with_buoyancy([0.0, 0.5])
            .unwrap()
    };
    let mut single = make();
    let mut pooled = make();
    pooled.set_threads(NonZeroUsize::new(4).unwrap()).unwrap();

    // Probe captured before wall speed change must refuse sampling once wall speed changes.
    let stale_probe = PointProbe::for_flow(&single, [0.5, 0.5]).unwrap();

    for step in 0..3 {
        let wall_u = 1.0 + 0.5 * step as f64;
        let force_x = 0.25 * (step as f64 + 1.0);
        single.set_force([force_x, -0.1]).unwrap();
        pooled.set_force([force_x, -0.1]).unwrap();
        single
            .set_wall_velocity(1, Wall::Upper, [wall_u, 0.0])
            .unwrap();
        pooled
            .set_wall_velocity(1, Wall::Upper, [wall_u, 0.0])
            .unwrap();
        if step == 0 {
            // Immediately after updating from rest (u = 0, nu = 0.05, h_y = 1/6, w = 1),
            // both wall_shear and wall_power (which reads refreshed ghosts) reflect w = 1.
            let expected_shear = 2.0 * 0.05 * wall_u / (1.0 / 6.0);
            let shear = single.wall_shear(1, Wall::Upper).unwrap()[0];
            assert!(
                (shear - expected_shear).abs() < 1e-12,
                "shear={shear} expected={expected_shear}"
            );
            let expected_power = 2.0 * wall_u * expected_shear;
            assert!(
                (single.wall_power() - expected_power).abs() < 1e-12,
                "wall_power={} expected={expected_power}",
                single.wall_power()
            );
        }
        assert_eq!(
            single.wall_shear(1, Wall::Upper),
            pooled.wall_shear(1, Wall::Upper)
        );
        let r1 = single.step(TimeStep::Cfl(0.7)).unwrap();
        let r4 = pooled.step(TimeStep::Cfl(0.7)).unwrap();
        assert_eq!(r1, r4);
        assert!(r1.energy.residual().is_finite());
        assert!(r1.scalar.unwrap().residual().abs() < 1e-12);
    }
    assert_eq!(bits(&single), bits(&pooled));
    assert_eq!(stale_probe.sample_flow(&single), Err(LayoutMismatch));

    // Refusals leave the flow unchanged: non-finite force, periodic axis, out-of-range axis,
    // leaking normal velocity, non-finite wall speed, and free-slip wall.
    let before_force = single.force();
    let before_ends = single.domain().ends();
    assert!(matches!(
        single.set_force([f64::NAN, 0.0]),
        Err(FlowError::Force { axis: 0, .. })
    ));
    assert_eq!(single.force(), before_force);
    assert_eq!(
        single.set_wall_velocity(0, Wall::Lower, [0.0, 1.0]),
        Err(FlowError::Layout(LayoutError::NotNoSlipWall {
            axis: 0,
            wall: Wall::Lower,
        }))
    );
    assert_eq!(
        single.set_wall_velocity(2, Wall::Lower, [0.0, 0.0]),
        Err(FlowError::Layout(LayoutError::Axis {
            axis: 2,
            dimensions: 2,
        }))
    );
    assert!(matches!(
        single.set_wall_velocity(1, Wall::Upper, [1.0, 0.1]),
        Err(FlowError::Layout(LayoutError::Wall { axis: 1 }))
    ));
    assert!(matches!(
        single.set_wall_velocity(1, Wall::Upper, [f64::INFINITY, 0.0]),
        Err(FlowError::Layout(LayoutError::Wall { axis: 1 }))
    ));
    assert_eq!(single.domain().ends(), before_ends);

    // Free-slip wall refuses set_wall_velocity with an accurate diagnostic while opposite
    // no-slip wall succeeds.
    let mut half = Flow::at_rest(
        Domain::half_channel([1.0, 1.0]).unwrap(),
        [4, 4],
        viscosity(0.1),
    )
    .unwrap();
    let free_slip_err = half
        .set_wall_velocity(1, Wall::Upper, [1.0, 0.0])
        .unwrap_err();
    assert_eq!(
        free_slip_err,
        FlowError::Layout(LayoutError::NotNoSlipWall {
            axis: 1,
            wall: Wall::Upper,
        })
    );
    let diagnostic = free_slip_err.to_string();
    assert!(
        diagnostic.contains("not a no-slip wall") && !diagnostic.contains("finite and tangential"),
        "unexpected diagnostic: {diagnostic}"
    );
    half.set_wall_velocity(1, Wall::Lower, [2.0, 0.0]).unwrap();
    assert_eq!(
        half.domain().ends()[1],
        Ends::Mixed {
            lower: Boundary::NoSlip([2.0, 0.0]),
            upper: Boundary::FreeSlip,
        }
    );
}
