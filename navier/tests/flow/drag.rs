//! Bodies and streams made of drag, against exact solutions, balances of momentum
//! and energy, and the drag of cylinders worked out by others.
use std::{cell::Cell, f64::consts::PI, num::NonZeroUsize};

use navier::flow::drag::fringe;

use super::*;

/// The velocity along axis 0 of a steady flow between solid layers, by Brinkman's
/// equation: `nu u'' = -force` in the fluid, of half width `a`, and
/// `nu u'' = rate u - force` in the solid, of half width `b`. `y` counts from the
/// middle of the fluid.
fn brinkman([a, b]: [f64; 2], nu: f64, rate: f64, force: f64) -> impl Fn(f64) -> f64 {
    // In the solid `force / rate + c cosh(k (a + b - y))`, whose slope and value
    // continue those of a parabola in the fluid.
    let k = (rate / nu).sqrt();
    let c = force * a / (nu * k * (k * b).sinh());
    let edge = force / rate + c * (k * b).cosh();
    move |y| {
        let y = y.abs();
        if y <= a {
            edge + force / (2.0 * nu) * (a * a - y * y)
        } else {
            force / rate + c * (k * (a + b - y)).cosh()
        }
    }
}

/// Solid from the middle of the box to its end, so the walls lie between faces.
fn layers(n: usize) -> (Flow<2>, f64) {
    let (nu, rate, force) = (0.5, 200.0, 3.0);
    let domain = Domain::periodic([0.3, 1.0]).unwrap();
    let mut flow = Flow::at_rest(domain, [3, n], viscosity(nu))
        .unwrap()
        .with_force([force, 0.0])
        .unwrap()
        .with_drag(|_, [_, y]| if y > 0.5 { rate } else { 0.0 }, |_, _| 0.0)
        .unwrap();
    // The slowest mode decays by exp(-pi² nu / 0.25 t).
    flow.run_until(2.0, TimeStep::Cfl(1.0), |_, _| {}).unwrap();
    let exact = brinkman([0.25, 0.25], nu, rate, force);
    let errors = errors(
        &flow,
        |axis, [_, y]| {
            if axis == 0 { exact(y - 0.25) } else { 0.0 }
        },
    );
    (flow, root_mean_square(errors.into_iter()))
}

#[test]
fn flow_between_solid_layers_converges_to_brinkmans_solution() {
    let runs = [16, 32, 64].map(layers);
    let [coarse, medium, fine] = runs.each_ref().map(|(_, error)| *error);
    let orders = [(coarse / medium).log2(), (medium / fine).log2()];
    assert!(orders.iter().all(|order| (1.8..2.2).contains(order)));
    // The solid carries the whole force on the 0.3 m² of the box.
    for (flow, _) in &runs {
        let [along, across] = flow.drag_force(0).unwrap();
        assert!((along / 0.9 - 1.0).abs() < 1e-10, "{along}");
        assert_eq!(across, 0.0);
    }
}

/// The force on each cylinder of a square array in creeping flow, over the viscosity
/// and the mean speed, if they fill `share` of the plane.
fn array(n: usize, share: f64) -> f64 {
    let h = 1.0 / n as f64;
    let radius = (share / PI).sqrt();
    // Off the lattice, so that no symmetry flatters the body.
    let centre = [0.5 + 0.3 * h, 0.5 + 0.17 * h];
    let mut flow = Flow::at_rest(Domain::periodic([1.0; 2]).unwrap(), [n; 2], viscosity(1.0))
        .unwrap()
        .with_force([1.0, 0.0])
        .unwrap()
        .with_body(4.0 / (h * h), |[x, y]| {
            (x - centre[0]).hypot(y - centre[1]) - radius
        })
        .unwrap();
    flow.run_until(0.5, TimeStep::Cfl(1.0), |_, _| {}).unwrap();
    let rows = flow.velocity().faces().rows().filter(|row| row.0 == 0);
    let mean = rows.flat_map(|(_, row)| row).sum::<f64>() * h * h;
    flow.drag_force(0).unwrap()[0] / mean
}

/// Sangani and Acrivos, Int. J. Multiphase Flow 8, 193 (1982), table 1.
#[test]
fn cylinders_in_creeping_flow_have_the_published_drag() {
    for (share, published) in [(0.1, 24.83), (0.2, 51.53)] {
        let off = [16, 24, 32].map(|n| (array(n, share) / published - 1.0).abs());
        let near = off.iter().zip([0.07, 0.03, 0.015]);
        assert!(
            near.clone().all(|(off, most)| *off < most),
            "{share}: {off:?}"
        );
    }
}

/// A box of fluid that starts at one speed in a porous medium that moves at another
/// closes the gap by `exp(-rate t)`, whatever the viscosity.
#[test]
fn a_porous_medium_carries_a_uniform_stream_along() {
    let run = |steps: u32| {
        let domain = Domain::<3>::periodic([1.0, 2.0, 3.0]).unwrap();
        let start = |axis: usize, _: [f64; 3]| [1.0, 0.0, -2.0][axis];
        let mut flow = Flow::new(domain, [4, 5, 6], viscosity(0.1), start)
            .unwrap()
            .with_drag(|_, _| 0.75, |axis, _| [0.0, 0.5, -2.0][axis])
            .unwrap()
            .with_drag(|_, _| 1.25, |axis, _| [0.0, 0.5, -2.0][axis])
            .unwrap();
        let size = TimeStep::Fixed(0.25 / f64::from(steps));
        // Both together have a rate of 2 / s, and the box has 6 m³.
        let [first, second] = [0, 1].map(|drag| flow.drag_force(drag).unwrap());
        for (force, rate) in [(first, 0.75), (second, 1.25)] {
            let expected = [1.0, -0.5, 0.0].map(|gap| 6.0 * rate * gap);
            let off = largest(force.iter().zip(expected).map(|(f, e)| f - e));
            assert!(off < 1e-14, "{force:?}");
        }
        assert_eq!(flow.drag_force(2), None);
        flow.run_until(0.25, size, |_, _| {}).unwrap();
        let left = (-0.5_f64).exp();
        largest(errors(&flow, |axis, _| {
            [left, 0.5 - 0.5 * left, -2.0][axis]
        }))
    };
    let errors = [4, 8, 16].map(run);
    let orders: Vec<_> = errors.windows(2).map(|e| (e[0] / e[1]).log2()).collect();
    assert!(
        orders.iter().all(|order| (2.8..3.2).contains(order)),
        "{errors:?}"
    );
}

/// What a body at rest takes from a flow without walls or force is all the momentum
/// that the flow loses.
#[test]
fn a_body_takes_the_momentum_that_the_fluid_loses() {
    let domain = Domain::periodic([3.0, 2.0]).unwrap();
    let start = |axis: usize, [x, _]: [f64; 2]| [1.0, 0.5 * x.sin()][axis];
    let mut flow = Flow::new(domain, [24, 16], viscosity(0.05), start)
        .unwrap()
        .with_body(20.0, |[x, y]| (x - 1.1).hypot(y - 0.9) - 0.4)
        .unwrap();
    let momentum = |flow: &Flow<2>| {
        let mut sums = [0.0; 2];
        for (axis, row) in flow.velocity().faces().rows() {
            sums[axis] += row.iter().sum::<f64>() * 0.125 * 0.125;
        }
        sums
    };
    // Simpson's rule over two steps, which the third order of the scheme meets.
    let run = |flow: &mut Flow<2>, dt: f64| {
        let before = momentum(flow);
        let mut push = flow.drag_force(0).unwrap();
        for weight in [4.0, 1.0] {
            flow.step(TimeStep::Fixed(dt)).unwrap();
            let now = flow.drag_force(0).unwrap();
            push = [0, 1].map(|axis| push[axis] + weight * now[axis]);
        }
        let after = momentum(flow);
        [0, 1].map(|axis| (before[axis] - after[axis]) / (dt / 3.0 * push[axis]) - 1.0)
    };
    let off = [1e-2, 5e-3].map(|dt| largest(run(&mut flow.clone(), dt)));
    assert!(off[0] < 1e-4 && off[0] > 6.0 * off[1], "{off:?}");
    let energy = flow.step(TimeStep::Cfl(1.0)).unwrap().energy;
    assert!(energy.drag_work < 0.0 && energy.after < energy.before);
}

/// The fluid presses on a body in it, but nothing has to hold the fluid.
#[test]
fn still_fluid_lifts_a_body_and_drags_nothing() {
    let (gravity, side) = (9.81, 0.5);
    let domain = Domain::cavity([1.0; 2], speed(0.0)).unwrap();
    let block = |x: [f64; 2]| {
        x.iter()
            .fold(-0.25, |d: f64, x| d.max((x - 0.5).abs() - 0.25))
    };
    let mut flow = Flow::at_rest(domain, [8; 2], viscosity(0.1))
        .unwrap()
        .with_force([0.0, -gravity])
        .unwrap()
        .with_body(10.0, block)
        .unwrap();
    flow.step(TimeStep::Cfl(1.0)).unwrap();
    assert_eq!(flow.drag_force(0), Some([0.0; 2]));

    // On the faces of the block, half way between the cells on either side.
    let pressure = flow.pressure().unwrap();
    let at = |x: usize, y: usize| pressure.values()[8 * x + y];
    let on = |y: usize| (2..6).map(|x| 0.5 * (at(x, y - 1) + at(x, y))).sum::<f64>() / 8.0;
    let lift = on(2) - on(6);
    assert!(
        (lift / (gravity * side * side) - 1.0).abs() < 1e-12,
        "{lift}"
    );
}

/// A uniform wind cannot move fluid that walls enclose, and pressure holds it.
#[test]
fn pressure_balances_a_drag_that_moves_nothing() {
    let domain = Domain::cavity([1.0; 2], speed(0.0)).unwrap();
    let wind = |axis: usize, _: [f64; 2]| [3.0, 0.0][axis];
    let mut flow = Flow::at_rest(domain, [8; 2], viscosity(0.1))
        .unwrap()
        .with_drag(|_, _| 2.0, wind)
        .unwrap();
    flow.step(TimeStep::Cfl(1.0)).unwrap();
    let fastest = flow.velocity().faces().rows().flat_map(|(_, row)| row);
    let fastest = fastest.fold(0.0, |most: f64, u| most.max(u.abs()));
    assert!(fastest < 1e-13, "{fastest}");
    let pressure = flow.pressure().unwrap();
    for (i, column) in pressure.values().chunks(8).enumerate() {
        let expected = 2.0 * 3.0 * ((i as f64 + 0.5) / 8.0 - 0.5);
        assert!(
            column.iter().all(|p| (p - expected).abs() < 1e-12),
            "{column:?}"
        );
    }
}

/// The strip turns whatever reaches it into the stream, by the factor its docs give.
/// The drag holds off a strong force at every face, so the fluid coasts. It coasts both
/// ways, and the works of the two cancel. The volume of a cell, 1e52, is not a whole number
/// of any unit that they share.
#[test]
fn works_that_cancel_leave_nothing_in_large_cells() {
    let push = 2.0_f64.powi(53);
    let speeds = [5.0, 3.0, -8.0, 0.0];
    let along = |axis: usize, x: [f64; 2]| match axis {
        0 => 0.0,
        _ => speeds[(x[0] / 1e26) as usize],
    };
    let domain = Domain::periodic([4e26; 2]).unwrap();
    let flow = Flow::new(domain, [4; 2], Viscosity::ZERO, along).unwrap();
    let flow = flow.with_force([0.0, push]).unwrap();
    let rate = |axis, _| if axis == 0 { 0.0 } else { 1.0 };
    let mut flow = flow
        .with_drag(rate, |axis, x| along(axis, x) - push)
        .unwrap();
    for threads in [1, 2] {
        flow.set_threads(NonZeroUsize::new(threads).unwrap())
            .unwrap();
        let energy = flow.step(TimeStep::Fixed(1.5)).unwrap().energy;
        assert_eq!([energy.force_work, energy.drag_work], [0.0; 2]);
        assert_eq!(energy.after, energy.before);
    }
}

#[test]
fn a_fringe_lets_through_what_its_rate_says() {
    let gust = |axis: usize, [x, _]: [f64; 2]| {
        let bump = (-(x - 2.0_f64).powi(2) / 0.08).exp();
        if axis == 0 { 1.0 } else { 0.01 * bump }
    };
    let stream = |axis: usize, _: [f64; 2]| [1.0, 0.0][axis];
    let run = |rate: f64| {
        let domain = Domain::periodic([8.0, 0.25]).unwrap();
        let flow = Flow::new(domain, [256, 4], Viscosity::ZERO, gust).unwrap();
        let mut flow = flow.with_drag(fringe(0, 3.0..5.0, rate), stream).unwrap();
        flow.run_until(4.0, TimeStep::Cfl(0.5), |_, _| {}).unwrap();
        largest(errors(&flow, stream))
    };
    let through = [0.5, 1.0, 2.0].map(|rate| run(rate) / 0.01 / (-rate).exp());
    // The grid disperses the gust a little, which lowers its peak.
    assert!(
        through.iter().all(|share| (0.95..1.0).contains(share)),
        "{through:?}"
    );
}

#[test]
fn a_drag_without_faces_or_with_bad_numbers_is_refused() {
    let flow = || {
        Flow::at_rest(
            Domain::cavity([1.0; 2], speed(0.0)).unwrap(),
            [4, 4],
            viscosity(0.1),
        )
        .unwrap()
    };
    let refused = |flow: Result<Flow<2>, FlowError>| match flow.unwrap_err() {
        FlowError::Drag(error) => error.to_string(),
        error => panic!("{error:?}"),
    };
    let still = |_, _| 0.0;
    let outside = flow().with_body(1.0, |[x, y]| (x - 5.0).hypot(y - 5.0) - 0.5);
    let empty = flow().with_drag(fringe(0, 0.75..0.25, 1.0), still);
    let no_axis = flow().with_drag(fringe(2, 0.0..1.0, 1.0), still);
    for flow in [outside, empty, no_axis] {
        assert_eq!(refused(flow), "no face has a rate above zero");
    }
    // Faces in walls do not move, so a rate only there holds nothing.
    let wall = |axis, x: [f64; 2]| if x[axis] == 0.0 { 1.0 } else { 0.0 };
    assert_eq!(
        refused(flow().with_drag(wall, still)),
        "no face has a rate above zero"
    );
    for bad in [-1.0, f64::INFINITY, f64::NAN] {
        let message =
            format!("a rate must be finite and not negative, not {bad} at some face of axis 1");
        let rate = |axis, _| if axis == 1 { bad } else { 1.0 };
        assert_eq!(refused(flow().with_drag(rate, still)), message);
    }
    for bad in [f64::NEG_INFINITY, f64::NAN] {
        let message = format!("a velocity must be finite, not {bad} at some face of axis 0");
        assert_eq!(refused(flow().with_drag(|_, _| 1.0, |_, _| bad)), message);
    }
    for bad in [-1.0, 0.0, f64::INFINITY, f64::NAN] {
        let error = flow().with_body(bad, |_| panic!("asked")).unwrap_err();
        let message = format!("the rate of a body must be finite and above zero, not {bad}");
        assert_eq!(error.to_string(), message);
    }
    // Beside finite distances and alone.
    for bad in [f64::NEG_INFINITY, f64::INFINITY, f64::NAN] {
        for from in [0.0, 0.7] {
            let distance = |[x, _]: [f64; 2]| if x >= from { bad } else { x - 0.5 };
            let error = flow().with_body(1.0, distance).unwrap_err();
            let message = format!("the distance to a body must be finite, not {bad}");
            assert_eq!(error.to_string(), message);
        }
    }
}

/// All drags count together, and the first face too many ends the sampling.
#[test]
fn the_faces_of_all_drags_are_limited_as_they_are_added() {
    let flow = Flow::at_rest(Domain::periodic([1.0; 2]).unwrap(), [4, 4], viscosity(0.1)).unwrap();
    // 16 faces of one component, then 32 of both.
    let along = |axis, _| if axis == 0 { 1.0 } else { 0.0 };
    let flow = flow.with_held_limit(47).with_drag(along, |_, _| 0.0);
    let flow = flow.unwrap();
    let asked = Cell::new(0);
    let inside = |_| {
        asked.set(asked.get() + 1);
        -1.0
    };
    let refused = flow.clone().with_body(1.0, inside).unwrap_err();
    assert!(
        matches!(refused, FlowError::Held { most: 47 }),
        "{refused:?}"
    );
    assert_eq!(asked.take(), 32);
    let refused = flow.clone().with_held_limit(18).with_body(1.0, inside);
    assert!(matches!(refused, Err(FlowError::Held { most: 18 })));
    assert_eq!(asked.take(), 3);
    // Below what it holds, nothing more goes in.
    let refused = flow.clone().with_held_limit(3).with_body(1.0, inside);
    assert!(matches!(refused, Err(FlowError::Held { most: 3 })));
    assert_eq!(asked.take(), 1);
    let both = flow.with_held_limit(48).with_body(1.0, inside).unwrap();
    assert_eq!(both.drags().len(), 2);
}

/// The limit counts the rates where they add up, and the most that each drag changes the
/// velocity: opposite ones add too, as they may act at different faces.
#[test]
fn drags_shorten_the_step_that_they_would_make_unstable() {
    let still =
        || Flow::at_rest(Domain::periodic([1.0; 2]).unwrap(), [4, 4], Viscosity::ZERO).unwrap();
    let half =
        |upper: bool| move |_, [x, _]: [f64; 2]| if (x > 0.6) == upper { 100.0 } else { 0.0 };
    let rest = |_, _| 0.0;
    let apart = still()
        .with_drag(half(false), rest)
        .unwrap()
        .with_drag(half(true), rest)
        .unwrap();
    assert!((apart.step_limit() / 0.025127 - 1.0).abs() < 1e-12);
    let twice = apart.with_drag(half(true), rest).unwrap();
    assert!((twice.step_limit() / 0.0125635 - 1.0).abs() < 1e-12);
    // 0.3 m/s² and 0.5 m/s² along `x` and 0.1 m/s² along `y`, over 0.25 m.
    let stream = still()
        .with_drag(|_, _| 0.1, |axis, _| [3.0, -1.0][axis])
        .unwrap()
        .with_drag(|axis, _| [0.1, 0.0][axis], |_, _| -5.0)
        .unwrap();
    let limit = 1.0 / (0.2_f64 / 2.5127).hypot((10.0_f64 * 0.9 / 0.25 / 3.0).sqrt());
    assert!((stream.step_limit() / limit - 1.0).abs() < 1e-12);
    // Each draws its half of the box to 1e308 m/s at 1 / s. Their sum overflows, but no
    // acceleration does.
    let unit = |upper: bool| move |axis, x| half(upper)(axis, x) / 100.0;
    let fast = |axis: usize, _: [f64; 2]| [1e308, 0.0][axis];
    let mut extreme = still().with_drag(unit(false), fast).unwrap();
    extreme = extreme.with_drag(unit(true), fast).unwrap();
    let limit = (0.3_f64 / 8.0).sqrt() / 1e154;
    assert!((extreme.step_limit() / limit - 1.0).abs() < 1e-12);
    extreme.step(TimeStep::Fixed(1e-160)).unwrap();
    // On twelve faces of 1/16 m² each: the accelerations add up to more than f64 holds.
    let force = extreme.drag_force(0).unwrap()[0] / 1e308;
    assert!((force + 0.75).abs() < 1e-12, "{force}");
}
