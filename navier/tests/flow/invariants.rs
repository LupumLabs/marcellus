use std::{array::from_fn, num::NonZeroUsize};

use navier::flow::{Ends, Wall};
use proptest::{array::uniform, collection::vec, option, prelude::*};

use super::*;

/// Room for the rounding of two energies.
const ROUNDING: f64 = 16.0 * f64::EPSILON;

/// How many units of rounding a divergence may reach. Over 6000 random flows it
/// reached 1.8.
const ROUNDINGS: f64 = 4.0;

/// The parameters of a random flow, for three axes. A flow in two dimensions
/// uses the first two.
#[derive(Debug, Clone)]
struct Setup {
    cells: [usize; 3],
    lengths: [f64; 3],
    walls: [bool; 3],
    /// The velocity of the lower and upper wall of each axis.
    slides: [[[f64; 3]; 2]; 3],
    viscosity: f64,
    force: [f64; 3],
    /// The highest rate of a drag along each axis, if any, and its velocity.
    drag: Option<[[f64; 3]; 2]>,
    /// Scale and seed of the initial noise.
    noise: (f64, u64),
}

prop_compose! {
    fn setups()(
        cells in uniform(3_usize..14),
        lengths in uniform(0.2_f64..5.0),
        walls: [bool; 3],
        slides in uniform(uniform(uniform(-2.0_f64..2.0))),
        viscosity in prop_oneof![Just(0.0), 1e-4_f64..1.0],
        force in uniform(-3.0_f64..3.0),
        // A rate on the first axis at least, or it would be no drag.
        most in 0.1_f64..1e3,
        others in uniform(prop_oneof![Just(0.0), 0.1_f64..1e3]),
        drawn in option::of(uniform(-2.0_f64..2.0)),
        noise in (prop_oneof![Just(0.0), 0.01_f64..10.0], any::<u64>()),
    ) -> Setup {
        let [second, third] = others;
        let drag = drawn.map(|velocity| [[most, second, third], velocity]);
        Setup { cells, lengths, walls, slides, viscosity, force, drag, noise }
    }
}

impl Setup {
    /// As it is, but nothing drives the flow, and with another viscosity.
    fn undriven(self, viscosity: f64) -> Self {
        Self {
            slides: [[[0.0; 3]; 2]; 3],
            force: [0.0; 3],
            // A body at rest takes energy and gives none.
            drag: self.drag.map(|[rate, _]| [rate, [0.0; 3]]),
            viscosity,
            ..self
        }
    }

    fn flow<const D: usize>(&self) -> Flow<D> {
        let ends = from_fn(|b| {
            let [lower, upper] = self.slides[b].map(|wall| {
                // A wall slides in its own plane.
                from_fn(|a| if a == b { 0.0 } else { wall[a] })
            });
            if self.walls[b] {
                Ends::Walls { lower, upper }
            } else {
                Ends::Periodic
            }
        });
        let domain = Domain::new(from_fn(|b| self.lengths[b]), ends).unwrap();
        let (scale, seed) = self.noise;
        let mut noise = noise(seed);
        let cells = from_fn(|b| self.cells[b]);
        let flow = Flow::new(domain, cells, viscosity(self.viscosity), |a, x| {
            scale * noise(a, x)
        });
        let flow = flow.unwrap().with_force(from_fn(|b| self.force[b]));
        let Some([most, velocity]) = self.drag else {
            return flow.unwrap();
        };
        let rate = |a, x| most[a] * noise(a, x).abs();
        flow.unwrap().with_drag(rate, |a, _| velocity[a]).unwrap()
    }

    /// The largest speed that a step of `dt` has to work with.
    fn speed<const D: usize>(&self, flow: &Flow<D>, dt: f64) -> f64 {
        let walls = self.slides.as_flattened().as_flattened().iter().copied();
        let pushed = dt * self.force.iter().map(|f| f.abs()).sum::<f64>();
        let drawn = self.drag.map_or(0.0, |[_, velocity]| largest(velocity));
        largest(values(flow)).max(largest(walls)).max(drawn) + pushed
    }
}

/// The divergence that rounding a velocity of size `speed` leaves.
fn rounding<const D: usize>(flow: &Flow<D>, speed: f64) -> f64 {
    let spacing = flow.velocity().layout().spacing();
    f64::EPSILON * speed * spacing.iter().map(|h| 1.0 / h).sum::<f64>()
}

fn stays_solenoidal<const D: usize>(setup: &Setup, sizes: &[f64]) -> Result<(), TestCaseError> {
    let mut flow = setup.flow::<D>();
    let started = largest_divergence(&flow);
    prop_assert_eq!(flow.max_divergence().unwrap(), started);
    let unit = rounding(&flow, setup.noise.0);
    prop_assert!(started <= ROUNDINGS * unit, "initial {started:e} {unit:e}");
    for &size in sizes {
        // Nothing moves and nothing can: no fraction of the limit exists.
        if flow.step_limit().is_infinite() {
            break;
        }
        let (before, energy) = (setup.speed(&flow, 0.0), flow.kinetic_energy());
        let pressure = largest(flow.pressure().unwrap().values().iter().copied());
        let report = flow.step(TimeStep::Cfl(size)).unwrap();
        // A stage removes the gradient of about `dt p`. The stencil multiplies
        // a rounding error in that by up to `4 sum 1 / h²`.
        let removed = report.dt * pressure * flow.velocity().layout().viscous_rate(1.0);
        let speed = before.max(setup.speed(&flow, report.dt));
        let unit = rounding(&flow, speed) + f64::EPSILON * removed;
        let left = largest_divergence(&flow);
        prop_assert_eq!(flow.max_divergence().unwrap(), left);
        prop_assert!(
            left <= ROUNDINGS * unit,
            "step {}: {left:e} {unit:e}",
            report.step
        );
        prop_assert!(report.energy.dissipated >= 0.0);
        prop_assert!(setup.drag.is_some() || report.energy.drag_work == 0.0);
        prop_assert_eq!(report.energy.before, energy);
        prop_assert_eq!(report.energy.after, flow.kinetic_energy());
    }
    Ok(())
}

/// The largest gain in energy of any of 60 steps, relative to the energy.
fn largest_gain<const D: usize>(setup: &Setup, size: f64) -> f64 {
    let mut flow = setup.flow::<D>();
    let mut largest = 0.0_f64;
    for _ in 0..60 {
        if flow.step_limit().is_infinite() {
            break;
        }
        let energy = flow.step(TimeStep::Cfl(size)).unwrap().energy;
        largest = largest.max(energy.after / energy.before - 1.0);
    }
    largest
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(96))]

    #[test]
    fn every_committed_velocity_is_free_of_divergence(
        setup in setups(),
        sizes in vec(0.01_f64..=1.0, 1..8),
    ) {
        stays_solenoidal::<2>(&setup, &sizes)?;
        stays_solenoidal::<3>(&setup, &sizes)?;
    }

    /// Viscosities above 1e-3 of the speed times the spacing. Below that a flow
    /// chosen for it can gain.
    #[test]
    fn undriven_viscous_flow_never_gains_energy(
        setup in setups(),
        viscosity in 3e-2_f64..1.0,
        size in prop_oneof![Just(1.0), 0.05_f64..=1.0],
    ) {
        let setup = Setup { drag: None, ..setup.undriven(viscosity) };
        let gains = [largest_gain::<2>(&setup, size), largest_gain::<3>(&setup, size)];
        prop_assert!(gains.iter().all(|gain| *gain <= ROUNDING), "{gains:?}");
    }

    /// Without viscosity nothing absorbs the error in time, which has either sign, and
    /// a body at rest that stops the fluid adds to it. At the step limit the largest gain
    /// of a random flow was 3e-3 of the energy, and a search for the worst flow found
    /// 7e-3. The gain falls with the fourth power of the step.
    #[test]
    fn undriven_inviscid_flow_gains_no_more_than_the_error_in_time(
        setup in setups(),
        size in prop_oneof![Just(1.0), 0.05_f64..=1.0],
    ) {
        let setup = setup.undriven(0.0);
        let gains = [largest_gain::<2>(&setup, size), largest_gain::<3>(&setup, size)];
        let bound = 1e-2 * size.powi(4) + ROUNDING;
        prop_assert!(gains.iter().all(|gain| *gain <= bound), "{gains:?} {bound}");
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(48))]

    #[test]
    fn the_number_of_threads_never_changes_a_bit(
        setup in setups(),
        threads in 2_usize..20,
        size in 0.05_f64..=1.0,
    ) {
        steps_alike::<2>(&setup, threads, size)?;
        steps_alike::<3>(&setup, threads, size)?;
    }
}

/// With all that a flow can hold.
fn steps_alike<const D: usize>(
    setup: &Setup,
    threads: usize,
    size: f64,
) -> Result<(), TestCaseError> {
    let threads = NonZeroUsize::new(threads).unwrap();
    let mut noise = noise(!setup.noise.1);
    let side = |axis, wall| match (axis, wall) {
        (0, _) => Side::Insulated,
        (_, Wall::Lower) => Side::Held(1.0),
        (_, Wall::Upper) => Side::Held(-0.5),
    };
    let mut one = setup
        .flow::<D>()
        .with_scalar(setup.viscosity, side, |x| noise(0, x))
        .unwrap()
        .with_buoyancy(from_fn(|b| b as f64 - 0.3))
        .unwrap();
    let mut many = one.clone();
    many.set_threads(threads).unwrap();
    let most = setup.cells[0].div_ceil(2);
    prop_assert_eq!(one.threads().get(), 1);
    prop_assert_eq!(many.threads().get(), threads.get().min(most));
    for step in 0..4 {
        // Not all at once, as the threads take the parts in another order each time.
        prop_assert_eq!(bits(&many), bits(&one), "after {} steps", step);
        let size = TimeStep::Cfl(size);
        let reports = [&mut many, &mut one].map(|flow| format!("{:?}", flow.step(size).unwrap()));
        prop_assert_eq!(&reports[0], &reports[1]);
    }
    prop_assert_eq!(bits(&many), bits(&one));
    prop_assert_eq!(pressure_bits(&many), pressure_bits(&one));
    Ok(())
}

fn pressure_bits<const D: usize>(flow: &Flow<D>) -> Vec<u64> {
    let pressure = flow.pressure().unwrap();
    pressure.values().iter().map(|p| p.to_bits()).collect()
}

/// Far more threads than there are lines to transform along the first axis, or far more
/// lines than a thread takes at a time. A drag for each layer holds a face there alone.
#[test]
fn a_long_narrow_box_steps_alike_on_any_number_of_threads() {
    steps_alike_when_narrow([61, 3]);
    steps_alike_when_narrow([9, 131]);
}

fn steps_alike_when_narrow(cells: [usize; 2]) {
    let domain = Domain::periodic(cells.map(|n| n as f64)).unwrap();
    let mut one = Flow::new(domain, cells, viscosity(0.1), noise(5)).unwrap();
    for layer in 0..cells[0] {
        let here = move |axis: usize, [x, y]: [f64; 2]| {
            let inside = axis == 0 && x == layer as f64 && y < 1.0;
            if inside { 0.1 } else { 0.0 }
        };
        one = one.with_drag(here, |_, _| 0.5).unwrap();
    }
    assert_eq!(one.drags().len(), cells[0]);
    let mut many = one.clone();
    many.set_threads(NonZeroUsize::MAX).unwrap();
    assert_eq!(many.threads().get(), cells[0].div_ceil(2));
    for _ in 0..3 {
        let size = TimeStep::Cfl(0.8);
        assert_eq!(many.step(size).unwrap(), one.step(size).unwrap());
        assert_eq!(bits(&many), bits(&one));
        assert_eq!(pressure_bits(&many), pressure_bits(&one));
    }
}

#[test]
fn a_long_box_takes_no_more_than_256_threads() {
    let domain = Domain::periodic([2048.0, 3.0]).unwrap();
    let mut flow = Flow::at_rest(domain, [2048, 3], viscosity(0.1)).unwrap();
    flow.set_threads(NonZeroUsize::MAX).unwrap();
    assert_eq!(flow.threads().get(), 256);
}

/// White noise holds every wave of the grid.
#[test]
fn rough_flow_only_loses_energy_over_many_steps_at_the_limit() {
    for nu in [0.0, 1e-3, 1.0] {
        for walls in [false, true] {
            let domain = if walls {
                Domain::cavity([1.0, 1.0], speed(0.0))
            } else {
                Domain::periodic([1.0, 1.0])
            };
            let nu = viscosity(nu);
            let mut flow = Flow::new(domain.unwrap(), [16; 2], nu, noise(3)).unwrap();
            let start = flow.kinetic_energy();
            for _ in 0..1000 {
                let energy = flow.step(TimeStep::Cfl(1.0)).unwrap().energy;
                assert!(energy.after <= energy.before * (1.0 + ROUNDING));
            }
            assert!(flow.kinetic_energy() < start);
        }
    }
}

/// Two fields that strain the projection: noise, and a gradient that spans the
/// box and must vanish altogether.
#[test]
fn initial_divergence_is_at_rounding_level_on_a_fine_grid() {
    let gradient = |axis: usize, x: [f64; 2]| {
        let [near, far] = [x[axis], x[1 - axis]].map(|x| std::f64::consts::PI * x);
        -near.sin() * far.cos()
    };
    for domain in [
        Domain::periodic([2.0; 2]),
        Domain::cavity([1.0; 2], speed(0.0)),
    ] {
        let (domain, still) = (domain.unwrap(), Viscosity::ZERO);
        let rough = Flow::new(domain, [128; 2], still, noise(5)).unwrap();
        let smooth = Flow::new(domain, [128; 2], still, gradient).unwrap();
        for flow in [&rough, &smooth] {
            let left = largest_divergence(flow) / rounding(flow, 1.0);
            assert!(left < ROUNDINGS, "{left}");
        }
        assert!(largest(values(&smooth)) < 64.0 * f64::EPSILON);
    }
}

/// The longest box for this grid is 2.35e7 times as long as high if periodic, and
/// 1.18e7 times between walls.
#[test]
fn a_flow_in_an_elongated_box_is_free_of_divergence_or_refused() {
    for (walls, admitted, refused) in [(false, 2e7, 2.5e7), (true, 1.1e7, 1.3e7)] {
        let flow = |length| {
            let domain = if walls {
                Domain::cavity([length, 1.0], speed(0.0))
            } else {
                Domain::periodic([length, 1.0])
            };
            Flow::new(domain.unwrap(), [12, 9], Viscosity::ZERO, noise(5))
        };
        let longest = flow(admitted).unwrap();
        assert!(largest_divergence(&longest) < ROUNDINGS * rounding(&longest, 1.0));
        assert_eq!(flow(refused).err(), Some(FlowError::Spacing));
    }
}

/// Each term of the limit alone, all together, and a force that adds speed.
#[test]
fn step_limit_covers_the_speed_that_a_force_adds() {
    let domain = Domain::periodic([1.0, 2.0]).unwrap();
    let flow = |nu, u, force| {
        let uniform = move |axis: usize, _: [f64; 2]| if axis == 0 { u } else { 0.0 };
        let flow = Flow::new(domain, [4, 5], viscosity(nu), uniform).unwrap();
        flow.with_force(force).unwrap()
    };
    let near = |value: f64, wanted: f64| assert!((value / wanted - 1.0).abs() < 1e-14, "{value}");
    let reach = 3.0_f64.sqrt();
    let (advective, viscous) = (2.0 * 4.0, 0.4 * (16.0 + 6.25));
    near(flow(0.0, 2.0, [0.0; 2]).step_limit(), reach / advective);
    near(flow(0.1, 0.0, [0.0; 2]).step_limit(), 2.5127 / viscous);
    let pushed = (10.0_f64 * (2.0 * 4.0 + 3.0 * 2.5)).sqrt();
    near(
        flow(0.1, 2.0, [2.0, -3.0]).step_limit(),
        1.0 / (viscous / 2.5127).hypot((advective + pushed) / reach),
    );
    // `|f| / h` is 1e-330 in the first and `10 |f| / h` 1.1e309 in the second.
    for (h, force) in [(1e110, 1e-220), (1.0, 1.1e308)] {
        let domain = Domain::periodic([4.0 * h; 2]).unwrap();
        let flow = Flow::at_rest(domain, [4; 2], Viscosity::ZERO).unwrap();
        let flow = flow.with_force([force, 0.0]).unwrap();
        near(flow.step_limit(), 0.3_f64.sqrt() * h.sqrt() / force.sqrt());
    }
}

/// A stream along `x` carries a wave of the velocity along `y`, whose energy stays the
/// same in exact time. Here a drag that spares the wave stops the stream within the
/// step, or a force starts it. Of the shapes, 4 by 64 m gains most.
#[test]
fn a_wave_gains_little_from_a_stream_that_changes_within_a_step() {
    let wave = |flow: &Flow<2>| {
        let rows = flow.velocity().faces().rows().filter(|row| row.0 == 1);
        rows.flat_map(|(_, row)| row).map(|v| v * v).sum::<f64>()
    };
    let gain = |height: f64, stream: f64, force: f64, rate: f64, size: f64| {
        let start = move |axis: usize, [x, _]: [f64; 2]| {
            [stream, size * [1.0, 0.0, -1.0, 0.0][x as usize]][axis]
        };
        let domain = Domain::periodic([4.0, height]).unwrap();
        let flow = Flow::new(domain, [4; 2], Viscosity::ZERO, start).unwrap();
        let mut flow = flow.with_force([force, 0.0]).unwrap();
        if rate > 0.0 {
            let along = |axis: usize, _| [rate, 0.0][axis];
            flow = flow.with_drag(along, |_, _| 0.0).unwrap();
        }
        let before = wave(&flow);
        let report = flow.step(TimeStep::Cfl(1.0)).unwrap();
        assert!(rate == 0.0 || report.energy.after < 1.01 * report.energy.before);
        wave(&flow) / before - 1.0
    };
    // Gained 54 % of all energy before the limit counted what a drag stops.
    assert!(gain(64.0, 1.0, 0.0, 2.0, 4.0) < 0.01);
    let most = [[1.0, 0.0], [0.0, 1.0]].map(|[force, rate]| {
        let gains = (0..60).flat_map(|step| {
            let strength = 0.01 * 10.0_f64.powf(f64::from(step) / 15.0);
            let gain = |stream| gain(4.0, stream, force * strength, rate * strength, 1e-3);
            [0.0, 1.0].map(gain)
        });
        gains.fold(0.0, f64::max)
    });
    let near = |gain: &f64| (0.004..0.008).contains(gain);
    assert!(most.iter().all(near), "{most:?}");
}

/// The stream, drag and force that a search over all found to gain most.
#[test]
fn a_wave_that_a_drag_and_a_force_carry_along_gains_a_hundredth() {
    let start = |axis: usize, [x, y, _]: [f64; 3]| {
        let wave = 1e-3 * [1.0, 0.0, -1.0, 0.0][(x as usize + y as usize) % 4];
        [1.0, 0.0, wave][axis]
    };
    let domain = Domain::periodic([4.0; 3]).unwrap();
    let mut flow = Flow::new(domain, [4; 3], Viscosity::ZERO, start)
        .unwrap()
        .with_force([0.0, -1.302, 0.0])
        .unwrap()
        .with_drag(|axis, _| [0.0, 3.562, 0.0][axis], |_, _| 0.0)
        .unwrap();
    let before = across(&flow);
    flow.step(TimeStep::Cfl(1.0)).unwrap();
    let gain = across(&flow) / before - 1.0;
    assert!((0.0093..0.0095).contains(&gain), "{gain}");
}

/// The sum of the squared velocity along the last axis.
fn across(flow: &Flow<3>) -> f64 {
    let rows = flow.velocity().faces().rows().filter(|row| row.0 == 2);
    rows.flat_map(|(_, row)| row).map(|w| w * w).sum()
}

/// A wave along the last axis that only a flow along the fine axis `y` can move. Nothing
/// flows there at first, but the drag that varies along a coarse axis changes the
/// pressure, which stirs the fine one within the step.
fn stirred(side: f64, stream: f64, force: f64, rate: f64) -> Flow<3> {
    let fine = side as usize;
    let start = |axis: usize, [_, y, _]: [f64; 3]| {
        [stream, 0.0, 2.0 * [1.0, 0.0, -1.0, 0.0][y as usize % 4]][axis]
    };
    let domain = Domain::periodic([side; 3]).unwrap();
    Flow::new(domain, [4, fine, 4], Viscosity::ZERO, start)
        .unwrap()
        .with_force([force, 0.0, 0.0])
        .unwrap()
        .with_drag(waking(side, rate), |_, _| 0.0)
        .unwrap()
}

/// Along the first axis only, and by turns twice `rate` and nothing.
fn waking(side: f64, rate: f64) -> impl Fn(usize, [f64; 3]) -> f64 {
    move |axis, [x, y, _]| {
        let slope = (std::f64::consts::TAU * (x + y) / side).cos();
        [rate * (1.0 + slope), 0.0, 0.0][axis]
    }
}

/// In the first flow the drag acts from the start, and in the second only on what the
/// force adds within the step. The waves gained 77 % and 404 % of their energy before
/// each step measured that.
#[test]
fn a_step_is_cut_where_the_flow_stirs_a_fine_axis_within_it() {
    for (flow, most) in [
        (stirred(512.0, 1.0, 0.0, 0.02), 0.05),
        (stirred(1024.0, 0.0, 1.0, 0.1), 0.05),
    ] {
        let (time, dt) = (0.0, flow.step_limit());
        let mut refused = flow.clone();
        assert_eq!(
            refused.step(TimeStep::Fixed(dt)),
            Err(StepError::Abrupt { time, dt })
        );
        assert_eq!(bits(&refused), bits(&flow));

        let mut cut = flow.clone();
        let report = cut.step(TimeStep::Cfl(1.0)).unwrap();
        let halvings = (dt / report.dt).log2();
        assert!(halvings >= 1.0 && halvings.fract() == 0.0, "{halvings}");
        // The refused stages leave no trace.
        refused.step(TimeStep::Fixed(report.dt)).unwrap();
        assert_eq!(bits(&refused), bits(&cut));

        // Nor does an end that the first try would have reached.
        let mut run = flow.clone();
        let mut first = None;
        run.run_until(0.9 * dt, TimeStep::Cfl(1.0), |flow, report| {
            first.get_or_insert_with(|| (*report, bits(flow)));
        })
        .unwrap();
        assert_eq!(first, Some((report, bits(&cut))));
        assert_eq!(run.time(), 0.9 * dt);

        let mut flow = flow;
        for _ in 0..8 {
            let before = across(&flow);
            flow.step(TimeStep::Cfl(1.0)).unwrap();
            let gain = across(&flow) / before - 1.0;
            assert!(gain < most, "{gain}");
        }
        // A run cuts its steps too, and still ends where it should.
        let end = flow.time() + 2.5 * dt;
        flow.run_until(end, TimeStep::Cfl(1.0), |_, _| {}).unwrap();
        assert_eq!(flow.time(), end);
    }
}

/// Late on the clock the time that a cut step takes differs from its length by rounding.
#[test]
fn a_run_split_at_a_step_that_was_cut_repeats_the_bits() {
    let domain = Domain::periodic([1024.0; 3]).unwrap();
    let mut flow = Flow::at_rest(domain, [4, 1024, 4], Viscosity::ZERO).unwrap();
    flow.step(TimeStep::Fixed(1e9)).unwrap();
    let mut flow = flow
        .with_force([1.0, 0.0, 0.0])
        .unwrap()
        .with_drag(waking(1024.0, 0.1), |_, _| 0.0)
        .unwrap();
    let (size, end) = (TimeStep::Cfl(1.0), flow.time() + 20.0);
    let mut whole = flow.clone();
    whole.run_until(end, size, |_, _| {}).unwrap();
    let mut cuts = 0;
    loop {
        let (mut split, limit) = (flow.clone(), flow.step_limit());
        let report = flow.step(size).unwrap();
        if report.time > end {
            break;
        }
        cuts += usize::from(report.dt < limit && report.time - split.time() != report.dt);
        split.run_until(report.time, size, |_, _| {}).unwrap();
        assert_eq!(bits(&split), bits(&flow));
        split.run_until(end, size, |_, _| {}).unwrap();
        assert_eq!(bits(&split), bits(&whole));
    }
    assert!(cuts > 0);
}

/// Between these columns friction alone changes the velocity, so that a step of `dt`
/// seconds shifts the fluid by `dt²` cells and may take one second.
fn stripes() -> Flow<2> {
    let domain = Domain::periodic([4.0, 40.0]).unwrap();
    let stripes = |axis: usize, [x, _]: [f64; 2]| {
        let sign = if (x as usize).is_multiple_of(2) {
            1.0
        } else {
            -1.0
        };
        [0.0, 10.0 * sign][axis]
    };
    Flow::new(domain, [4, 4], viscosity(0.25), stripes).unwrap()
}

/// What is left is no longer than the step that was asked, and the flow allows it where it
/// refuses that.
#[test]
fn what_is_left_is_one_step_if_the_flow_allows_it() {
    let flow = stripes();
    let size = TimeStep::Cfl(1.2 / flow.step_limit());
    let free = flow.clone().step(size).unwrap();
    assert!((free.dt - 0.6).abs() < 1e-15);
    // Longer than one second, so the first step is as without an end.
    for (end, expected) in [(0.9, vec![0.9]), (1.1, vec![free.dt, 1.1 - free.dt])] {
        let mut lengths = Vec::new();
        let mut run = flow.clone();
        run.run_until(end, size, |_, report| lengths.push(report.dt))
            .unwrap();
        assert_eq!((lengths, run.time()), (expected, end));
    }
}

#[test]
fn a_step_that_only_its_stretch_makes_abrupt_is_taken_as_asked() {
    let flow = stripes();
    let (asked, end) = (0.99999975, 1.00000025);
    let share = asked / flow.step_limit();
    for size in [TimeStep::Fixed(asked), TimeStep::Cfl(share)] {
        assert!(flow.clone().step(TimeStep::Fixed(end)).is_err());
        let mut one = flow.clone();
        let step = one.step(size).unwrap();
        assert!((step.dt - asked).abs() < 1e-15);

        let mut run = flow.clone();
        let mut steps = Vec::new();
        run.run_until(end, size, |flow, report| steps.push((*report, bits(flow))))
            .unwrap();
        assert_eq!(steps.len(), 2);
        assert_eq!(steps[0], (step, bits(&one)));
        assert_eq!(run.time(), end);
    }
}

/// So late that half the step, too, reaches the time that is one second away, and is just
/// too long for the drag.
#[test]
fn a_late_clock_cuts_a_fixed_step_to_what_is_left() {
    let late = 2.0_f64.powi(32);
    let rate = |axis: usize, [x, y]: [f64; 2]| {
        let wave = 1.0 + (std::f64::consts::TAU * (x + y) / 2048.0).cos();
        [0.3 * wave, 0.0][axis]
    };
    let domain = Domain::periodic([2048.0; 2]).unwrap();
    let mut flow = Flow::at_rest(domain, [4, 2048], Viscosity::ZERO).unwrap();
    flow.step(TimeStep::Fixed(late)).unwrap();
    let flow = flow.with_force([13.0872242562445, 0.0]).unwrap();
    let flow = flow.with_drag(rate, |_, _| 0.0).unwrap();
    let (asked, half) = (2.0000008, 1.0000004);
    assert_eq!(late + half, late + 1.0);
    assert!(matches!(
        flow.clone().step(TimeStep::Fixed(half)),
        Err(StepError::Abrupt { .. })
    ));
    for asked in [asked, half] {
        let (mut run, mut lengths) = (flow.clone(), Vec::new());
        run.run_until(late + 1.0, TimeStep::Fixed(asked), |_, report| {
            lengths.push(report.dt);
        })
        .unwrap();
        assert_eq!(lengths, [1.0], "{asked}");
    }
}

/// The drag turns the flow around, and faster the longer the step.
#[test]
fn a_step_that_only_its_stretch_makes_overflow_is_taken_as_asked() {
    let domain = Domain::periodic([1.0; 2]).unwrap();
    let flow = Flow::new(domain, [4, 4], Viscosity::ZERO, |axis, _| {
        [1.4e108, 0.0][axis]
    });
    let mut flow = flow.unwrap().with_drag(|_, _| 1e200, |_, _| 0.0).unwrap();
    let (asked, end) = (2.284066e-200, 2.284067e-200);
    let stretched = flow.clone().step(TimeStep::Fixed(end));
    assert!(matches!(stretched, Err(StepError::Nonfinite { .. })));
    let (mut run, mut lengths) = (flow.clone(), Vec::new());
    run.run_until(end, TimeStep::Fixed(asked), |_, report| {
        lengths.push(report.dt)
    })
    .unwrap();
    for dt in [asked, end - asked] {
        flow.step(TimeStep::Fixed(dt)).unwrap();
    }
    assert_eq!(lengths, [asked, end - asked]);
    assert_eq!((values(&run), run.time()), (values(&flow), end));
}

/// Half the step reaches the end by rounding of the clock, and overflows the energy that
/// what is left just holds.
#[test]
fn a_landing_that_overflows_is_cut_to_what_is_left() {
    let domain = Domain::periodic([8.0, 4.0]).unwrap();
    let flow = Flow::new(domain, [4, 4], Viscosity::ZERO, |_, _| 0.0);
    let mut flow = flow.unwrap();
    let (start, left) = (2.0_f64.powi(-481), 2.0_f64.powi(-513));
    flow.step(TimeStep::Fixed(start)).unwrap();
    let force = 2.0_f64.powi(1023) * (1.0 - 2.0_f64.powi(-23));
    let flow = flow.with_force([force, 0.0]).unwrap();
    let long = left * (1.0 + 2.0_f64.powi(-22));
    assert_eq!(start + long, start + left);
    let over = flow.clone().step(TimeStep::Fixed(long));
    assert!(matches!(over, Err(StepError::Nonfinite { .. })));

    let mut cut = flow.clone();
    cut.step(TimeStep::Fixed(left)).unwrap();
    let half = TimeStep::Cfl(2.0 * long / flow.step_limit());
    for size in [TimeStep::Fixed(long), half] {
        let (mut run, mut lengths) = (flow.clone(), Vec::new());
        run.run_until(start + left, size, |_, report| lengths.push(report.dt))
            .unwrap();
        assert_eq!(lengths, [left]);
        assert_eq!((values(&run), run.time()), (values(&cut), cut.time()));
    }
}

/// In one step over what is left the work of the force overflows, and in two it does not.
/// The length that was asked is too long for the drag, so a run without an end halves it.
#[test]
fn a_run_goes_on_from_a_landing_that_overflows() {
    // The flow of a second, in units of time as short as this.
    let fast = 8e149;
    let rate = |axis: usize, [x, y]: [f64; 2]| {
        let wave = 1.0 + (std::f64::consts::TAU * (x + y) / 2048.0).cos();
        [0.3 * fast * wave, 0.0][axis]
    };
    let domain = Domain::periodic([2048.0; 2]).unwrap();
    let flow = Flow::at_rest(domain, [4, 2048], Viscosity::ZERO).unwrap();
    let flow = flow.with_force([13.0 * fast * fast, 0.0]).unwrap();
    let flow = flow.with_drag(rate, |_, _| 0.0).unwrap();
    let (long, left) = (1.2 / fast, 0.95 / fast);
    let refusal = |dt| flow.clone().step(TimeStep::Fixed(dt)).unwrap_err();
    assert!(matches!(refusal(long), StepError::Abrupt { .. }));
    assert!(matches!(refusal(left), StepError::Nonfinite { .. }));

    let size = TimeStep::Cfl(long / flow.step_limit());
    let free = flow.clone().step(size).unwrap();
    let (mut run, mut steps) = (flow.clone(), Vec::new());
    run.run_until(left, size, |_, report| steps.push(*report))
        .unwrap();
    assert_eq!((steps[0], steps.len()), (free, 2));
    assert_eq!(run.time(), left);
}

/// The work of the force overflows in the time that is left, and in a longer step its
/// stages cancel.
#[test]
fn no_step_passes_the_end_if_a_landing_overflows() {
    let domain = Domain::periodic([4e77; 2]).unwrap();
    let flow = Flow::new(domain, [4, 4], Viscosity::ZERO, |axis, _| [4e76, 0.0][axis]);
    let flow = flow.unwrap().with_force([-2.6e79, 0.0]).unwrap();
    let flow = flow.with_drag(|_, _| 100.0, |axis, _| [1.4e77, 0.0][axis]);
    let flow = flow.unwrap();
    let (long, left) = (0.005, 0.003);
    let taken = |dt| flow.clone().step(TimeStep::Fixed(dt));
    assert_eq!(taken(long).unwrap().time, long);
    assert!(matches!(taken(left), Err(StepError::Nonfinite { .. })));
    // A fraction of the limit turns to the half, which overflows, too.
    let half = TimeStep::Cfl(long / flow.step_limit());
    for (size, dt) in [(TimeStep::Fixed(long), left), (half, 0.5 * long)] {
        let (mut run, mut steps) = (flow.clone(), 0);
        let end = run.run_until(left, size, |_, _| steps += 1);
        let Err(StepError::Nonfinite { time, dt: refused }) = end else {
            panic!("{end:?}");
        };
        assert!((refused / dt - 1.0).abs() < 1e-14, "{refused}");
        assert_eq!((time, steps, bits(&run)), (0.0, 0, bits(&flow)));
    }
}

/// The step that was asked reaches the end by rounding of the clock. It is shorter than what
/// is left, and overflows where that does not.
#[test]
fn what_is_left_is_tried_after_a_shorter_step_that_overflows() {
    let domain = Domain::periodic([4e77; 2]).unwrap();
    let mut flow = Flow::at_rest(domain, [4, 4], Viscosity::ZERO).unwrap();
    flow.step(TimeStep::Fixed(2.0_f64.powi(25))).unwrap();
    let mut flow = flow.with_force([8e76, 0.0]).unwrap();
    flow.step(TimeStep::Fixed(0.5)).unwrap();
    let flow = flow.with_force([-2.6e79, 0.0]).unwrap();
    let flow = flow.with_drag(|_, _| 100.0, |axis, _| [1.4e77, 0.0][axis]);
    let flow = flow.unwrap();
    let (asked, left) = (0.004441199, 0.004441201686859131);
    let end = flow.time() + left;
    assert_eq!((flow.time() + asked, end - flow.time()), (end, left));
    let taken = |dt| flow.clone().step(TimeStep::Fixed(dt));
    assert!(matches!(taken(asked), Err(StepError::Nonfinite { .. })));
    assert!(taken(left).is_ok());

    let (mut run, mut lengths) = (flow.clone(), Vec::new());
    run.run_until(end, TimeStep::Fixed(asked), |_, report| {
        lengths.push(report.dt)
    })
    .unwrap();
    assert_eq!((lengths, run.time()), (vec![left], end));
}

/// The end lies just beyond the longest step that the drag allows, and a landing there is
/// refused both when it cuts the first length and when it stretches the half of it.
#[test]
fn a_refused_landing_leaves_the_other_steps_as_they_are() {
    let domain = Domain::periodic([1024.0; 3]).unwrap();
    let flow = Flow::at_rest(domain, [4, 1024, 4], Viscosity::ZERO).unwrap();
    let flow = flow.with_force([1.0, 0.0, 0.0]).unwrap();
    let flow = flow.with_drag(waking(1024.0, 0.1), |_, _| 0.0).unwrap();
    let limit = flow.step_limit();
    let taken = |dt: f64| flow.clone().step(TimeStep::Fixed(dt)).is_ok();
    let (mut short, mut long) = (0.1 * limit, limit);
    assert!(taken(short) && !taken(long));
    while (long - short) / short > 1e-9 {
        let middle = short.midpoint(long);
        *(if taken(middle) { &mut short } else { &mut long }) = middle;
    }
    let (dt, end) = (short * (1.0 - 2e-7), long * (1.0 + 2e-7));
    for size in [dt, 2.0 * dt].map(|dt| TimeStep::Cfl(dt / limit)) {
        let mut free = flow.clone();
        let step = free.step(size).unwrap();
        assert!((step.dt / dt - 1.0).abs() < 1e-14, "{size:?} {step:?}");
        let (mut run, mut steps) = (flow.clone(), Vec::new());
        run.run_until(end, size, |flow, report| steps.push((*report, bits(flow))))
            .unwrap();
        assert_eq!(steps[0], (step, bits(&free)), "{size:?}");
        assert_eq!((steps.len(), run.time()), (2, end));
    }
}

/// Random flows are as rough as a grid can hold, and still need no cut.
#[test]
fn a_flow_that_nothing_stirs_takes_its_full_steps() {
    for (cells, seed) in [4, 8, 16]
        .into_iter()
        .flat_map(|n| (1..=8).map(move |s| (n, s)))
    {
        let domain = Domain::periodic([1.0; 2]).unwrap();
        let mut flow = Flow::new(domain, [cells; 2], Viscosity::ZERO, noise(seed)).unwrap();
        for _ in 0..10 {
            let limit = flow.step_limit();
            assert_eq!(flow.step(TimeStep::Cfl(1.0)).unwrap().dt, limit);
        }
    }
}

fn driven() -> Flow<2> {
    driven_at(1.0, 1.0)
}

/// The same flow at `scale` times the speed in a box `side` times as large. Powers
/// of two change no digit.
fn driven_at(scale: f64, side: f64) -> Flow<2> {
    let domain = Domain::couette([2.0 * side, side], speed(scale)).unwrap();
    let swirl = |axis: usize, x: [f64; 2]| {
        let [x, y] = x.map(|x| x / side);
        let (sin, cos) = (std::f64::consts::PI * x).sin_cos();
        let [u, v] = [sin * (3.0 * y).cos(), cos * y * (1.0 - y)];
        scale * [u, v][axis]
    };
    let layer = |_, x: [f64; 2]| {
        let inside = (0.25..0.5).contains(&(x[1] / side));
        if inside { 4.0 * scale / side } else { 0.0 }
    };
    Flow::new(domain, [16, 12], viscosity(0.02 * scale * side), swirl)
        .unwrap()
        .with_force([0.7, -0.4].map(|f| f * scale * scale / side))
        .unwrap()
        .with_drag(layer, |axis, _| [0.5, -0.25][axis] * scale)
        .unwrap()
}

/// Powers underflow in the first, as cubes of the speed, and in the second the
/// divergence of an acceleration does. Energies and pressures do not.
#[test]
fn a_flow_keeps_its_digits_at_any_scale() {
    let step = |scale: f64, side: f64| {
        let mut flow = driven_at(scale, side);
        let energy = flow.step(TimeStep::Fixed(1e-3 * side / scale)).unwrap();
        (flow.pressure().unwrap().values().to_vec(), energy.energy)
    };
    let (pressure, energy) = step(1.0, 1.0);
    assert!(energy.dissipated > 0.0 && energy.wall_work != 0.0);
    assert!(energy.force_work != 0.0 && energy.drag_work != 0.0);
    for [scale, side] in [[-400, 0], [-200, 400]].map(|powers| powers.map(|p| 2.0_f64.powi(p))) {
        let scaled = |value: f64| value * scale * scale * (side * side);
        let mut expected = energy;
        expected.before = scaled(energy.before);
        expected.after = scaled(energy.after);
        expected.dissipated = scaled(energy.dissipated);
        expected.wall_work = scaled(energy.wall_work);
        expected.force_work = scaled(energy.force_work);
        expected.drag_work = scaled(energy.drag_work);
        expected.buoyancy_work = scaled(energy.buoyancy_work);
        expected.driven_work = scaled(energy.driven_work);
        let pressure: Vec<_> = pressure.iter().map(|p| p * scale * scale).collect();
        assert_eq!(step(scale, side), (pressure, expected));
    }
}

#[test]
fn ledger_misses_only_the_error_in_time() {
    let limit = driven().step_limit();
    let residuals = [4, 8, 16, 32].map(|share| {
        let step = TimeStep::Fixed(limit / f64::from(share));
        let energy = driven().step(step).unwrap().energy;
        energy.residual()
    });
    let orders: Vec<_> = residuals.windows(2).map(|r| (r[0] / r[1]).log2()).collect();
    assert!(
        orders.iter().all(|p| (3.8..4.2).contains(p)),
        "{residuals:?} {orders:?}"
    );
}

#[test]
fn twins_step_to_the_same_bits_and_a_run_may_be_split() {
    for size in [TimeStep::Fixed(0.007), TimeStep::Cfl(0.6)] {
        let (mut whole, mut split) = (driven(), driven());
        let mut times = Vec::new();
        whole
            .run_until(0.5, size, |_, report| times.push(report.time))
            .unwrap();
        assert!(times.len() > 5);
        for &time in &times {
            split.run_until(time, size, |_, _| {}).unwrap();
        }
        assert_eq!(bits(&whole), bits(&split));
        assert_eq!(whole.time(), 0.5);
    }
}
