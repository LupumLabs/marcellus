//! A carried scalar and its buoyancy, against exact solutions and the sums it must keep.
use std::f64::consts::{PI, TAU};

use navier::flow::{Ends, ScalarError, Wall};
use proptest::{array::uniform, prelude::*};

use super::*;

const INSULATED: fn(usize, Wall) -> Side = |_, _| Side::Insulated;

fn scalar_errors<const D: usize>(flow: &Flow<D>, exact: impl Fn([f64; D]) -> f64) -> Vec<f64> {
    let cells = flow.scalar().unwrap();
    let exact = Cells::sample(cells.layout(), exact).unwrap();
    let pairs = cells.values().iter().zip(exact.values());
    pairs.map(|(c, exact)| c - exact).collect()
}

/// The rate at which diffusion on the grid damps a wave of `waves` periods over
/// `length`, at a diffusivity of one.
fn damping(waves: f64, length: f64, n: usize) -> f64 {
    let h = length / n as f64;
    (2.0 / h * (PI * waves * h / length).sin()).powi(2)
}

/// Layers of a temperature that varies along `x` alone push the fluid along `y`, which
/// carries none of it away: `v = b a (exp(-kappa k² t) - exp(-nu k² t)) / ((nu - kappa)
/// k²)`, on the grid too, with the `k²` of the grid.
#[test]
fn buoyancy_drives_the_shear_that_it_should() {
    let (nu, kappa, push, end) = (0.03, 0.01, 2.0, 1.5);
    let k2 = damping(1.0, 1.0, 16);
    let wave = |x: f64| (TAU * x).cos();
    let run = |steps: u32| {
        let domain = Domain::periodic([1.0, 0.5]).unwrap();
        let mut flow = Flow::at_rest(domain, [16, 4], viscosity(nu))
            .unwrap()
            .with_scalar(kappa, INSULATED, |[x, _]| wave(x))
            .unwrap()
            .with_buoyancy([0.0, push])
            .unwrap();
        let (mut work, start) = (0.0, flow.kinetic_energy());
        let size = TimeStep::Fixed(end / f64::from(steps));
        flow.run_until(end, size, |_, report| {
            work += report.energy.buoyancy_work - report.energy.dissipated;
            assert_eq!(report.energy.force_work, 0.0);
        })
        .unwrap();
        let [warm, moving] = [kappa, nu].map(|rate| (-rate * k2 * end).exp());
        let speed = push * (warm - moving) / ((nu - kappa) * k2);
        let shear = |axis: usize, [x, _]: [f64; 2]| if axis == 1 { speed * wave(x) } else { 0.0 };
        let kept = flow.kinetic_energy() - start - work;
        let warmth = largest(scalar_errors(&flow, |[x, _]| warm * wave(x)));
        [largest(errors(&flow, shear)), warmth, kept.abs()]
    };
    let runs = [40, 80, 160].map(run);
    for (pair, term) in runs
        .windows(2)
        .flat_map(|pair| (0..3).map(move |term| (pair, term)))
    {
        let order = (pair[0][term] / pair[1][term]).log2();
        assert!((2.7..3.3).contains(&order), "{term}: {order} {runs:?}");
    }
}

/// A stream carries a wave of the scalar along at its own speed, up to the dispersion
/// of centred differences.
#[test]
fn a_stream_carries_the_scalar_with_second_order() {
    let run = |n: usize| {
        let stream = |axis: usize, _: [f64; 3]| [1.0, -0.5, 0.25][axis];
        let domain = Domain::periodic([1.0, 1.0, 2.0]).unwrap();
        let wave = |[x, y, z]: [f64; 3]| (TAU * (x + y)).sin() * (PI * z).cos();
        let mut flow = Flow::new(domain, [n, n, n], viscosity(0.1), stream)
            .unwrap()
            .with_scalar(0.0, INSULATED, wave)
            .unwrap();
        flow.run_until(0.5, TimeStep::Cfl(0.2), |_, _| {}).unwrap();
        let back = |[x, y, z]: [f64; 3]| wave([x - 0.5, y + 0.25, z - 0.125]);
        largest(scalar_errors(&flow, back))
    };
    let [coarse, fine] = [12, 24].map(run);
    let order = (coarse / fine).log2();
    assert!((1.8..2.2).contains(&order), "{order}");
}

/// Warm above cold stays at rest: pressure holds the layers, and what conducts through
/// them does not change.
#[test]
fn layers_of_a_scalar_rest_on_their_pressure() {
    let domain = Domain::couette([1.0, 2.0], speed(0.0)).unwrap();
    let plates = |_, wall| Side::Held(if wall == Wall::Lower { -1.0 } else { 3.0 });
    let mut flow = Flow::at_rest(domain, [4, 16], viscosity(0.1))
        .unwrap()
        .with_scalar(0.2, plates, |[_, y]| 2.0 * y - 1.0)
        .unwrap()
        .with_buoyancy([0.0, 5.0])
        .unwrap();
    flow.run_until(2.0, TimeStep::Cfl(1.0), |_, report| {
        let ledger = report.scalar.unwrap();
        assert!(ledger.residual().abs() < 1e-14 && ledger.inflow.abs() < 1e-14);
    })
    .unwrap();
    assert!(largest(values(&flow)) < 1e-14);
    // The integral of `5 (2 y - 1)`, by the trapezoidal rule, which is exact here.
    let pressure = flow.pressure().unwrap();
    let layout = *pressure.layout();
    let exact = Cells::sample(&layout, |[_, y]| 5.0 * (y * y - y)).unwrap();
    let mean = exact.values().iter().sum::<f64>() / exact.values().len() as f64;
    let off = pressure.values().iter().zip(exact.values());
    assert!(largest(off.map(|(p, exact)| p - (exact - mean))) < 1e-12);
    for (wall, flux) in [(Wall::Lower, -0.4), (Wall::Upper, 0.4)] {
        assert!((flow.scalar_flux(1, wall).unwrap() - flux).abs() < 1e-13);
    }
    assert!((flow.nusselt(1).unwrap() - 1.0).abs() < 1e-13);
    assert_eq!(
        (flow.nusselt(0), flow.scalar_flux(0, Wall::Lower)),
        (None, None)
    );
}

prop_compose! {
    /// A box with walls that slide, hold and insulate, a force, a scalar and buoyancy.
    fn heated()(
        cells in uniform(3_usize..10),
        lengths in uniform(0.3_f64..3.0),
        walls: [bool; 3],
        held in uniform(uniform(prop_oneof![Just(None), (-2.0_f64..2.0).prop_map(Some)])),
        [nu, kappa] in uniform(prop_oneof![Just(0.0), 1e-3_f64..1.0]),
        [force, push] in uniform(uniform::<_, 3>(-3.0_f64..3.0)),
        slides in uniform(uniform::<_, 3>(-1.0_f64..1.0)),
        seed: u64,
    ) -> Flow<3> {
        let ends = [0, 1, 2].map(|across| {
            let [lower, upper] = slides.map(|mut slide: [f64; 3]| {
                slide[across] = 0.0;
                slide
            });
            if walls[across] { Ends::Walls { lower, upper } } else { Ends::Periodic }
        });
        let held: [[Option<f64>; 2]; 3] = held;
        let side = |axis: usize, wall| {
            held[axis][usize::from(wall == Wall::Upper)].map_or(Side::Insulated, Side::Held)
        };
        let mut start = noise(!seed);
        Flow::new(Domain::new(lengths, ends).unwrap(), cells, viscosity(nu), noise(seed))
            .unwrap()
            .with_scalar(kappa, side, |x| 1.0 + start(0, x))
            .unwrap()
            .with_buoyancy(push)
            .unwrap()
            .with_force(force)
            .unwrap()
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(96))]

    /// Whatever the flow does, the integral changes by what the walls pass in alone.
    #[test]
    fn the_integral_changes_by_what_the_walls_pass_in(
        mut flow in heated(),
        sizes in proptest::collection::vec(0.05_f64..=1.0, 1..6),
    ) {
        let integral = |flow: &Flow<3>| {
            let cells = flow.scalar().unwrap();
            cells.values().iter().sum::<f64>() * cells.layout().cell_volume()
        };
        let volume: f64 = flow.domain().lengths().iter().product();
        for size in sizes {
            let before = integral(&flow);
            let report = flow.step(TimeStep::Cfl(size)).unwrap();
            let ledger = report.scalar.unwrap();
            let most = largest(flow.scalar().unwrap().values().iter().copied()) + 5.0;
            let unit = f64::EPSILON * volume * most;
            prop_assert!((ledger.before - before).abs() <= 16.0 * unit);
            prop_assert!((ledger.after - integral(&flow)).abs() <= 16.0 * unit);
            prop_assert!(ledger.residual().abs() <= 64.0 * unit, "{ledger:?} {unit:e}");
        }
    }

    /// In a closed box neither diffusion nor the flow can add to the sum of the squares,
    /// but for the error in time, and at the limit of the step the two together stay
    /// stable.
    #[test]
    fn a_closed_box_makes_no_contrast(
        flow in heated(),
        kappa in prop_oneof![Just(0.0), 1e-3_f64..3.0],
        size in 0.05_f64..=1.0,
    ) {
        let carried = flow.scalar().unwrap().clone();
        let mut cells = carried.values().iter();
        let mut flow = flow
            .with_scalar(kappa, INSULATED, |_| *cells.next().unwrap())
            .unwrap()
            .with_buoyancy([1.0, -2.0, 0.5])
            .unwrap();
        let squares = |flow: &Flow<3>| {
            flow.scalar().unwrap().values().iter().map(|c| c * c).sum::<f64>()
        };
        for _ in 0..40 {
            let before = squares(&flow);
            flow.step(TimeStep::Cfl(size)).unwrap();
            let gain = squares(&flow) / before - 1.0;
            prop_assert!(gain < 1e-2 * size.powi(4) + 1e-13, "{gain}");
        }
    }
}

#[test]
fn a_scalar_with_bad_numbers_or_buoyancy_without_one_is_refused() {
    let flow = || {
        let domain = Domain::cavity([1.0; 2], speed(0.0)).unwrap();
        Flow::at_rest(domain, [4, 4], viscosity(0.1)).unwrap()
    };
    let refused = |flow: Result<Flow<2>, FlowError>| flow.unwrap_err().to_string();
    for bad in [-1.0, f64::INFINITY, f64::NAN] {
        let message = format!("a diffusivity must be finite and not negative, not {bad}");
        let refusal = flow().with_scalar(bad, |_, _| panic!("asked"), |_| panic!("asked"));
        assert_eq!(refused(refusal), message);
    }
    for bad in [f64::NEG_INFINITY, f64::NAN] {
        let held = |axis, _| {
            if axis == 1 {
                Side::Held(bad)
            } else {
                Side::Insulated
            }
        };
        assert!(matches!(
            flow()
                .with_scalar(0.1, held, |_| panic!("asked"))
                .unwrap_err(),
            FlowError::Scalar(ScalarError::Held { axis: 1, .. })
        ));
        let message = format!("the initial scalar is {bad} in some cell or in all together");
        let start = |[x, _]: [f64; 2]| if x > 0.5 { bad } else { 1.0 };
        assert_eq!(refused(flow().with_scalar(0.1, INSULATED, start)), message);
        let message = format!("the buoyancy along axis 1 is {bad} per unit of the scalar");
        let warm = flow().with_scalar(0.1, INSULATED, |_| 0.0).unwrap();
        assert_eq!(refused(warm.with_buoyancy([0.0, bad])), message);
    }
    // The unit square has a finite integral even when the unscaled sum overflows.
    assert!(flow().with_scalar(0.1, INSULATED, |_| f64::MAX).is_ok());
    let larger = Flow::at_rest(
        Domain::periodic([2.0, 1.0]).unwrap(),
        [4; 2],
        viscosity(0.1),
    )
    .unwrap();
    assert!(matches!(larger.with_scalar(0.1, INSULATED, |_| f64::MAX),
        Err(FlowError::InitialScalar(x)) if x == f64::INFINITY));
    let still = flow();
    assert_eq!((still.diffusivity(), still.buoyancy()), (None, None));
    let none = "the flow carries no scalar";
    assert_eq!(refused(flow().with_buoyancy([0.0, 1.0])), none);

    let still = flow();
    assert!(still.scalar().is_none() && still.nusselt(1).is_none());
    assert_eq!(still.scalar_flux(1, Wall::Lower), None);
    let warm = still.with_scalar(0.1, INSULATED, |_| 0.0).unwrap();
    assert_eq!(
        (warm.nusselt(2), warm.scalar_flux(2, Wall::Upper)),
        (None, None)
    );
    // Nothing is conducted between equal walls, nor to an insulated one.
    for upper in [Side::Held(1.0), Side::Insulated] {
        let sides = move |_, wall| {
            if wall == Wall::Lower {
                Side::Held(1.0)
            } else {
                upper
            }
        };
        let flow = flow().with_scalar(0.1, sides, |_| 0.0).unwrap();
        assert_eq!(flow.nusselt(1), None);
        assert!(flow.scalar_flux(1, Wall::Lower).unwrap() > 0.0);
    }
    // Nor by a scalar that does not diffuse.
    let sides = |_, wall| Side::Held(if wall == Wall::Lower { 1.0 } else { 0.0 });
    let flow = flow().with_scalar(0.0, sides, |_| 0.0).unwrap();
    assert_eq!(flow.nusselt(1), None);
    assert_eq!(flow.scalar_flux(1, Wall::Lower), Some(0.0));
}

/// The velocity stays in range here and the scalar does not.
#[test]
fn a_scalar_that_overflows_changes_nothing() {
    let domain = Domain::couette([1.0, 1.0], speed(0.0)).unwrap();
    let held = |_, _| Side::Held(1.7e308);
    let mut flow = Flow::new(domain, [4, 4], viscosity(0.1), noise(1))
        .unwrap()
        .with_scalar(1.0, held, |_| 0.0)
        .unwrap();
    let before = (bits(&flow), flow.scalar_flux(1, Wall::Lower));
    let (time, dt) = (0.0, flow.step_limit());
    let error = flow.step(TimeStep::Cfl(1.0)).unwrap_err();
    assert_eq!(error, StepError::Nonfinite { time, dt });
    let message = "gave a velocity, an energy or a scalar that is not finite";
    assert!(error.to_string().ends_with(message), "{error}");
    assert_eq!((bits(&flow), flow.scalar_flux(1, Wall::Lower)), before);
}

/// The buoyancy alone overflows, and none of the scalar times that would not be zero.
#[test]
fn the_highest_buoyancy_still_limits_the_step() {
    let warm = |by: f64| {
        let domain = Domain::periodic([1.0; 2]).unwrap();
        let flow = Flow::new(domain, [4, 4], viscosity(1.0), noise(1)).unwrap();
        let flow = flow.with_scalar(0.0, INSULATED, |_| by).unwrap();
        (
            flow.step_limit(),
            flow.with_buoyancy([f64::MAX; 2]).unwrap(),
        )
    };
    let (limit, mut flow) = warm(0.0);
    assert_eq!(flow.step_limit(), limit);
    let refused = flow.step(TimeStep::Fixed(1.0)).unwrap_err();
    assert_eq!(refused, StepError::Unstable { dt: 1.0, limit });
    flow.step(TimeStep::Cfl(1.0)).unwrap();

    // `sqrt(10 G / 3)` with `G` the norm of the buoyancy, which overflows, over 1 / 8.
    let (_, mut flow) = warm(1.0);
    let rate = (80.0 / 3.0 * 2.0_f64.sqrt()).sqrt() * f64::MAX.sqrt();
    let limit = flow.step_limit();
    assert!((limit * rate - 1.0).abs() < 1e-12, "{limit:e}");
    let refused = flow.step(TimeStep::Fixed(1.0)).unwrap_err();
    assert_eq!(refused, StepError::Unstable { dt: 1.0, limit });
    flow.step(TimeStep::Fixed(1e-300)).unwrap();
}

/// Their product is an acceleration that f64 cannot hold, or only once it is taken.
#[test]
fn the_step_limit_foresees_a_push_by_factors_of_any_size() {
    let h = 1e-30;
    for (buoyancy, scalar) in [(1e-170, 1e-160), (1e-160, 1e-170), (1e200, 1e-200)] {
        let domain = Domain::periodic([4.0 * h; 2]).unwrap();
        let flow = Flow::at_rest(domain, [4, 4], viscosity(0.0)).unwrap();
        let flow = flow.with_scalar(0.0, INSULATED, |_| scalar).unwrap();
        let mut flow = flow.with_buoyancy([buoyancy, 0.0]).unwrap();
        // `sqrt(10 G / 3)` with `G = 2 b c / h`, by logarithms.
        let square = (20.0_f64 / 3.0).log10() + buoyancy.log10() + scalar.log10() - h.log10();
        let limit = flow.step_limit();
        assert!((limit.log10() + 0.5 * square).abs() < 1e-12, "{limit:e}");
        let dt = 2.0 * limit;
        let refused = flow.step(TimeStep::Fixed(dt)).unwrap_err();
        assert_eq!(refused, StepError::Unstable { dt, limit });
    }
}

/// What is the same everywhere pushes nothing across a periodic box, and is held by a
/// linear pressure between walls. Either way it hides nothing of the rest.
#[test]
fn a_scalar_raised_everywhere_hides_no_pressure() {
    let weak = |axis: usize, x: [f64; 2]| if axis == 0 && x[0] == 0.0 { 1.0 } else { 0.0 };
    let still = |ends| {
        let flow = Flow::at_rest(
            Domain::new([4.0; 2], ends).unwrap(),
            [4; 2],
            Viscosity::ZERO,
        );
        let flow = flow.unwrap().with_drag(weak, |_, _| 1e-18).unwrap();
        flow.with_force([0.0; 2]).unwrap()
    };
    let walls = Ends::Walls {
        lower: [0.0; 2],
        upper: [0.0; 2],
    };
    let pressure = |flow: Flow<2>| flow.pressure().unwrap().values().to_vec();
    let carrying = |flow: Flow<2>, raise: f64, size: f64| {
        // Whole multiples of `size`, so that raising them rounds nothing.
        let initial = move |[x, y]: [f64; 2]| raise + size * ((x + 2.0 * y) % 3.0).floor();
        let flow = flow.with_scalar(0.0, INSULATED, initial).unwrap();
        flow.with_buoyancy([1.0, 2.0]).unwrap()
    };

    let periodic = || still([Ends::Periodic; 2]);
    let alone = pressure(periodic());
    assert!(largest(alone.iter().copied()) > 3e-19);
    assert_eq!(pressure(carrying(periodic(), 1.0, 0.0)), alone);
    // Nor do two of them, of which one buries the other.
    let forced = carrying(periodic(), 1.0, 0.0).with_force([1e20, 0.0]);
    assert_eq!(pressure(forced.unwrap()), alone);
    let raised = |raise| pressure(carrying(periodic(), raise, 2.0_f64.powi(-20)));
    assert_eq!(raised(300.0), raised(0.0));

    // A stream of its own, which balances itself, beside small values around zero.
    let beside = |stream: f64| {
        let initial = move |[x, y]: [f64; 2]| match y < 1.0 {
            true => stream,
            false => [0.0, 1.0, 0.0, -1.0][x as usize],
        };
        let flow = Flow::at_rest(Domain::periodic([4.0; 2]).unwrap(), [4; 2], Viscosity::ZERO);
        let flow = flow.unwrap().with_scalar(0.0, INSULATED, initial).unwrap();
        pressure(flow.with_buoyancy([1.0, 0.0]).unwrap())
    };
    let calm = beside(0.0);
    assert!(largest(calm.iter().copied()) > 0.1);
    for stream in [1e20, -1e20] {
        let pairs = beside(stream).into_iter().zip(&calm);
        let apart = pairs.map(|(p, calm)| p - calm);
        assert!(largest(apart) < 1e-14, "{stream}");
    }

    let layered = || still([Ends::Periodic, walls]);
    let pushed = layered().with_force([0.0, 2.0 * 300.0]).unwrap();
    assert_eq!(pressure(carrying(layered(), 300.0, 0.0)), pressure(pushed));
}

/// Nothing passes from a wall into fluid in which nothing diffuses.
#[test]
fn walls_that_pass_nothing_on_do_not_limit_the_step() {
    let run = |diffusivity: f64| {
        let domain = Domain::cavity([1.0; 2], speed(0.0)).unwrap();
        let flow = Flow::at_rest(domain, [8, 8], viscosity(1.0)).unwrap();
        let flow = flow.with_scalar(diffusivity, |_, _| Side::Held(1e6), |_| 0.0);
        let mut flow = flow.unwrap().with_buoyancy([0.0, 1.0]).unwrap();
        let limit = flow.step_limit();
        flow.step(TimeStep::Cfl(1.0)).unwrap();
        (
            limit,
            largest(flow.scalar().unwrap().values().iter().copied()),
        )
    };
    let ((free, cold), (pushed, warm)) = (run(0.0), run(1.0));
    assert!((free * 4.0 * 128.0 / 2.5127 - 1.0).abs() < 1e-12, "{free}");
    assert!(pushed < 0.5 * free, "{pushed} {free}");
    assert!(cold == 0.0 && warm > 0.0, "{cold} {warm}");

    let domain = Domain::cavity([1.0; 2], speed(0.0)).unwrap();
    let flow = Flow::at_rest(domain, [8, 8], viscosity(1.0)).unwrap();
    let flow = flow.with_scalar(0.0, |_, _| Side::Held(1e307), |_| 0.0);
    let mut flow = flow.unwrap();
    assert_eq!(flow.scalar_flux(1, Wall::Lower), Some(0.0));
    let ledger = flow.step(TimeStep::Cfl(1.0)).unwrap().scalar.unwrap();
    assert_eq!(ledger.residual(), 0.0, "{ledger:?}");
}

/// Still fluid at the neutral value beside a warm wall: buoyancy pushes nothing yet, but
/// it does as soon as the wall has warmed the first cells, within the same step.
#[test]
fn the_step_limit_counts_the_values_that_the_walls_hold() {
    let warm = |axis, wall| match (axis, wall) {
        (0, Wall::Lower) => Side::Held(-2.0),
        (0, Wall::Upper) => Side::Held(1.0),
        _ => Side::Insulated,
    };
    let domain = Domain::cavity([1.0; 2], speed(0.0)).unwrap();
    let mut flow = Flow::at_rest(domain, [10, 10], viscosity(1e-6))
        .unwrap()
        .with_scalar(1e-6, warm, |_| 0.0)
        .unwrap()
        .with_buoyancy([0.0, 3.0])
        .unwrap();
    // A push of 3 for each of the 2 units, along both axes, over a spacing of a tenth.
    let (braked, pushed) = (
        4e-6 * 200.0 / 2.5127,
        (10.0 * 2.0 * 3.0 * 2.0 * 10.0 / 3.0_f64).sqrt(),
    );
    let limit = 1.0 / f64::hypot(braked, pushed);
    assert!(
        (flow.step_limit() / limit - 1.0).abs() < 1e-12,
        "{}",
        flow.step_limit()
    );
    // The warm layer is a thousandth of a cell thick after a second, and rises slowly.
    flow.run_until(1.0, TimeStep::Cfl(1.0), |_, _| {}).unwrap();
    assert!(largest(values(&flow)) < 1e-3, "{}", largest(values(&flow)));
}

/// The drag stirs the fine axis within the step, which is refused after the scalar has
/// taken stages of its own.
#[test]
fn a_step_that_is_cut_leaves_no_trace_in_the_scalar() {
    let domain = Domain::periodic([512.0; 2]).unwrap();
    let start = |axis: usize, _: [f64; 2]| [1.0, 0.0][axis];
    let rate =
        |axis: usize, [x, y]: [f64; 2]| [0.02 * (1.0 + (TAU * (x + y) / 512.0).cos()), 0.0][axis];
    let flow = Flow::new(domain, [4, 512], Viscosity::ZERO, start)
        .unwrap()
        .with_drag(rate, |_, _| 0.0)
        .unwrap()
        .with_scalar(0.0, INSULATED, |[x, y]| (x / 128.0).floor() + y % 4.0)
        .unwrap()
        .with_buoyancy([1e-6, 0.0])
        .unwrap();
    let (time, dt) = (0.0, flow.step_limit());
    let [mut refused, mut cut] = [flow.clone(), flow.clone()];
    let error = refused.step(TimeStep::Fixed(dt)).unwrap_err();
    assert_eq!(error, StepError::Abrupt { time, dt });
    assert_eq!(bits(&refused), bits(&flow));

    let taken = cut.step(TimeStep::Cfl(1.0)).unwrap().dt;
    assert!(taken < dt);
    let mut fresh = flow;
    for flow in [&mut refused, &mut fresh] {
        flow.step(TimeStep::Fixed(taken)).unwrap();
        assert_eq!(bits(flow), bits(&cut));
    }
}

/// A force that balances the buoyancy of a scalar that is the same everywhere leaves a
/// drag towards a moving frame to act alone.
#[test]
fn a_balanced_push_hides_no_other_acceleration() {
    let dragged = || {
        let domain = Domain::periodic([4e20; 2]).unwrap();
        let flow = Flow::at_rest(domain, [4; 2], Viscosity::ZERO).unwrap();
        let moving = |axis, _| if axis == 0 { 1.0 } else { 0.0 };
        flow.with_drag(|_, _| 1.0, moving).unwrap()
    };
    let mut alone = dragged();
    let balanced = dragged().with_scalar(0.0, INSULATED, |_| 1.0).unwrap();
    let balanced = balanced.with_buoyancy([1e20, 0.0]).unwrap();
    let mut balanced = balanced.with_force([-1e20, 0.0]).unwrap();
    for _ in 0..2 {
        let [both, one] =
            [&mut balanced, &mut alone].map(|flow| flow.step(TimeStep::Fixed(0.1)).unwrap().energy);
        assert_eq!(values(&balanced), values(&alone));
        // Beside the opposite works of the two the digits of the drag's would be lost.
        assert!(both.force_work.abs() > 1e18 * both.drag_work);
        assert_eq!(both.residual(), one.residual());
    }
    let reached = largest(
        alone
            .velocity()
            .faces()
            .rows()
            .flat_map(|(_, row)| row)
            .copied(),
    );
    assert!(
        (reached - (1.0 - (-0.2_f64).exp())).abs() < 1e-5,
        "{reached}"
    );
}

/// A force takes away all of a uniform push, or all but a small part. The fluid slides in
/// sheets, along which the scalar does not change, so nothing else rounds differently.
#[test]
fn the_residual_does_not_show_pushes_that_balance() {
    const LIFT: f64 = (1_u128 << 100) as f64;
    const UNIT: f64 = (1_u64 << 60) as f64;
    let speeds = |shift: f64| [1.0, 5.0, -6.0, 0.0].map(|u| u + shift);
    // Of the lift the scalar makes `UNIT` for each unit, and the levels are exact.
    for (levels, left, shift) in [
        ([0.0; 4], 0.0, 0.0),
        ([0.0; 4], 0.0, 0.3),
        ([0.0; 4], UNIT, 0.3),
        ([0.0, 1.0, 2.0, 3.0], 0.0, 0.0),
        ([3.0, 0.0, 1.0, 5.0], -UNIT, 0.3),
    ] {
        let pushed = |raised: f64, force: f64| {
            let domain = Domain::periodic([4.0; 2]).unwrap();
            let sheet = |axis, [_, y]: [f64; 2]| match axis {
                0 => speeds(shift)[y as usize],
                _ => 0.0,
            };
            let flow = Flow::new(domain, [4; 2], Viscosity::ZERO, sheet).unwrap();
            let level = |[_, y]: [f64; 2]| raised + levels[y as usize];
            let flow = flow.with_scalar(0.0, INSULATED, level).unwrap();
            let flow = flow.with_buoyancy([UNIT, 0.0]).unwrap();
            flow.with_force([force, 0.0]).unwrap()
        };
        let mut balanced = pushed(LIFT / UNIT, left - LIFT);
        let mut alone = pushed(0.0, left);
        for _ in 0..3 {
            let size = TimeStep::Fixed(1.0 / (1024.0 * UNIT));
            let [both, one] =
                [&mut balanced, &mut alone].map(|flow| flow.step(size).unwrap().energy);
            assert_eq!(values(&balanced), values(&alone));
            assert_eq!(both.residual(), one.residual(), "{both:?} {one:?}");
            assert!(one.residual().abs() < 1e-13 * one.after, "{one:?}");
            if levels == [0.0; 4] && left == 0.0 {
                assert_eq!(both.force_work, -both.buoyancy_work);
            }
        }
    }
}

/// What balances the force is not the same in all cells, or not at all faces, but at each
/// face along axis 0. That must not hide the slow push along axis 1.
#[test]
fn pushes_that_balance_at_each_face_hide_no_other_work() {
    const H: f64 = 1e20;
    let stream = || {
        let domain = Domain::periodic([4.0 * H; 2]).unwrap();
        Flow::new(domain, [4; 2], Viscosity::ZERO, |_, _| 1.0).unwrap()
    };
    let stripes = |[x, _]: [f64; 2]| if x / H % 2.0 < 1.0 { 0.0 } else { 2.0 };
    let lifted = stream().with_scalar(0.0, INSULATED, stripes).unwrap();
    let lifted = lifted.with_buoyancy([1e20, 0.0]).unwrap();
    let dragged = stream().with_drag(|axis, _| if axis == 0 { 1.0 } else { 0.0 }, |_, _| 1e20);
    let mut alone = stream().with_force([0.0, 1.0]).unwrap();
    let size = TimeStep::Fixed(0.125);
    let expected = alone.step(size).unwrap().energy;
    assert!((expected.driven_work / (17.0 / 8.0 * H * H) - 1.0).abs() < 1e-14);
    for mut flow in [lifted, dragged.unwrap()].map(|flow| flow.with_force([-1e20, 1.0]).unwrap()) {
        let energy = flow.step(size).unwrap().energy;
        assert_eq!(values(&flow), values(&alone));
        // One takes the work of the push from a sum over the grid, the other face by face.
        let off = [
            energy.driven_work - expected.driven_work,
            energy.residual() - expected.residual(),
        ];
        assert!(largest(off) < 1e-14 * expected.driven_work, "{off:?}");
        assert!(energy.force_work < -1e18 * energy.driven_work);
    }
}

/// The lift grows across its own direction, so no pressure balances any of it.
#[test]
fn a_lift_that_no_pressure_balances_leaves_the_rest_of_the_pressure() {
    let dragged = || {
        let flow = Flow::at_rest(Domain::periodic([4.0; 2]).unwrap(), [4; 2], Viscosity::ZERO);
        let some = |axis, [x, y]: [f64; 2]| {
            if axis == 0 && x == 0.0 && y > 1.0 {
                1.0
            } else {
                0.0
            }
        };
        flow.unwrap().with_drag(some, |_, _| 1e-18).unwrap()
    };
    let lifted = dragged().with_scalar(0.0, INSULATED, |[_, y]| y).unwrap();
    let lifted = lifted.with_buoyancy([1.0, 0.0]).unwrap();
    let [expected, pressure] = [dragged(), lifted].map(|flow| flow.pressure().unwrap());
    assert!(largest(expected.values().iter().copied()) > 1e-19);
    let pairs = pressure.values().iter().zip(expected.values());
    assert!(largest(pairs.map(|(p, expected)| p - expected)) < 1e-33);
}

/// The two cancel at each face along axis 0, though no part of either is uniform.
#[test]
fn a_lift_and_a_drag_that_cancel_leave_the_rest_of_the_pressure() {
    let dragged = |along: f64| {
        let flow = Flow::at_rest(Domain::periodic([4.0; 2]).unwrap(), [4; 2], Viscosity::ZERO);
        let targets = move |axis, [x, y]: [f64; 2]| {
            if axis == 0 {
                [0.0, -along, 0.0, along][x as usize]
            } else {
                [0.0, 1.0, 0.0, -1.0][y as usize]
            }
        };
        flow.unwrap().with_drag(|_, _| 1.0, targets).unwrap()
    };
    let columns = |[x, _]: [f64; 2]| if x < 2.0 { 1.0 } else { -1.0 };
    let lifted = dragged(1e20).with_scalar(0.0, INSULATED, columns).unwrap();
    let lifted = lifted.with_buoyancy([1e20, 0.0]).unwrap();
    let steps = [-0.5, 0.5, 0.5, -0.5].into_iter().cycle();
    for flow in [dragged(0.0), lifted] {
        let pressure = flow.pressure().unwrap();
        let off = pressure.values().iter().zip(steps.clone());
        assert!(largest(off.map(|(p, step)| p - step)) < 1e-15);
    }
}

/// The first drag cancels the lift where the second one, far weaker, holds a face.
#[test]
fn a_weak_drag_keeps_its_pressure_where_a_strong_one_cancels_a_lift() {
    let weak = |axis: usize, [x, y]: [f64; 2]| {
        let held = axis == 0 && x == 1.0 && y < 1.0;
        if held { 1.0 } else { 0.0 }
    };
    let still = || Flow::at_rest(Domain::periodic([4.0; 2]).unwrap(), [4; 2], Viscosity::ZERO);
    let alone = still().unwrap().with_drag(weak, |_, _| 1.0).unwrap();
    let columns = |[x, _]: [f64; 2]| if x < 2.0 { 1.0 } else { -1.0 };
    let lifted = still()
        .unwrap()
        .with_scalar(0.0, INSULATED, columns)
        .unwrap();
    let lifted = lifted.with_buoyancy([1e20, 0.0]).unwrap();
    let against = |axis, [x, _]: [f64; 2]| {
        if axis == 0 {
            [0.0, -1e20, 0.0, 1e20][x as usize]
        } else {
            0.0
        }
    };
    let both = lifted.with_drag(|_, _| 1.0, against).unwrap();
    let both = both.with_drag(weak, |_, _| 1.0).unwrap();
    let [expected, pressure] = [alone, both].map(|flow| flow.pressure().unwrap());
    assert!(largest(expected.values().iter().copied()) > 0.1);
    let pairs = pressure.values().iter().zip(expected.values());
    assert!(largest(pairs.map(|(p, expected)| p - expected)) < 1e-15);
}

/// A number in `[-1, 1)` for each place, with all the digits of `f64`.
fn rough(seed: u64, axis: usize, [x, y]: [usize; 2]) -> f64 {
    noise::<2>(seed.wrapping_add((axis * 64 + x * 8 + y) as u64))(0, [0.0; 2])
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(512))]

    /// A force, a lift and two drags, each up to 1e30 times stronger than a last drag and
    /// with one against it. The drags come in any order.
    #[test]
    fn pushes_that_cancel_leave_the_pressure_of_the_weakest(
        walls in uniform(any::<bool>()),
        [weak, drag, scalar] in uniform(any::<u64>()),
        [force, buoyancy, rates] in uniform(uniform::<_, 2>(-1.0_f64..1.0)),
        (sizes, raise) in (uniform::<_, 4>(0..=100), 0..100),
        order in Just([0_usize, 1, 2, 3, 4, 5, 6]).prop_shuffle(),
    ) {
        let sizes = sizes.map(|size| 2.0_f64.powi(size));
        let at_rest = Ends::Walls { lower: [0.0; 2], upper: [0.0; 2] };
        let domain = Domain::new([4.0, 5.0], walls.map(|wall| match wall {
            true => at_rest,
            false => Ends::Periodic,
        })).unwrap();
        let cell = |x: [f64; 2]| x.map(|x| x as usize);
        // Whole parts of 2⁻²⁰, so that their means are exact.
        let steps = |x: f64| (x * 2.0_f64.powi(20)).round() / 2.0_f64.powi(20);
        let value = |x: [f64; 2]| f64::from(raise) + steps(rough(scalar, 0, cell(x)));
        let (force, buoyancy) = (force.map(|f| f * sizes[0]), buoyancy.map(|b| b * sizes[1]));
        let mean = |axis: usize, x: [f64; 2]| {
            let mut before = x;
            before[axis] = (x[axis] - 0.5).rem_euclid([4.0, 5.0][axis]);
            0.5 * (value(before) + value(x))
        };
        // The rate of each drag, and the velocity towards which it pulls.
        let pull = |part: usize, axis: usize, x: [f64; 2]| match part {
            0 => (1.0, rough(weak, axis, cell(x))),
            1 => (1.0, -force[axis]),
            2 if buoyancy[axis] == 0.0 => (1.0, 0.0),
            2 => (buoyancy[axis].abs(), -buoyancy[axis].signum() * mean(axis, x)),
            _ => {
                let (pair, sign) = ((part - 3) / 2, [1.0, -1.0][part % 2]);
                let rate = (1.0 + rates[pair].abs()) * sizes[2 + pair];
                (rate, sign * rough(drag ^ pair as u64, axis, cell(x)))
            }
        };
        let with = |flow: Flow<2>, part| {
            flow.with_drag(|axis, x| pull(part, axis, x).0, |axis, x| pull(part, axis, x).1)
        };
        let still = || Flow::at_rest(domain, [4, 5], Viscosity::ZERO).unwrap();
        let alone = with(still(), 0).unwrap();
        let mut all = still().with_scalar(0.0, INSULATED, value).unwrap();
        for part in order {
            all = with(all, part).unwrap();
        }
        let all = all.with_buoyancy(buoyancy).unwrap().with_force(force).unwrap();
        let [expected, pressure] = [alone, all].map(|flow| flow.pressure().unwrap());
        let pairs = pressure.values().iter().zip(expected.values());
        let off = largest(pairs.map(|(p, expected)| p - expected));
        prop_assert!(off < 1e-13, "{off:e}");
    }
}

/// Every face has a mean of one, but `b / 4` and `3 b / 4` have no sum in `f64`.
#[test]
fn a_lift_that_a_force_holds_between_walls_has_no_pressure() {
    let domain = Domain::cavity([4.0; 2], speed(0.0)).unwrap();
    let flow = Flow::at_rest(domain, [4; 2], Viscosity::ZERO).unwrap();
    let columns = |[x, _]: [f64; 2]| if x % 2.0 < 1.0 { 0.25 } else { 1.75 };
    let flow = flow.with_scalar(0.0, INSULATED, columns).unwrap();
    let push = 2.0_f64.powi(54) + 4.0;
    let flow = flow.with_buoyancy([push, 0.0]).unwrap();
    let flow = flow.with_force([-push, 0.0]).unwrap();
    assert_eq!(flow.pressure().unwrap().values(), [0.0; 16]);
}

/// The two add up to a swirl, which no pressure balances. Alone each has a strong one.
#[test]
fn drags_that_add_up_to_a_swirl_leave_the_rest_of_the_pressure() {
    let huge = 2.0_f64.powi(66);
    let swirl = |axis, x: [f64; 2]| match (axis, x.map(|x| x as usize)) {
        (0, [1, 0]) | (1, [1, 1]) => huge,
        (0, [1, 1]) | (1, [0, 1]) => -huge,
        _ => 0.0,
    };
    let along = |axis| if axis == 1 { huge } else { 0.0 };
    let domain = Domain::cavity([4.0; 2], speed(0.0)).unwrap();
    let flow = Flow::at_rest(domain, [4; 2], Viscosity::ZERO).unwrap();
    let flow = flow
        .with_drag(|_, _| 1.0, |axis, x| swirl(axis, x) + along(axis))
        .unwrap();
    let flow = flow.with_drag(|_, _| 1.0, |axis, _| -along(axis)).unwrap();
    let flow = flow.with_force([1.0, 0.0]).unwrap();
    let expected = Cells::sample(flow.velocity().layout(), |[x, _]| x - 2.0).unwrap();
    let pressure = flow.pressure().unwrap();
    let pairs = pressure.values().iter().zip(expected.values());
    assert!(largest(pairs.map(|(p, expected)| p - expected)) < 1e-15);
}

/// One drag per face, or one for all of them.
#[test]
fn many_small_drags_have_the_pressure_of_one() {
    let start = || {
        let wave = |axis: usize, x: [f64; 2]| (x[1 - axis] + axis as f64).sin();
        Flow::new(
            Domain::periodic([TAU; 2]).unwrap(),
            [16; 2],
            viscosity(0.1),
            wave,
        )
        .unwrap()
    };
    let target = |axis: usize, x: [f64; 2]| x[0] * x[1] - axis as f64;
    let one = start().with_drag(|_, _| 2.0, target).unwrap();
    let mut many = start();
    for face in 0..2 * 16 * 16 {
        let mut faces = 0..;
        let rate = |_, _| if faces.next() == Some(face) { 2.0 } else { 0.0 };
        many = many.with_drag(rate, target).unwrap();
    }
    assert_eq!(
        many.pressure().unwrap().values(),
        one.pressure().unwrap().values()
    );
}

/// No cell has the mean of its neighbours, but every face does, and there the force along
/// axis 1 cancels the lift.
#[test]
fn a_lift_that_is_uniform_at_the_faces_leaves_the_rest_of_the_pressure() {
    let domain = Domain::cavity([4.0; 2], speed(0.0)).unwrap();
    let flow = Flow::at_rest(domain, [4; 2], Viscosity::ZERO).unwrap();
    let rows = |[_, y]: [f64; 2]| if y % 2.0 < 1.0 { 0.0 } else { 2.0 };
    let flow = flow.with_scalar(0.0, INSULATED, rows).unwrap();
    let huge = 2.0_f64.powi(66);
    let flow = flow.with_buoyancy([0.0, huge]).unwrap();
    let flow = flow.with_force([1.0, -huge]).unwrap();
    let expected = Cells::sample(flow.velocity().layout(), |[x, _]| x - 2.0).unwrap();
    assert_eq!(flow.pressure().unwrap().values(), expected.values());
}

/// Every face that moves is free of both, or keeps the same of each: with the force along
/// axis 1 nothing is left but the unit force along axis 0.
#[test]
fn a_lift_and_a_drag_that_cancel_between_walls_leave_the_rest_of_the_pressure() {
    let huge = 2.0_f64.powi(66);
    let lift = |y: f64| y * huge;
    let cases: [(f64, &dyn Fn(f64) -> f64); 2] = [
        (0.0, &|y| -lift(y)),
        (-4.0 * huge, &|y| 4.0 * huge - lift(y)),
    ];
    for (force, target) in cases {
        let domain = Domain::cavity([4.0; 2], speed(0.0)).unwrap();
        let flow = Flow::at_rest(domain, [4; 2], Viscosity::ZERO).unwrap();
        // The means of neighbours are 1, 2 and 3.
        let rows = |[_, y]: [f64; 2]| if y < 2.0 { 1.0 } else { 3.0 };
        let flow = flow.with_scalar(0.0, INSULATED, rows).unwrap();
        let flow = flow.with_buoyancy([0.0, huge]).unwrap();
        let rate = |axis, _| if axis == 1 { 1.0 } else { 0.0 };
        let flow = flow.with_drag(rate, |_, [_, y]| target(y)).unwrap();
        let flow = flow.with_force([1.0, force]).unwrap();
        let expected = Cells::sample(flow.velocity().layout(), |[x, _]| x - 2.0).unwrap();
        assert_eq!(flow.pressure().unwrap().values(), expected.values());
    }
}

/// Every face has the mean value `m` and a lift of `b m`, all of it held by the force. The
/// push of the lowest value alone needs more digits than `f64` has.
#[test]
fn a_force_that_holds_a_scalar_far_from_neutral_moves_nothing() {
    let m = 2.0_f64.powi(27);
    let b = m + 1.0;
    let h = 2.0_f64.powi(60);
    let columns = |[x, _]: [f64; 2]| {
        if x / h % 2.0 < 1.0 {
            0.5 * m + 1.0
        } else {
            1.5 * m - 1.0
        }
    };
    let domain = Domain::periodic([4.0 * h; 2]).unwrap();
    let flow = Flow::at_rest(domain, [4; 2], Viscosity::ZERO).unwrap();
    let flow = flow.with_scalar(0.0, INSULATED, columns).unwrap();
    let flow = flow.with_buoyancy([b, 0.0]).unwrap();
    let mut flow = flow.with_force([-b * m, 0.0]).unwrap();
    flow.step(TimeStep::Fixed(1.0)).unwrap();
    assert_eq!(largest(values(&flow)), 0.0);
}

/// The energy is finite before and after, and so is what is left of the two works.
#[test]
fn works_that_overflow_are_refused_even_if_they_balance() {
    let (h, u) = (2.0_f64.powi(20), 2.9e147);
    let push = 100.0 * u * u / h;
    let domain = Domain::periodic([4.0 * h; 2]).unwrap();
    let stream = |axis, _| if axis == 0 { u } else { 0.0 };
    let flow = Flow::new(domain, [4; 2], Viscosity::ZERO, stream).unwrap();
    let flow = flow.with_scalar(0.0, INSULATED, |_| 1.0).unwrap();
    let flow = flow.with_buoyancy([push, 0.0]).unwrap();
    let mut flow = flow.with_force([-push, 0.0]).unwrap();
    let before = values(&flow);
    assert!((2.0 * flow.kinetic_energy()).is_finite());
    let dt = 0.5 * flow.step_limit();
    let error = flow.step(TimeStep::Fixed(dt)).unwrap_err();
    assert_eq!(error, StepError::Nonfinite { time: 0.0, dt });
    assert_eq!((values(&flow), flow.steps()), (before, 0));
}

/// Extreme buoyancy or drag factors with zero net force still yield finite zero pressure.
#[test]
fn pressure_stays_finite_for_extreme_buoyancy_and_drag_factors() {
    let domain = Domain::periodic([1.0; 2]).unwrap();
    let flow = Flow::at_rest(domain, [4, 4], viscosity(1.0))
        .unwrap()
        .with_scalar(0.0, INSULATED, |_| 0.0)
        .unwrap()
        .with_buoyancy([f64::MAX; 2])
        .unwrap();
    let pressure = flow.pressure().unwrap();
    assert!(pressure.values().iter().all(|p| p.is_finite() && *p == 0.0));

    let dragged = Flow::at_rest(domain, [4, 4], viscosity(1.0))
        .unwrap()
        .with_drag(|_, _| 1e305, |_, _| 0.0)
        .unwrap();
    let pressure = dragged.pressure().unwrap();
    assert!(pressure.values().iter().all(|p| p.is_finite() && *p == 0.0));
}

/// A uniform interior far from two closely spaced held walls preserves the exact Nusselt ratio.
#[test]
fn nusselt_preserves_small_wall_difference_against_large_interior() {
    let domain = Domain::channel([1.0, 1.0]).unwrap();
    let sides = |axis, wall| match (axis, wall) {
        (1, Wall::Lower) => Side::Held(1e-20),
        (1, Wall::Upper) => Side::Held(0.0),
        _ => Side::Insulated,
    };
    let flow = Flow::at_rest(domain, [4, 4], viscosity(1.0))
        .unwrap()
        .with_scalar(1.0, sides, |_| 1.0)
        .unwrap();
    assert_eq!(flow.nusselt(1), Some(4.0));

    // Also verify all three axes in 3D when an interior offset swamps the wall gap.
    let box3 = Domain::cavity([1.0; 3], speed(0.0)).unwrap();
    for axis in 0..3 {
        let sides3 = |a, wall| {
            if a == axis {
                match wall {
                    Wall::Lower => Side::Held(1e-20),
                    Wall::Upper => Side::Held(0.0),
                }
            } else {
                Side::Insulated
            }
        };
        let flow3 = Flow::at_rest(box3, [4, 5, 6], viscosity(1.0))
            .unwrap()
            .with_scalar(1.0, sides3, |_| 1.0)
            .unwrap();
        assert_eq!(flow3.nusselt(axis), Some([4.0, 5.0, 6.0][axis]));
    }
}

/// The push of a scalar far from neutral lifts all the fluid along a periodic axis, and
/// the ledger counts the work of that.
#[test]
fn the_ledger_counts_the_work_of_a_uniform_push() {
    let domain = Domain::periodic([1.0; 2]).unwrap();
    let flow = Flow::new(domain, [8; 2], viscosity(0.01), noise(9)).unwrap();
    let flow = flow.with_scalar(0.01, INSULATED, |[x, _]| 300.0 + (TAU * x).sin());
    let mut flow = flow.unwrap().with_buoyancy([0.0, 0.5]).unwrap();
    let report = flow.step(TimeStep::Fixed(1e-4)).unwrap();
    let energy = report.energy;
    assert!(energy.buoyancy_work.abs() > 1e-6, "{energy:?}");
    assert!(energy.residual().abs() < 1e-9 * energy.after, "{energy:?}");
}

#[test]
fn pooled_scalar_abrupt_and_nonfinite_refusals_restore_walls_and_recover() {
    use std::num::NonZeroUsize;

    // 1. Pooled scalar Abrupt refusal + CFL halving + bit-exact recovery with held walls.
    let domain = Domain::channel([2048.0, 256.0]).unwrap();
    let start = |axis: usize, _: [f64; 2]| [1.0, 0.0][axis];
    let rate = |axis: usize, [x, y]: [f64; 2]| {
        [0.02 * (1.0 + (TAU * (x / 2048.0 + y / 256.0)).cos()), 0.0][axis]
    };
    let walls = |_, wall| Side::Held(if wall == Wall::Lower { 1.0 } else { -1.0 });
    let base_abrupt = Flow::new(domain, [16, 256], Viscosity::ZERO, start)
        .unwrap()
        .with_drag(rate, |_, _| 0.0)
        .unwrap()
        .with_scalar(1e-4, walls, |[x, y]| {
            1.0 - 2.0 * y / 256.0 + 0.1 * (x / 128.0).floor()
        })
        .unwrap()
        .with_buoyancy([1e-6, 0.0])
        .unwrap();
    let dt_abrupt = base_abrupt.step_limit();
    let flux_lo_before = base_abrupt.scalar_flux(1, Wall::Lower).unwrap().to_bits();
    let flux_hi_before = base_abrupt.scalar_flux(1, Wall::Upper).unwrap().to_bits();
    let nusselt_before = base_abrupt.nusselt(1).unwrap().to_bits();

    let mut serial_cut = base_abrupt.clone();
    let want_cut = serial_cut.step(TimeStep::Cfl(1.0)).unwrap();
    assert!(want_cut.dt < dt_abrupt);
    let want_cut_bits = bits(&serial_cut);
    let want_cut_flux = serial_cut.scalar_flux(1, Wall::Lower).unwrap().to_bits();
    let want_cut_nusselt = serial_cut.nusselt(1).unwrap().to_bits();

    for threads in [2, 4, 7] {
        let mut flow = base_abrupt.clone();
        flow.set_threads(NonZeroUsize::new(threads).unwrap())
            .unwrap();
        assert_eq!(flow.threads().get(), threads);
        assert_eq!(
            flow.step(TimeStep::Fixed(dt_abrupt)),
            Err(StepError::Abrupt {
                time: 0.0,
                dt: dt_abrupt,
            })
        );
        assert_eq!(bits(&flow), bits(&base_abrupt));
        assert_eq!(
            flow.scalar_flux(1, Wall::Lower).unwrap().to_bits(),
            flux_lo_before
        );
        assert_eq!(
            flow.scalar_flux(1, Wall::Upper).unwrap().to_bits(),
            flux_hi_before
        );
        assert_eq!(flow.nusselt(1).unwrap().to_bits(), nusselt_before);

        // Verify a cloned pooled scalar flow also steps bit-identically.
        let mut cloned_cut = flow.clone();
        assert_eq!(cloned_cut.threads().get(), threads);
        assert_eq!(cloned_cut.step(TimeStep::Cfl(1.0)).unwrap(), want_cut);
        assert_eq!(bits(&cloned_cut), want_cut_bits);

        let retry = flow.step(TimeStep::Fixed(want_cut.dt)).unwrap();
        assert_eq!(retry, want_cut);
        assert_eq!(bits(&flow), want_cut_bits);
        assert_eq!(
            flow.scalar_flux(1, Wall::Lower).unwrap().to_bits(),
            want_cut_flux
        );
        assert_eq!(flow.nusselt(1).unwrap().to_bits(), want_cut_nusselt);
    }

    // 2. Pooled scalar Nonfinite overflow (stage 2) restores walls and recovers bit-identically.
    let couette = Domain::couette([64.0; 2], speed(0.2)).unwrap();
    let base_nf = Flow::new(couette, [16, 8], viscosity(0.01), noise(3))
        .unwrap()
        .with_scalar(0.05, walls, |[x, y]| 1.0 - 2.0 * y / 64.0 + 0.05 * x / 64.0)
        .unwrap()
        .with_buoyancy([0.0, 0.5])
        .unwrap();
    let nf_flux_before = base_nf.scalar_flux(1, Wall::Lower).unwrap().to_bits();
    let nf_nusselt_before = base_nf.nusselt(1).unwrap().to_bits();
    let mut serial_nf = base_nf.clone();
    let want_nf = serial_nf.step(TimeStep::Cfl(0.5)).unwrap();
    let want_nf_bits = bits(&serial_nf);

    for threads in [2, 4, 7] {
        let mut flow = base_nf.clone().with_force([5e307, 0.0]).unwrap();
        flow.set_threads(NonZeroUsize::new(threads).unwrap())
            .unwrap();
        assert_eq!(flow.threads().get(), threads);
        let dt = flow.step_limit();
        assert_eq!(
            flow.step(TimeStep::Cfl(1.0)),
            Err(StepError::Nonfinite { time: 0.0, dt })
        );
        assert_eq!(bits(&flow), bits(&base_nf));
        assert_eq!(
            flow.scalar_flux(1, Wall::Lower).unwrap().to_bits(),
            nf_flux_before
        );
        assert_eq!(flow.nusselt(1).unwrap().to_bits(), nf_nusselt_before);

        let mut recovered = flow.with_force([0.0; 2]).unwrap();
        assert_eq!(recovered.threads().get(), threads);
        assert_eq!(recovered.step(TimeStep::Cfl(0.5)).unwrap(), want_nf);
        assert_eq!(bits(&recovered), want_nf_bits);
    }

    // 3. Direct scalar wall overflow (velocity stays finite, scalar overflows) on 2, 4, 7 threads.
    let overflow_domain = Domain::couette([1.0, 1.0], speed(0.0)).unwrap();
    let hot = |_, _| Side::Held(1.7e308);
    let hot_base = Flow::new(overflow_domain, [16, 4], viscosity(0.1), noise(1))
        .unwrap()
        .with_scalar(1.0, hot, |_| 0.0)
        .unwrap();
    let hot_before = (bits(&hot_base), hot_base.scalar_flux(1, Wall::Lower));
    for threads in [2, 4, 7] {
        let mut flow = hot_base.clone();
        flow.set_threads(NonZeroUsize::new(threads).unwrap())
            .unwrap();
        assert_eq!(flow.threads().get(), threads);
        let dt = flow.step_limit();
        assert_eq!(
            flow.step(TimeStep::Cfl(1.0)),
            Err(StepError::Nonfinite { time: 0.0, dt })
        );
        assert_eq!((bits(&flow), flow.scalar_flux(1, Wall::Lower)), hot_before);
    }
}

/// Unified exact Kulisch stage-work and scalar-inflow ledgers with integer `[1, 1, 4] / 6`
/// RK3 weights preserve bit-exact agreement between serial and pooled execution (4 threads
/// on 8x4 grids, 2 threads where 4x4 caps thread count) under subnormal `dt`, normal-`dt`
/// `span * force` underflow, inert drags, underflowing drag acceleration, multi-axis
/// cancellation, uniform vs uneven buoyancy cancellation, overflowing buoyancy cancellation,
/// and subnormal midpoints.
#[test]
fn exact_stage_work_and_inflow_ledgers_hold_across_extreme_scales_and_cancellations() {
    use std::num::NonZeroUsize;

    let report_bits = |r: &navier::flow::StepReport| {
        (
            r.step,
            r.time.to_bits(),
            r.dt.to_bits(),
            r.energy.before.to_bits(),
            r.energy.after.to_bits(),
            r.energy.dissipated.to_bits(),
            r.energy.wall_work.to_bits(),
            r.energy.force_work.to_bits(),
            r.energy.drag_work.to_bits(),
            r.energy.buoyancy_work.to_bits(),
            r.energy.driven_work.to_bits(),
            r.scalar.map(|s| {
                (
                    s.before.to_bits(),
                    s.after.to_bits(),
                    s.inflow.to_bits(),
                    s.source.to_bits(),
                )
            }),
        )
    };

    let dt = f64::from_bits(2); // 2^-1073
    let dt_min = f64::from_bits(1); // 2^-1074
    let dom = Domain::periodic([8.0, 4.0]).unwrap();
    let dom4 = Domain::periodic([4.0, 4.0]).unwrap();

    // 1. Subnormal dt = 2^-1073 viscous dissipation (2^-966 exact across all 3 stages).
    let nu = 2.0_f64.powi(100);
    let shear = |axis: usize, [_, y]: [f64; 2]| {
        if axis != 0 {
            return 0.0;
        }
        if (y.floor() as usize).is_multiple_of(2) {
            1.0
        } else {
            -1.0
        }
    };
    let mut visc_1 = Flow::new(dom, [8, 4], viscosity(nu), shear).unwrap();
    let mut visc_4 = visc_1.clone();
    visc_4.set_threads(NonZeroUsize::new(4).unwrap()).unwrap();
    let rv1 = visc_1.step(TimeStep::Fixed(dt)).unwrap();
    let rv4 = visc_4.step(TimeStep::Fixed(dt)).unwrap();
    assert_eq!(bits(&visc_4), bits(&visc_1));
    assert_eq!(report_bits(&rv4), report_bits(&rv1));
    let expected_diss = 2.0_f64.powi(-966);
    assert_eq!(rv1.energy.dissipated, expected_diss);

    // 2. Subnormal dt = 2^-1073 uniform force + flux scalar wall.
    let channel = Domain::channel([8.0, 4.0]).unwrap();
    let flux_sides = |axis: usize, wall: Wall| {
        if axis == 1 && wall == Wall::Lower {
            Side::Flux(2.0_f64.powi(100))
        } else {
            Side::Insulated
        }
    };
    let mut sc_1 = Flow::new(channel, [8, 4], Viscosity::ZERO, |axis, _| {
        if axis == 0 { 1.0 } else { 0.0 }
    })
    .unwrap()
    .with_force([2.0_f64.powi(100), 0.0])
    .unwrap()
    .with_scalar(0.0, flux_sides, |_| 0.0)
    .unwrap();
    let mut sc_4 = sc_1.clone();
    sc_4.set_threads(NonZeroUsize::new(4).unwrap()).unwrap();
    let rs1 = sc_1.step(TimeStep::Fixed(dt)).unwrap();
    let rs4 = sc_4.step(TimeStep::Fixed(dt)).unwrap();
    assert_eq!(bits(&sc_4), bits(&sc_1));
    assert_eq!(report_bits(&rs4), report_bits(&rs1));
    assert_eq!(rs1.energy.force_work, 2.0_f64.powi(-968));
    assert_eq!(rs1.energy.driven_work, rs1.energy.force_work);
    let ledger = rs1.scalar.unwrap();
    assert_eq!(ledger.inflow, 2.0_f64.powi(-970));
    assert!(ledger.residual().abs() <= 2.0 * f64::EPSILON * ledger.inflow);

    // 3. Subnormal dt = 2^-1073 with u = 2^60, f = 0.25 (passive scalar and drag alone).
    let u_big = 2.0_f64.powi(60);
    let expected_passive = 2.0_f64.powi(-1010);
    let mut passive_1 = Flow::new(dom, [8, 4], Viscosity::ZERO, move |axis, _| {
        if axis == 0 { u_big } else { 0.0 }
    })
    .unwrap()
    .with_force([0.25, 0.0])
    .unwrap()
    .with_scalar(0.0, INSULATED, |_| 0.0)
    .unwrap();
    let mut passive_4 = passive_1.clone();
    passive_4
        .set_threads(NonZeroUsize::new(4).unwrap())
        .unwrap();
    let rp1 = passive_1.step(TimeStep::Fixed(dt)).unwrap();
    let rp4 = passive_4.step(TimeStep::Fixed(dt)).unwrap();
    assert_eq!(bits(&passive_4), bits(&passive_1));
    assert_eq!(report_bits(&rp4), report_bits(&rp1));
    assert_eq!(rp1.energy.force_work, expected_passive);
    assert_eq!(rp1.energy.driven_work, expected_passive);

    let mut drag_1 = Flow::new(dom, [8, 4], Viscosity::ZERO, move |axis, _| {
        if axis == 0 { u_big } else { 0.0 }
    })
    .unwrap()
    .with_drag(
        |axis, _| if axis == 0 { 1.0 / 1024.0 } else { 0.0 },
        move |axis, _| if axis == 0 { u_big + 256.0 } else { 0.0 },
    )
    .unwrap();
    let mut drag_4 = drag_1.clone();
    drag_4.set_threads(NonZeroUsize::new(4).unwrap()).unwrap();
    let rd1 = drag_1.step(TimeStep::Fixed(dt)).unwrap();
    let rd4 = drag_4.step(TimeStep::Fixed(dt)).unwrap();
    assert_eq!(bits(&drag_4), bits(&drag_1));
    assert_eq!(report_bits(&rd4), report_bits(&rd1));
    assert_eq!(rd1.energy.drag_work, expected_passive);
    assert_eq!(rd1.energy.driven_work, expected_passive);

    // 4. Normal dt = 2^-1000 with u = 2^100, f = 2^-100 (span * f underflows in f64).
    let dt_norm = 2.0_f64.powi(-1000);
    let u_100 = 2.0_f64.powi(100);
    let f_neg100 = 2.0_f64.powi(-100);
    let mut bare_norm = Flow::new(dom, [8, 4], Viscosity::ZERO, move |axis, _| {
        if axis == 0 { u_100 } else { 0.0 }
    })
    .unwrap()
    .with_force([f_neg100, 0.0])
    .unwrap();
    let mut passive_norm_1 = bare_norm
        .clone()
        .with_scalar(0.0, INSULATED, |_| 0.0)
        .unwrap();
    let mut passive_norm_4 = passive_norm_1.clone();
    passive_norm_4
        .set_threads(NonZeroUsize::new(4).unwrap())
        .unwrap();
    let rb = bare_norm.step(TimeStep::Fixed(dt_norm)).unwrap();
    let rpn1 = passive_norm_1.step(TimeStep::Fixed(dt_norm)).unwrap();
    let rpn4 = passive_norm_4.step(TimeStep::Fixed(dt_norm)).unwrap();
    assert_eq!(bits(&passive_norm_4), bits(&passive_norm_1));
    assert_eq!(report_bits(&rpn4), report_bits(&rpn1));
    assert_eq!(rpn1.energy.force_work, 2.0_f64.powi(-995));
    assert_eq!(rpn1.energy.driven_work, rb.energy.driven_work);
    assert_eq!(rpn1.energy.driven_work, rpn1.energy.force_work);

    // 5. Inert drag leaves driven_work bit-identical to bare force_work at subnormal midpoint
    // (u = [1.25, 0], force = [0.025, 0], dt = 2^-1074 -> exact 0.5 + 2^-55 -> 1 * 2^-1074).
    let mut inert_bare = Flow::new(dom4, [4, 4], Viscosity::ZERO, |axis, _| {
        if axis == 0 { 1.25 } else { 0.0 }
    })
    .unwrap()
    .with_force([0.025, 0.0])
    .unwrap();
    let mut inert_drag_1 = inert_bare
        .clone()
        .with_drag(
            |axis, _| if axis == 0 { 1.0 } else { 0.0 },
            |axis, _| if axis == 0 { 1.25 } else { 0.0 },
        )
        .unwrap();
    let mut inert_drag_4 = inert_drag_1.clone();
    inert_drag_4
        .set_threads(NonZeroUsize::new(4).unwrap())
        .unwrap();
    let rib = inert_bare.step(TimeStep::Fixed(dt_min)).unwrap();
    let rid1 = inert_drag_1.step(TimeStep::Fixed(dt_min)).unwrap();
    let rid4 = inert_drag_4.step(TimeStep::Fixed(dt_min)).unwrap();
    assert_eq!(rib.energy.force_work, f64::from_bits(1));
    assert_eq!(rib.energy.driven_work, f64::from_bits(1));
    assert_eq!(rid1.energy.force_work, f64::from_bits(1));
    assert_eq!(rid1.energy.drag_work, 0.0);
    assert_eq!(rid1.energy.driven_work, f64::from_bits(1));
    assert_eq!(report_bits(&rid4), report_bits(&rid1));
    assert_eq!(bits(&inert_drag_4), bits(&inert_drag_1));

    // 6. Per-row / cross-layer drag cancellation preserves unit power (`drag_work == driven_work`).
    let big_pow = 2.0_f64.powi(60);
    let dt_tiny = 3.0 * 2.0_f64.powi(-122);
    let mut row_cancel_1 = Flow::new(dom4, [4, 4], Viscosity::ZERO, |_, _| 1.0)
        .unwrap()
        .with_drag(
            |axis, [x, y]| {
                if axis == 0 && x < 0.5 && y < 1.0 {
                    1.0
                } else {
                    0.0
                }
            },
            |_, _| 2.0,
        )
        .unwrap()
        .with_drag(
            move |axis, [x, y]| {
                if axis == 1 && x < 1.0 && y < 1.5 {
                    big_pow
                } else {
                    0.0
                }
            },
            |_, [_, y]| if y < 0.5 { 2.0 } else { 0.0 },
        )
        .unwrap();
    let mut row_cancel_4 = row_cancel_1.clone();
    row_cancel_4
        .set_threads(NonZeroUsize::new(4).unwrap())
        .unwrap();
    let rc1 = row_cancel_1.step(TimeStep::Fixed(dt_tiny)).unwrap();
    let rc4 = row_cancel_4.step(TimeStep::Fixed(dt_tiny)).unwrap();
    assert_eq!(bits(&row_cancel_4), bits(&row_cancel_1));
    assert_eq!(report_bits(&rc4), report_bits(&rc1));
    assert_eq!(rc1.energy.drag_work, dt_tiny);
    assert_eq!(rc1.energy.driven_work, dt_tiny);

    // 7. Exact subnormal midpoint with integer RK3 weights `[1, 1, 4] / 6` for force work
    // (with and without passive scalar) and constant wall-flux scalar inflow.
    let mut mid_bare = Flow::new(dom4, [4, 4], Viscosity::ZERO, |axis, _| {
        if axis == 0 { 1.0 } else { 0.0 }
    })
    .unwrap()
    .with_force([3.0 / 32.0, 0.0])
    .unwrap();
    let mut mid_passive_1 = mid_bare
        .clone()
        .with_scalar(0.0, INSULATED, |_| 0.0)
        .unwrap();
    let mut mid_passive_4 = mid_passive_1.clone();
    mid_passive_4
        .set_threads(NonZeroUsize::new(4).unwrap())
        .unwrap();
    let rmb = mid_bare.step(TimeStep::Fixed(dt_min)).unwrap();
    let rmp1 = mid_passive_1.step(TimeStep::Fixed(dt_min)).unwrap();
    let rmp4 = mid_passive_4.step(TimeStep::Fixed(dt_min)).unwrap();
    assert_eq!(rmb.energy.force_work, f64::from_bits(2));
    assert_eq!(rmb.energy.driven_work, f64::from_bits(2));
    assert_eq!(rmp1.energy.force_work, f64::from_bits(2));
    assert_eq!(rmp1.energy.driven_work, f64::from_bits(2));
    assert_eq!(report_bits(&rmp4), report_bits(&rmp1));
    assert_eq!(bits(&mid_passive_4), bits(&mid_passive_1));

    let chan4 = Domain::channel([4.0, 4.0]).unwrap();
    let flux_mid = |axis: usize, wall: Wall| {
        if axis == 1 && wall == Wall::Lower {
            Side::Flux(0.375)
        } else {
            Side::Insulated
        }
    };
    let mut inflow_mid_1 = Flow::at_rest(chan4, [4, 4], Viscosity::ZERO)
        .unwrap()
        .with_scalar(0.0, flux_mid, |_| 0.0)
        .unwrap();
    let mut inflow_mid_4 = inflow_mid_1.clone();
    inflow_mid_4
        .set_threads(NonZeroUsize::new(4).unwrap())
        .unwrap();
    let rim1 = inflow_mid_1.step(TimeStep::Fixed(dt_min)).unwrap();
    let rim4 = inflow_mid_4.step(TimeStep::Fixed(dt_min)).unwrap();
    assert_eq!(rim1.scalar.unwrap().inflow, f64::from_bits(2));
    assert_eq!(report_bits(&rim4), report_bits(&rim1));
    assert_eq!(bits(&inflow_mid_4), bits(&inflow_mid_1));

    // 8. Exact cancellation between uniform lift and uneven buoyancy on balanced shear
    // (`u = 1.25 / -0.625`, `c = 1 / 2`, `b = 0.1 * 2^120`, `dt = 2^-65` -> `buoyancy_work == 0`).
    let b_sh = 0.1 * 2.0_f64.powi(120);
    let dt_sh = 2.0_f64.powi(-65);
    let mut bal_sh_1 = Flow::new(dom4, [4, 4], Viscosity::ZERO, |axis, [_, y]| {
        if axis != 0 {
            0.0
        } else if y < 2.0 {
            1.25
        } else {
            -0.625
        }
    })
    .unwrap()
    .with_scalar(0.0, INSULATED, |[_, y]| if y < 2.0 { 1.0 } else { 2.0 })
    .unwrap()
    .with_buoyancy([b_sh, 0.0])
    .unwrap()
    .with_drag(
        |axis, _| if axis == 0 { 1.0 } else { 0.0 },
        move |axis, [_, y]| {
            if axis != 0 {
                0.0
            } else if y < 2.0 {
                -b_sh
            } else {
                -2.0 * b_sh
            }
        },
    )
    .unwrap();
    let mut bal_sh_4 = bal_sh_1.clone();
    bal_sh_4.set_threads(NonZeroUsize::new(4).unwrap()).unwrap();
    let rbs1 = bal_sh_1.step(TimeStep::Fixed(dt_sh)).unwrap();
    let rbs4 = bal_sh_4.step(TimeStep::Fixed(dt_sh)).unwrap();
    assert_eq!(bits(&bal_sh_4), bits(&bal_sh_1));
    assert_eq!(report_bits(&rbs4), report_bits(&rbs1));
    assert_eq!(rbs1.energy.buoyancy_work, 0.0);
    assert_eq!(rbs1.energy.driven_work, 0.0);

    // 9. Overflowing uniform/uneven buoyancy cancellation (`±1.125 * 2^1024 -> 0.0`) and
    // two-half-minimum-subnormal buoyancy addition (`0.5 + 0.5 -> 1 * 2^-1074`).
    let h_ov = 2.0_f64.powi(20);
    let dom_ov = Domain::periodic([4.0 * h_ov, 4.0 * h_ov]).unwrap();
    let b_ov = 2.0_f64.powi(976);
    let u_lo = 2.0_f64.powi(488);
    let u_hi = -2.0_f64.powi(487);
    let dt_ov = 1.125 * 2.0_f64.powi(-482);
    let mut ov_1 = Flow::new(dom_ov, [4, 4], Viscosity::ZERO, move |axis, [_, y]| {
        if axis != 0 {
            0.0
        } else if y < 2.0 * h_ov {
            u_lo
        } else {
            u_hi
        }
    })
    .unwrap()
    .with_scalar(
        0.0,
        INSULATED,
        move |[_, y]| {
            if y < 2.0 * h_ov { 1.0 } else { 2.0 }
        },
    )
    .unwrap()
    .with_buoyancy([b_ov, 0.0])
    .unwrap()
    .with_drag(
        |axis, _| if axis == 0 { 1.0 } else { 0.0 },
        move |axis, [_, y]| {
            if axis != 0 {
                0.0
            } else if y < 2.0 * h_ov {
                -b_ov
            } else {
                -2.0 * b_ov
            }
        },
    )
    .unwrap();
    let mut ov_4 = ov_1.clone();
    ov_4.set_threads(NonZeroUsize::new(4).unwrap()).unwrap();
    let rov1 = ov_1.step(TimeStep::Fixed(dt_ov)).unwrap();
    let rov4 = ov_4.step(TimeStep::Fixed(dt_ov)).unwrap();
    assert_eq!(bits(&ov_4), bits(&ov_1));
    assert_eq!(report_bits(&rov4), report_bits(&rov1));
    assert_eq!(rov1.energy.buoyancy_work, 0.0);
    assert_eq!(rov1.energy.driven_work, 0.0);

    let mut sub_buoy_1 = Flow::new(dom4, [4, 4], Viscosity::ZERO, |axis, [_, y]| {
        if axis == 0 && y >= 2.0 { 1.0 } else { 0.0 }
    })
    .unwrap()
    .with_scalar(0.0, INSULATED, |[_, y]| if y < 2.0 { 1.0 } else { 2.0 })
    .unwrap()
    .with_buoyancy([1.0 / 16.0, 0.0])
    .unwrap();
    let mut sub_buoy_4 = sub_buoy_1.clone();
    sub_buoy_4
        .set_threads(NonZeroUsize::new(4).unwrap())
        .unwrap();
    let rsb1 = sub_buoy_1.step(TimeStep::Fixed(dt_min)).unwrap();
    let rsb4 = sub_buoy_4.step(TimeStep::Fixed(dt_min)).unwrap();
    assert_eq!(bits(&sub_buoy_4), bits(&sub_buoy_1));
    assert_eq!(report_bits(&rsb4), report_bits(&rsb1));
    assert_eq!(rsb1.energy.buoyancy_work, f64::from_bits(1));
    assert_eq!(rsb1.energy.driven_work, f64::from_bits(1));

    // 10. Two-axis opposite uniform force and buoyancy do exact opposite work to the last bit.
    let scale_2a = 2.0_f64.powi(118);
    let b_2a = [0.1 * scale_2a, -0.125 * scale_2a];
    let f_2a = [-b_2a[0], -b_2a[1]];
    let dt_2a = 2.0_f64.powi(-65);
    let mut opp_2a_1 = Flow::new(dom4, [4, 4], Viscosity::ZERO, |axis, _| {
        if axis == 0 { 1.25 } else { 1.0 }
    })
    .unwrap()
    .with_scalar(0.0, INSULATED, |_| 1.0)
    .unwrap()
    .with_buoyancy(b_2a)
    .unwrap()
    .with_force(f_2a)
    .unwrap();
    let mut opp_2a_4 = opp_2a_1.clone();
    opp_2a_4.set_threads(NonZeroUsize::new(4).unwrap()).unwrap();
    let r2a1 = opp_2a_1.step(TimeStep::Fixed(dt_2a)).unwrap();
    let r2a4 = opp_2a_4.step(TimeStep::Fixed(dt_2a)).unwrap();
    assert_eq!(bits(&opp_2a_4), bits(&opp_2a_1));
    assert_eq!(report_bits(&r2a4), report_bits(&r2a1));
    assert_eq!(r2a1.energy.driven_work, 0.0);
    assert_eq!(r2a1.energy.force_work, -r2a1.energy.buoyancy_work);
    assert_eq!(r2a1.energy.force_work, -1.0);

    // 11. Underflowing instantaneous drag acceleration (`rate * (target - u) == 0.0` in f64)
    // still produces exact finite integrated `drag_work` on both 4x4 (2t) and 8x4 (4t), while
    // `driven_work` tracks the applied f64 face acceleration (zero here, matching unchanged
    // kinetic energy so `residual() == 0.0`).
    let h_big = 2.0_f64.powi(400);
    let u_small = 2.0_f64.powi(-400);
    let rate_tiny = 2.0_f64.powi(-700);
    let dt_long = 3.0 * 2.0_f64.powi(697);
    for (cells, expected_threads, expected_drag) in [([4, 4], 2, -6.0), ([8, 4], 4, -12.0)] {
        let dom_big = Domain::periodic([cells[0] as f64 * h_big, cells[1] as f64 * h_big]).unwrap();
        let bare = Flow::new(dom_big, cells, Viscosity::ZERO, |axis, _| {
            if axis == 0 { u_small } else { 0.0 }
        })
        .unwrap()
        .with_drag(
            |axis, _| if axis == 0 { rate_tiny } else { 0.0 },
            |_, _| 0.0,
        )
        .unwrap();
        let spatial = bare.clone().with_body_force(|_, _| 0.0).unwrap();
        for mut drag_1 in [bare, spatial] {
            assert!(dt_long <= drag_1.step_limit());
            let mut drag_p = drag_1.clone();
            drag_p.set_threads(NonZeroUsize::new(4).unwrap()).unwrap();
            assert_eq!(drag_p.threads().get(), expected_threads);
            let rd1 = drag_1.step(TimeStep::Fixed(dt_long)).unwrap();
            let rdp = drag_p.step(TimeStep::Fixed(dt_long)).unwrap();
            assert_eq!(bits(&drag_p), bits(&drag_1));
            assert_eq!(report_bits(&rdp), report_bits(&rd1));
            assert_eq!(rd1.energy.drag_work, expected_drag);
            assert_eq!(rd1.energy.driven_work, 0.0);
            assert_eq!(rd1.energy.residual(), 0.0);
        }
    }

    // 12. Unrounded buoyancy work cancels exactly across `[1, 1, 2, 4]` scalar rows where
    // splitting into `round(b * neutral)` and `round(3 * b)` would leave `-0.8125`, and a
    // walled hydrostatic column (`c == neutral`) records exact zero buoyancy work.
    let b_un = 0.1 * 2.0_f64.powi(120);
    let dt_un = 2.0_f64.powi(-65);
    let row_scalar = |y: f64| match y.floor() as usize {
        0 | 1 => 1.0,
        2 => 2.0,
        _ => 4.0,
    };
    let row_speed = |axis: usize, y: f64| {
        if axis != 0 {
            return 0.0;
        }
        match y.floor() as usize {
            0 | 1 => 0.0,
            2 => 13.0 / 32.0,
            _ => -13.0 / 64.0,
        }
    };
    for (cells, expected_threads) in [([4, 4], 2), ([8, 4], 4)] {
        let dom_un = Domain::periodic([cells[0] as f64, cells[1] as f64]).unwrap();
        let mut un_1 = Flow::new(dom_un, cells, Viscosity::ZERO, |axis, [_, y]| {
            row_speed(axis, y)
        })
        .unwrap()
        .with_scalar(0.0, INSULATED, |[_, y]| row_scalar(y))
        .unwrap()
        .with_buoyancy([b_un, 0.0])
        .unwrap()
        .with_drag(
            |axis, _| if axis == 0 { 1.0 } else { 0.0 },
            move |axis, [_, y]| {
                if axis == 0 {
                    -b_un * row_scalar(y)
                } else {
                    0.0
                }
            },
        )
        .unwrap();
        let mut un_p = un_1.clone();
        un_p.set_threads(NonZeroUsize::new(4).unwrap()).unwrap();
        assert_eq!(un_p.threads().get(), expected_threads);
        let run1 = un_1.step(TimeStep::Fixed(dt_un)).unwrap();
        let runp = un_p.step(TimeStep::Fixed(dt_un)).unwrap();
        assert_eq!(bits(&un_p), bits(&un_1));
        assert_eq!(report_bits(&runp), report_bits(&run1));
        assert_eq!(run1.energy.buoyancy_work, 0.0);
    }

    let mut hydro_1 = Flow::new(channel, [8, 4], Viscosity::ZERO, |axis, [x, y]| {
        if axis == 0 {
            (TAU * y / 4.0).cos()
        } else {
            (TAU * x / 8.0).sin() * (std::f64::consts::PI * y / 4.0).sin()
        }
    })
    .unwrap()
    .with_scalar(0.0, INSULATED, |_| 2.0_f64.powi(100))
    .unwrap()
    .with_buoyancy([0.0, 2.0_f64.powi(100)])
    .unwrap();
    let mut hydro_4 = hydro_1.clone();
    hydro_4.set_threads(NonZeroUsize::new(4).unwrap()).unwrap();
    assert_eq!(hydro_4.threads().get(), 4);
    let rh1 = hydro_1.step(TimeStep::Cfl(0.5)).unwrap();
    let rh4 = hydro_4.step(TimeStep::Cfl(0.5)).unwrap();
    assert_eq!(bits(&hydro_4), bits(&hydro_1));
    assert_eq!(report_bits(&rh4), report_bits(&rh1));
    assert_eq!(rh1.energy.buoyancy_work, 0.0);

    // 13. Single-rounding viscous/wall stage combination preserves subnormal dissipation
    // above the half-subnormal midpoint (`f64::from_bits(1)`) and keeps stationary Couette
    // finite right below the `f64::MAX` overflow midpoint on both 4x4 (2t) and 8x4 (4t).
    let nu_sub = 0.001_116_071_428_571_428_7;
    let dt_sub7 = f64::from_bits(7);
    for (cells, expected_threads, nu_case) in [([4, 4], 2, nu_sub), ([8, 4], 4, nu_sub * 0.5)] {
        let dom_s = Domain::periodic([cells[0] as f64, cells[1] as f64]).unwrap();
        let mut sub_1 = Flow::new(dom_s, cells, viscosity(nu_case), shear).unwrap();
        let mut sub_p = sub_1.clone();
        sub_p.set_threads(NonZeroUsize::new(4).unwrap()).unwrap();
        assert_eq!(sub_p.threads().get(), expected_threads);
        let rs1 = sub_1.step(TimeStep::Fixed(dt_sub7)).unwrap();
        let rsp = sub_p.step(TimeStep::Fixed(dt_sub7)).unwrap();
        assert_eq!(bits(&sub_p), bits(&sub_1));
        assert_eq!(report_bits(&rsp), report_bits(&rs1));
        assert_eq!(rs1.energy.dissipated.to_bits(), 1);
    }

    let h_c = 2.0_f64.powi(300);
    let nu_c = 1.6 * 2.0_f64.powi(421);
    let dt_c = 0.624_999_999_999_999_9;
    let want_max_m1 = f64::from_bits(f64::MAX.to_bits() - 1);
    for (cells, expected_threads, nu_case, want) in [
        ([4, 4], 2, nu_c, f64::MAX),
        ([8, 4], 4, nu_c * 0.5, want_max_m1),
    ] {
        let dom_c =
            Domain::couette([cells[0] as f64 * h_c, cells[1] as f64 * h_c], speed(h_c)).unwrap();
        let mut couette_1 = Flow::at_rest(dom_c, cells, viscosity(nu_case)).unwrap();
        let mut couette_p = couette_1.clone();
        couette_p
            .set_threads(NonZeroUsize::new(4).unwrap())
            .unwrap();
        assert_eq!(couette_p.threads().get(), expected_threads);
        let rc1 = couette_1.step(TimeStep::Fixed(dt_c)).unwrap();
        let rcp = couette_p.step(TimeStep::Fixed(dt_c)).unwrap();
        assert_eq!(bits(&couette_p), bits(&couette_1));
        assert_eq!(report_bits(&rcp), report_bits(&rc1));
        assert_eq!(rc1.energy.dissipated, want);
        assert_eq!(rc1.energy.wall_work, want);
    }
}
