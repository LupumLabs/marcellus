//! Cell sources, wall inflow and their effect on the buoyancy limit.
use std::num::NonZeroUsize;

use navier::flow::{ScalarLedger, Wall};
use num_rational::BigRational;
use proptest::prelude::*;

use super::*;

const INSULATED: fn(usize, Wall) -> Side = |_, _| Side::Insulated;
const HUGE: f64 = 1e20;

fn periodic(lengths: [f64; 2]) -> Flow<2> {
    Flow::at_rest(Domain::periodic(lengths).unwrap(), [8, 4], Viscosity::ZERO)
        .unwrap()
        .with_scalar(0.0, INSULATED, |_| 0.0)
        .unwrap()
}

#[test]
fn volumetric_scalar_source_conservation_buoyancy_limit_and_threads() {
    let domain = Domain::couette([2.0, 1.0], speed(0.3)).unwrap();
    let sides = |_, wall| match wall {
        Wall::Lower => Side::Held(0.5),
        Wall::Upper => Side::Insulated,
    };
    let mut single = Flow::at_rest(domain, [8, 6], viscosity(0.05))
        .unwrap()
        .with_body_force(|axis, [x, y]| if axis == 1 { 0.2 * x.sin() * y } else { 0.0 })
        .unwrap()
        .with_drag(|_, [x, _]| 0.1 * x, |_, _| 0.0)
        .unwrap()
        .with_scalar(0.04, sides, |[_, y]| 0.5 * (1.0 - y))
        .unwrap()
        .with_buoyancy([0.0, 0.8])
        .unwrap()
        .with_scalar_source(|[x, y]| {
            let r2 = (x - 1.0).powi(2) + (y - 0.5).powi(2);
            2.5 * (-8.0 * r2).exp() - 0.3
        })
        .unwrap();
    let mut pooled = single.clone();
    pooled.set_threads(NonZeroUsize::new(4).unwrap()).unwrap();
    for f in [&mut single, &mut pooled] {
        f.set_wall_velocity(1, Wall::Upper, [0.6, 0.0]).unwrap();
        assert_eq!(f.scalar_source().unwrap().layout(), f.velocity().layout());
    }
    for _ in 0..4 {
        let step = TimeStep::Cfl(0.7);
        assert_eq!(single.step_limit().to_bits(), pooled.step_limit().to_bits());
        let report = single.step(step).unwrap();
        assert_eq!(report, pooled.step(step).unwrap());
        let ledger = report.scalar.unwrap();
        assert!(ledger.source > 0.0);
        assert!(ledger.residual().abs() < 1e-13, "{ledger:?}");
        assert_eq!(bits(&single), bits(&pooled));
    }
}

#[test]
fn a_source_belongs_to_one_scalar_and_failed_replacement_preserves_it() {
    let mut bare = Flow::at_rest(
        Domain::channel([2.0, 1.0]).unwrap(),
        [8, 4],
        Viscosity::ZERO,
    )
    .unwrap();
    assert_eq!(
        bare.set_scalar_source(|_| panic!()),
        Err(FlowError::NoScalar)
    );
    bare.clear_scalar_source();
    let mut flow = bare
        .with_scalar(0.0, INSULATED, |_| 0.0)
        .unwrap()
        .with_buoyancy([0.0, 1.0])
        .unwrap()
        .with_scalar_source(|[x, _]| x)
        .unwrap();
    let mut reference = flow.clone();
    let mut calls = 0;
    let err = flow.set_scalar_source(|_| {
        calls += 1;
        if calls == 5 { f64::NAN } else { -4.0 }
    });
    assert!(matches!(err, Err(FlowError::ScalarSource(x)) if x.is_nan()));
    assert_eq!(calls, 5);
    assert!(matches!(flow.set_scalar_source(|_| f64::MAX),
        Err(FlowError::ScalarSource(x)) if x.is_infinite()));
    assert_eq!(
        flow.scalar_source().unwrap().values(),
        reference.scalar_source().unwrap().values()
    );
    assert_eq!(flow.step_limit(), reference.step_limit());
    let step = TimeStep::Cfl(0.5);
    assert_eq!(flow.step(step).unwrap(), reference.step(step).unwrap());
    assert_eq!(bits(&flow), bits(&reference));
    let replaced = flow.with_scalar(0.0, INSULATED, |_| 1.0).unwrap();
    assert!(replaced.scalar_source().is_none());
    let before = bits(&reference);
    reference.clear_scalar_source();
    reference.clear_scalar_source();
    assert!(reference.scalar_source().is_none());
    assert_eq!(bits(&reference), before);
}

#[test]
fn source_alone_drives_an_inviscid_fluid_from_rest() {
    let passive = periodic([8.0, 4.0]).with_scalar_source(|_| -1.0).unwrap();
    assert!(passive.step_limit().is_infinite());
    let mut flow = passive.with_buoyancy([0.0, 1.0]).unwrap();
    let limit = flow.step_limit();
    let dt = BigRational::from_float(limit).unwrap();
    assert!(dt.pow(2) <= BigRational::new(3.into(), 20.into()));
    assert!((limit - (3.0_f64 / 20.0).sqrt()).abs() < 1e-14);
    let before = bits(&flow);
    assert!(matches!(
        flow.step(TimeStep::Fixed(1.0)),
        Err(StepError::Unstable { .. })
    ));
    assert_eq!(bits(&flow), before);
    let mut cleared = flow.clone();
    cleared.clear_scalar_source();
    assert!(cleared.step_limit().is_infinite());
    let report = flow.step(TimeStep::Cfl(0.5)).unwrap();
    let ledger = report.scalar.unwrap();
    // Uniform c(t) = -t drives u_y(t) = -t² / 2 without a pressure gradient.
    let speed = -0.5 * report.dt.powi(2);
    assert!(
        largest(errors(&flow, |axis, _| [0.0, speed][axis])) <= 4.0 * f64::EPSILON * speed.abs()
    );
    assert_eq!(ledger.source, -32.0 * report.dt);
    assert!(ledger.residual().abs() < 1e-13);
    let with_source = flow.step_limit();
    flow.clear_scalar_source();
    assert!(flow.step_limit() > with_source);
}

#[test]
fn replacement_updates_the_peak_even_when_the_net_source_is_unchanged() {
    for n in [1, 4] {
        let mut flow = periodic([8.0, 4.0])
            .with_buoyancy([0.0, 1.0])
            .unwrap()
            .with_scalar_source(|[x, _]| if x < 4.0 { -1.0 } else { 1.0 })
            .unwrap();
        flow.set_threads(NonZeroUsize::new(n).unwrap()).unwrap();
        let limit = flow.step_limit();
        flow.set_scalar_source(|[_, y]| if y < 2.0 { 8.0 } else { -8.0 })
            .unwrap();
        // The integral is still zero. The cube root of the peak doubled.
        let reduced = flow.step_limit();
        assert!((reduced / limit - 0.5).abs() < 1e-14);
        let dt = BigRational::from_float(reduced).unwrap();
        assert!(dt.pow(2) <= BigRational::new(3.into(), 80.into()));
        let before = bits(&flow);
        assert!(matches!(
            flow.step(TimeStep::Fixed(limit)),
            Err(StepError::Unstable { .. })
        ));
        assert_eq!(bits(&flow), before);
        flow.set_scalar_source(|_| 0.0).unwrap();
        assert!(flow.step_limit().is_infinite());
    }
}

#[test]
fn internal_heating_can_leave_both_walls_extracting_heat_at_steady_state() {
    // With unit spacing and diffusivity, these four temperatures have
    // second difference -2, including the ghost samples at both walls.
    let grid = Domain::channel([8.0, 4.0]).unwrap();
    let mut flow = Flow::at_rest(grid, [8, 4], Viscosity::ZERO)
        .unwrap()
        .with_scalar(
            1.0,
            |_, side| Side::Held(if side == Wall::Lower { 4.0 } else { 0.0 }),
            |[_, y]| [5.5, 6.5, 5.5, 2.5][y as usize],
        )
        .unwrap()
        .with_scalar_source(|_| 2.0)
        .unwrap();
    let before = flow.scalar().unwrap().values().to_vec();
    let ledger = flow.step(TimeStep::Fixed(0.125)).unwrap().scalar.unwrap();
    assert_eq!(flow.scalar().unwrap().values(), before);
    assert_eq!((ledger.inflow, ledger.source), (-8.0, 8.0));
    assert_eq!(flow.scalar_flux(1, Wall::Lower), Some(-3.0));
    assert_eq!(flow.scalar_flux(1, Wall::Upper), Some(-5.0));
    assert_eq!(flow.nusselt(1), Some(1.0));
}

#[test]
fn a_corner_counts_the_source_and_both_wall_fluxes_at_zero_diffusivity() {
    let grid = Domain::cavity([4.0, 32.0], speed(0.0)).unwrap();
    let flow = Flow::at_rest(grid, [4; 2], Viscosity::ZERO)
        .unwrap()
        .with_scalar(0.0, |axis, _| Side::Flux([1.0, 64.0][axis]), |_| 0.0)
        .unwrap()
        .with_buoyancy([8.0, 0.0])
        .unwrap()
        .with_scalar_source(|[x, y]| if x < 1.0 && y < 8.0 { -27.0 } else { 0.0 })
        .unwrap();
    // Cube roots of peak rates 1, 8 and 27 sum to 6. With |b| = 8,
    // F² = 12² + 6² = 180, and R² = (10/3) F² = 600.
    let limit = flow.step_limit();
    let dt = BigRational::from_float(limit).unwrap();
    assert!(dt.pow(2) <= BigRational::new(1.into(), 600.into()));
    assert!((limit - 1.0 / 600.0_f64.sqrt()).abs() < 1e-14);
}

fn opposing(_: usize, wall: Wall) -> Side {
    Side::Flux(if wall == Wall::Lower { HUGE } else { -HUGE })
}

fn band(y: f64, middle: f64) -> f64 {
    if y < 1.0 {
        -HUGE
    } else if y < 2.0 {
        middle
    } else {
        HUGE
    }
}

#[test]
fn opposing_sources_preserve_weak_interior_heating_on_attach_and_replace() {
    let mut flow = Flow::at_rest(
        Domain::channel([8.0, 3.0]).unwrap(),
        [8, 3],
        Viscosity::ZERO,
    )
    .unwrap()
    .with_scalar(0.0, opposing, |_| 0.0)
    .unwrap()
    .with_scalar_source(|[_, y]| band(y, 1.0))
    .unwrap();
    for rate in [1.0, 2.0] {
        if rate == 2.0 {
            flow.set_scalar_source(|[_, y]| band(y, rate)).unwrap();
        }
        let ledger = flow.step(TimeStep::Fixed(1.0)).unwrap().scalar.unwrap();
        assert_eq!(ledger.inflow, 0.0);
        assert_eq!(ledger.source, 8.0 * rate);
        assert_eq!(ledger.after - ledger.before, ledger.source);
        assert_eq!(ledger.residual(), 0.0);
    }
}

#[test]
fn cancelling_sources_leave_insulated_diffusion_bit_exact() {
    let grid = Domain::channel([8.0, 3.0]).unwrap();
    let init = |[_, y]: [f64; 2]| if (1.0..2.0).contains(&y) { 1.0 } else { 0.0 };
    let bare = Flow::at_rest(grid, [8, 3], Viscosity::ZERO).unwrap();
    let mut expected = bare.clone().with_scalar(1.0, INSULATED, init).unwrap();
    let step = TimeStep::Fixed(0.125);
    let report = expected.step(step).unwrap();
    for n in [1, 4] {
        let mut actual = bare
            .clone()
            .with_scalar(1.0, opposing, init)
            .unwrap()
            .with_scalar_source(|[_, y]| band(y, 0.0))
            .unwrap();
        actual.set_threads(NonZeroUsize::new(n).unwrap()).unwrap();
        assert_eq!(actual.step(step).unwrap(), report);
        assert_eq!(bits(&actual), bits(&expected));
    }
}

#[test]
fn opposing_fluxes_leave_a_weak_corner_source_intact() {
    let grid = Domain::cavity([8.0; 2], speed(0.0)).unwrap();
    for n in [1, 4] {
        let edge = |x| !(1.0..7.0).contains(&x);
        let mut flow = Flow::at_rest(grid, [8; 2], Viscosity::ZERO)
            .unwrap()
            .with_scalar(0.0, |axis, _| Side::Flux([HUGE, -HUGE][axis]), |_| 0.0)
            .unwrap()
            .with_scalar_source(|[x, y]| match (edge(x), edge(y)) {
                (true, true) => 1.0,
                (true, false) => -HUGE,
                (false, true) => HUGE,
                (false, false) => 0.0,
            })
            .unwrap();
        flow.set_threads(NonZeroUsize::new(n).unwrap()).unwrap();
        let ledger = flow.step(TimeStep::Fixed(1.0)).unwrap().scalar.unwrap();
        assert_eq!(
            (ledger.before, ledger.after, ledger.source, ledger.inflow),
            (0.0, 4.0, 4.0, 0.0),
        );
        for i in [0, 7] {
            for j in [0, 7] {
                assert_eq!(flow.scalar().unwrap().get([i, j]), Some(1.0));
            }
        }
    }
}

#[test]
fn zero_ledgers_start_with_no_stored_energy_mass_or_transfers() {
    let scalar = ScalarLedger::ZERO;
    let mass = [scalar.before, scalar.after, scalar.inflow, scalar.source];
    assert_eq!(mass.map(f64::to_bits), [0; 4]);
    let energy = navier::flow::EnergyLedger::ZERO;
    let terms = [
        energy.before,
        energy.after,
        energy.dissipated,
        energy.wall_work,
        energy.force_work,
        energy.drag_work,
        energy.buoyancy_work,
        energy.driven_work,
    ];
    assert_eq!(terms.map(f64::to_bits), [0; 8]);
}

#[test]
fn cancelling_prefixes_need_not_fit_a_binary64_word() {
    let grid = Domain::channel([3.0; 2]).unwrap();
    let rows = |[x, y]: [f64; 2]| match (x.floor() as usize, y.floor() as usize) {
        (0, 0) | (1, 0) => 1e308,
        (1, 1) | (2, 0) => -1e308,
        _ => 0.0,
    };
    let bare = Flow::at_rest(grid, [3; 2], Viscosity::ZERO).unwrap();
    let initial = bare.clone().with_scalar(0.0, INSULATED, rows).unwrap();
    assert_eq!(initial.scalar().unwrap().get([1, 1]), Some(-1e308));
    let mut flow = bare
        .with_scalar(0.0, INSULATED, |_| 0.0)
        .unwrap()
        .with_scalar_source(rows)
        .unwrap();
    let ledger = flow.step(TimeStep::Fixed(0.25)).unwrap().scalar.unwrap();
    assert_eq!(ledger.source, 0.0);
    assert_eq!(ledger.after, 0.0);
    assert!(flow.scalar().unwrap().get([1, 1]).unwrap() < 0.0);
    let mut ledger = ScalarLedger::ZERO;
    ledger.before = -9e307;
    ledger.after = 9e307;
    ledger.inflow = 9e307;
    ledger.source = 9e307;
    assert_eq!(ledger.residual(), 0.0);
}

#[test]
fn step_and_volume_scale_the_exact_rate_before_rounding() {
    let pow = |e| 2.0_f64.powi(e);
    let h = pow(-200);
    let cases = [
        // The sum of rates overflows before volume scaling.
        ([1.0; 2], pow(1021), 0.5, pow(1020)),
        // The integral of rates rounds to zero before time scaling.
        ([8.0 * h, 4.0 * h], pow(-800), pow(400), pow(-795)),
    ];
    for (lengths, rate, dt, expected) in cases {
        for threads in [1, 4] {
            let mut flow = periodic(lengths).with_scalar_source(|_| rate).unwrap();
            flow.set_threads(NonZeroUsize::new(threads).unwrap())
                .unwrap();
            let ledger = flow.step(TimeStep::Fixed(dt)).unwrap().scalar.unwrap();
            assert_eq!(ledger.source, expected);
            assert_eq!(ledger.after, expected);
            assert_eq!(ledger.residual(), 0.0);
        }
    }
}

#[test]
fn a_nonfinite_step_integral_leaves_the_clock_and_scalar_retryable() {
    for threads in [1, 4] {
        retry_after_overflow(threads);
    }
}

fn retry_after_overflow(threads: usize) {
    let mut flow = periodic([8.0, 4.0])
        .with_scalar_source(|_| 2.0_f64.powi(1018))
        .unwrap();
    let mut reference = flow.clone();
    flow.set_threads(NonZeroUsize::new(threads).unwrap())
        .unwrap();
    let before = bits(&flow);
    // Every updated cell fits, but its integral over the domain does not.
    assert!(matches!(
        flow.step(TimeStep::Fixed(2.0)),
        Err(StepError::Nonfinite { .. })
    ));
    assert_eq!(bits(&flow), before);
    let step = TimeStep::Fixed(0.25);
    assert_eq!(flow.step(step).unwrap(), reference.step(step).unwrap());
    assert_eq!(bits(&flow), bits(&reference));
}

#[test]
fn the_last_short_slab_cancels_the_first_across_thread_changes() {
    let domain = Domain::periodic([17.0, 5.0, 3.0]).unwrap();
    let mut serial = Flow::at_rest(domain, [17, 5, 3], Viscosity::ZERO)
        .unwrap()
        .with_scalar(0.0, INSULATED, |_| 0.0)
        .unwrap()
        .with_scalar_source(|[x, _, _]| match x as usize {
            0 => 2.0_f64.powi(80),
            16 => -2.0_f64.powi(80),
            _ => 1.0,
        })
        .unwrap();
    let mut pooled = serial.clone();
    let dt = 0.125;
    let change = 15.0 * 5.0 * 3.0 * dt;
    let mut before = 0.0;
    for threads in [3, 7, 9, 1, 2, 2] {
        pooled
            .set_threads(NonZeroUsize::new(threads).unwrap())
            .unwrap();
        let report = serial.step(TimeStep::Fixed(dt)).unwrap();
        let actual = pooled.step(TimeStep::Fixed(dt)).unwrap();
        assert_eq!(report, actual);
        assert_eq!(bits(&serial), bits(&pooled));
        let ledger = actual.scalar.unwrap();
        assert_eq!(ledger.before, before);
        assert_eq!(ledger.source, change);
        assert_eq!(ledger.after, before + change);
        assert_eq!(ledger.residual(), 0.0);
        before = ledger.after;
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(48))]

    /// With no transport, the result is the sum of the interior rows
    /// even when a worker's local sum rounds away every one of them.
    #[test]
    fn pooled_integrals_retain_weak_rows_without_a_source(
        rows in proptest::collection::vec(-65536_i32..=65536, 3..38),
        exponent in 90_i32..=850,
        threads in 2_usize..8,
    ) {
        let layers = rows.len() + 2;
        let domain = Domain::periodic([layers as f64, 3.0]).unwrap();
        let large = 2.0_f64.powi(exponent);
        let mut flow = Flow::at_rest(domain, [layers, 3], Viscosity::ZERO)
            .unwrap()
            .with_scalar(0.0, INSULATED, |[x, _]| match x as usize {
                0 => large,
                i if i == layers - 1 => -large,
                i => f64::from(rows[i - 1]) / 256.0,
            })
            .unwrap();
        flow.set_threads(NonZeroUsize::new(threads).unwrap()).unwrap();
        let expected = 3.0 * f64::from(rows.iter().sum::<i32>()) / 256.0;
        for _ in 0..2 {
            let ledger = flow.step(TimeStep::Fixed(0.25)).unwrap().scalar.unwrap();
            prop_assert_eq!(ledger.before.to_bits(), expected.to_bits());
            prop_assert_eq!(ledger.after.to_bits(), expected.to_bits());
            prop_assert_eq!(ledger.residual(), 0.0);
        }
    }
}

fn mixed_weak_inflow(held_at: Wall, exponent: i32, threads: usize) {
    // The held boundary produces a rate below the subnormal range. The
    // independent inflow sum can still see it after time scaling.
    let held = 2.0_f64.powi(exponent - 1);
    let flux = -f64::from_bits(1);
    let mut flow = Flow::at_rest(
        Domain::channel([8.0, 4.0]).unwrap(),
        [8, 4],
        Viscosity::ZERO,
    )
    .unwrap()
    .with_scalar(
        2.0_f64.powi(-1000),
        |_, wall| {
            if wall == held_at {
                Side::Held(held)
            } else {
                Side::Flux(flux)
            }
        },
        |_| 0.0,
    )
    .unwrap();
    flow.set_threads(NonZeroUsize::new(threads).unwrap())
        .unwrap();
    assert_eq!(flow.scalar_flux(1, held_at), Some(0.0));
    let ledger = flow
        .step(TimeStep::Fixed(2.0_f64.powi(100)))
        .unwrap()
        .scalar
        .unwrap();
    let from_flux = -2.0_f64.powi(-971);
    let from_held = 2.0_f64.powi(exponent - 897);
    assert_eq!(ledger.inflow, from_flux + from_held);
    assert_eq!(ledger.after, from_flux);
    assert_eq!(ledger.residual(), -from_held);
}

#[test]
fn held_gradient_underflow_survives_a_mixed_wall_step() {
    for threads in [1, 4] {
        for wall in [Wall::Lower, Wall::Upper] {
            mixed_weak_inflow(wall, -100, threads);
            mixed_weak_inflow(wall, -126, threads);
        }
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(40))]

    #[test]
    fn scalar_side_edits_agree_with_the_last_valid_prescription(
        edits in proptest::collection::vec((any::<bool>(), 0u8..5, -500i16..500), 1..24)
    ) {
        let domain = Domain::free_slip_channel([2.0, 1.0, 1.5]).unwrap();
        let bare = Flow::at_rest(domain, [6, 4, 5], Viscosity::ZERO).unwrap();
        let initial = |[x, y, z]: [f64; 3]| x * y - z;
        let mut updated = bare.clone().with_scalar(0.1, INSULATED, initial).unwrap();
        let mut expected = [Side::Insulated; 2];
        for (upper, tag, magnitude) in edits {
            let wall = if upper { Wall::Upper } else { Wall::Lower };
            let value = f64::from(magnitude) / 16.0;
            let side = match tag {
                0 => Side::Insulated,
                1 => Side::Flux(value),
                2 => Side::Held(value),
                3 => Side::Held(f64::NAN),
                _ => Side::Flux(f64::NEG_INFINITY),
            };
            let result = updated.set_scalar_side(1, wall, side);
            prop_assert_eq!(result.is_ok(), tag < 3);
            if tag < 3 {
                expected[usize::from(upper)] = side;
            }
            prop_assert_eq!(updated.scalar_side(1, wall), Some(expected[usize::from(upper)]));
        }
        let mut fresh = bare.with_scalar(0.1, |_, w| expected[usize::from(w == Wall::Upper)], initial).unwrap();
        let step = TimeStep::Cfl(0.25);
        prop_assert_eq!(updated.step(step).unwrap(), fresh.step(step).unwrap());
        prop_assert_eq!(updated.scalar().unwrap().values(), fresh.scalar().unwrap().values());
    }
    #[test]
    fn mixed_wall_inflow_uses_the_three_distinct_gradient_samples(
        initial in prop::array::uniform4(-256_i16..256),
        boundary in -256_i16..256,
        flux in -256_i16..256,
        diffusivity in 0_u8..5,
        reversed in any::<bool>(),
    ) {
        let [a, b, c, _] = initial.map(f64::from);
        let (held, flux, k) = (f64::from(boundary), f64::from(flux), f64::from(diffusivity) / 4.0);
        let wall = if reversed { Wall::Upper } else { Wall::Lower };
        let mut flow = Flow::at_rest(Domain::channel([8.0, 4.0]).unwrap(), [8, 4], Viscosity::ZERO)
            .unwrap()
            .with_scalar(
                k,
                |_, end| if end == wall { Side::Held(held) } else { Side::Flux(flux) },
                |[_, y]| f64::from(initial[if reversed { 3 - y as usize } else { y as usize }]),
            ).unwrap();
        // Unit spacing, no flow. Only the first three layers can affect
        // the held gradient before the third stage. All are exact dyadics.
        let dt = 0.125;
        let inward = |x| 2.0 * k * (held - x);
        let rate = |x, y| inward(x) + k * (y - x);
        let a2 = a + dt * rate(a, b);
        let b2 = b + dt * k * (a - 2.0 * b + c);
        let a3 = a + 0.25 * (a2 - a + dt * rate(a2, b2));
        let net = |x| inward(x) + flux;
        // The area and dt cancel. Only division by six can round.
        let expected: f64 = (net(a) + net(a2) + 4.0 * net(a3)) / 6.0;
        let ledger = flow.step(TimeStep::Fixed(dt)).unwrap().scalar.unwrap();
        prop_assert_eq!(ledger.inflow.to_bits(), expected.to_bits());
    }
}

#[test]
fn inflow_divides_cell_volume_before_scaling_by_face_count() {
    let mut flow = Flow::at_rest(
        Domain::channel([1.7, 1.5]).unwrap(),
        [10, 4],
        Viscosity::ZERO,
    )
    .unwrap()
    .with_scalar(
        0.0,
        |_, wall| match wall {
            Wall::Lower => Side::Flux(1.0),
            Wall::Upper => Side::Insulated,
        },
        |_| 0.0,
    )
    .unwrap();
    // Unit time and flux expose the area word. Multiplying the volume
    // first or using the stored inverse would give either of two lower words.
    let ledger = flow.step(TimeStep::Fixed(1.0)).unwrap().scalar.unwrap();
    assert_eq!(ledger.inflow.to_bits(), 1.7_f64.next_up().to_bits());
}

#[test]
fn changing_scalar_sides_updates_ghosts_and_buoyancy_before_the_next_step() {
    let domain = Domain::half_channel([2.0, 1.0]).unwrap();
    let bare = Flow::at_rest(domain, [24, 8], Viscosity::new(0.04).unwrap()).unwrap();
    let state = |lower, upper| {
        bare.clone()
            .with_scalar(
                0.1,
                |_, wall| if wall == Wall::Lower { lower } else { upper },
                |[x, y]| x * y,
            )
            .unwrap()
            .with_scalar_source(|[x, y]| x - y)
            .unwrap()
            .with_body_force(|a, [_, y]| if a == 0 { y } else { 0.0 })
            .unwrap()
    };
    for (lo, hi) in [
        (Side::Held(2.0), Side::Held(-1.0)),
        (Side::Insulated, Side::Flux(0.0)),
        (Side::Flux(100.0), Side::Held(1.0)),
    ] {
        let mut flow = state(Side::Held(-1.0), Side::Held(2.0));
        flow.set_threads(3.try_into().unwrap()).unwrap();
        flow.set_scalar_side(1, Wall::Lower, lo).unwrap();
        flow.set_scalar_side(1, Wall::Upper, hi).unwrap();
        flow.set_buoyancy([0.125, 1.5]).unwrap();
        let mut fresh = state(lo, hi).with_buoyancy([0.125, 1.5]).unwrap();
        assert_eq!(flow.scalar_side(0, Wall::Upper), None);
        assert_eq!(flow.nusselt(1), fresh.nusselt(1));
        for wall in [Wall::Lower, Wall::Upper] {
            assert_eq!(flow.scalar_side(1, wall), fresh.scalar_side(1, wall));
            assert_eq!(flow.scalar_flux(1, wall), fresh.scalar_flux(1, wall));
        }
        assert_eq!(flow.step_limit().to_bits(), fresh.step_limit().to_bits());
        let pressure = |f: &Flow<2>| {
            f.pressure()
                .unwrap()
                .values()
                .iter()
                .map(|x| x.to_bits())
                .collect::<Vec<_>>()
        };
        assert_eq!(pressure(&flow), pressure(&fresh));
        let step = TimeStep::Cfl(0.5);
        assert_eq!(flow.step(step).unwrap(), fresh.step(step).unwrap());
        assert_eq!(
            flow.scalar().unwrap().values(),
            fresh.scalar().unwrap().values()
        );
    }
}

#[test]
fn refused_scalar_side_or_buoyancy_leaves_the_next_step_unchanged() {
    let domain = Domain::channel([1.0; 2]).unwrap();
    let mut flow = Flow::at_rest(domain, [8; 2], Viscosity::ZERO).unwrap();
    assert_eq!(flow.scalar_side(1, Wall::Lower), None);
    assert_eq!(
        flow.set_scalar_side(1, Wall::Lower, Side::Held(0.0)),
        Err(FlowError::NoScalar)
    );
    assert_eq!(flow.set_buoyancy([1.0; 2]), Err(FlowError::NoScalar));
    let mut flow = flow
        .with_scalar(0.05, |_, _| Side::Held(-0.5), |x| x[1])
        .unwrap()
        .with_buoyancy([1.0, -0.25])
        .unwrap();
    let mut baseline = flow.clone();
    for axis in [0, 2, usize::MAX] {
        assert!(
            flow.set_scalar_side(axis, Wall::Lower, Side::Insulated)
                .is_err()
        );
    }
    for value in [f64::INFINITY, f64::NEG_INFINITY, f64::NAN] {
        for side in [Side::Held(value), Side::Flux(value)] {
            assert!(flow.set_scalar_side(1, Wall::Upper, side).is_err());
        }
        assert!(flow.set_buoyancy([2.0, value]).is_err());
    }
    assert_eq!(flow.buoyancy(), baseline.buoyancy());
    assert_eq!(flow.scalar_side(1, Wall::Upper), Some(Side::Held(-0.5)));
    let step = TimeStep::Cfl(0.5);
    assert_eq!(flow.step(step).unwrap(), baseline.step(step).unwrap());
    assert_eq!(
        flow.scalar().unwrap().values(),
        baseline.scalar().unwrap().values()
    );
}
