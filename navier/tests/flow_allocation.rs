//! Steps and integrals must not allocate, and a field that does not fit must be an
//! error. The allocator counts and refuses for the thread that asks, so the test
//! harness does not disturb it.
use std::{
    alloc::{GlobalAlloc, Layout, System},
    cell::Cell,
    num::NonZeroUsize,
};

use navier::flow::{
    Domain, FieldAverager, Flow, FlowError, PlanarProfile, ProfileAverager, ProfileError, Side,
    TimeStep, Viscosity, Wall, WallSpeed,
    diagnostics::{SpectrumError, enstrophy, q_criterion, spectrum, vorticity, vorticity3},
};

thread_local! {
    // Const, so that reading it does not allocate.
    static CALLS: Cell<usize> = const { Cell::new(0) };
    /// Larger requests, in bytes, fail.
    static LIMIT: Cell<usize> = const { Cell::new(usize::MAX) };
    /// Reject just the nth allocation or reallocation. Zero disables rejection.
    static REFUSE: Cell<usize> = const { Cell::new(0) };
}

struct Counting;

fn count() {
    // A thread that is shutting down has nothing left to count.
    let _ = CALLS.try_with(|calls| calls.set(calls.get().wrapping_add(1)));
}

fn admits(bytes: usize) -> bool {
    let reject = REFUSE
        .try_with(|n| {
            let remaining = n.get();
            n.set(remaining.saturating_sub(1));
            remaining == 1
        })
        .unwrap_or(false);
    !reject && LIMIT.try_with(|limit| bytes <= limit.get()).unwrap_or(true)
}

// SAFETY: every call goes to `System` unchanged or fails, as the trait allows.
unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        count();
        if !admits(layout.size()) {
            return std::ptr::null_mut();
        }
        unsafe { System.alloc(layout) }
    }

    unsafe fn dealloc(&self, pointer: *mut u8, layout: Layout) {
        count();
        unsafe { System.dealloc(pointer, layout) }
    }

    unsafe fn realloc(&self, pointer: *mut u8, layout: Layout, size: usize) -> *mut u8 {
        count();
        if !admits(size) {
            return std::ptr::null_mut();
        }
        unsafe { System.realloc(pointer, layout, size) }
    }
}

#[global_allocator]
static ALLOCATOR: Counting = Counting;

fn allocator_calls(run: impl FnOnce()) -> usize {
    let before = CALLS.get();
    run();
    CALLS.get() - before
}

fn with_limit(bytes: usize, run: impl FnOnce()) {
    /// Lifts the limit even if `run` panics.
    struct Limited;
    impl Drop for Limited {
        fn drop(&mut self) {
            LIMIT.set(usize::MAX);
        }
    }
    LIMIT.set(bytes);
    let _limited = Limited;
    run();
}

fn steps_do_not_allocate<const D: usize>(domain: Domain<D>, cells: [usize; D], carry_scalar: bool) {
    let mut flow = Flow::new(domain, cells, Viscosity::new(0.01).unwrap(), |axis, x| {
        (axis as f64 + x.iter().sum::<f64>()).sin()
    })
    .unwrap()
    .with_force([0.1; D])
    .unwrap()
    .with_body(10.0, |x| (x[0] - 0.5).hypot(x[1] - 0.5) - 0.2)
    .unwrap();
    if carry_scalar {
        flow = flow
            .with_scalar(0.01, |_, _| Side::Held(1.0), |x| x[0])
            .unwrap()
            .with_buoyancy([0.1; D])
            .unwrap();
    }
    let calls = allocator_calls(|| {
        flow.run_until(2.5 * flow.step_limit(), TimeStep::Cfl(0.9), |_, _| {})
            .unwrap();
        flow.step(TimeStep::Cfl(0.9)).unwrap();
        // A refusal is as silent as a step.
        flow.step(TimeStep::Cfl(2.0)).unwrap_err();
        // So is the number of threads that it already has.
        flow.set_threads(flow.threads()).unwrap();
    });
    assert!(flow.steps() >= 4);
    assert_eq!(calls, 0);
}

#[test]
fn whole_grid_statistics_need_no_field_copy() {
    let flow = navier::flow::Case::RayleighBenard {
        rayleigh: 2500.0,
        prandtl: 1.0,
        aspect: 2.0,
        perturbation: 1e-6,
    }
    .build([16, 8])
    .unwrap();
    assert_eq!(
        allocator_calls(|| {
            assert_eq!(flow.bulk_velocity(), [0.0, 0.0]);
            assert!(flow.scalar_statistics().unwrap().variance > 0.0);
        }),
        0
    );
}

#[test]
fn cell_velocity_reuses_one_field_and_refuses_allocation_failure() {
    let flow = Flow::at_rest(
        Domain::periodic([1.0; 3]).unwrap(),
        [4, 5, 6],
        Viscosity::new(0.0).unwrap(),
    )
    .unwrap();
    let mut field = flow.cell_velocity(0).unwrap();
    assert_eq!(
        allocator_calls(|| {
            for axis in 0..3 {
                flow.cell_velocity_into(axis, &mut field).unwrap();
            }
        }),
        0
    );
    with_limit(0, || {
        assert!(matches!(
            flow.cell_velocity(1),
            Err(navier::flow::CellVelocityError::Memory(_))
        ));
        assert!(matches!(
            flow.cell_velocity(3),
            Err(navier::flow::CellVelocityError::Axis { .. })
        ));
    });
}

#[test]
fn line_probe_sampling_reuses_its_stencils() {
    let flow = navier::flow::Case::LidDrivenCavity { reynolds: 100.0 }
        .build([8; 2])
        .unwrap();
    let line = flow.probe_line([0.5, 0.0], [0.5, 1.0], 17).unwrap();
    let pressure = flow.pressure().unwrap();
    let calls = allocator_calls(|| {
        for (_, sample) in line.sample_flow(&flow).unwrap() {
            assert!(sample.velocity[0].is_finite());
        }
        for (_, p) in line.cells(&pressure).unwrap() {
            assert!(p.is_finite());
        }
    });
    assert_eq!(calls, 0);
    with_limit(0, || {
        assert!(matches!(
            flow.probe_line([0.0; 2], [1.0; 2], 8),
            Err(navier::flow::LineProbeError::Memory(_))
        ));
    });
}

#[test]
fn point_probe_does_not_touch_the_heap_on_sample() {
    let domain = Domain::couette([2.0, 1.0], WallSpeed::new(1.0).unwrap()).unwrap();
    let sides = |_, wall| Side::Held(if wall == Wall::Lower { 1.0 } else { 0.0 });
    let mut flow = Flow::at_rest(domain, [8, 6], Viscosity::new(0.05).unwrap())
        .unwrap()
        .with_scalar(0.05, sides, |[_, y]| 1.0 - y)
        .unwrap();
    let layout = *flow.layout();
    let probe = flow.probe([0.7, 0.4]).unwrap();
    let mut profile = PlanarProfile::new(&layout, 1).unwrap();
    let mut favg = FieldAverager::new(&layout).unwrap();
    let mut pavg = flow.profile_averager(1).unwrap();
    let mut pavg_from_profile = ProfileAverager::new(&layout, 1).unwrap();
    let mut rms_cells = navier::flow::Cells::zeros(&layout).unwrap();
    let mut rms_vel = [[0.0; 2]; 6];
    let mut rms_scalar = [0.0; 6];

    let calls = allocator_calls(|| {
        flow.advance_to(0.125, TimeStep::Cfl(0.5)).unwrap();
        for _ in 0..3 {
            flow.step(TimeStep::Cfl(0.5)).unwrap();
            let sample = probe.sample_flow(&flow).unwrap();
            assert!(sample.velocity[0].is_finite() && sample.scalar.unwrap().is_finite());
            profile.sample_into(&flow).unwrap();
            favg.record(flow.scalar().unwrap()).unwrap();
            favg.rms_into(&mut rms_cells).unwrap();
            pavg.record_flow(&flow).unwrap();
            pavg_from_profile.record_profile(&profile).unwrap();
            pavg.temporal_rms_velocity_into(&mut rms_vel).unwrap();
            pavg.temporal_rms_scalar_into(&mut rms_scalar).unwrap();
        }
    });
    assert_eq!(calls, 0);
    assert_eq!(favg.samples(), 3);
    assert_eq!(pavg.samples(), 3);
    assert_eq!(pavg_from_profile.samples(), 3);
    assert_eq!(pavg.mean_velocity(), pavg_from_profile.mean_velocity());
    assert_eq!(
        pavg.mean_scalar_flux(),
        pavg_from_profile.mean_scalar_flux()
    );

    // Constructor allocation refusal: cap below one buffer and verify fallible Memory errors.
    with_limit(0, || {
        assert!(matches!(
            PlanarProfile::new(&layout, 1),
            Err(ProfileError::Memory(_))
        ));
        assert!(FieldAverager::new(&layout).is_err());
        assert!(matches!(
            ProfileAverager::new(&layout, 1),
            Err(ProfileError::Memory(_))
        ));
    });
}

#[test]
fn trace_storage_is_fallible_and_reused_for_measurement_and_queries() {
    use navier::flow::diagnostics::{Trace, TraceError};

    with_limit(64, || {
        assert!(matches!(Trace::new(32), Err(TraceError::Memory(_))))
    });
    let mut trace = Trace::new(64).unwrap();
    let calls = allocator_calls(|| {
        for i in 0..64 {
            trace.record(f64::from(i), f64::from(i % 4)).unwrap();
        }
        assert_eq!(trace.is_steady(8, 1.0, 0.0).unwrap(), Some(false));
        assert_eq!(trace.time_mean(8).unwrap(), Some(1.5));
        assert_eq!(trace.time_integral(8).unwrap(), Some(10.5));
        std::hint::black_box(trace.oscillation());
        trace.reset();
        trace.record(0.0, 0.0).unwrap();
    });
    assert_eq!(calls, 0);
}

#[test]
fn physical_time_sampling_does_not_touch_the_heap() {
    let domain = Domain::periodic([1.0; 2]).unwrap();
    let mut flow = Flow::at_rest(domain, [8; 2], Viscosity::ZERO).unwrap();
    let mut layers = flow.profile_averager(1).unwrap();
    let calls = allocator_calls(|| {
        let mut run = flow.sample_every(0.125, 6, TimeStep::Fixed(0.03)).unwrap();
        while let Some(state) = run.next_sample().unwrap() {
            layers.record_flow(state).unwrap();
        }
    });
    assert_eq!(calls, 0);
    assert_eq!(layers.samples(), 6);
    assert_eq!(flow.time(), 0.75);
}

#[test]
fn step_boundary_mutators_do_not_touch_the_heap() {
    for threads in [1usize, 4] {
        let domain = Domain::couette([2.0, 1.0], WallSpeed::new(1.0).unwrap()).unwrap();
        let sides = |_, wall| Side::Held(if wall == Wall::Lower { 1.0 } else { 0.0 });
        let mut flow = Flow::at_rest(domain, [8, 6], Viscosity::new(0.05).unwrap())
            .unwrap()
            .with_body_force(|axis, [x, _]| if axis == 0 { x.sin() } else { 0.0 })
            .unwrap()
            .with_drag(
                |axis, [x, _]| if axis == 0 && x < 0.5 { 2.0 } else { 0.0 },
                |_, _| 0.0,
            )
            .unwrap()
            .with_scalar(0.05, sides, |[_, y]| 1.0 - y)
            .unwrap()
            .with_scalar_source(|[x, _]| x)
            .unwrap();
        flow.set_threads(NonZeroUsize::new(threads).unwrap())
            .unwrap();
        let calls = allocator_calls(|| {
            flow.set_force([0.5, -0.2]).unwrap();
            flow.set_body_force(|axis, [_, y]| if axis == 0 { y.cos() } else { 0.0 })
                .unwrap();
            flow.set_wall_velocity(1, Wall::Upper, [2.0, 0.0]).unwrap();
            flow.set_scalar_source(|[x, y]| x - y).unwrap();
            flow.set_buoyancy([0.0, 0.25]).unwrap();
            flow.set_scalar_side(1, Wall::Lower, Side::Flux(-0.25))
                .unwrap();
            let _ = flow.set_buoyancy([f64::NAN, 0.0]).unwrap_err();
            let _ = flow
                .set_scalar_side(1, Wall::Upper, Side::Held(f64::INFINITY))
                .unwrap_err();
            let _ = flow.set_scalar_source(|_| f64::NAN).unwrap_err();
            let _ = flow.set_force([f64::NAN, 0.0]).unwrap_err();
            let _ = flow
                .set_body_force(|axis, _| if axis == 0 { f64::NAN } else { 0.0 })
                .unwrap_err();
            let _ = flow
                .set_wall_velocity(0, Wall::Lower, [0.0, 1.0])
                .unwrap_err();
            flow.step(TimeStep::Cfl(0.5)).unwrap();
        });
        assert_eq!(calls, 0, "threads={threads} allocated during mutators/step");
    }
}

#[test]
fn every_fork_reservation_can_fail_without_disturbing_the_source() {
    let mut flow = Flow::at_rest(
        Domain::half_channel([1.0; 3]).unwrap(),
        [7, 6, 5],
        Viscosity::new(0.01).unwrap(),
    )
    .unwrap()
    .with_scalar(0.01, |_, _| Side::Held(0.5), |p| p[1])
    .unwrap()
    .with_scalar_source(|p| p[2])
    .unwrap()
    .with_body_force(|a, p| p[a])
    .unwrap()
    .with_drag(|_, _| 0.75, |_, p| p[1])
    .unwrap();
    flow.set_threads(3.try_into().unwrap()).unwrap();
    let step = TimeStep::Cfl(0.5);
    flow.step(step).unwrap();
    let mut control = flow.try_fork().unwrap();

    // The successful run counts deallocations too, so this is an upper bound.
    let calls = allocator_calls(|| drop(flow.try_fork().unwrap()));
    for n in 1..=calls + 1 {
        REFUSE.set(n);
        let result = flow.try_fork();
        let rejected = REFUSE.replace(0) == 0;
        if !rejected {
            assert!(n > 1 && result.is_ok());
            break;
        }
        assert!(matches!(result, Err(FlowError::Memory(_))), "request {n}");
    }
    assert_eq!(flow.threads().get(), 3);
    assert_eq!(flow.step(step).unwrap(), control.step(step).unwrap());
    assert_eq!(
        flow.scalar().unwrap().values(),
        control.scalar().unwrap().values()
    );
    for ((_, a), (_, b)) in flow
        .velocity()
        .faces()
        .rows()
        .zip(control.velocity().faces().rows())
    {
        assert_eq!(a, b);
    }
}

#[test]
fn a_failed_body_force_attachment_leaves_a_pooled_channel_usable() {
    let domain = Domain::channel([1.0; 2]).unwrap();
    let mut flow = Flow::at_rest(domain, [8, 4], Viscosity::new(0.05).unwrap()).unwrap();
    flow.set_threads(NonZeroUsize::new(4).unwrap()).unwrap();
    // The face blocks fit in 1024 bytes each. The shared exact extrema do not.
    for cap in [0, 1024] {
        with_limit(cap, || {
            let result = flow.set_body_force(|axis, x| x[axis]);
            assert!(matches!(result, Err(FlowError::Memory(_))));
        });
        assert!(flow.body_force().is_none());
        flow.step(TimeStep::Cfl(0.5)).unwrap();
        assert_eq!(flow.kinetic_energy(), 0.0);
    }
    flow.set_body_force(|axis, x| x[axis]).unwrap();
    assert_eq!(
        allocator_calls(|| {
            flow.step(TimeStep::Cfl(0.5)).unwrap();
        }),
        0
    );
}

#[test]
fn a_failed_source_attachment_preserves_the_pooled_scalar() {
    let mut flow = Flow::at_rest(Domain::channel([1.0; 2]).unwrap(), [8, 4], Viscosity::ZERO)
        .unwrap()
        .with_scalar(0.0, |_, _| Side::Insulated, |_| 1.0)
        .unwrap();
    flow.set_threads(NonZeroUsize::new(4).unwrap()).unwrap();
    with_limit(0, || {
        assert!(matches!(
            flow.set_scalar_source(|_| 2.0),
            Err(FlowError::Memory(_))
        ));
    });
    assert!(flow.scalar_source().is_none());
    let step = TimeStep::Fixed(0.5);
    assert_eq!(flow.step(step).unwrap().scalar.unwrap().after, 1.0);
    flow.set_scalar_source(|_| 2.0).unwrap();
    assert_eq!(flow.step(step).unwrap().scalar.unwrap().after, 2.0);
    flow.clear_scalar_source();
    with_limit(0, || {
        assert!(matches!(
            flow.set_scalar_source(|_| 3.0),
            Err(FlowError::Memory(_))
        ));
    });
    assert!(flow.scalar_source().is_none());
    assert_eq!(flow.step(step).unwrap().scalar.unwrap().after, 2.0);
}

#[test]
fn steps_do_not_touch_the_heap() {
    assert_eq!(
        allocator_calls(|| drop(std::hint::black_box(vec![1_u8; 64]))),
        2
    );
    let lid = WallSpeed::new(1.0).unwrap();
    // Smooth and prime lengths take different transforms with different scratch.
    for carry_scalar in [false, true] {
        steps_do_not_allocate(Domain::periodic([1.0; 2]).unwrap(), [97, 12], carry_scalar);
        steps_do_not_allocate(
            Domain::cavity([1.0; 2], lid).unwrap(),
            [23, 97],
            carry_scalar,
        );
        steps_do_not_allocate(
            Domain::couette([1.0; 3], lid).unwrap(),
            [12, 23, 5],
            carry_scalar,
        );
    }
}

#[test]
fn a_grid_beyond_the_solver_is_refused_before_its_fields_exist() {
    let domain = Domain::periodic([1e10, 1.0]).unwrap();
    let mut refused = None;
    let calls = allocator_calls(|| {
        refused = Flow::at_rest(domain, [12, 9], Viscosity::ZERO).err();
    });
    assert_eq!((refused, calls), (Some(FlowError::Spacing), 0));
}

#[test]
fn integrals_do_not_touch_the_heap() {
    fn check<const D: usize>(cells: [usize; D]) {
        let domain = Domain::couette([1.0; D], WallSpeed::new(1.0).unwrap()).unwrap();
        let plates = |_, wall| Side::Held(if wall == Wall::Lower { 1.0 } else { 0.0 });
        let flow = Flow::at_rest(domain, cells, Viscosity::new(0.1).unwrap())
            .unwrap()
            .with_drag(|_, _| 1.0, |_, _| -1.0)
            .unwrap()
            .with_scalar(0.1, plates, |x| 1.0 - x[1])
            .unwrap();
        let mut found = [0.0; 8];
        let calls = allocator_calls(|| {
            found = [
                enstrophy(flow.velocity()),
                flow.dissipation(),
                flow.wall_power(),
                flow.wall_shear(1, Wall::Upper).unwrap()[0],
                flow.friction_reynolds(1, Wall::Upper).unwrap(),
                flow.drag_force(0).unwrap()[0],
                flow.scalar_flux(1, Wall::Lower).unwrap(),
                flow.nusselt(1).unwrap(),
            ];
        });
        assert!(found.iter().all(|value| *value > 0.0));
        assert_eq!(calls, 0);
    }
    check([5, 6]);
    check([5, 6, 7]);
}

#[test]
fn a_field_that_does_not_fit_is_an_error() {
    fn still<const D: usize>(lengths: [f64; D], cells: [usize; D]) -> Flow<D> {
        let domain = Domain::periodic(lengths).unwrap();
        Flow::at_rest(domain, cells, Viscosity::ZERO).unwrap()
    }
    let (plane, space) = (still([1.0; 2], [64; 2]), still([1.0; 3], [16; 3]));
    let field = size_of::<f64>() * 4096;
    for (limit, fits) in [(field, true), (field - 1, false)] {
        with_limit(limit, || {
            assert_eq!(vorticity(plane.velocity()).is_ok(), fits);
            assert_eq!(vorticity3(space.velocity()).is_ok(), fits);
            assert_eq!(q_criterion(space.velocity()).is_ok(), fits);
            let found = spectrum(space.velocity());
            assert_eq!(found.is_ok(), fits);
            assert_eq!(matches!(found, Err(SpectrumError::Memory(_))), !fits);
        });
    }
    // Three pairs of long lines are larger than the field. The plan is smaller.
    let thin = still([4096.0, 5.0], [4096, 5]);
    let field = size_of::<f64>() * 5 * 4096;
    for (limit, fits) in [(2 * field, true), (field, false)] {
        with_limit(limit, || {
            assert!(vorticity(thin.velocity()).is_ok());
            let found = spectrum(thin.velocity());
            assert_eq!(found.is_ok(), fits);
            assert_eq!(matches!(found, Err(SpectrumError::Memory(_))), !fits);
        });
    }
    // Few cells, but four million shells.
    let long = still([1e6, 1.0], [12, 9]);
    with_limit(1 << 20, || {
        let found = spectrum(long.velocity());
        assert!(matches!(found, Err(SpectrumError::Memory(_))));
    });
}

/// The list of the drags takes more memory than the one face that this drag holds.
#[test]
fn a_small_drag_that_does_not_fit_is_an_error() {
    let domain = Domain::periodic([1.0; 2]).unwrap();
    let flow = Flow::at_rest(domain, [4; 2], Viscosity::ZERO).unwrap();
    let limits = (0..=2048).step_by(16);
    let flows: Vec<_> = limits.map(|limit| (limit, flow.clone())).collect();
    let mut fits = Vec::with_capacity(flows.len());
    for (limit, flow) in flows {
        with_limit(limit, || {
            let corner = |axis: usize, [x, y]: [f64; 2]| {
                f64::from(u8::from(axis == 0 && x == 0.0 && y < 0.25))
            };
            let held = flow.with_drag(corner, |_, _| 0.0);
            assert!(matches!(held, Ok(_) | Err(FlowError::Memory(_))));
            fits.push(held.is_ok());
        });
    }
    assert!(fits.is_sorted() && !fits[0] && fits[fits.len() - 1]);
}

#[test]
fn threads_that_do_not_fit_leave_the_flow_as_it_was() {
    let domain = Domain::periodic([1.0; 2]).unwrap();
    let speed = |axis: usize, x: [f64; 2]| (axis as f64 + x[0] + 2.0 * x[1]).sin();
    let start = Flow::new(domain, [16, 9], Viscosity::new(0.01).unwrap(), speed).unwrap();
    let step = |mut flow: Flow<2>| {
        let report = flow.step(TimeStep::Cfl(0.5)).unwrap();
        (format!("{report:?}"), format!("{:?}", flow.velocity()))
    };
    let after = step(start.clone());
    let mut fits = Vec::with_capacity(65);
    for limit in (0..=1 << 14).step_by(1 << 8) {
        let mut flow = start.clone();
        let mut taken = false;
        with_limit(limit, || {
            taken = flow.set_threads(NonZeroUsize::new(4).unwrap()).is_ok();
        });
        assert_eq!(flow.threads().get(), if taken { 4 } else { 1 });
        assert_eq!(step(flow), after);
        fits.push(taken);
    }
    assert!(fits.is_sorted() && !fits[0] && fits[fits.len() - 1]);
}

#[test]
fn set_threads_reuses_transposed_scratch() {
    let domain = Domain::periodic([1.0; 2]).unwrap();
    let speed = |axis: usize, x: [f64; 2]| (axis as f64 + x[0] + 2.0 * x[1]).sin();
    let mut flow = Flow::new(domain, [256, 128], Viscosity::new(0.01).unwrap(), speed).unwrap();
    let mut single = flow.clone();
    // Each axis-0 batch on [256, 128] is 16 * 256 * 16 = 64 KiB; capping below one batch
    // ensures `set_threads` cannot reallocate any transposed batch buffer.
    let one_batch_bytes = 16 * 256 * (2 * size_of::<f64>());
    with_limit(one_batch_bytes / 2, || {
        flow.set_threads(NonZeroUsize::new(4).unwrap()).unwrap();
    });
    assert_eq!(flow.threads().get(), 4);
    let r1 = single.step(TimeStep::Cfl(0.5)).unwrap();
    let r4 = flow.step(TimeStep::Cfl(0.5)).unwrap();
    assert_eq!(r1, r4);
    for ((a1, r1), (a4, r4)) in single
        .velocity()
        .faces()
        .rows()
        .zip(flow.velocity().faces().rows())
    {
        assert_eq!(a1, a4);
        assert!(
            r1.iter()
                .map(|x| x.to_bits())
                .eq(r4.iter().map(|x| x.to_bits()))
        );
    }
}

#[test]
fn small_grid_scalar_fits_within_field_buffer_budget() {
    let domain = Domain::periodic([1.0; 2]).unwrap();
    let flow = Flow::at_rest(domain, [3, 3], Viscosity::new(0.01).unwrap()).unwrap();
    let other = flow.clone();
    // A 3x3 padded scalar holds (3+2)*(3+2) = 25 f64 values = 200 bytes.
    let padded_bytes = 5 * 5 * size_of::<f64>();
    with_limit(padded_bytes, || {
        let with_scalar = other.with_scalar(0.01, |_, _| Side::Insulated, |x| x[0]);
        assert!(with_scalar.is_ok());
    });
    with_limit(padded_bytes - 1, || {
        let refused = flow.with_scalar(0.01, |_, _| Side::Insulated, |x| x[0]);
        assert!(matches!(refused, Err(FlowError::Memory(_))));
    });
}

#[test]
fn pooled_with_scalar_refuses_cleanly_under_memory_cap() {
    let domain = Domain::periodic([1.0; 2]).unwrap();
    let mut base = Flow::at_rest(domain, [4, 4], Viscosity::new(0.01).unwrap()).unwrap();
    base.set_threads(NonZeroUsize::new(2).unwrap()).unwrap();
    let limits = (0..=1024).step_by(32);
    let flows: Vec<_> = limits.map(|limit| (limit, base.clone())).collect();
    let mut fits = Vec::with_capacity(flows.len());
    for (limit, flow) in flows {
        with_limit(limit, || {
            let attached = flow.with_scalar(0.01, |_, _| Side::Insulated, |x| x[0]);
            assert!(matches!(attached, Ok(_) | Err(FlowError::Memory(_))));
            fits.push(attached.is_ok());
        });
    }
    assert!(fits.is_sorted() && !fits[0] && fits[fits.len() - 1]);
}

/// A limit below one field and above the buffer of the reader, and one that takes
/// every field but not the faces that a drag holds.
#[cfg(feature = "io")]
#[test]
fn a_checkpoint_that_does_not_fit_is_an_error() {
    use navier::flow::io::{Limits, LoadError};

    let domain = Domain::periodic([1.0; 2]).unwrap();
    let flow = Flow::at_rest(domain, [512; 2], Viscosity::ZERO).unwrap();
    let field = size_of::<f64>() * 512 * 512;
    with_limit(2 * field, || {
        let refused = flow.clone().with_drag(|_, _| 1.0, |_, _| 0.0);
        assert!(matches!(refused, Err(FlowError::Memory(_))));
    });
    let flow = flow.with_drag(|_, _| 1.0, |_, _| 0.0).unwrap();
    // One that exists may belong to another process.
    let name = |n| format!("navier-allocation-{}-{n}", std::process::id());
    let mut paths = (0..100).map(|n| std::env::temp_dir().join(name(n)));
    let made = paths.find(|path| std::fs::create_dir(path).is_ok());
    let directory = made.unwrap();
    let path = directory.join("flow");
    flow.save(&path).unwrap();
    let limits = Limits {
        cells: usize::MAX,
        held: usize::MAX,
        divergence: 0.0,
    };
    for limit in [field - 1, 2 * field] {
        with_limit(limit, || {
            let refused = Flow::<2>::load(&path, limits);
            assert!(matches!(
                refused,
                Err(LoadError::Flow(FlowError::Memory(_)))
            ));
        });
    }
    assert!(Flow::<2>::load(&path, limits).is_ok());
    std::fs::remove_dir_all(directory).unwrap();
}

/// Invalid header-only parameters on a large checkpoint must fail closed before reserving
/// any grid-sized field or workspace buffer.
#[cfg(feature = "io")]
#[test]
fn malformed_checkpoint_header_parameters_refuse_before_grid_allocation() {
    use navier::flow::{
        ScalarError,
        io::{Limits, LoadError},
    };

    fn crc64_xz(bytes: &[u8]) -> u64 {
        let mut crc = !0_u64;
        for &byte in bytes {
            crc ^= u64::from(byte);
            for _ in 0..8 {
                crc = (crc >> 1) ^ (0xc96c_5795_d787_0f42 * (crc & 1));
            }
        }
        !crc
    }

    let domain = Domain::channel([1.0; 2]).unwrap();
    let sides = |_, wall| Side::Held(if wall == Wall::Lower { 1.0 } else { 0.0 });
    let flow = Flow::at_rest(domain, [512; 2], Viscosity::new(0.1).unwrap())
        .unwrap()
        .with_scalar(0.1, sides, |[_, y]| 1.0 - y)
        .unwrap()
        .with_buoyancy([0.0, 1.0])
        .unwrap();

    let name = |n| format!("navier-header-alloc-{}-{n}", std::process::id());
    let mut paths = (0..100).map(|n| std::env::temp_dir().join(name(n)));
    let directory = paths
        .find(|path| std::fs::create_dir(path).is_ok())
        .unwrap();
    let path = directory.join("flow");
    flow.save(&path).unwrap();
    let original = std::fs::read(&path).unwrap();

    // Header in 2D has 36 words followed by its CRC-64/XZ word at index 36.
    // Indices: force = 18..20, diffusivity = 25, buoyancy = 26..28, upper/lower y sides = 33/35.
    const HEADER_WORDS: usize = 36;
    let field = size_of::<f64>() * 512 * 512; // 2 MiB (> 1 MiB BufReader buffer)
    let limits = Limits {
        cells: usize::MAX,
        held: usize::MAX,
        divergence: f64::INFINITY,
    };

    type Case = (usize, f64, fn(&LoadError) -> bool);
    let cases: &[Case] = &[
        (19, f64::NAN, |e| {
            matches!(e, LoadError::Flow(FlowError::Force { axis: 1, .. }))
        }),
        (
            25,
            -1.0,
            |e| matches!(e, LoadError::Flow(FlowError::Diffusivity(d)) if *d == -1.0),
        ),
        (27, f64::INFINITY, |e| {
            matches!(e, LoadError::Flow(FlowError::Buoyancy { axis: 1, .. }))
        }),
        (33, f64::NEG_INFINITY, |e| {
            matches!(
                e,
                LoadError::Flow(FlowError::Scalar(ScalarError::Held { axis: 1, .. }))
            )
        }),
    ];

    for &(word_index, bad_value, check) in cases {
        let mut forged = original.clone();
        let start = 8 * word_index;
        forged[start..start + 8].copy_from_slice(&bad_value.to_le_bytes());
        let crc = crc64_xz(&forged[..8 * HEADER_WORDS]);
        forged[8 * HEADER_WORDS..8 * (HEADER_WORDS + 1)].copy_from_slice(&crc.to_le_bytes());
        std::fs::write(&path, &forged).unwrap();

        // Cap below a single 2 MiB grid field (above the 1 MiB BufReader buffer): if
        // header validation ran after Workspace::new, this would return Memory instead.
        with_limit(field - 1, || {
            let refused = Flow::<2>::load(&path, limits).unwrap_err();
            assert!(check(&refused), "unexpected error: {refused:?}");
        });
    }
    std::fs::remove_dir_all(directory).unwrap();
}
