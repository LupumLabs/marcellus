//! Cross-thread allocation silence for the persistent worker pool.
//!
//! Kept as a single-test integration binary so no sibling test-harness threads allocate or
//! deallocate concurrently while the global counter is armed.
use std::{
    alloc::{GlobalAlloc, Layout, System},
    cell::Cell,
    num::NonZeroUsize,
    sync::{
        Arc, Barrier,
        atomic::{AtomicBool, AtomicUsize, Ordering},
    },
};

use navier::flow::{Domain, Flow, Side, TimeStep, Viscosity, Wall, WallSpeed};

static GLOBAL_ACTIVE: AtomicBool = AtomicBool::new(false);
static GLOBAL_CALLS: AtomicUsize = AtomicUsize::new(0);

thread_local! {
    static CALLER_CALLS: Cell<usize> = const { Cell::new(0) };
}

struct Counting;

// SAFETY: forwards every request to `System` unchanged.
unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        if GLOBAL_ACTIVE.load(Ordering::Relaxed) {
            GLOBAL_CALLS.fetch_add(1, Ordering::Relaxed);
        }
        let _ = CALLER_CALLS.try_with(|c| c.set(c.get().wrapping_add(1)));
        unsafe { System.alloc(layout) }
    }

    unsafe fn dealloc(&self, pointer: *mut u8, layout: Layout) {
        if GLOBAL_ACTIVE.load(Ordering::Relaxed) {
            GLOBAL_CALLS.fetch_add(1, Ordering::Relaxed);
        }
        let _ = CALLER_CALLS.try_with(|c| c.set(c.get().wrapping_add(1)));
        unsafe { System.dealloc(pointer, layout) }
    }

    unsafe fn realloc(&self, pointer: *mut u8, layout: Layout, size: usize) -> *mut u8 {
        if GLOBAL_ACTIVE.load(Ordering::Relaxed) {
            GLOBAL_CALLS.fetch_add(1, Ordering::Relaxed);
        }
        let _ = CALLER_CALLS.try_with(|c| c.set(c.get().wrapping_add(1)));
        unsafe { System.realloc(pointer, layout, size) }
    }
}

#[global_allocator]
static ALLOCATOR: Counting = Counting;

fn global_allocator_calls(run: impl FnOnce()) -> (usize, usize) {
    struct Stop;
    impl Drop for Stop {
        fn drop(&mut self) {
            GLOBAL_ACTIVE.store(false, Ordering::SeqCst);
        }
    }
    let caller_before = CALLER_CALLS.get();
    GLOBAL_CALLS.store(0, Ordering::SeqCst);
    GLOBAL_ACTIVE.store(true, Ordering::SeqCst);
    let _stop = Stop;
    run();
    GLOBAL_ACTIVE.store(false, Ordering::SeqCst);
    (
        GLOBAL_CALLS.load(Ordering::SeqCst),
        CALLER_CALLS.get() - caller_before,
    )
}

#[test]
fn multithreaded_steps_do_not_touch_the_heap_on_any_thread() {
    // Prove the global counter observes an allocation performed solely on a worker thread.
    // Run one barrier round before arming the counter so OS condvar internals are initialized.
    let start = Arc::new(Barrier::new(2));
    let done = Arc::new(Barrier::new(2));
    let (s, d) = (Arc::clone(&start), Arc::clone(&done));
    let probe = std::thread::spawn(move || {
        s.wait();
        d.wait();
        s.wait();
        drop(std::hint::black_box(vec![1_u8; 64]));
        d.wait();
    });
    start.wait();
    done.wait();
    let (global, caller) = global_allocator_calls(|| {
        start.wait();
        done.wait();
    });
    probe.join().unwrap();
    assert_eq!(caller, 0);
    assert!(
        global >= 2,
        "expected worker-only allocations to be observed, got {global}"
    );

    let lid = WallSpeed::new(1.0).unwrap();
    for carry_scalar in [false, true] {
        let mut flow = Flow::new(
            Domain::cavity([1.0; 2], lid).unwrap(),
            [23, 97],
            Viscosity::new(0.01).unwrap(),
            |axis, x| (axis as f64 + x[0] + x[1]).sin(),
        )
        .unwrap()
        .with_force([0.1; 2])
        .unwrap()
        .with_body(10.0, |x| (x[0] - 0.5).hypot(x[1] - 0.5) - 0.2)
        .unwrap();
        if carry_scalar {
            flow = flow
                .with_scalar(0.01, |_, _| Side::Held(1.0), |x| x[0])
                .unwrap()
                .with_buoyancy([0.1; 2])
                .unwrap();
        }
        flow.set_threads(NonZeroUsize::new(4).unwrap()).unwrap();
        let (global, caller) = global_allocator_calls(|| {
            flow.run_until(2.5 * flow.step_limit(), TimeStep::Cfl(0.9), |_, _| {})
                .unwrap();
            flow.step(TimeStep::Cfl(0.9)).unwrap();
            flow.step(TimeStep::Cfl(2.0)).unwrap_err();
            flow.set_threads(flow.threads()).unwrap();
        });
        assert!(flow.steps() >= 4);
        assert_eq!((global, caller), (0, 0));

        // Transfer the stepped flow across a terminated thread and verify stepping on the
        // new caller thread performs zero allocations or deallocations anywhere.
        let mut migrated = std::thread::spawn(move || {
            flow.step(TimeStep::Cfl(0.9)).unwrap();
            flow
        })
        .join()
        .unwrap();
        let (global, caller) = global_allocator_calls(|| {
            migrated.step(TimeStep::Cfl(0.9)).unwrap();
        });
        assert_eq!((global, caller), (0, 0));
    }

    let mut flow3 = Flow::new(
        Domain::couette([1.0; 3], lid).unwrap(),
        [12, 23, 5],
        Viscosity::new(0.01).unwrap(),
        |axis, x| (axis as f64 + x[0] + x[1] + x[2]).sin(),
    )
    .unwrap()
    .with_force([0.1; 3])
    .unwrap()
    .with_body(10.0, |x| (x[0] - 0.5).hypot(x[1] - 0.5) - 0.2)
    .unwrap()
    .with_scalar(0.01, |_, _| Side::Held(1.0), |x| x[0])
    .unwrap()
    .with_buoyancy([0.1; 3])
    .unwrap();
    flow3.set_threads(NonZeroUsize::new(4).unwrap()).unwrap();
    let (global, caller) = global_allocator_calls(|| {
        flow3
            .run_until(2.5 * flow3.step_limit(), TimeStep::Cfl(0.9), |_, _| {})
            .unwrap();
        flow3.step(TimeStep::Cfl(0.9)).unwrap();
    });
    assert!(flow3.steps() >= 4);
    assert_eq!((global, caller), (0, 0));

    // Attaching a scalar after `set_threads` lazily populates scalar slabs once, then steps
    // silently with zero cross-thread allocations.
    let mut late_scalar = Flow::new(
        Domain::cavity([1.0; 2], lid).unwrap(),
        [23, 97],
        Viscosity::new(0.01).unwrap(),
        |axis, x| (axis as f64 + x[0] + x[1]).sin(),
    )
    .unwrap();
    late_scalar
        .set_threads(NonZeroUsize::new(4).unwrap())
        .unwrap();
    let mut late_scalar = late_scalar
        .with_scalar(0.01, |_, _| Side::Held(1.0), |x| x[0])
        .unwrap()
        .with_buoyancy([0.1; 2])
        .unwrap();
    let (global, caller) = global_allocator_calls(|| {
        late_scalar.step(TimeStep::Cfl(0.9)).unwrap();
        late_scalar.step(TimeStep::Cfl(0.9)).unwrap();
    });
    assert_eq!(late_scalar.steps(), 2);
    assert_eq!((global, caller), (0, 0));

    // Pooled flow with spatial body force and step-boundary mutators performs zero
    // allocations across caller and worker threads.
    let mut forced = Flow::at_rest(
        Domain::couette([2.0, 1.0], lid).unwrap(),
        [16, 12],
        Viscosity::new(0.05).unwrap(),
    )
    .unwrap()
    .with_body_force(|axis, [_, y]| if axis == 0 { y.sin() } else { 0.0 })
    .unwrap()
    .with_scalar(0.05, |_, _| Side::Insulated, |[_, y]| y)
    .unwrap()
    .with_buoyancy([0.0, 0.5])
    .unwrap()
    .with_scalar_source(|[x, _]| x)
    .unwrap();
    forced.set_threads(NonZeroUsize::new(4).unwrap()).unwrap();
    let (global, caller) = global_allocator_calls(|| {
        forced.set_force([0.2, 0.0]).unwrap();
        forced
            .set_body_force(|axis, [x, _]| if axis == 1 { 0.1 * x.cos() } else { 0.0 })
            .unwrap();
        forced
            .set_wall_velocity(1, Wall::Upper, [1.5, 0.0])
            .unwrap();
        forced.set_scalar_source(|[x, y]| x - y).unwrap();
        forced.step(TimeStep::Cfl(0.7)).unwrap();
        forced.step(TimeStep::Cfl(0.7)).unwrap();
    });
    assert_eq!(forced.steps(), 2);
    assert_eq!((global, caller), (0, 0));
}
