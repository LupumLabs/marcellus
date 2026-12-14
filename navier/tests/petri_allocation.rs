use std::{
    alloc::{GlobalAlloc, Layout, System},
    cell::Cell,
    ptr,
};

use minerva::metis::{PetriLimits, PetriNet, PetriTransition};

#[derive(Clone, Copy, Default)]
struct Trace {
    active: bool,
    fail_at: usize,
    calls: usize,
    freed: usize,
    live: [usize; 2],
}

thread_local! {
    // Const TLS avoids allocating while the allocator reads its own controls.
    static TRACE: Cell<Trace> = const { Cell::new(Trace {
        active: false, fail_at: 0, calls: 0, freed: 0, live: [0; 2],
    }) };
}

struct Allocator;

// Only rejection is injected. Successful allocations retain System's contract.
unsafe impl GlobalAlloc for Allocator {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        let refused = TRACE
            .try_with(|state| {
                let mut trace = state.get();
                if !trace.active {
                    return false;
                }
                trace.calls = trace.calls.saturating_add(1);
                state.set(trace);
                trace.calls == trace.fail_at
            })
            .unwrap_or(false);
        if refused {
            return ptr::null_mut();
        }
        // SAFETY: The caller supplies a valid allocation layout.
        let pointer = unsafe { System.alloc(layout) };
        if !pointer.is_null() {
            let _ = TRACE.try_with(|state| {
                let mut trace = state.get();
                if trace.active {
                    if let Some(slot) = trace.live.iter_mut().find(|slot| **slot == 0) {
                        *slot = pointer as usize;
                    }
                    state.set(trace);
                }
            });
        }
        pointer
    }

    unsafe fn dealloc(&self, pointer: *mut u8, layout: Layout) {
        let _ = TRACE.try_with(|state| {
            let mut trace = state.get();
            if trace.active {
                if let Some(slot) = trace
                    .live
                    .iter_mut()
                    .find(|slot| **slot == pointer as usize)
                {
                    *slot = 0;
                    trace.freed = trace.freed.saturating_add(1);
                }
                state.set(trace);
            }
        });
        // SAFETY: All non-null allocations come from System with this layout.
        unsafe { System.dealloc(pointer, layout) };
    }
}

#[global_allocator]
static ALLOCATOR: Allocator = Allocator;

struct Injection;

impl Drop for Injection {
    fn drop(&mut self) {
        TRACE.with(|state| {
            state.set(Trace {
                active: false,
                ..state.get()
            })
        });
    }
}

fn inject<T>(fail_at: usize, run: impl FnOnce() -> T) -> (T, Trace) {
    TRACE.with(|state| {
        assert!(!state.get().active);
        state.set(Trace {
            active: true,
            fail_at,
            ..Trace::default()
        });
    });
    let guard = Injection;
    let result = run();
    let trace = TRACE.with(Cell::get);
    drop(guard);
    (result, trace)
}

struct Local<'a>(&'a Cell<usize>);

impl Drop for Local<'_> {
    fn drop(&mut self) {
        self.0.set(self.0.get() + 1);
    }
}

#[test]
fn each_startup_allocation_can_refuse_and_partial_storage_is_released() {
    let initial = [1];
    let transitions = [PetriTransition {
        pre: &[1],
        post: &[0],
    }];
    let net = PetriNet::check(
        &initial,
        &transitions,
        PetriLimits {
            places: 1,
            transitions: 1,
        },
    )
    .unwrap();

    for fail_at in [1, 2] {
        let drops = Cell::new(0);
        let (result, trace) = inject(fail_at, || net.start(Local(&drops), 1));
        assert!(result.is_err());
        assert_eq!(drops.get(), 1);
        assert_eq!(trace.calls, fail_at);
        assert_eq!(trace.freed, fail_at - 1);
        assert_eq!(trace.live, [0; 2]);
        assert_eq!(initial, [1]);

        let (result, trace) = inject(0, || net.start((), 1));
        let mut retry = result.unwrap();
        assert_eq!(trace.calls, 2);
        assert_eq!(trace.freed, 0);
        assert!(trace.live.iter().all(|pointer| *pointer != 0));
        assert_ne!(trace.live[0], trace.live[1]);
        assert_eq!(retry.marking(), &[1]);
        assert_eq!(retry.remaining(), 1);
        retry
            .prepare(0)
            .unwrap()
            .apply(|_, _, _| Ok::<_, ()>(()))
            .unwrap();
        assert_eq!(retry.marking(), &[0]);
        assert_eq!(retry.remaining(), 0);
        assert!(retry.is_terminal());
    }
}

#[test]
fn empty_markings_require_no_storage_even_when_allocation_would_refuse() {
    let net = PetriNet::check(
        &[],
        &[],
        PetriLimits {
            places: 0,
            transitions: 0,
        },
    )
    .unwrap();
    let (result, trace) = inject(1, || net.start((), 0));
    let execution = result.unwrap();
    assert!(execution.marking().is_empty());
    assert_eq!(trace.calls, 0);
    assert_eq!(trace.live, [0; 2]);
    assert!(execution.is_terminal());
}
