//! Steps and readings must not allocate, and fields that do not fit must be an
//! error. The allocator counts and refuses for the thread that asks, so the test
//! harness does not disturb it.
use std::{
    alloc::{GlobalAlloc, Layout, System},
    cell::Cell,
    env, fs,
    hint::black_box,
    io::{ErrorKind, Write},
    path::PathBuf,
    process,
};

use max::Axis;
use max::field::{
    Domain, FieldError, Initial, Limits, Maxwell, Medium, Setup, TimeStep,
    io::{LoadError, Series, SeriesError},
};

thread_local! {
    // Const, so that reading it does not allocate.
    static CALLS: Cell<usize> = const { Cell::new(0) };
    /// So many more requests are granted, and all for a path.
    static GRANTS: Cell<usize> = const { Cell::new(usize::MAX) };
}

struct Counting;

fn count() {
    // A thread that is shutting down has nothing left to count.
    let _ = CALLS.try_with(|calls| calls.set(calls.get().wrapping_add(1)));
}

fn grant(bytes: usize, align: usize) -> bool {
    // For the characters of a path the standard library may ask, and it ends the
    // process if it gets nothing.
    if align <= 2 && bytes < 4096 {
        return true;
    }
    let granted = GRANTS.try_with(|grants| {
        let left = grants.get();
        grants.set(left.saturating_sub(1));
        left > 0
    });
    granted.unwrap_or(true)
}

// SAFETY: every call goes to `System` unchanged or fails, as the trait allows.
unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        count();
        if !grant(layout.size(), layout.align()) {
            return std::ptr::null_mut();
        }
        // SAFETY: the caller keeps the contract, which is that of `System`.
        unsafe { System.alloc(layout) }
    }

    unsafe fn dealloc(&self, pointer: *mut u8, layout: Layout) {
        count();
        // SAFETY: as above, and every pointer came from `System`.
        unsafe { System.dealloc(pointer, layout) }
    }

    unsafe fn realloc(&self, pointer: *mut u8, layout: Layout, size: usize) -> *mut u8 {
        count();
        if !grant(size, layout.align()) {
            return std::ptr::null_mut();
        }
        // SAFETY: as above, and every pointer came from `System`.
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

fn vacuum<const D: usize>(_: [f64; D]) -> Medium {
    Medium::new(1.0, 1.0).unwrap()
}

/// Of a conductivity that varies.
fn metal<const D: usize>(x: [f64; D]) -> Medium {
    vacuum(x).with_conductivity(x[0]).unwrap()
}

fn setup<const D: usize>(domain: Domain<D>, cells: [usize; D]) -> Setup<D> {
    Setup::new(domain, cells, TimeStep::Cfl(0.9), 64.0, Limits::new(4096)).unwrap()
}

fn steps_do_not_allocate<const D: usize>(mut solver: Maxwell<D>) {
    let antenna = solver.antenna(|_, x| x[0]).unwrap();
    let calls = allocator_calls(|| {
        for _ in 0..20 {
            solver.step().unwrap();
            solver.drive(&antenna, 0.1).unwrap();
            black_box(solver.max_net_flux());
            black_box(solver.energy());
            black_box(solver.electric(Axis::Z, [1; D]));
            black_box(solver.induction(Axis::Z, [1; D]));
        }
    });
    assert_eq!(calls, 0);
}

#[test]
fn a_passive_winding_allocates_only_at_connection() {
    let setup = setup(Domain::periodic([1.0; 2]), [8, 12]);
    let wave = Initial {
        electric: |_, _: [f64; 2]| 1.0,
        potential: |_, _| 0.0,
    };
    let mut field = Maxwell::te(&setup, metal, wave).unwrap();
    let mut port = persist(|| field.resistive_port(12.0, |axis, _| i16::from(axis == Axis::X)));
    let mut other = Maxwell::tm(&setup, metal, wave).unwrap();
    let calls = allocator_calls(|| {
        for _ in 0..8 {
            port.step(&mut field).unwrap();
            assert!(port.step(&mut other).is_err());
        }
    });
    assert!(port.heat() > 0.0);
    assert_eq!(calls, 0);
}

#[test]
fn a_series_coil_allocates_only_at_connection() {
    let grid = setup(Domain::periodic([1.0; 2]), [4, 4]);
    let wave = Initial {
        electric: |_, _: [f64; 2]| 0.0,
        potential: |_, _| 0.0,
    };
    let mut field = Maxwell::te(&grid, vacuum, wave).unwrap();
    let mut coil =
        persist(|| field.rl_port(1.0, 0.5, 0.25, |a, i| i16::from(a == Axis::X && i[1] == 1)));
    let mut other = Maxwell::tm(&grid, vacuum, wave).unwrap();
    let calls = allocator_calls(|| {
        for _ in 0..8 {
            coil.step(&mut field).unwrap();
            assert!(coil.step(&mut other).is_err());
            black_box((coil.current(), coil.midpoint(), coil.energy(), coil.heat()));
        }
    });
    assert_eq!(calls, 0);
}

#[test]
fn full_discharge_across_unequal_areas_needs_no_allocation() {
    // The two groups divide by 3 * 3 and 1 * 3. At a midpoint of
    // 1 A the signed errors cancel exactly for all three transfers.
    let grid = setup(Domain::periodic([1.0, 3.0]), [1; 2]).with_step(TimeStep::Fixed(0.5));
    for (x, y, r) in [(1.25, -1.5, 0.5), (0.0, 0.5, 2.0), (-0.5, 1.75, 3.5)] {
        let wave = Initial {
            electric: |axis, _| if axis == Axis::X { x } else { y },
            potential: |_, _| 0.0,
        };
        let mut field =
            Maxwell::te(&grid, |p| vacuum(p).with_conductivity(2.0).unwrap(), wave).unwrap();
        let mut coil =
            persist(|| field.rl_port(r, 0.5, 2.0, |a, _| if a == Axis::X { 3 } else { 1 }));
        let calls = allocator_calls(|| {
            coil.step(&mut field).unwrap();
        });
        assert_eq!(calls, 0);
        assert_eq!(
            (coil.midpoint(), coil.current(), coil.energy()),
            (1.0, 0.0, 0.0)
        );
        assert_eq!(coil.heat(), r * 0.5);
    }
}

#[test]
fn regrouping_a_silent_winding_reuses_storage_across_media() {
    let grid = setup(Domain::periodic([64.0, 1.0]), [64, 1]).with_step(TimeStep::Fixed(0.5));
    let field = |stride: usize| {
        let wave = Initial {
            electric: |a, [x, _]: [f64; 2]| match a {
                Axis::X if x < 32.0 => 1.0,
                Axis::X => -1.0,
                _ => 0.0,
            },
            potential: |_, _| 0.0,
        };
        Maxwell::te(
            &grid,
            |p| {
                let load = (stride * p[0] as usize) % 32;
                vacuum(p)
                    .with_conductivity(2.0 + 4.0 * load as f64)
                    .unwrap()
            },
            wave,
        )
        .unwrap()
    };
    let mut a = field(1);
    let mut b = field(13);
    let mut coil = persist(|| a.rl_port(1.0, 0.5, 0.0, |axis, _| i16::from(axis == Axis::X)));
    let calls = allocator_calls(|| {
        for _ in 0..3 {
            coil.step(&mut a).unwrap();
            coil.step(&mut b).unwrap();
            assert_eq!((coil.current(), coil.heat()), (0.0, 0.0));
        }
    });
    assert_eq!(calls, 0);
}

#[test]
fn the_allocator_counts() {
    assert!(allocator_calls(|| drop(black_box(vec![0_u8; 100]))) >= 2);
}

#[test]
fn checking_a_grid_does_not_allocate() {
    let check = |cells, bound| {
        Setup::new(
            Domain::open([1.0, 2.0, 3.0]),
            black_box(cells),
            TimeStep::Cfl(0.8),
            black_box(bound),
            Limits::new(385),
        )
    };
    let calls = allocator_calls(|| {
        assert!(black_box(check([5, 7, 11], 1.0)).is_ok());
        assert_eq!(
            check([5, 7, 12], 1.0),
            Err(FieldError::Capacity { limit: 385 })
        );
        assert_eq!(check([5, 7, 11], f64::NAN), Err(FieldError::MaxInduction));
    });
    assert_eq!(calls, 0);
}

#[test]
fn no_step_allocates() {
    let wave = |axis: Axis, x: [f64; 3]| (axis.index() as f64 + x.iter().sum::<f64>()).sin();
    let initial = Initial {
        electric: wave,
        potential: wave,
    };
    let solid = setup(Domain::cavity([1.0; 3]), [8, 9, 10]);
    steps_do_not_allocate(Maxwell::new(&solid, vacuum, initial).unwrap());
    steps_do_not_allocate(Maxwell::new(&solid, metal, initial).unwrap());
    let wave = |axis: Axis, x: [f64; 2]| (axis.index() as f64 + x[0] + x[1]).sin();
    let initial = Initial {
        electric: wave,
        potential: wave,
    };
    let flat = setup(Domain::periodic([1.0; 2]), [16, 20]);
    steps_do_not_allocate(Maxwell::tm(&flat, vacuum, initial).unwrap());
    steps_do_not_allocate(Maxwell::te(&flat, vacuum, initial).unwrap());
    steps_do_not_allocate(Maxwell::tm(&flat, metal, initial).unwrap());
    steps_do_not_allocate(Maxwell::te(&flat, metal, initial).unwrap());
    let open = setup(Domain::open([1.0; 2]), [16, 20]);
    steps_do_not_allocate(Maxwell::tm(&open, vacuum, initial).unwrap());
    steps_do_not_allocate(Maxwell::te(&open, metal, initial).unwrap());
}

/// What `run` gives with so many requests granted.
fn granted<T>(count: usize, run: impl FnOnce() -> T) -> T {
    /// Grants everything again, even if `run` panics.
    struct Limited;
    impl Drop for Limited {
        fn drop(&mut self) {
            GRANTS.set(usize::MAX);
        }
    }
    let _limited = Limited;
    GRANTS.set(count);
    run()
}

/// What `make` gives once memory suffices. Lets each of its requests fail before.
fn persist<T>(make: impl Fn() -> Result<T, FieldError>) -> T {
    for count in 0..1000 {
        match granted(count, &make) {
            Ok(made) => {
                assert!(count > 0, "nothing was asked for");
                return made;
            }
            Err(FieldError::Memory(_)) => {}
            Err(error) => panic!("{error:?}"),
        }
    }
    panic!("no memory suffices");
}

#[test]
fn every_request_for_memory_that_fails_is_an_error() {
    let still = Initial {
        electric: |_, _: [f64; 3]| 0.0,
        potential: |_, _: [f64; 3]| 0.0,
    };
    for domain in [Domain::cavity([1.0; 3]), Domain::open([1.0; 3])] {
        for medium in [vacuum, metal as fn([f64; 3]) -> Medium] {
            let setup = setup(domain, [3, 4, 5]);
            let solver = persist(|| Maxwell::new(&setup, medium, still));
            persist(|| solver.try_clone().map_err(FieldError::Memory));
            // Some rows have a current and some none.
            persist(|| solver.antenna(|_, [x, ..]| if x < 0.5 { 1.0 } else { 0.0 }));
        }
    }
}

/// A new directory, removed when dropped.
struct Directory(PathBuf);

impl Directory {
    /// Not one that exists, which another process may be using.
    fn new() -> Self {
        let mut number = 0;
        loop {
            let name = format!("max-field-allocation-{}-{number}", process::id());
            let path = env::temp_dir().join(name);
            match fs::create_dir(&path) {
                Err(e) if e.kind() == ErrorKind::AlreadyExists => number += 1,
                made => return made.map(|()| Self(path)).unwrap(),
            }
        }
    }
}

impl Drop for Directory {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[test]
fn a_checkpoint_needs_no_memory_but_for_its_solver() {
    let directory = Directory::new();
    let path = directory.0.join("checkpoint");
    let still = Initial {
        electric: |_, _: [f64; 3]| 0.0,
        potential: |_, _: [f64; 3]| 0.0,
    };
    let setup = setup(Domain::open([1.0; 3]), [10, 11, 12]);
    let solver = Maxwell::new(&setup, metal, still).unwrap();
    granted(0, || solver.save(&path)).unwrap();
    let load = |limits| Maxwell::<3>::load(&path, limits);
    let loaded = persist(|| {
        load(setup.limits()).map_err(|error| match error {
            LoadError::Field(error) => error,
            error => panic!("{error:?}"),
        })
    });
    // Too many cells and a wrong length show before the solver takes any.
    let few = granted(0, || load(Limits::new(1319)));
    let file = fs::OpenOptions::new().append(true).open(&path);
    file.unwrap().write_all(&[0; 8]).unwrap();
    let long = granted(0, || load(setup.limits()));
    assert_eq!(format!("{loaded:?}"), format!("{solver:?}"));
    let capacity = FieldError::Capacity { limit: 1319 };
    assert!(matches!(few, Err(LoadError::Field(error)) if error == capacity));
    assert!(matches!(long, Err(LoadError::Length { .. })));
}

#[test]
fn a_series_that_cannot_note_a_snapshot_writes_none() {
    let directory = Directory::new();
    let still = Initial {
        electric: |_, _: [f64; 2]| 0.0,
        potential: |_, _: [f64; 2]| 0.0,
    };
    let solver = Maxwell::tm(&setup(Domain::cavity([1.0; 2]), [3; 2]), metal, still).unwrap();
    let mut series = Series::create(&directory.0, "run").unwrap();
    let list = || fs::read(directory.0.join("run.pvd")).unwrap();
    let files = || fs::read_dir(&directory.0).unwrap().count();
    let empty = list();
    let refused = granted(0, || series.append(&solver)).unwrap_err();
    assert!(matches!(refused, SeriesError::Memory(_)));
    assert!(list() == empty && files() == 1);
    // The same snapshot takes no other request.
    granted(1, || series.append(&solver)).unwrap();
    assert!(list() != empty && files() == 2);
}

/// Paths take some requests, but the same for every snapshot.
#[test]
fn a_longer_list_of_snapshots_takes_no_more_requests() {
    let directory = Directory::new();
    let still = Initial {
        electric: |_, _: [f64; 2]| 0.0,
        potential: |_, _: [f64; 2]| 0.0,
    };
    let mut solver = Maxwell::tm(&setup(Domain::cavity([1.0; 2]), [3; 2]), metal, still).unwrap();
    let mut series = Series::create(&directory.0, "run").unwrap();
    let calls: [usize; 8] = std::array::from_fn(|_| {
        solver.step().unwrap();
        allocator_calls(|| series.append(&solver).unwrap())
    });
    // The record of them grew for the first and the fifth.
    assert_eq!([calls[2], calls[3], calls[6], calls[7]], [calls[1]; 4]);
}
