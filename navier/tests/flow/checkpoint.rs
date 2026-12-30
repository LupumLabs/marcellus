use std::{fs, num::NonZeroUsize, path::Path};

use navier::flow::{
    Wall,
    io::{Limits, LoadError},
};

use super::*;

/// Those of a file of our own.
fn most(cells: usize) -> Limits {
    Limits {
        cells,
        held: 6 * cells,
        divergence: f64::INFINITY,
    }
}

/// Steps on from a file and in memory, and asserts equal reports and states.
fn resumes<const D: usize>(cells: [usize; D], path: &Path) {
    let domain = Domain::cavity([1.0; D], speed(-1.5)).unwrap();
    let flow = Flow::new(domain, cells, viscosity(0.01), noise(11)).unwrap();
    let flow = flow.with_force([0.3; D]).unwrap();
    let ball = |x: [f64; D]| x.iter().map(|x| (x - 0.4).powi(2)).sum::<f64>().sqrt() - 0.2;
    let flow = flow.with_body(20.0, ball).unwrap();
    let flow = flow.with_drag(|_, _| 0.5, |axis, x| x[axis]).unwrap();
    let side = |axis, _| {
        if axis == 1 {
            Side::Held(1.5)
        } else {
            Side::Insulated
        }
    };
    let flow = flow.with_scalar(0.03, side, |x| x[0]).unwrap();
    let mut flow = flow
        .with_buoyancy([0.0, 2.0, 0.0][..D].try_into().unwrap())
        .unwrap();
    let size = TimeStep::Cfl(0.9);
    for _ in 0..3 {
        flow.step(size).unwrap();
    }
    flow.save(path).unwrap();
    let limits = Limits::for_flow(&flow, f64::INFINITY).unwrap();
    assert_eq!(limits.cells, cells.iter().product::<usize>());
    assert_eq!(
        limits.held,
        flow.drags()[0].face_count() + flow.drags()[1].face_count()
    );
    let mut resumed = Flow::load(path, limits).unwrap();
    // `Debug` prints every parameter so that it reads back exactly.
    assert_eq!(format!("{resumed:?}"), format!("{flow:?}"));
    assert_eq!(bits(&resumed), bits(&flow));
    assert_eq!(resumed.drags(), flow.drags());
    assert_eq!(resumed.diffusivity(), Some(0.03));
    assert_eq!(resumed.buoyancy().unwrap()[..], [0.0, 2.0, 0.0][..D]);
    for _ in 0..4 {
        let reports = [&mut resumed, &mut flow].map(|flow| flow.step(size).unwrap());
        assert_eq!(reports[0], reports[1]);
        assert_eq!(bits(&resumed), bits(&flow));
    }
}

#[test]
fn restart_limits_keep_the_callers_divergence_bound() {
    let domain = Domain::periodic([1.0; 2]).unwrap();
    let flow = Flow::at_rest(domain, [7, 5], Viscosity::ZERO).unwrap();
    let limits = Limits::for_flow(&flow, 1e-10).unwrap();
    assert_eq!(
        limits,
        Limits {
            cells: 35,
            held: 0,
            divergence: 1e-10
        }
    );
    for bound in [f64::NAN, -f64::from_bits(1), f64::NEG_INFINITY] {
        assert!(matches!(
            Limits::for_flow(&flow, bound),
            Err(LoadError::Limit(_))
        ));
    }
}

#[test]
fn a_run_resumed_from_a_file_repeats_the_bits_of_one_that_never_stopped() {
    let directory = Directory::new("resume");
    let [path, link] = ["flow", "link"].map(|name| directory.0.join(name));
    resumes([12, 7], &path);
    fs::hard_link(&path, &link).unwrap();
    let old = fs::read(&link).unwrap();
    // A new file takes the place of the old one, whose bytes stay as they are.
    resumes([6, 9, 5], &path);
    assert!(fs::read(&link).unwrap() == old);
    assert_eq!(directory.names(), ["flow", "link"]);
}

#[test]
fn subnormal_kinetic_energy_survives_pooling_and_restart() {
    let directory = Directory::new("subnormal-kinetic");
    let path = directory.0.join("flow");
    let domain = Domain::periodic([4.0, 2.0]).unwrap();
    // Each two-layer slab ties at half the least subnormal. Rounding
    // either slab before the merge would lose the global result.
    let mut serial = Flow::new(domain, [4; 2], Viscosity::ZERO, |axis, _| {
        if axis == 0 { 2.0_f64.powi(-538) } else { 0.0 }
    })
    .unwrap();
    let expected = f64::from_bits(1);
    assert_eq!(serial.kinetic_energy(), expected);
    serial.save(&path).unwrap();
    let mut resumed = Flow::<2>::load(&path, most(16)).unwrap();
    resumed.set_threads(NonZeroUsize::new(4).unwrap()).unwrap();
    for _ in 0..3 {
        let [a, b] =
            [&mut serial, &mut resumed].map(|flow| flow.step(TimeStep::Fixed(1.0)).unwrap());
        assert_eq!(a, b);
        assert_eq!([a.energy.before, a.energy.after], [expected; 2]);
        assert_eq!(a.energy.residual().to_bits(), 0);
        assert_eq!(bits(&serial), bits(&resumed));
    }
}

/// Checkpointing midway and resuming on a different thread count reproduces every bit
/// of velocity, scalar, pressure, and observables from continuous 1-thread and 7-thread runs.
#[test]
fn checkpoint_and_threads_agree_to_the_last_bit() {
    fn check<const D: usize>(cells: [usize; D], path: &Path) {
        let domain = Domain::cavity([1.0; D], speed(-1.2)).unwrap();
        let ball = |x: [f64; D]| x.iter().map(|x| (x - 0.4).powi(2)).sum::<f64>().sqrt() - 0.2;
        let side = |axis, wall| match (axis, wall) {
            (1, Wall::Lower) => Side::Held(1.5),
            (1, Wall::Upper) => Side::Held(-0.5),
            _ => Side::Insulated,
        };
        let mut cont_1 = Flow::new(domain, cells, viscosity(0.01), noise(23))
            .unwrap()
            .with_force([0.25; D])
            .unwrap()
            .with_body(20.0, ball)
            .unwrap()
            .with_drag(|_, _| 0.5, |axis, x| x[axis])
            .unwrap()
            .with_scalar(0.03, side, |x| x[0] - x[1])
            .unwrap()
            .with_buoyancy([0.0, 1.5, 0.0][..D].try_into().unwrap())
            .unwrap();
        let mut cont_7 = cont_1.clone();
        cont_7.set_threads(NonZeroUsize::new(7).unwrap()).unwrap();
        assert_eq!(cont_7.threads().get(), 7);
        let mut split = cont_1.clone();
        split.set_threads(NonZeroUsize::new(3).unwrap()).unwrap();
        assert_eq!(split.threads().get(), 3);

        let size = TimeStep::Cfl(0.8);
        for _ in 0..3 {
            cont_1.step(size).unwrap();
            cont_7.step(size).unwrap();
            split.step(size).unwrap();
        }
        split.save(path).unwrap();
        let mut resumed = Flow::<D>::load(path, most(cells.iter().product())).unwrap();
        assert_eq!(resumed.threads().get(), 1);
        resumed.set_threads(NonZeroUsize::new(4).unwrap()).unwrap();
        assert_eq!(resumed.threads().get(), 4);
        assert_eq!(cont_1.threads().get(), 1);

        for _ in 0..4 {
            let r1 = cont_1.step(size).unwrap();
            let r7 = cont_7.step(size).unwrap();
            let rr = resumed.step(size).unwrap();
            assert_eq!(r1, r7);
            assert_eq!(r1, rr);
        }

        let snapshot = |flow: &Flow<D>| {
            let pressure: Vec<u64> = flow
                .pressure()
                .unwrap()
                .values()
                .iter()
                .map(|p| p.to_bits())
                .collect();
            let drag: Vec<u64> = flow
                .drag_force(0)
                .unwrap()
                .into_iter()
                .map(f64::to_bits)
                .collect();
            (
                bits(flow),
                pressure,
                flow.kinetic_energy().to_bits(),
                flow.nusselt(1).map(f64::to_bits),
                flow.scalar_flux(1, Wall::Lower).map(f64::to_bits),
                drag,
            )
        };
        let expected = snapshot(&cont_1);
        assert_eq!(snapshot(&cont_7), expected);
        assert_eq!(snapshot(&resumed), expected);
    }

    let directory = Directory::new("resume-threads");
    check([16, 10], &directory.0.join("flow2d"));
    check([14, 6, 5], &directory.0.join("flow3d"));
}

/// The dimension is known only once the file is open.
#[test]
fn an_open_file_keeps_its_flow_while_another_takes_its_path() {
    let directory = Directory::new("open");
    let path = directory.0.join("flow");
    let cube = Domain::periodic([1.0; 3]).unwrap();
    let cube = Flow::at_rest(cube, [4, 5, 6], viscosity(0.1)).unwrap();
    cube.save(&path).unwrap();
    let mut file = fs::File::open(&path).unwrap();
    let refused = Flow::<2>::load_from(&mut file, most(1000)).unwrap_err();
    assert!(matches!(refused, LoadError::Dimension { found: 3, .. }));

    let square = Domain::periodic([1.0; 2]).unwrap();
    let square = Flow::at_rest(square, [4, 5], viscosity(0.1)).unwrap();
    square.save(&path).unwrap();
    for _ in 0..2 {
        let found = Flow::<3>::load_from(&mut file, most(1000)).unwrap();
        assert_eq!(bits(&found), bits(&cube));
    }
    assert!(Flow::<2>::load(&path, most(1000)).is_ok());
}

#[test]
fn a_file_is_refused_for_its_size_dimension_or_absence() {
    let directory = Directory::new("refused");
    let path = directory.0.join("flow");
    let domain = Domain::periodic([1.0; 2]).unwrap();
    let flow = Flow::at_rest(domain, [4, 5], viscosity(0.1)).unwrap();
    flow.save(&path).unwrap();
    let refused = Flow::<2>::load(&path, most(19)).unwrap_err();
    let message = "the checkpoint declares 20 cells, more than 19";
    assert_eq!(refused.to_string(), message);
    let refused = Flow::<3>::load(&path, most(1000)).unwrap_err();
    assert!(matches!(
        refused,
        LoadError::Dimension {
            expected: 3,
            found: 2
        }
    ));
    let refused = Flow::<2>::load(directory.0.join("none"), most(1000)).unwrap_err();
    assert!(matches!(refused, LoadError::Read(e) if e.kind() == std::io::ErrorKind::NotFound));
    Flow::<2>::load(&directory.0, most(1000)).unwrap_err();
    // Nothing of a failed save stays, not even over a directory.
    flow.save(&directory.0).unwrap_err();
    flow.save(directory.0.join("none").join("flow"))
        .unwrap_err();
    assert_eq!(directory.names(), ["flow"]);
}
