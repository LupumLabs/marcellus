use max::Axis;
use max::field::{Domain, FieldError, Limits, Maxwell, io::LoadError};

use crate::{Directory, driven, medium, setup};

#[test]
fn a_run_goes_on_from_its_checkpoint_under_other_limits() {
    let directory = Directory::new("resumed");
    let path = directory.0.join("run");
    let metal = |x: [f64; 3]| medium().with_conductivity(0.1 * x[0]).unwrap();
    let wave = driven(|_, [x, y, z]: [f64; 3]| (7.0 * x + 2.0 * y + z).sin());
    let setup = setup(Domain::open([1.0, 1.5, 0.7]), [4, 5, 3]);
    let mut solver = Maxwell::new(&setup, metal, wave).unwrap();
    let antenna = solver.antenna(|_, [x, ..]| x).unwrap();
    let mut saves = 0;
    for _ in 0..4 {
        solver.save(&path).unwrap();
        saves += 1;
        assert_eq!(directory.names(), ["run"]);
        let mut resumed = Maxwell::<3>::load(&path, Limits::new(60)).unwrap();
        assert_eq!(resumed.setup().limits().cells(), 60);
        assert_eq!(resumed.time(), solver.time());
        // The antenna of the one drives the other too.
        for amplitude in [0.0, 1.0, -0.5] {
            let report = solver.drive(&antenna, amplitude).unwrap();
            assert!(report.energy().after() > 0.0 && report.energy().heat() > 0.0);
            assert_eq!(resumed.drive(&antenna, amplitude), Ok(report));
        }
        assert_eq!(resumed.max_net_flux(), 0.0);
    }
    assert_eq!(solver.steps(), 3 * saves);
    let refused = Maxwell::<3>::load(&path, Limits::new(59)).unwrap_err();
    let capacity = FieldError::Capacity { limit: 59 };
    assert!(matches!(refused, LoadError::Field(error) if error == capacity));
    let refused = Maxwell::<2>::load(&path, setup.limits()).unwrap_err();
    assert!(matches!(
        refused,
        LoadError::Dimension {
            expected: 2,
            found: 3
        }
    ));
}

#[test]
fn a_restart_between_observations_preserves_the_absolute_sampling_phase() {
    use max::experiment::Schedule;

    let directory = Directory::new("sampled");
    let path = directory.0.join("run");
    let setup = setup(Domain::periodic([1.0, 1.0]), [8, 8]);
    let wave = driven(|_, [x, _]: [f64; 2]| (std::f64::consts::TAU * x).sin());
    let mut solver = Maxwell::tm(&setup, |_| medium(), wave).unwrap();
    let period = 3.25 * solver.dt();
    let run = |solver: &mut Maxwell<2>, end| {
        let grid = Schedule::new(solver.dt(), period, end).unwrap();
        let mut rows = Vec::new();
        while solver.steps() < grid.steps() {
            let report = solver.step().unwrap();
            if let Some(sample) = grid.at(report.step()) {
                assert_eq!(sample.time(), solver.time());
                let field = solver.electric(Axis::Z, [2, 0]).unwrap();
                rows.push((sample, field.to_bits(), report.energy().after().to_bits()));
            }
        }
        rows
    };
    let mut observed = run(&mut solver, 8);
    solver.save(&path).unwrap();
    let mut resumed = Maxwell::<2>::load(&path, setup.limits()).unwrap();
    let suffix = run(&mut solver, 32);
    assert_eq!(run(&mut resumed, 32), suffix);
    observed.extend(suffix);
    assert_eq!(observed.len(), 10);
    for (k, (sample, _, _)) in observed.iter().enumerate() {
        assert_eq!(sample.index(), k as u64 + 1);
    }
}
