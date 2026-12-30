use super::{Cavity, CavityError};
use max::field::{FieldError, Limits, Medium, TimeStep};

const MODE: Cavity = Cavity {
    lengths: [1.0, 0.75],
    mode: [2, 1],
    medium: Medium::VACUUM,
    peak: -1.0,
};

#[test]
fn an_unresolved_or_lossy_mode_has_no_lossless_reference() {
    let start = |case: Cavity| case.start([8, 6], TimeStep::Cfl(0.8), 1e-8, Limits::new(48));
    for mode in [[0, 1], [2, 0], [8, 1], [2, 6], [usize::MAX, 1]] {
        assert!(matches!(
            start(Cavity { mode, ..MODE }),
            Err(CavityError::Mode { .. })
        ));
    }
    for peak in [0.0, f64::NAN, f64::INFINITY] {
        assert_eq!(
            start(Cavity { peak, ..MODE }).unwrap_err(),
            CavityError::Peak
        );
    }
    let medium = MODE.medium.with_conductivity(1.0).unwrap();
    assert_eq!(
        start(Cavity { medium, ..MODE }).unwrap_err(),
        CavityError::Loss
    );
    let error = MODE
        .start([8, 6], TimeStep::Cfl(0.8), 1e-8, Limits::new(47))
        .unwrap_err();
    assert!(matches!(
        error,
        CavityError::Field(FieldError::Capacity { limit: 47 })
    ));
}

#[test]
fn a_signed_crest_has_the_same_phase_in_a_dielectric_at_two_fixed_steps() {
    let case = Cavity {
        medium: Medium::new(0.8, 5.0).unwrap(),
        ..MODE
    };
    let mut previous = None;
    for dt in [0.05, 0.1] {
        let mut run = case
            .start([8, 6], TimeStep::Fixed(dt), 4.0, Limits::new(48))
            .unwrap();
        let crest = run.probe([2, 3]).unwrap();
        assert_eq!(crest.position, [0.25, 0.375]);
        assert_eq!(crest.electric, -1.0);
        assert_eq!(run.probe([0, 3]).unwrap().electric, 0.0);
        assert!(run.probe([usize::MAX, 0]).is_none());
        assert!((run.continuum_hz() - 0.25 * 2.0_f64.hypot(1.0 / 0.75)).abs() < 1e-14);
        if let Some(hz) = previous {
            assert!(run.grid_hz() > hz);
        }
        previous = Some(run.grid_hz());
        for _ in 0..100 {
            run.step().unwrap();
            let reading = run.probe([2, 3]).unwrap();
            assert!((reading.electric - reading.grid).abs() < 1e-10);
        }
        assert_eq!(run.field().steps(), 100);
    }
}
