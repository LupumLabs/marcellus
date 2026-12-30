use std::f64::consts::PI;

use navier::flow::{Case, CaseError, Wall};
use proptest::prelude::*;

use super::*;

fn layer(rayleigh: f64, prandtl: f64, aspect: f64, perturbation: f64) -> Case {
    Case::RayleighBenard {
        rayleigh,
        prandtl,
        aspect,
        perturbation,
    }
}

fn compare(mut case: Flow<2>, mut manual: Flow<2>) {
    assert_eq!(case.domain(), manual.domain());
    assert_eq!(case.viscosity(), manual.viscosity());
    assert_eq!(case.diffusivity(), manual.diffusivity());
    assert_eq!(case.buoyancy(), manual.buoyancy());
    assert_eq!(case.force(), manual.force());
    assert_eq!(bits(&case), bits(&manual));
    for _ in 0..5 {
        let step = TimeStep::Cfl(0.75);
        assert_eq!(case.step(step).unwrap(), manual.step(step).unwrap());
        assert_eq!(bits(&case), bits(&manual));
    }
    #[cfg(feature = "io")]
    {
        let dir = Directory::new("case");
        let (a, b) = (dir.0.join("case"), dir.0.join("manual"));
        case.save(&a).unwrap();
        manual.save(&b).unwrap();
        assert_eq!(std::fs::read(a).unwrap(), std::fs::read(b).unwrap());
    }
}

#[test]
fn all_cases_repeat_the_manual_setups_on_different_grids() {
    let cavity = Case::LidDrivenCavity { reynolds: 100.0 };
    let channel = Case::PlanePoiseuille {
        reynolds: 250.0,
        aspect: 3.0,
    };
    let heat = layer(1e4, 0.71, 2.0, -0.01);
    for cells in [[8, 8], [15, 7]] {
        let square = Domain::cavity([1.0; 2], speed(1.0)).unwrap();
        compare(
            cavity.build(cells).unwrap(),
            Flow::at_rest(square, cells, viscosity(0.01)).unwrap(),
        );
        let pipe = Domain::channel([3.0, 1.0]).unwrap();
        compare(
            channel.build(cells).unwrap(),
            Flow::at_rest(pipe, cells, viscosity(0.004))
                .unwrap()
                .with_force([0.032, 0.0])
                .unwrap(),
        );
        let room = Domain::channel([2.0, 1.0]).unwrap();
        let nu = (0.71_f64 / 1e4).sqrt();
        let plates = |_, w| match w {
            Wall::Lower => Side::Held(0.5),
            Wall::Upper => Side::Held(-0.5),
        };
        let temperature = |[x, y]: [f64; 2]| 0.5 - y - 0.01 * (PI * x).cos() * (PI * y).sin();
        compare(
            heat.build(cells).unwrap(),
            Flow::at_rest(room, cells, viscosity(nu))
                .unwrap()
                .with_scalar(nu / 0.71, plates, temperature)
                .unwrap()
                .with_buoyancy([0.0, 1.0])
                .unwrap(),
        );
    }
}

#[test]
fn the_unit_centreline_speed_is_the_continuum_limit() {
    let case = Case::PlanePoiseuille {
        reynolds: 10.0,
        aspect: 2.0,
    };
    for n in [5, 9] {
        let mut flow = case.build([2 * n, n]).unwrap();
        assert_eq!(flow.kinetic_energy(), 0.0);
        flow.advance_to(36.0, TimeStep::Cfl(0.8)).unwrap();
        let expected = 1.0 + 1.0 / (n * n) as f64;
        let centreline = flow.velocity().faces().get(0, [0, n / 2]).unwrap();
        assert!((centreline - expected).abs() < 1e-12, "{n}: {centreline}");
    }
}

#[test]
fn thermal_width_sets_the_period_and_zero_perturbation_gives_conduction() {
    let cells = [21, 9];
    for amplitude in [-0.03, 0.0, 0.03] {
        let mut flow = layer(1e4, 1.0, 3.5, amplitude).build(cells).unwrap();
        let temperatures = flow.scalar().unwrap().values();
        for i in 0..cells[0] {
            let phase = 2.0 * PI * (i as f64 + 0.5) / cells[0] as f64;
            assert!((temperatures[i * cells[1] + 4] - amplitude * phase.cos()).abs() < 1e-15);
        }
        if amplitude == 0.0 {
            flow.advance_to(0.5, TimeStep::Cfl(0.7)).unwrap();
            assert!((flow.nusselt(1).unwrap() - 1.0).abs() < 1e-12);
        }
    }
}

#[test]
fn invalid_physical_parameters_are_refused_before_the_grid() {
    let bad_grid = [usize::MAX, usize::MAX];
    for x in [f64::NAN, f64::INFINITY, -1.0, -0.0] {
        assert!(matches!(
            Case::LidDrivenCavity { reynolds: x }.build(bad_grid),
            Err(CaseError::Reynolds(_))
        ));
        assert!(matches!(
            Case::PlanePoiseuille {
                reynolds: 10.0,
                aspect: x
            }
            .build(bad_grid),
            Err(CaseError::Aspect(_))
        ));
        assert!(matches!(
            layer(x, 1.0, 1.0, 0.1).build(bad_grid),
            Err(CaseError::Rayleigh(_))
        ));
        assert!(matches!(
            layer(1.0, x, 1.0, 0.1).build(bad_grid),
            Err(CaseError::Prandtl(_))
        ));
        assert!(matches!(
            layer(1.0, 1.0, x, 0.1).build(bad_grid),
            Err(CaseError::Aspect(_))
        ));
    }
    assert!(matches!(
        layer(1.0, 1.0, 2.0, f64::NAN).build(bad_grid),
        Err(CaseError::Perturbation(_))
    ));
    let tiny = f64::from_bits(1);
    assert!(matches!(
        Case::LidDrivenCavity { reynolds: tiny }.build(bad_grid),
        Err(CaseError::Drive(_))
    ));
    assert!(matches!(
        Case::PlanePoiseuille {
            reynolds: f64::MIN_POSITIVE,
            aspect: 2.0
        }
        .build(bad_grid),
        Err(CaseError::Drive(_))
    ));
    assert!(matches!(
        layer(tiny, tiny, 1.0, 0.0).build(bad_grid),
        Err(CaseError::Thermal { .. })
    ));
    assert!(matches!(
        layer(1.0, 1.0, 1.0, 0.0).build(bad_grid),
        Err(CaseError::Flow(_))
    ));
}

#[test]
fn physical_coefficients_survive_overflow_and_underflow_of_their_ratio() {
    let big = 2.0_f64.powi(1000);
    for viscosity in [big, big.recip()] {
        let flow = layer(viscosity.recip(), viscosity, 1.0, 0.0)
            .build([4; 2])
            .unwrap();
        assert_eq!(flow.viscosity().get(), viscosity);
        assert_eq!(flow.diffusivity(), Some(1.0));
    }
}

fn power(k: i32) -> f64 {
    if k < -1022 {
        f64::from_bits(1_u64 << (1074 + k))
    } else if k > 1023 {
        f64::INFINITY
    } else {
        f64::from_bits(((1023 + k) as u64) << 52)
    }
}

proptest! {
    #[test]
    fn powers_of_two_realize_the_prescribed_free_fall_scales(r in -537i32..512, p in -537i32..512) {
        let case = layer(power(2*r), power(2*p), 1.0, 0.0);
        let nu = power(p-r);
        let kappa = power(-p-r);
        if nu.is_finite() && kappa.is_finite() {
            let flow = case.build([4;2]).unwrap();
            prop_assert_eq!(flow.viscosity().get(), nu);
            prop_assert_eq!(flow.diffusivity(), Some(kappa));
        } else {
            prop_assert!(case.build([4;2]).is_err());
        }
    }
}
