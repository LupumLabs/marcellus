use super::*;
use crate::{case::grid, eddy::Drive};
use num_bigint::BigInt;
use proptest::prelude::*;

const REFERENCE: Reference = Reference {
    length: 2.0,
    speed: 4.0,
    density: 8.0,
};
const SHEAR: Hartmann = Hartmann {
    reference: REFERENCE,
    hartmann: 8.0,
    interaction: 2.0,
    conductivity: 2.0,
    axis: Axis3::Y,
};
const WAVE: HallWave = HallWave {
    reference: REFERENCE,
    magnetic_reynolds: 16.0,
    lundquist: 8.0,
    hall_length: 0.5,
    permeability: 2.0,
    viscosity: 0.125,
    axis: Axis3::Z,
};
const RING: EddyRing = EddyRing {
    length: 2.0,
    area: 1.0,
    speed: 4.0,
    permeability: 2.0,
    magnetic_reynolds: 16.0,
    inductance: 0.5,
};

#[test]
fn fixed_physical_groups_survive_mesh_refinement() {
    assert_eq!(SHEAR.coefficients().unwrap(), (0.25, [0.0, 4.0, 0.0]));
    let limits = HallCtGridLimits { max_sites: 512 };
    for n in [4, 8] {
        let mesh = grid([n; 3], [2.0; 3]).unwrap();
        let wave = WAVE
            .spec(mesh.shape(), mesh.spacing(), limits)
            .unwrap()
            .build(limits)
            .unwrap();
        let case = SHEAR.build(mesh.clone()).unwrap();
        let native = Case::uniform(mesh, 8.0, 0.25, 2.0, [0.0, 4.0, 0.0]).unwrap();
        assert_eq!(case.model().fingerprint(), native.model().fingerprint());
        assert_eq!(wave.guide(), [0.0, 0.0, 8.0]);
        assert_eq!(wave.alfven_velocity(), [0.0, 0.0, 2.0]);
        assert_eq!(wave.resistivity(), 0.5);
        assert!(
            wave.induction()
                .hall_coefficient()
                .iter()
                .all(|&x| x == 0.125)
        );
        assert_eq!(wave.kinematic_viscosity(), 0.125);
    }
    let ideal = HallWave {
        hall_length: 0.0,
        ..WAVE
    };
    let spec = ideal.spec([1; 3], [2.0; 3], limits).unwrap();
    assert_eq!(spec.induction.hall_coefficient, [0.0]);
}

#[test]
fn reversing_the_drive_leaves_refined_ring_heat_invariant() {
    assert_eq!(RING.conductivity().unwrap(), 1.0);
    // R = 2 ohms, L = 1/2 H, dt = 1/2 s. Four volts give one amp at midpoint.
    for n in [2, 4, 8, 16, MAX_LINKS] {
        let model = RING.build(n).unwrap();
        for sign in [-1_i32, 1] {
            let mut state = model.state(&[0.0]).unwrap();
            let drive = Drive {
                source: f64::from(sign) * 4.0 / n as f64,
                motion: 0.0,
            };
            let out = state.advance(0.5, &vec![drive; n]).unwrap();
            assert!(
                out.currents()
                    .map(|v| v.ratio())
                    .eq([&Q::from_integer((sign * 2).into())])
            );
            assert_eq!(out.joule_heat().ratio(), &Q::from_integer(1.into()));
            assert_eq!(out.magnetic_after(), out.joule_heat());
            let share = Q::new(1.into(), n.into());
            assert_eq!(out.cell_heat().len(), n);
            assert!(out.cell_heat().all(|v| v.ratio() == &share));
        }
    }
}

#[test]
fn invalid_and_unrepresentable_inputs_fail_before_construction() {
    let limits = HallCtGridLimits { max_sites: 16 };
    for x in [f64::NAN, 0.0, -1.0, f64::INFINITY] {
        let shear = Hartmann {
            hartmann: x,
            ..SHEAR
        };
        let wave = HallWave {
            magnetic_reynolds: x,
            ..WAVE
        };
        let ring = EddyRing { length: x, ..RING };
        assert!(matches!(shear.coefficients(), Err(PresetError::Input(_))));
        assert!(matches!(
            wave.spec([1; 3], [1.0; 3], limits),
            Err(PresetError::Input(_))
        ));
        assert!(matches!(ring.build(3), Err(PresetError::Input(_))));
    }
    for n in [0, 1, MAX_LINKS + 1, usize::MAX] {
        assert!(matches!(RING.build(n), Err(PresetError::Segments(_))));
    }
    assert!(matches!(
        WAVE.spec([4; 3], [1.0; 3], limits),
        Err(PresetError::Hall(_))
    ));
    let shear = Hartmann {
        hartmann: f64::MAX,
        ..SHEAR
    };
    assert!(matches!(
        shear.coefficients(),
        Err(PresetError::Range("viscosity"))
    ));
    let wave = HallWave {
        hall_length: f64::from_bits(1),
        ..WAVE
    };
    assert!(matches!(
        wave.spec([1; 3], [1.0; 3], limits),
        Err(PresetError::Range("Hall coefficient"))
    ));
    let ring = EddyRing {
        area: f64::MAX,
        length: 8.0,
        ..RING
    };
    assert!(matches!(
        ring.build(2),
        Err(PresetError::Range("segment volume"))
    ));
}

#[test]
fn squares_may_leave_binary64_without_losing_the_field() {
    for exponent in [-800, 800] {
        let x = 2_f64.powi(exponent);
        let value = Q::from_float(x).unwrap();
        assert_eq!(root("field", &value * &value).unwrap(), x);
    }
    let shear = Hartmann {
        hartmann: f64::MAX,
        interaction: f64::MAX,
        conductivity: f64::MAX,
        reference: Reference {
            length: f64::MAX,
            speed: 1.0,
            density: f64::MAX,
        },
        axis: Axis3::X,
    };
    assert_eq!(shear.coefficients().unwrap(), (1.0, [1.0, 0.0, 0.0]));
    let overflow =
        Q::from_integer((BigInt::from(1) << 1024_usize) - (BigInt::from(1) << 970_usize));
    assert!(matches!(
        root("field", &overflow * &overflow),
        Err(PresetError::Range(_))
    ));
    let tiny = Q::from_float(f64::from_bits(1)).unwrap() / BigInt::from(2);
    assert!(matches!(
        root("field", &tiny * &tiny),
        Err(PresetError::Range(_))
    ));
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(32))]
    #[test]
    fn exact_square_midpoints_round_to_even(lo in 1_u64..f64::MAX.to_bits()) {
        let a = Q::from_float(f64::from_bits(lo)).unwrap();
        let b = Q::from_float(f64::from_bits(lo+1)).unwrap();
        let mid = (&a + &b) / BigInt::from(2);
        let expected = lo + (lo & 1);
        prop_assert_eq!(root("field", &mid * &mid).unwrap().to_bits(), expected);
        prop_assert_eq!(root("field", &a * &mid).unwrap().to_bits(), lo);
        prop_assert_eq!(root("field", &b * &mid).unwrap().to_bits(), lo + 1);
    }
}

#[test]
fn subnormal_segment_conductance_changes_the_effective_loop_resistance() {
    let least = f64::from_bits(1);
    let ring = EddyRing {
        length: 4.0,
        area: 1.0,
        speed: 1.0,
        permeability: 1.0,
        magnetic_reynolds: 4.0 * least,
        inductance: 1.0,
    };
    let one = Q::from_integer(1.into());
    let two = Q::from_integer(2.into());
    let mut measured = Vec::new();
    for n in [3, 4] {
        let model = ring.build(n).unwrap();
        let mut state = model.state(&[0.0]).unwrap();
        let mut drive = vec![Drive::default(); n];
        drive[0].source = 1.0;
        let step = state.advance(1.0, &drive).unwrap();
        // With L = dt = V = 1 and zero initial current, I₁ = 2/(2 + R).
        let resistance = &two / step.currents().next().unwrap().ratio() - &two;
        assert_eq!(
            resistance,
            Q::from_integer(n.into()) / Q::from_float(least).unwrap()
        );
        measured.push(resistance);
    }
    assert_eq!(
        &measured[1] / &measured[0] - one,
        Q::new(1.into(), 3.into())
    );
}
