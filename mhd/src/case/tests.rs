use super::*;
use proptest::prelude::*;

#[test]
fn sizing_precedes_any_field_allocation() {
    assert!(matches!(
        grid([3, 3, 2], [1.0; 3]),
        Err(Grid3Error::Dimensions)
    ));
    assert!(matches!(
        grid([usize::MAX, 3, 3], [1.0; 3]),
        Err(Grid3Error::Dimensions)
    ));
    assert!(matches!(
        grid([64, 64, 65], [1.0; 3]),
        Err(Grid3Error::Cells { .. })
    ));
    assert!(grid([64; 3], [1.0; 3]).is_ok());
    assert!(matches!(
        grid([3; 3], [f64::NAN; 3]),
        Err(Grid3Error::Length { .. })
    ));
}

#[test]
fn invalid_conductivity_and_diverging_velocity_never_install_a_state() {
    let mesh = grid([3; 3], [3.0; 3]).unwrap();
    let invalid = Case::from_fn(
        mesh.clone(),
        1.0,
        0.25,
        |axis, p| {
            if axis == Axis3::Y && p[1] == 3.0 {
                0.0
            } else {
                1.0
            }
        },
        [1.0; 3],
    );
    assert!(matches!(invalid, Err(Error::Circuit(_))));
    let case = Case::uniform(mesh, 1.0, 0.25, 1.0, [1.0; 3]).unwrap();
    assert!(matches!(
        case.state_from_fn(|axis, p| p[axis.index()], 0.0),
        Err(Error::SourceDivergence { .. })
    ));
    assert!(case.uniform_state([0.0, f64::INFINITY, 1.0], 0.0).is_err());
}

#[test]
fn sampled_material_and_shear_match_native_inputs_including_seams() {
    let mesh = grid([3, 4, 5], [3.0, 8.0, 20.0]).unwrap();
    let b = [0.0, 1.0, 0.0];
    let case = Case::from_fn(mesh.clone(), 2.0, 0.25, |axis, p| 1.0 + p[axis.index()], b).unwrap();
    let mut sigma = Vec::new();
    let mut velocity = Vec::new();
    for face in mesh.faces() {
        let [x, y, z] = mesh.coordinates(face.tail()).unwrap();
        sigma.push(match face.axis() {
            Axis3::X => 2.0 + x as f64,
            Axis3::Y => 3.0 + 2.0 * y as f64,
            Axis3::Z => 5.0 + 4.0 * z as f64,
        });
        velocity.push(if face.axis() == Axis3::X {
            2.0 * y as f64 - 3.0
        } else {
            0.0
        });
    }
    let reference = PeriodicMhd3::new(mesh, 2.0, 0.25, &sigma, b).unwrap();
    assert_eq!(case.model().fingerprint(), reference.fingerprint());
    let mut trial = case
        .state_from_fn(
            |axis, p| if axis == Axis3::X { p[1] - 4.0 } else { 0.0 },
            1.0,
        )
        .unwrap();
    assert_eq!(trial.velocity(), velocity);
    let mut native = reference.state(velocity, 1.0, 0.0).unwrap();
    let a = trial
        .advance(0.01, case.limits(), &mut case.budget().unwrap())
        .unwrap();
    let b = native
        .advance(0.01, case.limits(), &mut StepBudget::new(1_000_000))
        .unwrap();
    assert_eq!(a.energy(), b.energy());
    assert_eq!(trial.velocity(), native.velocity());
    assert_eq!(trial.pressure(), native.pressure());
}

#[test]
fn rejected_policy_preserves_admission_and_work_credits() {
    let mut case = Case::uniform(grid([3; 3], [1.0; 3]).unwrap(), 1.0, 0.1, 1.0, [0.0; 3]).unwrap();
    let original = case.limits();
    let credits = case.budget().unwrap().remaining();
    for invalid in [f64::NAN, f64::INFINITY, -f64::from_bits(1)] {
        let mut limits = original;
        limits.coupling_iterations = NonZeroU32::MIN;
        limits.fluid.divergence = invalid;
        assert!(matches!(case.set_limits(limits), Err(Error::Limits)));
        assert_eq!(case.limits().fluid.divergence, original.fluid.divergence);
        assert_eq!(case.budget().unwrap().remaining(), credits);
        case.uniform_state([0.0; 3], 0.0).unwrap();
    }
}

#[test]
fn custom_limits_remain_binding_after_setup() {
    let mut case = Case::uniform(
        grid([3; 3], [3.0; 3]).unwrap(),
        2.0,
        0.125,
        3.0,
        [0.0, 1.0, 0.0],
    )
    .unwrap();
    let mut limits = case.limits();
    limits.coupling_iterations = NonZeroU32::MIN;
    case.set_limits(limits).unwrap();
    let mut state = case.uniform_state([1.0, 0.0, 0.0], 1.0).unwrap();
    let before = state.velocity().to_vec();
    let mut budget = case.budget().unwrap();
    assert!(matches!(
        state.advance(0.05, case.limits(), &mut budget),
        Err(Error::Coupling { iterations: 1, .. })
    ));
    assert_eq!(state.velocity(), before);
    assert_eq!((state.time(), state.step()), (1.0, 0));
    assert!(budget.remaining() < case.budget().unwrap().remaining());
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(24))]
    #[test]
    fn a_full_accepted_trial_consumes_exactly_one_share(
        shape in prop::array::uniform3(3_usize..=6),
        count in 1u32..64,
        tight in any::<bool>(),
    ) {
        let mesh = grid(shape, [1.0; 3]).unwrap();
        let precision = if tight { Precision::Tight } else { Precision::Standard };
        let mut case = Case::uniform(mesh, 1.0, 0.1, 3.0, [0.0; 3]).unwrap();
        let mut limits = StepLimits::for_grid(case.model().grid(), precision).unwrap();
        limits.coupling_iterations = NonZeroU32::new(count).unwrap();
        case.set_limits(limits).unwrap();
        let mut state = case.uniform_state([0.0; 3], 0.0).unwrap();
        let mut budget = case.budget().unwrap();
        let total = budget.remaining();
        let share = total / u64::from(count);
        let mut short = StepBudget::new(share - 1);
        let refused = state.advance(0.25, case.limits(), &mut short);
        prop_assert!(matches!(refused, Err(Error::Fluid(Stokes3Error::Work))));
        prop_assert_eq!(short.remaining(), share - 1);
        prop_assert_eq!(state.step(), 0);
        let receipt = state.advance(0.25, case.limits(), &mut budget).unwrap();
        prop_assert_eq!(receipt.coupling_iterations(), 1);
        prop_assert_eq!(budget.remaining(), total - share);
        prop_assert_eq!(share * u64::from(count), total);
    }
}

#[test]
fn precision_tiers_and_potential_iteration_bounds() {
    for (dims, iterations) in [
        ([3, 3, 11], 200),
        ([4, 5, 5], 200),
        ([3, 4, 9], 216),
        ([8, 16, 16], 4096),
        ([8, 16, 17], 4096),
    ] {
        let mesh = grid(dims, [1.0; 3]).unwrap();
        for (tier, residual, work, energy) in [
            (Precision::Standard, 1e-9, 1e-7, 1e-6),
            (Precision::Tight, 1e-12, 1e-10, 1e-9),
        ] {
            let limits = StepLimits::for_grid(&mesh, tier).unwrap();
            assert_eq!(limits.electric.max_iterations, iterations);
            assert_eq!(limits.electric.tolerance_amperes, residual);
            assert_eq!(limits.fluid.momentum, residual);
            assert_eq!(limits.fluid.divergence, residual);
            assert_eq!(limits.fluid.velocity_imaginary, residual);
            assert_eq!(limits.fluid.pressure_imaginary, residual);
            assert_eq!(limits.fluid.work_balance, work);
            assert_eq!(limits.energy_joules, energy);
        }
    }
}
