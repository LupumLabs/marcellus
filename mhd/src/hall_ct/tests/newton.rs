use super::*;

#[test]
fn workspace_preserves_thread_and_unwind_traits() {
    fn check<T: Send + Sync + std::panic::RefUnwindSafe + std::panic::UnwindSafe>() {}
    check::<HallCtWorkspace>();
}

fn limits() -> HallCtLimits {
    HallCtLimits {
        max_iterations: NonZeroU32::new(6).unwrap(),
        faraday_residual: 1e-12,
        divergence: 1e-12,
        energy_balance: 1e-11,
        relaxation: 1.0,
    }
}

#[test]
fn stiff_whistler_matches_midpoint_phase_outside_picard_stability() {
    for n in [8, 16, 32, 64] {
        let m = bm([1, 1, n], [1.0, 1.0, 0.5], 1.0, 0.0);
        let mut state = state0(&m, whistler_flux(&m, 1.0, 0.01, n / 4));
        let mut budget = HallCtBudget::new(1_000_000);
        let dt = 4.0;
        let control = HallCtControl::default();
        assert!(matches!(
            state.advance(dt, control, limits(), &mut ws_for(&m), &mut budget),
            Err(HallCtError::DidNotConverge { .. })
        ));
        let mut solver = HallCtWorkspace::for_model_with_newton(&m, 1).unwrap();
        let receipt = state
            .advance(dt, control, limits(), &mut solver, &mut budget)
            .unwrap();
        assert_eq!(receipt.ohmic_dissipation(), 0.0);
        assert!(receipt.max_faraday_residual() <= limits().faraday_residual);
        let phase = 2.0 * (4.0 * dt / 2.0).atan();
        for (z, row) in state.flux().iter().enumerate() {
            let angle = TAU * z as f64 / 4.0 + phase;
            assert!((row[0] - 0.005 * angle.cos()).abs() < 1e-13);
            assert!((row[1] - 0.005 * angle.sin()).abs() < 1e-13);
        }
    }
}

#[test]
fn budget_and_drop_preserve_state_and_allow_newton_retry() {
    let m = bm([1, 1, 16], [1.0; 3], 1.0, 0.0);
    let initial = whistler_flux(&m, 1.0, 0.125, 4);
    let mut state = state0(&m, initial.clone());
    for depth in [0, super::super::MAX_KRYLOV_DIMENSION + 1] {
        assert!(matches!(
            HallCtWorkspace::for_model_with_newton(&m, depth),
            Err(HallCtError::InvalidLimits)
        ));
    }
    let mut ws = HallCtWorkspace::for_model_with_newton(&m, 4).unwrap();
    let mut ample = HallCtBudget::new(u64::MAX);
    let control = HallCtControl::default();
    let dt = 4.0;
    let receipt = *state
        .prepare(dt, control, limits(), &mut ws, &mut ample)
        .unwrap()
        .receipt();
    assert!(ws.jacobian_products() > 0);
    assert!(ws.midpoint_flux().unwrap().is_none());
    let mut short = HallCtBudget::new(ample.spent() / 2);
    assert!(matches!(
        state.advance(dt, control, limits(), &mut ws, &mut short),
        Err(HallCtError::BudgetExhausted { .. })
    ));
    assert!(short.spent() > 0);
    assert_eq!(state.flux(), initial);
    let token = CancelToken::new();
    token.cancel();
    let mut cancelled = HallCtBudget::with_cancellation(u64::MAX, token);
    assert!(matches!(
        state.advance(dt, control, limits(), &mut ws, &mut cancelled),
        Err(HallCtError::Cancelled)
    ));
    assert_eq!(cancelled.spent(), 0);
    assert_eq!(ws.jacobian_products(), 0);
    let mut exact = HallCtBudget::new(ample.spent());
    assert_eq!(
        state
            .advance(dt, control, limits(), &mut ws, &mut exact)
            .unwrap(),
        receipt
    );
    assert_eq!(exact.spent(), ample.spent());
}

#[test]
fn heterogeneous_forced_step_matches_independent_picard_and_reuses_plans() {
    let extents = [3, 4, 5];
    let grid = HallCtGridLimits { max_sites: 60 };
    let mut solver =
        HallCtWorkspace::for_model_with_newton(&bm(extents, [1.0; 3], 0.0, 0.0), 8).unwrap();
    for eta in [0.0625, 0.0] {
        let mut spec = HallCtSpec::uniform(extents, [1.0, 0.75, 1.25], 1.0, eta, grid).unwrap();
        for (i, k) in spec.hall_coefficient.iter_mut().enumerate() {
            *k = 0.25 + 0.5 * (i as f64).sin();
        }
        let m = spec.build(grid).unwrap();
        let field: Vec<_> = (0..60)
            .map(|i| std::array::from_fn(|a| 0.01 * ((i * 13 + a) as f64).cos()))
            .collect();
        let initial = m.flux_from_potential(&field, [0.5, -0.25, 1.0]).unwrap();
        let mut state = HallCtState::new(Arc::clone(&m), initial, 0.0, 1e-12).unwrap();
        let mut reference = state.clone();
        let control = HallCtControl {
            external_emf: Some(&field),
        };
        let mut budget = HallCtBudget::new(100_000_000);
        let dt = 0.125;
        let extended = HallCtLimits {
            max_iterations: NonZeroU32::new(64).unwrap(),
            ..limits()
        };
        let base = reference
            .advance(dt, control, extended, &mut ws_for(&m), &mut budget)
            .unwrap();
        let step = state
            .advance(dt, control, limits(), &mut solver, &mut budget)
            .unwrap();
        assert!(solver.jacobian_products() > 1);
        for (x, y) in state
            .flux()
            .iter()
            .flatten()
            .zip(reference.flux().iter().flatten())
        {
            assert!((x - y).abs() < 2e-12);
        }
        assert!((base.ohmic_dissipation() - step.ohmic_dissipation()).abs() < 2e-12);
        assert!((base.external_work() - step.external_work()).abs() < 2e-12);
    }
}

// The preconditioner norm of the Nyquist mode lies on the overflow boundary in this step.
#[test]
fn forced_step_at_the_largest_resistivity_is_refused_without_a_commit() {
    let m = bm([2, 1, 1], [1.0; 3], 0.0, f64::MAX);
    let initial = vec![[0.0, 0.0, 0.5]; 2];
    let mut state = state0(&m, initial.clone());
    let control = HallCtControl {
        external_emf: Some(&ey(&[0.01, -0.01])),
    };
    let mut solver = HallCtWorkspace::for_model_with_newton(&m, 2).unwrap();
    let mut budget = HallCtBudget::new(1_000_000);
    assert!(matches!(
        state.advance(0.5, control, limits(), &mut solver, &mut budget),
        Err(HallCtError::DidNotConverge { .. })
    ));
    assert!(solver.jacobian_products() > 0);
    assert_eq!(state.flux(), initial);
}

use crate::hall_ct::certify::{CertifyError, FrozenCriterion::*, FrozenError};

#[test]
fn initial_frozen_bound_is_guide_independent_and_current_uses_the_accepted_midpoint() {
    let m = bm([1, 1, 16], [1.0, 1.0, 0.5], 1.0, 0.0);
    let mut ws = HallCtWorkspace::for_model_with_newton(&m, 2).unwrap();
    let mut budget = HallCtBudget::new(u64::MAX);
    let amplitude = 1.0 / 1024.0;
    for guide in [1.0, 16.0] {
        let mut state = state0(&m, whistler_flux(&m, guide, amplitude, 4));
        let step = state
            .prepare(
                4.0,
                HallCtControl::default(),
                limits(),
                &mut ws,
                &mut budget,
            )
            .unwrap();
        let (step, branch) = step
            .certify_frozen(InitialFluctuation, &mut budget)
            .unwrap();
        let (step, current) = step.certify_frozen(MidpointCurrent, &mut budget).unwrap();
        assert!((branch.contraction_upper - 0.125).abs() < 1e-14);
        // Centered difference at mode π/2 has magnitude 2. Midpoint
        // rotation attenuates the wave by 1 / hypot(1, 8 guide).
        let expected = 16.0 * amplitude / (8.0 * guide).hypot(1.0);
        assert!((current.contraction_upper - expected).abs() < 1e-12);
        let residual = step.receipt().max_faraday_residual();
        for bound in [branch, current] {
            let predicted = 12.0 * residual / (1.0 - bound.contraction_upper);
            assert!(bound.endpoint_l2_error_tesla >= predicted.next_down());
            assert!(bound.endpoint_l2_error_tesla < 1e-12);
        }
        assert_eq!(step.commit().step(), 1);
    }
}

#[test]
fn current_certifies_when_initial_ball_fails_and_rejects_equality() {
    let m = bm([1, 1, 4], [2.0, 4.0, 0.5], -2.0, 0.0);
    let mut ws = ws_for(&m);
    let mut budget = HallCtBudget::new(u64::MAX);
    for amplitude in [0.0625, 0.125] {
        // Bx(z) produces only a longitudinal EMF. The exact endpoint is unchanged.
        let initial = fx(&[2.0 * amplitude, 0.0, -2.0 * amplitude, 0.0]);
        let mut state = state0(&m, initial.clone());
        let step = state
            .prepare(
                1.0,
                HallCtControl::default(),
                limits(),
                &mut ws,
                &mut budget,
            )
            .unwrap();
        assert!(matches!(
            step.certify_frozen(InitialFluctuation, &mut budget),
            Err(FrozenError::NotContractive { .. })
        ));
        assert_eq!(state.step(), 0);
        let step = state
            .prepare(
                1.0,
                HallCtControl::default(),
                limits(),
                &mut ws,
                &mut budget,
            )
            .unwrap();
        let result = step.certify_frozen(MidpointCurrent, &mut budget);
        if amplitude == 0.0625 {
            let (step, cert) = result.unwrap();
            assert_eq!(cert.contraction_upper, 0.5);
            assert_eq!(cert.endpoint_l2_error_tesla, 0.0);
            step.commit();
        } else {
            assert!(matches!(
                result,
                Err(FrozenError::NotContractive { upper: 1.0 })
            ));
            assert_eq!(state.step(), 0);
        }
        assert_eq!(state.flux(), initial);
    }
}

#[test]
fn frozen_refusal_is_transactional_and_zero_coefficients_ignore_stale_current() {
    let extents = [1, 1, 4];
    let mut ws = ws_for(&bm(extents, [1.0; 3], 1.0, 0.0));
    let mut budget = HallCtBudget::new(u64::MAX);
    for (eta, emf) in [(1.0, 0.0), (0.0, 1.0), (0.0, 0.0)] {
        let m = bm(extents, [1.0; 3], 1.0, eta);
        let mut state = state0(&m, vec![[1.0; 3]; 4]);
        let control = HallCtControl {
            external_emf: Some(&[[emf; 3]; 4]),
        };
        let step = state
            .prepare(1.0, control, limits(), &mut ws, &mut budget)
            .unwrap();
        let mut short = HallCtBudget::new(4);
        let err = step
            .certify_frozen(InitialFluctuation, &mut short)
            .unwrap_err();
        match (eta, emf, err) {
            (1.0, _, FrozenError::Check(CertifyError::NonzeroResistivity))
            | (_, 1.0, FrozenError::Check(CertifyError::NonzeroExternalEmf))
            | (
                0.0,
                0.0,
                FrozenError::Check(CertifyError::Solver(HallCtError::BudgetExhausted { .. })),
            ) => (),
            other => panic!("{other:?}"),
        }
        assert_eq!(state.step(), 0);
        assert!(ws.midpoint_flux().unwrap().is_none());
    }
    let m = bm(extents, [1.0; 3], 1.0, 0.0);
    let mut state = state0(&m, fx(&[1.0, 0.0, -1.0, 0.0]));
    let step = state
        .prepare(
            1.0,
            HallCtControl::default(),
            limits(),
            &mut ws,
            &mut budget,
        )
        .unwrap();
    let token = CancelToken::new();
    token.cancel();
    let mut stopped = HallCtBudget::with_cancellation(u64::MAX, token);
    assert!(matches!(
        step.certify_frozen(MidpointCurrent, &mut stopped),
        Err(FrozenError::Check(CertifyError::Solver(
            HallCtError::Cancelled
        )))
    ));
    assert_eq!(state.step(), 0);
    let m = bm(extents, [p2(-500), p2(500), 1.0], 0.0, 0.0);
    let mut state = state0(&m, vec![[0.0; 3]; 4]);
    let step = state
        .prepare(
            1.0,
            HallCtControl::default(),
            limits(),
            &mut ws,
            &mut budget,
        )
        .unwrap();
    let (_, bound) = step.certify_frozen(MidpointCurrent, &mut budget).unwrap();
    assert_eq!(bound.contraction_upper, 0.0);
    assert_eq!(bound.endpoint_l2_error_tesla, 0.0);
}

#[test]
fn current_bound_requires_a_closed_ball_even_when_the_factor_is_below_one() {
    let m = bm([1, 1, 4], [1.0; 3], 1.0, 0.0);
    let mut state = state0(&m, whistler_flux(&m, 1.0, 0.08, 1));
    let mut ws = ws_for(&m);
    let mut budget = HallCtBudget::new(u64::MAX);
    let loose = HallCtLimits {
        faraday_residual: 0.1,
        ..limits()
    };
    let step = state
        .prepare(1.0, HallCtControl::default(), loose, &mut ws, &mut budget)
        .unwrap();
    assert_eq!(step.receipt().iterations(), 1);
    assert!(matches!(
        step.certify_frozen(MidpointCurrent, &mut budget),
        Err(FrozenError::ResidualTooLarge)
    ));
    assert_eq!(state.step(), 0);
}

#[test]
fn certificates_cover_the_exact_quarter_turn_when_the_initial_guess_is_accepted() {
    let m = bm([1, 1, 4], [1.0; 3], 1.0, 0.0);
    let a = 1.0 / 128.0;
    let initial = vec![[a, 0.0, 1.0], [0.0, a, 1.0], [-a, 0.0, 1.0], [0.0, -a, 1.0]];
    let mut state = state0(&m, initial.clone());
    let mut ws = ws_for(&m);
    let mut budget = HallCtBudget::new(u64::MAX);
    let loose = HallCtLimits {
        faraday_residual: 2.0 * a,
        ..limits()
    };
    let step = state
        .prepare(2.0, HallCtControl::default(), loose, &mut ws, &mut budget)
        .unwrap();
    assert_eq!(step.candidate_flux(), initial);
    assert_eq!(step.receipt().max_faraday_residual(), 2.0 * a);
    // Discrete frequency 1 and dt 2 rotate (x,y) to (-y,x).
    // Every one of the four sites therefore contributes 2 a² to the error.
    let error = (8.0 * a * a).sqrt();
    let (step, directional) = step.certify_directional(&mut budget).unwrap();
    assert_eq!(directional.coercivity_lower, 1.0 - 1.5 * a);
    assert_eq!(directional.residual_l2_tesla, 4.0 * a);
    assert!(directional.endpoint_l2_error_tesla >= error);
    assert!(directional.endpoint_l2_error_tesla < 3.0 * error);
    let (step, branch) = step
        .certify_frozen(InitialFluctuation, &mut budget)
        .unwrap();
    let (_, current) = step.certify_frozen(MidpointCurrent, &mut budget).unwrap();
    for certificate in [branch, current] {
        assert!(certificate.endpoint_l2_error_tesla >= error);
        assert!(certificate.endpoint_l2_error_tesla < 4.0 * error);
    }
}

#[test]
fn background_validation_precedes_allocation() {
    let m = u1([1; 3]);
    for k in [f64::NAN, f64::INFINITY, f64::NEG_INFINITY] {
        assert!(matches!(
            HallCtWorkspace::for_model_with_newton_background(&m, 3, k),
            Err(HallCtError::NonFinite(crate::hall_ct::HallCtStage::Model))
        ));
    }
    for d in [0, usize::MAX] {
        assert!(matches!(
            HallCtWorkspace::for_model_with_newton_background(&m, d, 0.0),
            Err(HallCtError::InvalidLimits)
        ));
    }
}

#[test]
fn one_inclusion_is_resolved_in_one_bounded_correction() {
    let cap = HallCtGridLimits { max_sites: 64 };
    let base = HallCtSpec::uniform([4; 3], [1.0; 3], 1.0, 0.0, cap).unwrap();
    let m = base.clone().build(cap).unwrap();
    let mut background = HallCtWorkspace::for_model_with_newton_background(&m, 3, 1.0).unwrap();
    let mut mean = HallCtWorkspace::for_model_with_newton(&m, 3).unwrap();
    let mut emf = [[0.0; 3]; 64];
    emf[0] = [1e-7, -2e-7, 3e-7];
    let control = HallCtControl {
        external_emf: Some(&emf),
    };
    let limits = HallCtLimits {
        divergence: 1e-12,
        ..lim(2, 1e-11, 1e-10)
    };
    for (k, guide) in [(-1023.0, [1.0, -2.0, 4.0]), (1025.0, [-2.0, 4.0, 1.0])] {
        let mut spec = base.clone();
        spec.hall_coefficient[0] = k;
        let model = spec.build(cap).unwrap();
        let mut state = state0(&model, vec![guide; 64]);
        let mut budget = HallCtBudget::new(100_000);
        assert!(matches!(
            state.advance(1.0, control, limits, &mut mean, &mut budget),
            Err(HallCtError::DidNotConverge { residual, .. }) if residual > 1e-9
        ));
        assert_eq!(state.step(), 0);
        let receipt = state
            .advance(1.0, control, limits, &mut background, &mut budget)
            .unwrap();
        assert_eq!(receipt.iterations(), 2);
        assert!(receipt.max_faraday_residual() <= limits.faraday_residual);
        assert_eq!(background.jacobian_products(), 3);
        assert_eq!(state.step(), 1);
    }

    // The rank estimate closes a linear solve. A larger forcing leaves
    // enough quadratic remainder to fail the same nonlinear acceptance gate.
    let mut spec = base;
    spec.hall_coefficient[0] = 1025.0;
    let mut state = state0(&spec.build(cap).unwrap(), vec![[1.0, -2.0, 4.0]; 64]);
    emf[0] = [1e-3, -2e-3, 3e-3];
    let strong = HallCtControl {
        external_emf: Some(&emf),
    };
    let mut budget = HallCtBudget::new(100_000);
    assert!(
        matches!(state.advance(1.0, strong, limits, &mut background, &mut budget),
       Err(HallCtError::DidNotConverge { residual, .. }) if residual > 1e-9)
    );
    assert_eq!(state.step(), 0);
}
