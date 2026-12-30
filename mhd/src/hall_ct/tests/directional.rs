use super::*;
use crate::hall_ct::certify::{CertifyError, DirectionalError, FrozenCriterion, FrozenError};

#[test]
fn smooth_wave_retains_a_margin_under_refinement() {
    for n in [32, 64, 128, 256] {
        let dz = 1.0 / n as f64;
        let m = bm([1, 1, n], [1.0, 1.0, dz], 1.0, 0.0);
        let mut state = state0(&m, whistler_flux(&m, 1.0, 0.125, 1));
        let mut ws = HallCtWorkspace::for_model_with_newton(&m, 4).unwrap();
        let mut budget = HallCtBudget::new(10_000_000);
        let step = state
            .prepare(
                1.0,
                HallCtControl::default(),
                lim(6, dz * 1e-9, 1e-10),
                &mut ws,
                &mut budget,
            )
            .unwrap();
        let (step, cert) = step.certify_directional(&mut budget).unwrap();
        assert!(cert.coercivity_lower > 0.8, "{n}: {cert:?}");
        assert!(cert.endpoint_l2_error_tesla < 1e-7);
        assert!(
            matches!(
                step.certify_frozen(FrozenCriterion::MidpointCurrent, &mut budget),
                Err(FrozenError::NotContractive { .. })
            ),
            "{n}"
        );
        assert_eq!(state.step(), 0);
    }
}

#[test]
fn stress_counts_material_jumps_and_rejects_equality() {
    // A static field has zero residual. Its y current is supported on
    // sites 1 and 3, and the narrow y spacing doubles the variation cost.
    let gl = HallCtGridLimits { max_sites: 4 };
    for i in 0..4 {
        let mut spec = HallCtSpec::uniform([1, 1, 4], [1.0, 0.5, 1.0], 0.5, 0.0, gl).unwrap();
        spec.hall_coefficient[i] = -1.0;
        let m = spec.build(gl).unwrap();
        let mut state = state0(&m, fx(&[0.5, 0.0, -0.5, 0.0]));
        let mut ws = ws_for(&m);
        let mut budget = HallCtBudget::new(100_000);
        let step = state
            .prepare(
                2.0,
                HallCtControl::default(),
                lim(1, 0.0, 0.0),
                &mut ws,
                &mut budget,
            )
            .unwrap();
        let result = step.certify_directional(&mut budget);
        if i % 2 == 0 {
            let (step, cert) = result.unwrap();
            assert_eq!(cert.coercivity_lower, 0.5);
            assert_eq!(cert.endpoint_l2_error_tesla, 0.0);
            step.commit();
            assert_eq!(state.step(), 1);
        } else {
            assert!(matches!(
                result,
                Err(DirectionalError::Stress { loss: 1.0 })
            ));
            assert_eq!(state.step(), 0);
        }
    }
}

#[test]
fn localized_defect_charges_only_active_faces_and_can_refuse() {
    let n = 128;
    let m = bm([1, 1, n], [1.0; 3], 1.0, 0.0);
    let mut ws = ws_for(&m);
    let mut budget = HallCtBudget::new(100_000);
    for guide in [1.0, 512.0] {
        let mut flux = vec![[0.0, 0.0, guide]; n];
        flux[0][0] = 0.125;
        let mut state = state0(&m, flux);
        let step = state
            .prepare(
                1.0,
                HallCtControl::default(),
                lim(1, 64.0, 0.0),
                &mut ws,
                &mut budget,
            )
            .unwrap();
        let peak = step.receipt().max_faraday_residual();
        let result = step.certify_directional(&mut budget);
        if guide == 1.0 {
            // Two centered differences of an impulse give [1,-2,1]/4.
            let (_, cert) = result.unwrap();
            let exact = (1.5 * peak * peak).sqrt();
            assert!(cert.residual_l2_tesla >= exact && cert.residual_l2_tesla <= exact.next_up());
        } else {
            assert!(matches!(result, Err(DirectionalError::Residual { .. })));
            assert_eq!(state.step(), 0);
        }
    }
}

#[test]
fn refusal_and_reuse_preserve_directional_scratch_invariants() {
    let ext = [1, 1, 4];
    let m = bm(ext, [1.0; 3], 1.0, 0.0);
    let mut ws = ws_for(&m);
    let mut budget = HallCtBudget::new(100_000);
    let mut state = state0(&m, fx(&[1.0, 0.0, -1.0, 0.0]));
    for cancelled in [false, true] {
        let step = state
            .prepare(
                1.0,
                HallCtControl::default(),
                lim(1, 0.0, 0.0),
                &mut ws,
                &mut budget,
            )
            .unwrap();
        let token = CancelToken::new();
        if cancelled {
            token.cancel();
        }
        let mut short = HallCtBudget::with_cancellation(7, token);
        let err = step.certify_directional(&mut short).unwrap_err();
        match (cancelled, err) {
            (true, DirectionalError::Check(CertifyError::Solver(HallCtError::Cancelled)))
            | (
                false,
                DirectionalError::Check(CertifyError::Solver(HallCtError::BudgetExhausted {
                    ..
                })),
            ) => (),
            other => panic!("{other:?}"),
        }
        assert_eq!(state.step(), 0);
        assert!(ws.midpoint_flux().unwrap().is_none());
    }
    for (eta, emf) in [(1.0, 0.0), (0.0, 1.0), (0.0, 0.0)] {
        let m = bm(ext, [1.0; 3], 0.0, eta);
        let mut state = state0(&m, vec![[1.0; 3]; 4]);
        let control = HallCtControl {
            external_emf: Some(&[[emf; 3]; 4]),
        };
        let step = state
            .prepare(1.0, control, lim(1, 0.0, 0.0), &mut ws, &mut budget)
            .unwrap();
        let mut exact = HallCtBudget::new(8);
        match (eta, emf, step.certify_directional(&mut exact)) {
            (1.0, _, Err(DirectionalError::Check(CertifyError::NonzeroResistivity)))
            | (_, 1.0, Err(DirectionalError::Check(CertifyError::NonzeroExternalEmf))) => (),
            (0.0, 0.0, Ok((_, c))) => {
                assert_eq!(c.coercivity_lower, 1.0);
                assert_eq!(c.endpoint_l2_error_tesla, 0.0);
                assert_eq!(exact.remaining(), 0);
            }
            other => panic!("{other:?}"),
        }
    }
}

#[test]
fn anisotropic_cyclic_shear_matches_the_centered_curl() {
    let cap = HallCtGridLimits { max_sites: 64 };
    let mut spec = HallCtSpec::uniform([4; 3], [1.0, 2.0, 4.0], 1.0, 0.0, cap).unwrap();
    let sine = [0.0, 1.0, 0.0, -1.0];
    let mut flux = Vec::new();
    // B = (2 sin y, 4 sin z, sin x), with phases in quarter turns.
    for z in 0..4 {
        for y in 0..4 {
            for x in 0..4 {
                if (x + y + z) % 2 != 0 {
                    spec.hall_coefficient[flux.len()] = -1.0;
                }
                flux.push([16.0 * sine[y], 16.0 * sine[z], 2.0 * sine[x]]);
            }
        }
    }
    let m = spec.build(cap).unwrap();
    let mut state = state0(&m, flux);
    let mut ws = ws_for(&m);
    let mut budget = HallCtBudget::new(100_000);
    let dt = 1.0 / 64.0;
    let step = state
        .prepare(
            dt,
            HallCtControl::default(),
            lim(1, 16.0, 0.0),
            &mut ws,
            &mut budget,
        )
        .unwrap();
    let (_, cert) = step.certify_directional(&mut budget).unwrap();
    // Gathered curl = -(cos z, cos x, cos y). With alternating signs
    // the physical difference rows are (2,1,¼), (1,1,½), (2,½,½).
    // Each maximum transverse width is 2.
    let stress = 7.0 + 1.0625_f64.sqrt() + 1.25_f64.sqrt() + 4.25_f64.sqrt();
    let alpha = 1.0 - dt * stress / 4.0;
    assert!((alpha - 2.0 * f64::EPSILON..=alpha).contains(&cert.coercivity_lower));
}
