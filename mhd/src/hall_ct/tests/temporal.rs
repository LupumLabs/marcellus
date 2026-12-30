use super::*;
use crate::hall_ct::certify::{CertifyError, TemporalError};

fn wave(m: &M, amplitude: f64) -> Vec<[f64; 3]> {
    let [dx, dy, dz] = m.spacing();
    let a = amplitude;
    [[a, 0.0], [0.0, a], [-a, 0.0], [0.0, -a]]
        .map(|[x, y]| [x * dy * dz, y * dx * dz, dx * dy])
        .to_vec()
}

#[test]
fn zero_faraday_defect_can_still_miss_the_time_tolerance() {
    let m = bm([1, 1, 4], [1.0; 3], 1.0, 0.0);
    let a = 1.0 / 32.0;
    let initial = wave(&m, a);
    let mut state = state0(&m, initial.clone());
    let mut ws = HallCtWorkspace::for_model_with_newton(&m, 2).unwrap();
    let mut budget = HallCtBudget::new(100_000);
    let limits = lim(8, 0.0, 0.0);
    let step = state
        .prepare(2.0, HallCtControl::default(), limits, &mut ws, &mut budget)
        .unwrap();
    assert_eq!(step.receipt().max_faraday_residual(), 0.0);
    let (step, discrete) = step.certify_directional(&mut budget).unwrap();
    assert_eq!(discrete.endpoint_l2_error_tesla, 0.0);
    // Exact grid phase 2 versus the midpoint quarter turn.
    let error = 4.0 * a * (1.0 - TAU / 8.0).sin();
    assert!(error > 0.02);
    let upper = match step.certify_temporal(0.02, &mut budget).unwrap_err() {
        TemporalError::ToleranceExceeded { upper, .. } => upper,
        other => panic!("{other:?}"),
    };
    assert!(upper >= error && upper < 5.0 * error);
    assert_eq!(state.flux(), initial);
    assert_eq!(state.step(), 0);
    assert!(ws.midpoint_flux().unwrap().is_none());

    // The comparison must not overwrite the accepted trial or other certificates.
    let step = state
        .prepare(2.0, HallCtControl::default(), limits, &mut ws, &mut budget)
        .unwrap();
    let (step, time) = step.certify_temporal(upper, &mut budget).unwrap();
    let (step, repeated) = step.certify_directional(&mut budget).unwrap();
    assert_eq!(repeated, discrete);
    assert_eq!(time.faraday_l2_tesla, 0.0);
    assert_eq!(time.growth_upper, 0.1875);
    assert_eq!(time.endpoint_l2_error_tesla, upper);
    let (step, again) = step.certify_temporal(upper, &mut budget).unwrap();
    assert_eq!(time, again);
    step.commit();
    assert_eq!(state.flux()[0], [0.0, a, 1.0]);
    assert_eq!(
        ws.midpoint_flux().unwrap().unwrap()[0],
        [a / 2.0, a / 2.0, 1.0]
    );
}

#[test]
fn signed_layered_frequencies_are_enclosed_under_time_refinement() {
    let cap = HallCtGridLimits { max_sites: 4 };
    let mut spec = HallCtSpec::uniform([1, 1, 4], [0.5, 2.0, 0.5], 1.0, 0.0, cap).unwrap();
    spec.hall_coefficient = vec![-2.0, 2.0, 0.0, 1.0];
    let m = spec.build(cap).unwrap();
    let mut ws = HallCtWorkspace::for_model_with_newton(&m, 6).unwrap();
    let mut budget = HallCtBudget::new(1_000_000);
    let initial = wave(&m, 1.0 / 64.0);
    let mut state = state0(&m, initial.clone());
    let mut previous = None;
    for dt in [0.0625, 0.03125, 0.015625, 0.0078125] {
        let step = state
            .prepare(
                dt,
                HallCtControl::default(),
                lim(6, 1e-13, 1e-12),
                &mut ws,
                &mut budget,
            )
            .unwrap();
        let (step, cert) = step.certify_temporal(f64::MAX, &mut budget).unwrap();
        // On four layers the two centered differences rotate each opposite
        // pair with the other pair's mean k divided by dz². Face areas differ.
        let mut sq = 0.0;
        for (i, row) in step.candidate_flux().iter().enumerate() {
            let omega = if i % 2 == 0 { 6.0 } else { -4.0 };
            let (s, c) = (omega * dt).sin_cos();
            let x = initial[i][0];
            let y = initial[i][1] * 4.0;
            sq += (row[0] - (c * x - s * y)).powi(2)
                + (row[1] * 4.0 - (s * x + c * y)).powi(2)
                + (row[2] - 1.0).powi(2);
        }
        let error = sq.sqrt();
        let upper = cert.endpoint_l2_error_tesla;
        assert!(upper >= error && upper < 5.0 * error, "{error} {cert:?}");
        if let Some(last) = previous {
            assert!((7.0..9.0).contains(&(last / upper)));
        }
        previous = Some(upper);
    }
}

#[test]
fn loose_trial_charges_the_actual_endpoint_mismatch() {
    let m = bm([1, 1, 4], [1.0; 3], 1.0, 0.0);
    let a = 1.0 / 128.0;
    let mut state = state0(&m, wave(&m, a));
    let mut ws = ws_for(&m);
    let mut budget = HallCtBudget::new(100_000);
    let step = state
        .prepare(
            0.125,
            HallCtControl::default(),
            lim(1, a, 0.0),
            &mut ws,
            &mut budget,
        )
        .unwrap();
    let (_, cert) = step.certify_temporal(f64::MAX, &mut budget).unwrap();
    assert_eq!(cert.faraday_l2_tesla, a / 4.0);
    assert!(cert.endpoint_l2_error_tesla >= cert.faraday_l2_tesla + cert.defect_l2_tesla);
}

#[test]
fn late_budget_refusal_and_cancel_allow_a_clean_retry() {
    let m = bm([1, 1, 4], [1.0; 3], 1.0, 0.0);
    let mut state = state0(&m, fx(&[1.0, 0.0, -1.0, 0.0]));
    let mut ws = ws_for(&m);
    let mut budget = HallCtBudget::new(100_000);
    let credits = 51 * 4;
    for cancelled in [false, true] {
        let step = state
            .prepare(
                2.0,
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
        let mut short = HallCtBudget::with_cancellation(credits - 1, token);
        let err = step.certify_temporal(0.0, &mut short).unwrap_err();
        match (cancelled, err) {
            (
                false,
                TemporalError::Check(CertifyError::Solver(HallCtError::BudgetExhausted { .. })),
            ) => assert_eq!(short.spent(), credits - 4),
            (true, TemporalError::Check(CertifyError::Solver(HallCtError::Cancelled))) => {
                assert_eq!(short.spent(), 0)
            }
            other => panic!("{other:?}"),
        }
        assert_eq!(state.step(), 0);
        assert!(ws.midpoint_flux().unwrap().is_none());
    }
    let step = state
        .prepare(
            2.0,
            HallCtControl::default(),
            lim(1, 0.0, 0.0),
            &mut ws,
            &mut budget,
        )
        .unwrap();
    let mut exact = HallCtBudget::new(credits);
    let (step, cert) = step.certify_temporal(0.0, &mut exact).unwrap();
    assert_eq!(exact.remaining(), 0);
    assert_eq!(cert.growth_upper, 1.5);
    assert_eq!(cert.endpoint_l2_error_tesla, 0.0);
    step.commit();
}

#[test]
fn rejects_invalid_requests_before_the_first_scan() {
    let mut budget = HallCtBudget::new(100_000);
    for (eta, emf, limit) in [
        (0.0, 0.0, -1.0),
        (0.0, 0.0, f64::INFINITY),
        (0.0, 0.0, f64::NAN),
        (0.0, 1.0, 0.0),
        (1.0, 0.0, 0.0),
    ] {
        let m = bm([1, 1, 4], [1.0; 3], 1.0, eta);
        let mut state = state0(&m, vec![[0.0; 3]; 4]);
        let mut ws = ws_for(&m);
        let control = HallCtControl {
            external_emf: Some(&[[emf; 3]; 4]),
        };
        let step = state
            .prepare(1.0, control, lim(1, 0.0, 0.0), &mut ws, &mut budget)
            .unwrap();
        let mut empty = HallCtBudget::new(0);
        let err = step.certify_temporal(limit, &mut empty).unwrap_err();
        match (eta, emf, err) {
            (0.0, 0.0, TemporalError::InvalidLimit)
            | (0.0, 1.0, TemporalError::Check(CertifyError::NonzeroExternalEmf))
            | (1.0, 0.0, TemporalError::Check(CertifyError::NonzeroResistivity)) => (),
            other => panic!("{other:?}"),
        }
        assert_eq!(state.step(), 0);
    }
}

#[test]
fn nonlinear_anisotropic_control_charges_the_last_sample() {
    let cap = HallCtGridLimits { max_sites: 27 };
    let mut spec = HallCtSpec::uniform([3; 3], [0.5, 1.0, 2.0], 0.0, 0.0, cap).unwrap();
    let f = [0.0, 1.0, -1.0];
    let mut flux = Vec::new();
    for z in 0..3 {
        for y in 0..3 {
            for x in 0..3 {
                spec.hall_coefficient[flux.len()] = ((x + 2 * y + z) % 4) as f64 - 1.0;
                let q = [x, y, z];
                flux.push(std::array::from_fn(|i| {
                    let density =
                        f[q[(i + 1) % 3]] / 4.0 + f[q[(i + 2) % 3]] / 8.0 + f64::from(i == 2);
                    density * [2.0, 1.0, 0.5][i]
                }));
            }
        }
    }
    let model = spec.build(cap).unwrap();
    let mut state = state0(&model, flux);
    let mut ws = ws_for(&model);
    let mut budget = HallCtBudget::new(100_000);
    let step = state
        .prepare(
            0.125,
            HallCtControl::default(),
            lim(1, 1.0, 0.0),
            &mut ws,
            &mut budget,
        )
        .unwrap();
    let (_, cert) = step.certify_temporal(1.0, &mut budget).unwrap();
    // With x=a the curve is a+s v. Exact rational density stencils give
    // the squared norms of v and v-h F(a+v). The last node maximizes both
    // defect and stress (initial growth 0.679724, middle 0.683491).
    let faraday = (16_133_833.0 * p2(-29)).sqrt();
    let defect = 2.25 * (12_693_416_694_895_672_024_059.0 * p2(-84)).sqrt();
    for (bound, reference) in [
        (cert.faraday_l2_tesla, faraday),
        (cert.defect_l2_tesla, defect),
        (cert.growth_upper, 0.6873098585546495),
    ] {
        assert!((bound - reference).abs() < 2e-15, "{bound} vs {reference}");
    }
}

#[test]
fn growth_above_one_amplifies_a_nonzero_defect() {
    let m = bm([1, 1, 4], [1.0; 3], 1.0, 0.0);
    let mut state = state0(&m, wave(&m, 0.25));
    let mut ws = HallCtWorkspace::for_model_with_newton(&m, 2).unwrap();
    let mut budget = HallCtBudget::new(100_000);
    let step = state
        .prepare(
            2.0,
            HallCtControl::default(),
            lim(8, 1e-13, 1e-12),
            &mut ws,
            &mut budget,
        )
        .unwrap();
    let (_, cert) = step.certify_temporal(f64::MAX, &mut budget).unwrap();
    let g = cert.growth_upper;
    assert!((g - 1.5).abs() < 1e-12);
    assert!(cert.defect_l2_tesla > 0.0);
    // For 0 < g < n, the first two terms of -n log(1-g/n) give
    // a lower bound. A geometric series bounds all remaining terms.
    let n = 65536.0;
    let lo = g + g * g / (2.0 * n);
    let hi = lo + g.powi(3) / (3.0 * n * (n - g));
    let factor = (cert.endpoint_l2_error_tesla - cert.faraday_l2_tesla) / cert.defect_l2_tesla;
    assert!(
        (lo.exp()..=hi.exp() * (1.0 + 1e-10)).contains(&factor),
        "{cert:?}"
    );
}

#[test]
fn zero_growth_margin_refuses_before_division() {
    // A static field with a single nonzero difference bound D_yz = 32768.
    let m = bm([1, 1, 4], [1.0, 0.5, 1.0], 65536.0, 0.0);
    let mut state = state0(&m, fx(&[0.25, 0.0, -0.25, 0.0]));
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
    assert!(matches!(
        step.certify_temporal(f64::MAX, &mut budget),
        Err(TemporalError::Growth { upper: 65536.0 })
    ));
    assert_eq!(state.step(), 0);
    assert!(ws.midpoint_flux().unwrap().is_none());
}
