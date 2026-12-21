use std::{f64::consts::TAU, sync::Arc};

use proptest::prelude::*;

use super::{
    CancelToken, HallCtBudget, HallCtControl, HallCtError, HallCtGridLimits, HallCtSpec,
    HallCtState, HallCtWorkspace, bm, default_limits,
};
use crate::hall_ct::{
    certify::{CertifyError, certify_resistive_midpoint_coercivity},
    spectrum::compare_modes,
};

#[test]
fn checkpoint_and_snapshot_restore_preserve_invariants_and_reject_mismatches() {
    let model_a = bm([4, 2, 2], [0.5, 0.5, 0.5], 0.2, 0.05);
    let model_b = bm([4, 2, 2], [0.5, 0.5, 0.5], 0.3, 0.05);
    let model_geom = bm([2, 2, 2], [0.5, 0.5, 0.5], 0.2, 0.05);

    assert_ne!(model_a.fingerprint(), model_b.fingerprint());
    assert_ne!(model_a.fingerprint(), model_geom.fingerprint());
    let model_a_dup = bm([4, 2, 2], [0.5, 0.5, 0.5], 0.2, 0.05);
    assert_eq!(model_a.fingerprint(), model_a_dup.fingerprint());

    let pot: Vec<_> = (0..model_a.site_count())
        .map(|s| {
            let [x, y, z] = model_a.coordinates(s).unwrap();
            let arg = TAU * x as f64 / 4.0;
            [
                0.0,
                0.01 * (arg + y as f64).sin(),
                0.01 * (arg + z as f64).cos(),
            ]
        })
        .collect();
    let flux0 = model_a.flux_from_potential(&pot, [0.1, 0.0, 0.2]).unwrap();
    let mut state = HallCtState::new(Arc::clone(&model_a), flux0.clone(), 0.25, 1e-12).unwrap();
    let cp0 = state.checkpoint().unwrap();
    let snap0 = state.snapshot().unwrap();
    let run_id_before = state.run_id();

    let mut ws = HallCtWorkspace::for_model(&model_a).unwrap();
    let mut budget = HallCtBudget::new(100_000);
    let receipt1 = state
        .advance(
            0.01,
            HallCtControl::default(),
            default_limits(),
            &mut ws,
            &mut budget,
        )
        .unwrap();
    assert_eq!(state.step(), 1);
    assert_ne!(state.flux(), flux0.as_slice());

    // Restoring the checkpoint resets flux, time, step, and divergence in place with a fresh run_id.
    state.restore_checkpoint(&cp0).unwrap();
    assert_eq!(state.step(), 0);
    assert_eq!(state.time(), 0.25);
    assert_eq!(state.flux(), flux0.as_slice());
    assert_eq!(state.divergence(), cp0.divergence());
    assert_ne!(state.run_id(), run_id_before);

    // Stepping again from the restored checkpoint reproduces the exact trajectory.
    let receipt2 = state
        .advance(
            0.01,
            HallCtControl::default(),
            default_limits(),
            &mut ws,
            &mut budget,
        )
        .unwrap();
    assert_eq!(receipt1, receipt2);

    // Mismatched material or geometry fails closed and leaves state untouched.
    let mut other_mat = HallCtState::new(
        Arc::clone(&model_b),
        vec![[0.0, 0.0, 0.1]; model_b.site_count()],
        1.0,
        1e-12,
    )
    .unwrap();
    let before_other = other_mat.flux().to_vec();
    assert!(matches!(
        other_mat.restore_checkpoint(&cp0),
        Err(HallCtError::CheckpointModelMismatch)
    ));
    assert_eq!(other_mat.flux(), before_other.as_slice());
    assert_eq!(other_mat.time(), 1.0);

    let mut other_geom = HallCtState::new(
        Arc::clone(&model_geom),
        vec![[0.0, 0.0, 0.1]; model_geom.site_count()],
        2.0,
        1e-12,
    )
    .unwrap();
    assert!(matches!(
        other_geom.restore_checkpoint(&cp0),
        Err(HallCtError::ModelMismatch {
            expected: [2, 2, 2],
            actual: [4, 2, 2]
        })
    ));

    // In-place snapshot restore works and rejects corrupted divergence or mismatched spec.
    state.restore_from_snapshot(&snap0, 1e-12).unwrap();
    assert_eq!(state.step(), 0);
    assert_eq!(state.time(), 0.25);
    assert_eq!(state.flux(), flux0.as_slice());

    let mut bad_snap = snap0.clone();
    bad_snap.flux[0][0] += 1.0;
    assert!(matches!(
        state.restore_from_snapshot(&bad_snap, 1e-12),
        Err(HallCtError::DivergenceExceeded { .. })
    ));
    assert_eq!(state.flux(), flux0.as_slice());

    let mut wrong_spec_snap = snap0;
    wrong_spec_snap.spec.resistivity = 0.06;
    assert!(matches!(
        state.restore_from_snapshot(&wrong_spec_snap, 1e-12),
        Err(HallCtError::CheckpointModelMismatch)
    ));
}

#[test]
fn prepared_resistive_coercivity_certifies_forced_and_unforced_steps_and_rolls_back_on_refusal() {
    let model = bm([4, 2, 2], [0.5, 0.5, 0.5], 0.25, 0.2);
    let pot: Vec<_> = (0..model.site_count())
        .map(|s| {
            let [x, _, _] = model.coordinates(s).unwrap();
            let arg = TAU * x as f64 / 4.0;
            [0.0, 0.02 * arg.sin(), 0.02 * arg.cos()]
        })
        .collect();
    let flux = model.flux_from_potential(&pot, [0.1, 0.0, 0.0]).unwrap();
    let emf: Vec<_> = (0..model.site_count())
        .map(|s| {
            let [x, _, _] = model.coordinates(s).unwrap();
            let arg = TAU * x as f64 / 4.0;
            [0.0, 0.005 * arg.cos(), -0.005 * arg.sin()]
        })
        .collect();

    let mut state = HallCtState::new(Arc::clone(&model), flux.clone(), 0.0, 1e-12).unwrap();
    let mut ws = HallCtWorkspace::for_model(&model).unwrap();
    let mut budget = HallCtBudget::new(500_000);

    let prepared = state
        .prepare(
            0.01,
            HallCtControl {
                external_emf: Some(&emf),
            },
            default_limits(),
            &mut ws,
            &mut budget,
        )
        .unwrap();
    let spent_before_cert = budget.spent();
    let (prepared, cert) = prepared.certify_resistive_coercivity(&mut budget).unwrap();
    assert_eq!(
        budget.spent() - spent_before_cert,
        model.site_count() as u64
    );
    assert!(cert.coercivity_margin > 0.0 && cert.coercivity_margin <= 1.0);
    assert!(cert.coercivity_deficit < 1.0);
    assert!(cert.hodge_inverse_bound >= 1.0);
    assert!(cert.euclidean_inverse_bound >= 1.0);

    let receipt = prepared.commit();
    assert_eq!(receipt.step, 1);

    // Compare against the standalone midpoint coercivity helper on the committed midpoint.
    let mid = ws.midpoint_flux().unwrap().unwrap();
    let standalone = certify_resistive_midpoint_coercivity(&model, &mid, 0.01).unwrap();
    assert!(
        (cert.shear_bound - standalone.shear_bound).abs()
            <= 1e-12 * standalone.shear_bound.max(1.0)
    );

    // Zero resistivity refuses cleanly without committing state.
    let pure_hall = bm([4, 2, 2], [0.5, 0.5, 0.5], 0.25, 0.0);
    let mut pure_state =
        HallCtState::new(Arc::clone(&pure_hall), flux.clone(), 0.0, 1e-12).unwrap();
    let mut pure_ws = HallCtWorkspace::for_model(&pure_hall).unwrap();
    let mut pure_budget = HallCtBudget::new(500_000);
    let pure_step = pure_state
        .prepare(
            0.01,
            HallCtControl::default(),
            default_limits(),
            &mut pure_ws,
            &mut pure_budget,
        )
        .unwrap();
    assert!(matches!(
        pure_step.certify_resistive_coercivity(&mut pure_budget),
        Err(CertifyError::ZeroResistivity)
    ));
    assert_eq!(pure_state.step(), 0);
    assert_eq!(pure_state.flux(), flux.as_slice());

    // Zero Hall coefficient certifies margin = 1.0 with zero extra passes.
    let pure_res = bm([4, 2, 2], [0.5, 1.0, 0.5], 0.0, 0.2);
    let mut res_state = HallCtState::new(Arc::clone(&pure_res), flux.clone(), 0.0, 1e-12).unwrap();
    let mut res_ws = HallCtWorkspace::for_model(&pure_res).unwrap();
    let mut res_budget = HallCtBudget::new(500_000);
    let res_step = res_state
        .prepare(
            0.01,
            HallCtControl::default(),
            default_limits(),
            &mut res_ws,
            &mut res_budget,
        )
        .unwrap();
    let spent_before = res_budget.spent();
    let (res_step, res_cert) = res_step
        .certify_resistive_coercivity(&mut res_budget)
        .unwrap();
    assert_eq!(res_budget.spent(), spent_before);
    assert_eq!(res_cert.shear_bound, 0.0);
    assert_eq!(res_cert.coercivity_margin, 1.0);
    assert_eq!(res_cert.hodge_inverse_bound, 1.0);
    assert_eq!(res_cert.euclidean_inverse_bound, 2.0);
    res_step.cancel();
    assert_eq!(res_state.step(), 0);

    // Exhausted budget refuses coercivity without installing the prepared step.
    let mut tight_state = HallCtState::new(Arc::clone(&model), flux.clone(), 0.0, 1e-12).unwrap();
    let mut tight_ws = HallCtWorkspace::for_model(&model).unwrap();
    let mut tight_budget = HallCtBudget::new(500_000);
    let tight_step = tight_state
        .prepare(
            0.01,
            HallCtControl::default(),
            default_limits(),
            &mut tight_ws,
            &mut tight_budget,
        )
        .unwrap();
    let mut empty_budget = HallCtBudget::new(0);
    assert!(matches!(
        tight_step.certify_resistive_coercivity(&mut empty_budget),
        Err(CertifyError::Solver(HallCtError::BudgetExhausted { .. }))
    ));
    assert_eq!(tight_state.step(), 0);
}

#[test]
fn spectral_summary_recovers_pure_whistler_mode_and_respects_budget_and_cancel() {
    let extents = [1, 1, 8];
    let spacing = [0.5, 0.5, 0.5];
    let model = bm(extents, spacing, 0.1, 0.0);
    let area = spacing[0] * spacing[1];
    let amp = 0.25;
    let guide_b = 1.5;

    let flux: Vec<_> = (0..model.site_count())
        .map(|z| {
            let theta = TAU * (z as f64) / 8.0;
            [
                amp * theta.cos() * area,
                amp * theta.sin() * area,
                guide_b * area,
            ]
        })
        .collect();
    let state = HallCtState::new(Arc::clone(&model), flux, 0.0, 1e-12).unwrap();

    let spec = state.spectral_summary(4).unwrap();
    assert_eq!(spec.extents, extents);
    assert!((spec.dc_power - guide_b * guide_b).abs() <= 1e-12);
    assert!((spec.total_fluctuation_power - amp * amp).abs() <= 1e-12);
    assert!(!spec.dominant_modes.is_empty());
    let top = spec.dominant_modes[0];
    assert_eq!(top.wavevector, [0, 0, 1]);
    assert_eq!(top.wavenumber_sq, 1);
    assert!((top.amplitude - amp).abs() <= 1e-12);
    assert!((top.energy_fraction - 1.0).abs() <= 1e-12);

    // Budgeted call bills credits; pre-cancelled token rejects with zero credits spent.
    let mut budget = HallCtBudget::new(100_000);
    let metered = state.spectral_summary_metered(4, &mut budget).unwrap();
    assert_eq!(metered, spec);
    assert!(budget.spent() > 0);

    let token = CancelToken::new();
    token.cancel();
    let mut cancelled = HallCtBudget::with_cancellation(100_000, token);
    assert!(matches!(
        state.spectral_summary_metered(4, &mut cancelled),
        Err(HallCtError::Cancelled)
    ));
    assert_eq!(cancelled.spent(), 0);
}

#[test]
fn spectral_summary_handles_subnormal_volume_tiny_fluctuation_and_large_amplitude() {
    // Regression 1: subnormal cell volume must not corrupt transverse face-area density scaling.
    let h = 2.0_f64.powi(-358);
    let sub_model = bm([1, 1, 1], [1.5 * h, h, h], 0.0, 0.0);
    let sub_state =
        HallCtState::new(Arc::clone(&sub_model), vec![[h * h, 0.0, 0.0]], 0.0, 0.0).unwrap();
    let sub_spec = sub_state.spectral_summary(4).unwrap();
    assert!((sub_spec.dc_power - 1.0).abs() <= 1e-15);
    assert_eq!(sub_spec.total_fluctuation_power, 0.0);
    assert!(sub_spec.dominant_modes.is_empty());

    // Regression 2: small fluctuation on a large guide with non-power-of-two face area survives.
    let guide_model = bm([1, 1, 2], [1.0, 3.0, 1.0], 0.0, 0.0);
    let guide_state = HallCtState::new(
        Arc::clone(&guide_model),
        vec![[1.5, 0.0, 0.0], [1.5_f64.next_up(), 0.0, 0.0]],
        0.0,
        0.0,
    )
    .unwrap();
    let guide_spec = guide_state.spectral_summary(4).unwrap();
    let expected_fluct = (2.0_f64.powi(-52) / 6.0).powi(2);
    assert!(
        (guide_spec.total_fluctuation_power - expected_fluct).abs() <= 1e-12 * expected_fluct,
        "got {}, expected {}",
        guide_spec.total_fluctuation_power,
        expected_fluct
    );
    assert_eq!(guide_spec.dominant_modes.len(), 1);
    assert_eq!(guide_spec.dominant_modes[0].wavevector, [0, 0, 1]);

    // Regression 3: large finite amplitude (1e154) must not spuriously overflow before 1/N normalization.
    let large_model = bm([1, 1, 2], [1.0, 1.0, 1.0], 0.0, 0.0);
    let large_state = HallCtState::new(
        Arc::clone(&large_model),
        vec![[1e154, 0.0, 0.0], [-1e154, 0.0, 0.0]],
        0.0,
        0.0,
    )
    .unwrap();
    let large_spec = large_state.spectral_summary(1).unwrap();
    assert_eq!(large_spec.dc_power, 0.0);
    assert!((large_spec.total_fluctuation_power - 1e308).abs() <= 1e-12 * 1e308);
    assert_eq!(large_spec.dominant_modes.len(), 1);
    assert!((large_spec.dominant_modes[0].amplitude - 1e154).abs() <= 1e-12 * 1e154);

    // Bounded top-k honors max_modes = 1 and agrees with full ranking prefix.
    let multi_model = bm([4, 4, 2], [0.5, 0.5, 0.5], 0.1, 0.0);
    let pot: Vec<_> = (0..multi_model.site_count())
        .map(|s| {
            let [x, y, z] = multi_model.coordinates(s).unwrap();
            [
                0.05 * (TAU * x as f64 / 4.0).sin(),
                0.03 * (TAU * y as f64 / 4.0).cos(),
                0.02 * (TAU * (x + y + z) as f64 / 4.0).sin(),
            ]
        })
        .collect();
    let flux = multi_model
        .flux_from_potential(&pot, [0.2, -0.1, 0.3])
        .unwrap();
    let multi_state = HallCtState::new(Arc::clone(&multi_model), flux, 0.0, 1e-12).unwrap();
    let top1 = multi_state.spectral_summary(1).unwrap();
    let top8 = multi_state.spectral_summary(8).unwrap();
    assert_eq!(top1.dominant_modes.len(), 1);
    assert_eq!(top1.dominant_modes[0], top8.dominant_modes[0]);
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(24))]

    #[test]
    fn spectral_summary_satisfies_parseval_and_deterministic_ordering(
        nx in 2usize..=4,
        ny in 2usize..=4,
        nz in 2usize..=4,
        raw in prop::collection::vec((-50i16..=50, -50i16..=50, -50i16..=50), 64..=64),
    ) {
        let sites = nx * ny * nz;
        let limits = HallCtGridLimits { max_sites: 64 };
        let model = HallCtSpec::uniform([nx, ny, nz], [0.5, 1.0, 0.25], 0.1, 0.0, limits)
            .unwrap()
            .build(limits)
            .unwrap();
        let pot: Vec<_> = raw[..sites]
            .iter()
            .map(|&(x, y, z)| [f64::from(x) * 0.01, f64::from(y) * 0.01, f64::from(z) * 0.01])
            .collect();
        let flux = model.flux_from_potential(&pot, [0.1, -0.2, 0.3]).unwrap();
        let state = HallCtState::new(Arc::clone(&model), flux, 0.0, 1e-11).unwrap();

        let spectrum = state.spectral_summary(sites).unwrap();

        // Independently verify DC and centered fluctuation powers via transverse areas h_j * h_k.
        let spacing = model.spacing();
        let areas = [
            spacing[1] * spacing[2],
            spacing[0] * spacing[2],
            spacing[0] * spacing[1],
        ];
        let mut mean_flux = [0.0_f64; 3];
        for row in state.flux() {
            for a in 0..3 {
                mean_flux[a] += row[a];
            }
        }
        for m in &mut mean_flux {
            *m /= sites as f64;
        }
        let expected_dc: f64 = (0..3).map(|a| (mean_flux[a] / areas[a]).powi(2)).sum();
        let mut expected_fluct = 0.0_f64;
        for row in state.flux() {
            for a in 0..3 {
                let db = (row[a] - mean_flux[a]) / areas[a];
                expected_fluct += db * db;
            }
        }
        expected_fluct /= sites as f64;

        let dc_tol = 1e-11 * expected_dc.max(1.0);
        let fluct_tol = 1e-11 * expected_fluct.max(1e-12);
        prop_assert!((spectrum.dc_power - expected_dc).abs() <= dc_tol);
        prop_assert!((spectrum.total_fluctuation_power - expected_fluct).abs() <= fluct_tol);

        let shell_sum: f64 = spectrum.shell_power.iter().sum();
        prop_assert!((shell_sum - (expected_dc + expected_fluct)).abs() <= dc_tol + fluct_tol);

        // Dominant modes are deterministically sorted and their fractions sum to 1 when nonzero.
        for pair in spectrum.dominant_modes.windows(2) {
            prop_assert!(compare_modes(&pair[0], &pair[1]).is_le());
        }
        if spectrum.total_fluctuation_power > 0.0 {
            let frac_sum: f64 = spectrum.dominant_modes.iter().map(|m| m.energy_fraction).sum();
            prop_assert!((frac_sum - 1.0).abs() <= 1e-11);
        }
    }
}
