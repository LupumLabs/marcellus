use std::{f64::consts::TAU, num::NonZeroU32, sync::Arc};

use proptest::prelude::*;

use super::{
    CancelToken, HallCtBudget, HallCtControl, HallCtError, HallCtGridLimits, HallCtLimits,
    HallCtModel, HallCtSnapshot, HallCtSpec, HallCtState, HallCtWorkspace, MAX_ANDERSON_DEPTH,
    arith::ScaledPairErr,
    energy_replay::{EnergyCheck, TrialEnergy},
    operator::{
        EmfScratch, evaluate_hall_emf_num, forward_curl_exact, forward_curl_f64_terms,
        hall_emf_bilinear_bound, magnetic_energy, max_abs, max_divergence, model_volume_exact,
        scaled_norm3,
    },
};

type M = Arc<HallCtModel>;
type R = super::HallCtReceipt;
type StepRes = Result<(HallCtState, R), HallCtError>;
fn try_bm(ext: [usize; 3], sp: [f64; 3], k: f64, eta: f64) -> Result<M, HallCtError> {
    let gl = HallCtGridLimits { max_sites: 512 };
    HallCtSpec::uniform(ext, sp, k, eta, gl)?.build(gl)
}
fn bm(ext: [usize; 3], sp: [f64; 3], k: f64, eta: f64) -> M {
    try_bm(ext, sp, k, eta).unwrap()
}
fn state0(m: &M, flux: Vec<[f64; 3]>) -> HallCtState {
    HallCtState::new(Arc::clone(m), flux, 0.0, 0.0).unwrap()
}
fn ws_for(m: &HallCtModel) -> HallCtWorkspace {
    HallCtWorkspace::for_model(m).unwrap()
}
fn p2(e: i32) -> f64 {
    2.0_f64.powi(e)
}
fn fx(xs: &[f64]) -> Vec<[f64; 3]> {
    xs.iter().map(|&x| [x, 0.0, 0.0]).collect()
}
fn ey(ys: &[f64]) -> Vec<[f64; 3]> {
    ys.iter().map(|&y| [0.0, y, 0.0]).collect()
}
fn err_e<T>(r: Result<T, HallCtError>) {
    assert!(matches!(r, Err(HallCtError::EnergyBalanceExceeded { .. })));
}
fn me(m: &M, f: &[[f64; 3]]) -> f64 {
    magnetic_energy(m, f, &mut || Ok(())).unwrap()
}
fn xcol(s: &HallCtState) -> Vec<f64> {
    s.flux().iter().map(|r| r[0]).collect()
}
fn b2(s: [f64; 3], eta: f64) -> M {
    bm([1, 1, 2], s, 0.0, eta)
}
fn u1(ext: [usize; 3]) -> M {
    bm(ext, [1.0; 3], 0.0, 0.0)
}
fn run1(m: &M, f: Vec<[f64; 3]>, e: Option<&[[f64; 3]]>, l: HallCtLimits) -> (HallCtState, R) {
    run(m, f, 1.0, e, l).unwrap()
}
fn r1(m: &M, x: &[f64], y: &[f64], l: HallCtLimits) -> StepRes {
    ry(m, x, 1.0, y, l)
}
fn ok2(m: &M, x: &[f64], dt: f64, y: &[f64], l: HallCtLimits, e: [f64; 2]) -> R {
    let (s, r) = ry(m, x, dt, y, l).unwrap();
    eq2(&s, e[0], e[1]);
    assert_eq!((r.max_faraday_residual(), r.energy_defect()), (0.0, 0.0));
    r
}
fn o1(m: &M, x: &[f64], y: &[f64], l: HallCtLimits, e: [f64; 2]) -> R {
    ok2(m, x, 1.0, y, l, e)
}
fn dnc(r: StepRes, min: f64) {
    assert!(matches!(r, Err(HallCtError::DidNotConverge { residual, .. }) if residual >= min));
}
fn eq2(s: &HallCtState, a: f64, b: f64) {
    assert_eq!((s.flux()[0][0], s.flux()[1][0]), (a, b));
}
fn run(m: &M, flux: Vec<[f64; 3]>, dt: f64, ext: Option<&[[f64; 3]]>, l: HallCtLimits) -> StepRes {
    let (mut s, mut w, mut b) = (state0(m, flux), ws_for(m), HallCtBudget::new(100_000));
    let r = s.advance(dt, HallCtControl { external_emf: ext }, l, &mut w, &mut b)?;
    Ok((s, r))
}
fn ry(m: &M, x: &[f64], dt: f64, y: &[f64], l: HallCtLimits) -> StepRes {
    run(m, fx(x), dt, Some(&ey(y)), l)
}
fn eval_emf(m: &HallCtModel, f: &[[f64; 3]]) -> (Vec<[ScaledPairErr; 3]>, Vec<[ScaledPairErr; 3]>) {
    let z = || vec![[ScaledPairErr::ZERO; 3]; m.site_count()];
    let mid: Vec<_> = f.iter().map(|r| r.map(ScaledPairErr::from_f64)).collect();
    let (mut cur, mut fg, mut pr, mut ce, mut ee) = (z(), z(), z(), z(), z());
    let mut s = EmfScratch {
        current: &mut cur,
        face_gather: &mut fg,
        pairing: &mut pr,
        cell_emf: &mut ce,
        edge_emf: &mut ee,
    };
    evaluate_hall_emf_num(m, &mid, &mut s);
    (cur, ee)
}
fn lim(it: u32, far: f64, eng: f64) -> HallCtLimits {
    HallCtLimits {
        max_iterations: NonZeroU32::new(it).unwrap(),
        faraday_residual: far,
        divergence: 0.0,
        energy_balance: eng,
        relaxation: 1.0,
    }
}
fn default_limits() -> HallCtLimits {
    HallCtLimits {
        divergence: 1e-13,
        ..lim(64, 1e-13, 1e-12)
    }
}

#[test]
fn uniform_flux_receipt_preserves_clock_guide_and_hodge_energy() {
    let model = u1([1; 3]);
    let field = [1.0, -2.0, 4.0];
    let mut ws = ws_for(&model);
    let mut state = HallCtState::new(model, vec![field], -0.25, 0.0).unwrap();
    let receipt = state
        .advance(
            0.125,
            HallCtControl::default(),
            lim(2, 0.0, 0.0),
            &mut ws,
            &mut HallCtBudget::new(1_000),
        )
        .unwrap();
    assert_eq!(receipt.source_time(), -0.25);
    assert_eq!(receipt.duration(), 0.125);
    assert_eq!(receipt.endpoint_time(), -0.125);
    assert_eq!(receipt.step(), state.step());
    assert_eq!(receipt.guide_flux(), field);
    assert_eq!(receipt.midpoint_norm_inf(), 4.0);
    assert_eq!(receipt.magnetic_energy_before(), 10.5);
    assert_eq!(receipt.magnetic_energy_after(), 10.5);
    assert_eq!(receipt.ohmic_dissipation(), 0.0);
    assert_eq!(receipt.external_work(), 0.0);
    assert_eq!(receipt.energy_defect(), 0.0);
}

#[test]
fn exact_balance_recovers_wide_work_and_ohmic_cancellation() {
    let a = p2(100) + p2(48);
    let before = vec![[a, 1.0, 0.0], [-a, -1.0, 0.0]];
    // With unit z spacing, these edge EMFs cancel the resistive EMF at the unchanged midpoint.
    let ext = [[2.0, -2.0 * a, 0.0], [-2.0, 2.0 * a, 0.0]];
    let mut broken = ext;
    broken[0][0] += 1.0;
    for spacing in [[1.0; 3], [2.0, 3.0, 1.0]] {
        let model = b2(spacing, 1.0);
        for (timestep, max_iterations) in [(1.0, 1), (0.5, 2)] {
            let (state, receipt) = run(
                &model,
                before.clone(),
                timestep,
                Some(&ext),
                lim(max_iterations, 0.0, 0.0),
            )
            .unwrap();
            assert_eq!(state.flux(), before.as_slice());
            assert_eq!(receipt.iterations(), 1);
            assert_eq!(
                (receipt.max_faraday_residual(), receipt.energy_defect()),
                (0.0, 0.0)
            );
            assert_eq!(receipt.external_work(), receipt.ohmic_dissipation());
            assert!(receipt.ohmic_dissipation() > 0.0);
        }
        err_e(run(
            &model,
            before.clone(),
            1.0,
            Some(&broken),
            lim(1, 1.0, 0.0),
        ));
    }
}

#[test]
fn exact_balance_replay_reserves_receipt_credits() {
    let model = b2([1.0; 3], 1.0);
    let a = p2(100) + p2(48);
    let mut state = state0(&model, vec![[a, 1.0, 0.0], [-a, -1.0, 0.0]]);
    let mut workspace = ws_for(&model);
    let ext = [[2.0, -2.0 * a, 0.0], [-2.0, 2.0 * a, 0.0]];
    let control = HallCtControl {
        external_emf: Some(&ext),
    };
    // The terminal trial costs 32 credits, replay costs four, and the receipt costs 12.
    for credits in [36, 44] {
        let mut budget = HallCtBudget::new(credits);
        err_e(state.prepare(1.0, control, lim(1, 0.0, 0.0), &mut workspace, &mut budget));
        assert_eq!(budget.spent(), 32);
    }

    for (max_iterations, anderson_depth) in [(1, 0), (2, 0), (2, 1)] {
        let mut workspace =
            HallCtWorkspace::for_model_with_anderson(&model, anderson_depth).unwrap();
        let mut budget = HallCtBudget::new(48);
        let prepared = state
            .prepare(
                1.0,
                control,
                lim(max_iterations, 0.0, 0.0),
                &mut workspace,
                &mut budget,
            )
            .unwrap();
        assert_eq!(prepared.receipt().energy_defect(), 0.0);
        assert_eq!(prepared.receipt().iterations(), 1);
        assert_eq!(budget.remaining(), 0);
    }
}

fn replay_wide_balance(timestep: f64, available_passes: u64) -> (bool, u64) {
    let model = b2([1.0; 3], 1.0);
    let a = p2(100) + p2(48);
    let flux = [[a, 1.0, 0.0], [-a, -1.0, 0.0]];
    let midpoint = flux.map(|row| row.map(ScaledPairErr::from_f64));
    let mut curl = [[[0.0; 4]; 3]; 2];
    forward_curl_f64_terms(
        &model,
        &[[2.0, -2.0 * a, 0.0], [-2.0, 2.0 * a, 0.0]],
        &mut curl,
    );
    let volume = model_volume_exact(&model);
    let trial = || TrialEnergy {
        model: &model,
        before: &flux,
        after: &flux,
        external_curl: Some(&curl),
        timestep,
    };
    let site_cost = 2;
    let mut normal = HallCtBudget::new(100_000);
    let EnergyCheck::Refused(refusal) = trial()
        .check(&midpoint, volume, 0.0, &mut normal, site_cost)
        .unwrap()
    else {
        panic!("ordinary gate must refuse the wide cancellation");
    };
    let mut budget = HallCtBudget::new(available_passes * site_cost);
    let recovered = trial()
        .replay_zero(&refusal, &mut budget, site_cost, 0)
        .unwrap();
    (recovered, budget.spent())
}

#[test]
fn exact_balance_replay_obeys_the_optional_pass_budget() {
    assert_eq!(replay_wide_balance(1.0, 1), (false, 0));
    assert_eq!(replay_wide_balance(1.0, 2), (true, 4));
    assert_eq!(replay_wide_balance(0.5, 2), (true, 4));
}

#[test]
fn exact_balance_replay_skips_an_impossible_initial_bound() {
    // Both signed totals scale by dt, but the lattice now needs 55 fractional bits.
    assert_eq!(replay_wide_balance(0.1, 2), (false, 0));
}

#[test]
fn exact_balance_replay_preserves_retry_budget_when_zero_is_excluded() {
    let model = u1([1, 1, 2]);
    let mut state = state0(&model, fx(&[1.0, -1.0]));
    let mut workspace = ws_for(&model);
    let mut budget = HallCtBudget::new(42);
    let receipt = state
        .advance(
            1.0,
            HallCtControl {
                external_emf: Some(&ey(&[1.0, 0.0])),
            },
            lim(2, 1.0, 0.0),
            &mut workspace,
            &mut budget,
        )
        .unwrap();
    assert_eq!(receipt.iterations(), 2);
    assert_eq!(receipt.energy_defect(), 0.0);
    eq2(&state, 0.0, 0.0);
}

#[test]
fn exact_balance_replay_preserves_retry_budget_when_zero_is_possible() {
    let model = b2([1.0; 3], 0.25);
    let a = p2(100) + p2(48);
    let mut state = state0(&model, vec![[a, 1.0, 0.0], [-a, -1.0, 0.0]]);
    let mut workspace = ws_for(&model);
    let mut budget = HallCtBudget::new(68);
    let receipt = state
        .advance(
            1.0,
            HallCtControl {
                external_emf: Some(&ey(&[-a / 2.0, a / 2.0])),
            },
            lim(2, 1.0, 1.75),
            &mut workspace,
            &mut budget,
        )
        .unwrap();
    assert_eq!(receipt.iterations(), 2);
    assert_eq!(budget.remaining(), 0);
}

fn whistler_flux(m: &HallCtModel, b0: f64, amp: f64, mode_z: usize) -> Vec<[f64; 3]> {
    let ([_, _, nz], [hx, hy, hz]) = (m.extents(), m.spacing());
    let area = [hy * hz, hz * hx, hx * hy];
    (0..m.site_count())
        .map(|site| {
            let phase =
                TAU * (mode_z as f64) * (m.coordinates(site).unwrap()[2] as f64) / (nz as f64);
            [
                amp * phase.cos() * area[0],
                amp * phase.sin() * area[1],
                b0 * area[2],
            ]
        })
        .collect()
}

#[test]
fn model_validation_whistler_dispersion_and_energy_balance() {
    let min_f = f64::from_bits(1);
    let e_sp = try_bm([2, 2, 2], [1e120; 3], 1.0, 0.0);
    let e_rs = try_bm([1, 1, 2], [1.0; 3], 0.0, -1.0);
    assert!(matches!(e_sp, Err(HallCtError::InvalidSpacing)));
    assert!(matches!(e_rs, Err(HallCtError::InvalidResistivity)));
    assert_eq!(b2([2.0; 3], min_f).resistivity(), min_f);
    let hs = 1.125 * p2(-537);
    for s in [[hs, hs, 0.5], [hs, 0.5, hs], [0.5, hs, hs]] {
        assert_eq!(bm([1, 1, 1], s, 0.0, 0.0).cell_volume(), min_f);
    }
    let (nz, b0, amp, dt) = (16, 1.0, 0.05, 0.02);
    let model = bm([2, 2, nz], [1.0, 1.0, 0.5], 0.25, 0.0);
    let initial = whistler_flux(&model, b0, amp, 1);
    let e0 = me(&model, &initial);
    let mut state = HallCtState::new(Arc::clone(&model), initial, 0.0, 1e-13).unwrap();
    let (mut ws, mut budget) = (ws_for(&model), HallCtBudget::new(500_000));
    let (ctrl0, dl) = (HallCtControl::default(), default_limits());
    for step in 1..=20 {
        let r = state.advance(dt, ctrl0, dl, &mut ws, &mut budget).unwrap();
        assert_eq!(r.step(), step);
        assert!(r.max_divergence() <= 1e-14 && r.energy_defect().abs() <= 1e-13);
        assert!((r.magnetic_energy_after() - e0).abs() <= 1e-12);
    }
    let theta = TAU / (nz as f64);
    let kz = 2.0 * (0.5 * theta).sin() / 0.5;
    let omega_d = 0.25 * b0 * kz * kz * (0.5 * theta).cos().powi(2);
    let expected = 40.0 * (0.5 * dt * omega_d).atan();
    let idx = |c| model.site_index(c).unwrap();
    let bx = state.flux()[idx([0, 0, 0])][0] + state.flux()[idx([1, 0, 0])][0];
    let by = state.flux()[idx([0, 0, 0])][1] + state.flux()[idx([0, 1, 0])][1];
    assert!((by.atan2(bx) - expected).abs() <= 1e-9 && by.atan2(bx) > 0.0);
    let m334 = bm([3, 3, 4], [1.0; 3], 0.1, 0.05);
    let wf = whistler_flux(&m334, 0.5, 0.2, 1);
    let mut s = HallCtState::new(Arc::clone(&m334), wf, 0.0, 1e-13).unwrap();
    let ext: Vec<_> = (0..m334.site_count())
        .map(|i| {
            let [x, _, z] = m334.coordinates(i).unwrap();
            [
                0.03 * (TAU * (z as f64) / 4.0).sin(),
                0.02 * (x as f64),
                0.0,
            ]
        })
        .collect();
    let ctrl = HallCtControl {
        external_emf: Some(&ext),
    };
    let r = s
        .advance(0.02, ctrl, dl, &mut ws_for(&m334), &mut budget)
        .unwrap();
    assert!(r.ohmic_dissipation() > 0.0 && r.external_work().abs() > 0.0);
    assert!(r.energy_defect().abs() <= 1e-12 && r.max_divergence() <= 1e-14);
}

#[test]
fn prepare_rollback_cancellation_budget_and_exact_arithmetic_gates() {
    let model = bm([2, 2, 4], [1.0; 3], 0.2, 0.0);
    let initial = whistler_flux(&model, 1.0, 0.1, 1);
    let mut state = HallCtState::new(Arc::clone(&model), initial.clone(), 1.5, 1e-13).unwrap();
    let (mut ws, mut budget) = (ws_for(&model), HallCtBudget::new(100_000));
    let (no_ctrl, dl) = (HallCtControl::default(), default_limits());
    let prep = state
        .prepare(0.02, no_ctrl, dl, &mut ws, &mut budget)
        .unwrap();
    assert_eq!(
        (prep.receipt().step(), state.step(), state.flux()),
        (1, 0, initial.as_slice())
    );
    assert!(budget.spent() > 0);
    let token = CancelToken::new();
    token.cancel();
    let mut cb = HallCtBudget::with_cancellation(100_000, token);
    assert!(
        matches!(
            state.advance(0.02, no_ctrl, dl, &mut ws, &mut cb),
            Err(HallCtError::Cancelled)
        ) && cb.spent() == 0
    );
    let (big, m222) = (p2(54), u1([2, 2, 2]));
    let bad_div: Vec<[f64; 3]> = (0..8)
        .map(|i| {
            let [x, y, z] = m222.coordinates(i).unwrap();
            let s = if (x + z) % 2 == 0 { 1.0 } else { -1.0 };
            [s * big, if y % 2 == 0 { 0.5 } else { -0.5 }, -s * big]
        })
        .collect();
    let d1 = HallCtState::new(m222, bad_div, 0.0, 0.0);
    assert!(matches!(d1, Err(HallCtError::DivergenceExceeded { actual, .. }) if actual == 1.0));
    let (zlim, ext3) = (lim(4, 0.0, 0.0), ey(&[0.0, -big, 0.0]));
    dnc(
        run(
            &u1([1, 1, 3]),
            fx(&[big, 1.0, -big]),
            1.0,
            Some(&ext3),
            zlim,
        ),
        1.0,
    );
    let (m122, z4) = (u1([1, 2, 2]), vec![[0.0; 3]; 4]);
    let e122 = [
        [0.0, 1.0, 0.0],
        [0.0, 0.0, big],
        [0.0, big, big],
        [0.0, -big, 0.0],
    ];
    let s122 = run1(&m122, z4.clone(), Some(&e122), zlim).0;
    assert_eq!((s122.flux()[0][0], s122.flux()[2][0]), (-1.0, 1.0));
    let (b0_t, sf) = (p2(-120), ScaledPairErr::from_f64);
    let s_t = ScaledPairErr::sum_slice(&[sf(1.5 * b0_t), sf(-b0_t), sf(1.0)]);
    assert!(!s_t.abs_up().abs_up_le_f64(1.0));
    let (m4, m112, m10, m1u) = (
        u1([1, 1, 4]),
        b2([1.0; 3], 0.0),
        u1([1, 1, 10]),
        u1([1, 1, 1]),
    );
    let (m311, m100) = (b2([3.0, 1.0, 1.0], 0.0), b2([p2(100); 3], 0.0));
    let (m2, mres) = (b2([2.0; 3], 0.0), b2([1.0; 3], 1.0));
    let (m311_r, m113) = (b2([3.0, 1.0, 1.0], 9.0), b2([1.0, 1.0, 3.0], 1.0));
    let (a, b500, b511, b1023, bsub) = (p2(27), p2(500), p2(511), p2(1023), p2(-537));
    let (b48, p971, p972, min_f) = (p2(48), p2(-971), p2(-972), f64::from_bits(1));
    let (l1, l2, z2, one) = (lim(1, 0.0, 0.0), lim(2, 0.0, 0.0), [0.0, 0.0], [1.0, -1.0]);
    let (eps, o_up) = (f64::EPSILON, 1.0_f64.next_up());
    let (mut bx10, mut ey10) = ([0.0; 10], [0.0; 10]);
    (bx10[0], bx10[2], bx10[3], bx10[4], bx10[5]) = (b48, -o_up * p971, -p971, -p972, -p972);
    (ey10[0], ey10[3], ey10[5]) = (1.0, p971, p971);
    let (xa, ya) = ([a + 1.0, a, 0.0, 0.0], [0.0, 1.0 - a, 1.0, 0.0]);
    let (xb, yb) = ([b500, b500, 1.0, 0.0], [0.0, -p2(600), 0.0, -1.0]);
    let (xs, ys) = ([bsub, -bsub], [0.0, 1.25 * bsub]);
    err_e(ry(&m4, &xa, 1.0 / a, &ya, lim(4, 1.0, 0.0)));
    err_e(r1(&m4, &xb, &yb, lim(4, p2(600), 0.0)));
    err_e(r1(&m2, &xs, &ys, lim(1, 1.0, min_f)));
    err_e(r1(&m10, &bx10, &ey10, lim(1, 1.0, b48)));
    let (f311, e311) = (
        vec![[p2(100), p2(100), 0.0], [0.0; 3]],
        [[0.0; 3], [-1.5, -(1.0 / 6.0), 0.0]],
    );
    err_e(run(&m311, f311, 1.0, Some(&e311), lim(4, 1.5, 0.0)));
    let d2 = HallCtState::new(u1([2, 1, 1]), fx(&[-p2(-54), 1.0]), 0.0, 1.0);
    assert!(matches!(d2, Err(HallCtError::DivergenceExceeded { actual, .. }) if actual > 1.0));
    let chk0 = |r: R| assert_eq!((r.max_faraday_residual(), r.energy_defect()), (0.0, 0.0));
    let (m_irr, m_ru) = (b2([1.1, 1.2, 1.3], 0.0), b2([o_up, o_up, 1.0], 1.0));
    let (ep_p, ep_n) = ([1.0 + eps, 1.0 - eps], [1.0 + eps, -(1.0 + eps)]);
    let (yf, ef) = ([0.0, -(1.0 - eps)], [p2(-104), -p2(-104)]);
    o1(&m112, &[1.0, 1.0], &[0.0, eps], zlim, ep_p);
    ok2(&m112, &one, 1.0 + eps, &yf, zlim, ef);
    o1(&m_irr, &z2, &[0.0, 1.0], l2, one);
    let r_c = o1(&m112, &one, &[0.0, 1.0], lim(2, 1.0, 0.0), [2.0, -2.0]);
    let (x_ov, y_ov, l_ov) = ([b511, -b511], [0.0, -2.0 * b511], lim(2, 2.0 * b511, 0.0));
    let r_o = o1(&m112, &x_ov, &y_ov, l_ov, [-b511, b511]);
    let r_u = o1(&m_ru, &one, &[-2.0, 2.0], l1, one);
    let l_damp = HallCtLimits {
        relaxation: 0.5,
        ..l2
    };
    o1(&m112, &one, &[0.0, eps], l_damp, ep_n);
    let (ca, cc) = ((1.0 - p2(-54)) / 3.0, p2(-110));
    let cb = p2(-54) * ca;
    let e_3t = [
        [0.0, cc, -cb],
        [0.0, 0.0, ca],
        [0.0, 0.0, ca],
        [0.0, cc, -cb],
    ];
    let (s_3t, r_3t) = run(&m122, fx(&[1.0, -1.0, -1.0, 1.0]), 3.0, Some(&e_3t), l2).unwrap();
    assert_eq!(xcol(&s_3t), [cc, -cc, -cc, cc]);
    chk0(r_3t);
    let (m11, h11) = (b2([1.0, 1.0, 1.1], 1.1), [1.1, -1.1]);
    ok2(&m11, &h11, 1.1, &[-2.0, 2.0], l1, h11);
    dnc(run(&mres, fx(&one), 1.0, None, lim(2, 4.0, 0.0)), 8.0);
    assert_eq!((r_c.iterations(), r_o.iterations()), (2, 2));
    assert_eq!((r_u.ohmic_dissipation(), r_u.external_work()), (8.0, 8.0));
    let (y_tie, l_tie) = ([-p2(-53), p2(-150)], lim(2, p2(-53), p2(-50)));
    let (s_tie, r_tie) = r1(&m112, &one, &y_tie, l_tie).unwrap();
    eq2(&s_tie, ep_n[0], ep_n[1]);
    assert!(r_tie.max_faraday_residual() <= p2(-53));
    let (x5, y5) = ([b511, b511, 1.5, 1.0], [0.0, -b511, 0.0, -1.0]);
    assert_eq!(
        r1(&m4, &x5, &y5, lim(4, b511, 0.75))
            .unwrap()
            .1
            .external_work(),
        -0.5
    );
    let mh = bm([1, 1, 4], [1.0; 3], 1.0, 0.0);
    let f_alt = vec![
        [big, 0.0, 1.0],
        [1.0, 0.0, 1.0],
        [big, 0.0, 1.0],
        [0.0, 0.0, 1.0],
    ];
    dnc(run(&mh, f_alt.clone(), 1.0, None, l1), 0.5);
    let mut cf = vec![[ScaledPairErr::ZERO; 3]; 4];
    forward_curl_exact(&mh, &eval_emf(&mh, &f_alt).1, &mut cf);
    let cf_y: Vec<_> = cf.iter().map(|r| r[1].hi.to_f64()).collect();
    assert_eq!(cf_y, [0.0, -0.5, 0.0, 0.5]);
    dnc(r1(&mres, &[1.5, 1.5], &[0.0, eps], l2), 2.0 * eps);
    for (m, dt, y, l, exp) in [
        (&m100, 1.0, &[0.0, p2(450)][..], l2, p2(800)),
        (&m112, p2(-600), &[-b1023, b1023][..], l2, p2(848)),
        (&m311, 1.0, &[0.0, 1.0][..], lim(2, 0.0, 1e-14), 3.0),
    ] {
        let (s, r) = ry(m, &z2, dt, y, l).unwrap();
        assert_eq!(
            (
                r.magnetic_energy_after(),
                r.external_work(),
                r.energy_defect()
            ),
            (exp, exp, 0.0)
        );
        if exp == p2(848) {
            eq2(&s, p2(424), -p2(424));
        }
    }
    let rmin = run(&m112, fx(&z2), min_f, None, l1).unwrap().1;
    assert_eq!(rmin.endpoint_time(), min_f);
    chk0(rmin);
    chk0(run1(&m112, fx(&z2), Some(&[[0.0, 1.0, b1023]; 2]), l1).1);
    let mrel = b2([p2(-536), p2(255), p2(255)], 1.0);
    let (srel, rrel) = run(&mrel, fx(&[b1023, -b1023]), p2(509), None, l_damp).unwrap();
    assert_eq!(srel.flux(), &[[0.0; 3]; 2]);
    let p1k = p2(1000);
    assert_eq!(
        (rrel.magnetic_energy_before(), rrel.ohmic_dissipation()),
        (p1k, p1k)
    );
    assert_eq!(rrel.energy_defect(), 0.0);
    let (a500, d530) = (p2(500), p2(-530));
    let e_sep = [
        [0.0; 3],
        [0.0, 0.0, d530],
        [0.0, a500, 0.0],
        [0.0, a500, d530],
    ];
    let (s_sep, r_sep) = run1(&m122, fx(&[-a500, -a500, a500, a500]), Some(&e_sep), l2);
    chk0(r_sep);
    assert_eq!(xcol(&s_sep), [-d530, d530, -d530, d530]);
    let l14 = lim(1, 1e-14, 1e-14);
    chk0(r1(&m311_r, &one, &[-18.0, 18.0], l14).unwrap().1);
    chk0(r1(&m113, &[9.0, -9.0], &[-2.0, 2.0], l1).unwrap().1);
    let (x16, y16) = ([b511, 0.0, 0.0, 0.0], [0.0, -b511, 0.0, 0.25]);
    let rw16 = r1(&m4, &x16, &y16, l2).unwrap().1;
    assert_eq!(rw16.external_work(), 0.0625);
    chk0(rw16);
    let chk_e = |r: R, v| {
        assert_eq!(
            (r.magnetic_energy_before(), r.magnetic_energy_after()),
            (v, v)
        )
    };
    let m111 = bm([1, 1, 1], [2.0, o_up, 1.0_f64.next_down()], 0.0, 0.0);
    chk_e(run1(&m111, fx(&[p2(512)]), None, l1).1, f64::MAX);
    assert_eq!(
        me(&m112, &[[1.0, p2(-27), 0.0], [p2(-27), min_f, 0.0]]),
        0.5_f64.next_up()
    );
    let (h28, m115) = (p2(-28), u1([1, 1, 5]));
    let mut f_neg = [[h28, h28, 0.0]; 5];
    (f_neg[0][0], f_neg[4]) = (1.0, [h28.next_down(), min_f, 0.0]);
    assert_eq!(me(&m115, &f_neg), 0.5);
    let mut e_bnd = [[0.0; 3]; 4];
    (e_bnd[0][1], e_bnd[1][2], e_bnd[2][1]) = (p2(-55), -p2(-112), 1.0);
    let r_bnd = run1(&m122, z4, Some(&e_bnd), lim(1, 1.0, 0.0)).1;
    assert!(r_bnd.max_faraday_residual() <= 1.0 && r_bnd.energy_defect() == 0.0);
    let (m119, f400) = (bm([1, 1, 9], [1.0, 1.0, 3.0], 0.0, 1.0), p2(400));
    let mut e119 = [[0.0; 3]; 9];
    e119[0][1] = f400;
    let b119 = (0..9).map(|z| [(z as f64) * f400, 0.0, 0.0]).collect();
    chk0(run1(&m119, b119, Some(&e119), l1).1);
    let m122_p1 = bm([1, 2, 2], [1.0, 3.0, 1.0], 0.0, 0.5);
    let m122_z = bm([1, 2, 2], [1.0, 1.0, 3.0], 0.0, 1.0 + eps);
    let mut e_p1 = [[0.0; 3]; 4];
    e_p1[0] = [0.0, -p2(-555), f64::from_bits(0x3c5c_71c7_1c71_c71c)];
    (e_p1[1][2], e_p1[2][1]) = (-f64::from_bits(0x3fbc_71c7_1c71_c71c), -p2(-500));
    let mut s_p1 = state0(&m122_p1, fx(&[0.5, -0.5, 0.5, -0.5]));
    let (mut w_p1, mut b_p1) = (ws_for(&m122_p1), HallCtBudget::new(100_000));
    let c_p1 = HallCtControl {
        external_emf: Some(&e_p1),
    };
    assert!(matches!(
        s_p1.prepare(1.0, c_p1, l1, &mut w_p1, &mut b_p1),
        Err(HallCtError::DidNotConverge { .. })
    ));
    let b_z: Vec<_> = [1.0, -1.0, -1.0, 1.0]
        .map(|s| [0.0, 4.5 * s, 0.5 * s])
        .into();
    let mut s_z = HallCtState::new(Arc::clone(&m122_z), b_z, 0.0, 10.0).unwrap();
    let l_z = HallCtLimits {
        divergence: 10.0,
        ..l1
    };
    let r_z = s_z
        .advance(1.0 + eps, no_ctrl, l_z, &mut w_p1, &mut b_p1)
        .unwrap();
    chk0(r_z);
    assert_eq!(r_z.ohmic_dissipation(), 0.0);
    let m222_r = bm([2, 2, 2], [1.0, 5.0, 10.0], 0.0, 1.0);
    let sg = |i| {
        if m222_r.coordinates(i).unwrap().iter().sum::<usize>() % 2 == 0 {
            1.0
        } else {
            -1.0
        }
    };
    let b222_r = (0..8)
        .map(|i| [-25.0 * sg(i), 20.0 * sg(i), 5.0 * sg(i)])
        .collect();
    let e222_r: Vec<_> = (0..8).map(|i| [0.0, 10.5 * sg(i), -42.0 * sg(i)]).collect();
    chk0(run1(&m222_r, b222_r, Some(&e222_r), l1).1);
    let (m118, a512, b485) = (bm([1, 1, 8], [3.0, 1.0, 1.0], 0.0, 0.0), p2(512), p2(485));
    let (ad, bd) = (a512.next_down(), b485.next_down());
    let f118 = ey(&[a512, a512, a512, a512, ad, ad, bd, bd.next_down()]);
    chk_e(run1(&m118, f118, None, l1).1, f64::MAX);
    chk0(run1(&mh, fx(&[1.0, p2(-200), p2(-400), 0.0]), None, l1).1);
    let mut s_st = state0(&m112, fx(&[1.0, 1.0]));
    let (mut w_st, mut b_st, e_st) = (ws_for(&m112), HallCtBudget::new(20), ey(&[0.0, p2(-55)]));
    let c_st = HallCtControl {
        external_emf: Some(&e_st),
    };
    let r_st = s_st.prepare(1.0, c_st, lim(10, 0.0, 0.0), &mut w_st, &mut b_st);
    assert!(
        matches!(r_st, Err(HallCtError::DidNotConverge { iterations: 1, residual }) if residual >= p2(-55))
    );
    chk_e(run1(&m1u, vec![[bsub, p2(-600), 0.0]], None, l1).1, min_f);
    let mut s_band = state0(&m1u, vec![[b500, p2(-500), 0.0]]);
    let (mut ws1u, mut b_band) = (ws_for(&m1u), HallCtBudget::new(3));
    let eb = s_band.prepare(1.0, no_ctrl, l1, &mut ws1u, &mut b_band);
    assert!(matches!(eb, Err(HallCtError::BudgetExhausted { .. })) && b_band.spent() == 3);
    let mut tight = HallCtBudget::new(100);
    let et = state.advance(0.02, no_ctrl, dl, &mut ws, &mut tight);
    assert!(matches!(et, Err(HallCtError::BudgetExhausted { .. })) && tight.spent() > 0);
    assert_eq!((state.step(), state.flux()), (0, initial.as_slice()));
    assert_eq!(
        state
            .advance(0.02, no_ctrl, dl, &mut ws, &mut budget)
            .unwrap()
            .step(),
        1
    );
}

#[test]
fn potential_constructor_and_to_spec_round_trip() {
    let m = bm([3, 2, 4], [0.5, 1.0, 2.0], 0.25, 0.05);
    let spec = m.to_spec().unwrap();
    let rebuilt = spec
        .clone()
        .build(HallCtGridLimits { max_sites: 64 })
        .unwrap();
    assert_eq!(rebuilt.to_spec().unwrap(), spec);

    // Exact solenoidal curl + guide flux with zero divergence.
    let pot: Vec<[f64; 3]> = (0..m.site_count())
        .map(|s| {
            let [x, y, z] = m.coordinates(s).unwrap();
            let fx = (x as f64 + 1.0) * 0.25;
            let fy = (y as f64 - 0.5) * 0.5;
            let fz = (z as f64 + 2.0) * 0.125;
            [fx - fy, fy * 2.0 + fz, fz - fx]
        })
        .collect();
    let guide = [1.5, -0.75, 2.25];
    let flux = m.flux_from_potential(&pot, guide).unwrap();
    assert_eq!(max_divergence(&m, &flux).unwrap(), 0.0);
    let st = HallCtState::new(Arc::clone(&m), flux, 0.0, 0.0).unwrap();
    assert_eq!(st.diagnostics().unwrap().guide_flux, guide);

    // Singleton axis zeroes self-difference identically.
    let m1 = bm([1, 1, 2], [1.0, 1.0, 1.0], 0.0, 0.0);
    let p1 = vec![[1e300, 1e300, 1e300], [1e300, 1e300, 1e300]];
    let f1 = m1.flux_from_potential(&p1, [0.0, 0.0, 0.0]).unwrap();
    assert_eq!(f1, vec![[0.0; 3]; 2]);

    // Explicit sign and location check of forward curl: A_y(0,0,1) = 1 produces
    // B_x(0,0,0) = -(A_y(0,0,1) - A_y(0,0,0)) = -1 and B_x(0,0,1) = -(0 - 1) = +1.
    let f_curl = m1
        .flux_from_potential(&[[0.0, 0.0, 0.0], [0.0, 1.0, 0.0]], [0.0, 0.0, 0.0])
        .unwrap();
    assert_eq!(f_curl, vec![[-1.0, 0.0, 0.0], [1.0, 0.0, 0.0]]);

    // Small guide flux added to large curl rounds into face values, shifting the
    // installed mean to 0 even while divergence remains identically zero.
    let f_shift = m1
        .flux_from_potential(&[[0.0, 0.0, 0.0], [0.0, p2(54), 0.0]], [1.0, 0.0, 0.0])
        .unwrap();
    assert_eq!(f_shift, vec![[-p2(54), 0.0, 0.0], [p2(54), 0.0, 0.0]]);
    let st_shift = HallCtState::new(Arc::clone(&m1), f_shift, 0.0, 0.0).unwrap();
    assert_eq!(st_shift.diagnostics().unwrap().guide_flux, [0.0, 0.0, 0.0]);

    // Large guide flux relative to curl increment can introduce rounding divergence
    // that zero-tolerance state admission catches.
    let m221 = bm([2, 2, 1], [1.0; 3], 0.0, 0.0);
    let mut p_big = vec![[0.0; 3]; m221.site_count()];
    p_big[m221.site_index([1, 1, 0]).unwrap()][2] = 1.0;
    let f_big = m221
        .flux_from_potential(&p_big, [p2(53), 0.0, 0.0])
        .unwrap();
    assert_eq!(max_divergence(&m221, &f_big).unwrap(), 1.0);
    assert!(matches!(
        HallCtState::new(Arc::clone(&m221), f_big, 0.0, 0.0),
        Err(HallCtError::DivergenceExceeded { actual, .. }) if actual == 1.0
    ));

    // Validation failures.
    assert!(matches!(
        m.flux_from_potential(&pot[..1], guide),
        Err(HallCtError::FieldShape { .. })
    ));
    assert!(matches!(
        m.flux_from_potential(&pot, [f64::NAN, 0.0, 0.0]),
        Err(HallCtError::NonFinite(super::HallCtStage::Input))
    ));
    let mut bad_pot = pot.clone();
    bad_pot[0][2] = f64::INFINITY;
    assert!(matches!(
        m.flux_from_potential(&bad_pot, guide),
        Err(HallCtError::NonFinite(super::HallCtStage::Input))
    ));
}

#[test]
fn diagnostics_field_view_evaluate_and_snapshots() {
    let m = bm([2, 2, 8], [1.0, 0.5, 0.25], 0.5, 0.1);
    let init = whistler_flux(&m, 1.0, 0.05, 1);
    let mut state = HallCtState::new(Arc::clone(&m), init, 0.25, 1e-13).unwrap();
    let mut ws = ws_for(&m);
    let mut budget = HallCtBudget::new(500_000);
    let receipt = state
        .advance(
            0.01,
            HallCtControl::default(),
            default_limits(),
            &mut ws,
            &mut budget,
        )
        .unwrap();

    // evaluate() matches individual diagnostics() and field_view() identically.
    let eval = state.evaluate().unwrap();
    assert_eq!(eval.diagnostics, state.diagnostics().unwrap());
    assert_eq!(eval.fields, state.field_view().unwrap());
    assert_eq!(eval.diagnostics.step, 1);
    assert_eq!(eval.diagnostics.time, receipt.endpoint_time());
    assert_eq!(
        eval.diagnostics.magnetic_energy,
        receipt.magnetic_energy_after()
    );
    assert!(eval.diagnostics.fluctuation_energy > 0.0);
    assert!(eval.diagnostics.fluctuation_energy < eval.diagnostics.magnetic_energy);
    assert!(eval.diagnostics.ohmic_power > 0.0);
    assert!(eval.diagnostics.max_magnetic_field > 0.0);
    assert!(eval.diagnostics.max_current_density > 0.0);
    let expected_hp = 0.5 * eval.diagnostics.max_magnetic_field / 0.1;
    assert!((eval.diagnostics.hall_parameter.unwrap() - expected_hp).abs() <= 1e-12 * expected_hp);
    assert_eq!(eval.fields.cell_magnetic_field.len(), m.site_count());
    assert_eq!(eval.fields.edge_current_density.len(), m.site_count());

    // Pure ideal (eta == 0) returns hall_parameter == None and ohmic_power == 0.
    let m_ideal = bm([2, 2, 4], [1.0; 3], 0.5, 0.0);
    let s_ideal = state0(&m_ideal, vec![[0.0, 0.0, 1.0]; m_ideal.site_count()]);
    let d_ideal = s_ideal.diagnostics().unwrap();
    assert_eq!(d_ideal.hall_parameter, None);
    assert_eq!(d_ideal.ohmic_power, 0.0);
    assert_eq!(d_ideal.fluctuation_energy, 0.0);

    // Shifted fluctuation energy preserves precision on tiny wave atop huge guide flux
    // (2^30 +/- 2^-20 are exact f64s, while naive E_total - E_guide loses 100 bits).
    let huge = p2(30);
    let tiny = p2(-20);
    let m_shift = bm([1, 1, 2], [1.0; 3], 0.0, 0.0);
    let s_shift = state0(
        &m_shift,
        vec![[huge + tiny, 0.0, 0.0], [huge - tiny, 0.0, 0.0]],
    );
    assert_eq!(
        s_shift.diagnostics().unwrap().fluctuation_energy,
        tiny * tiny
    );

    // True zero-mean fluctuation energy stays exact even when the mean falls between floats
    // (1 and 1 + 2^-52 have true mean 1 + 2^-53 which rounds to 1).
    let s_half = state0(&m_shift, vec![[1.0, 0.0, 0.0], [1.0 + p2(-52), 0.0, 0.0]]);
    let d_half = s_half.diagnostics().unwrap();
    assert_eq!(d_half.guide_flux[0], 1.0);
    assert_eq!(d_half.fluctuation_energy, p2(-106));

    // Regression: 240-bit residual sum S_a^2 resolves rounding-boundary tie to 0.75.next_up().
    let m411 = bm([4, 1, 1], [1.0; 3], 0.0, 0.0);
    let b60 = p2(-60);
    let f411 = vec![
        [1.0, 1.0, p2(-27)],
        [b60, -b60, -p2(-27)],
        [3.0 * b60 * b60, 15.0 * b60 * b60 * b60 * b60, 0.0],
        [-3.0 * b60 * b60 * b60, 0.0, 0.0],
    ];
    let s411 = HallCtState::new(Arc::clone(&m411), f411, 0.0, 10.0).unwrap();
    assert_eq!(
        s411.diagnostics().unwrap().fluctuation_energy,
        0.75_f64.next_up()
    );

    // Hall ratio stays exact even when physical max_B underflows to 0.0 in f64.
    let m_hp = bm([1, 1, 1], [1.0, p2(50), p2(50)], p2(1000), p2(-100));
    let s_hp = state0(&m_hp, vec![[p2(-1000), 0.0, 0.0]]);
    let d_hp = s_hp.diagnostics().unwrap();
    assert_eq!(d_hp.max_magnetic_field, 0.0);
    assert_eq!(d_hp.hall_parameter, Some(1.0));

    // Overflow- and underflow-safe 3-norm on scaled components.
    let norm3_unit = |vals: [f64; 3]| {
        let v = vals.map(ScaledPairErr::from_f64);
        let t0 = [v[0].hi];
        let t1 = [v[1].hi];
        let t2 = [v[2].hi];
        let den = [super::arith::ScaledVal::from_f64(1.0)];
        scaled_norm3(
            v,
            |mid| super::operator::cmp_terms_sq_exact([&t0, &t1, &t2], &den, mid),
            super::HallCtStage::Operator,
        )
        .unwrap()
    };
    assert_eq!(norm3_unit([0.0, 0.0, 0.0]), 0.0);
    assert_eq!(
        norm3_unit([3.0 * p2(500), 4.0 * p2(500), 0.0]),
        5.0 * p2(500)
    );
    assert_eq!(
        norm3_unit([3.0 * p2(-500), 4.0 * p2(-500), 0.0]),
        5.0 * p2(-500)
    );

    // Regression: subnormal physical field magnitude is computed from scaled components
    // before rounding individual components to f64.
    let m_sub = bm([1, 1, 1], [2.0; 3], 0.0, 0.0);
    let s_sub = state0(&m_sub, vec![[f64::from_bits(2); 3]]);
    let fv_sub = s_sub.field_view().unwrap();
    assert_eq!(fv_sub.cell_magnetic_field[0], [0.0; 3]);
    assert_eq!(fv_sub.cell_magnetic_magnitude[0], f64::from_bits(1));

    // Regression: near-f64::MAX magnetic magnitude resolves the overflow boundary in
    // compensated arithmetic instead of spuriously returning NonFinite(Operator).
    let m_ov = bm([1, 1, 1], [1.0, 1.0, 1.0000000000000002], 0.0, 0.0);
    let f_ov = vec![[
        p2(1023) * 1.3410000000000002,
        p2(1023) * 1.483819059049991,
        0.0,
    ]];
    let s_ov = state0(&m_ov, f_ov);
    assert_eq!(
        s_ov.field_view().unwrap().cell_magnetic_magnitude[0],
        f64::MAX
    );

    // Regression: exact norm strictly above overflow midpoint returns NonFinite(Operator),
    // Hall-ratio overflow with finite energy reports Operator rather than Energy,
    // and subnormal norm strictly above delta/2 rounds up to delta.
    let m_unit1 = bm([1, 1, 1], [1.0; 3], 0.0, 0.0);
    let s_over = state0(&m_unit1, vec![[f64::MAX, p2(997), p2(997)]]);
    assert!(matches!(
        s_over.field_view(),
        Err(HallCtError::NonFinite(super::HallCtStage::Operator))
    ));
    let m_hp_ov = bm([1, 1, 1], [1.0; 3], 1.0, f64::from_bits(1));
    let s_hp_ov = state0(&m_hp_ov, vec![[1.0, 0.0, 0.0]]);
    assert!(matches!(
        s_hp_ov.diagnostics(),
        Err(HallCtError::NonFinite(super::HallCtStage::Operator))
    ));
    let delta = f64::from_bits(1);
    let m_sub2 = bm([1, 1, 1], [p2(52), 1.0, 2.0], 0.0, 0.0);
    let s_sub2 = state0(&m_sub2, vec![[delta, delta, 0.0]]);
    assert_eq!(
        s_sub2.field_view().unwrap().cell_magnetic_magnitude[0],
        delta
    );
    // Exact tie-breaking when a tiny transverse component lifts ||B|| strictly above 1 + 2^-53.
    let m_tie = bm([2, 1, 1], [1.0; 3], 0.0, 0.0);
    let s_tie = HallCtState::new(
        Arc::clone(&m_tie),
        vec![[1.0, p2(-100), 0.0], [1.0 + p2(-52), p2(-100), 0.0]],
        0.0,
        p2(-52),
    )
    .unwrap();
    assert_eq!(
        s_tie.field_view().unwrap().cell_magnetic_magnitude,
        vec![1.0_f64.next_up(), 1.0_f64.next_up()]
    );
    // Exact tie-breaking on non-dyadic spacing [1, 1, 5]: exact cell-0 ||B|| == 1 + 2^-53
    // must round-to-nearest-even to 1.0 despite non-dyadic division by 5.
    let m_nd = bm([2, 2, 1], [1.0, 1.0, 5.0], 0.0, 0.0);
    let s_nd = HallCtState::new(
        Arc::clone(&m_nd),
        vec![
            [6.0, 8.0, 0.0],
            [3.0 * p2(-52), 0.0, 0.0],
            [0.0, 4.0 * p2(-52), 0.0],
            [0.0, 0.0, 0.0],
        ],
        0.0,
        14.0,
    )
    .unwrap();
    assert_eq!(s_nd.field_view().unwrap().cell_magnetic_magnitude[0], 1.0);
    // Exact edge-current magnitude tie-break when a tiny curl limb t = 2^-200 lifts ||J||
    // strictly above 1 + 2^-53 on a divergence-free [1, 2, 2] grid.
    let u53 = p2(-53);
    let t200 = p2(-200);
    let m_jtie = bm([1, 2, 2], [1.0; 3], 0.0, 0.0);
    let s_jtie = state0(
        &m_jtie,
        vec![
            [0.0, -t200, 1.0],
            [0.0, -t200, -u53],
            [0.0, 0.0, 1.0],
            [0.0, 0.0, -u53],
        ],
    );
    assert_eq!(
        s_jtie.field_view().unwrap().edge_current_magnitude[0],
        1.0_f64.next_up()
    );
    // Exact scalar ratio rounding when non-dyadic spacing [1, 1 - 4u, 1 - 12u] places
    // Bx (and hall_parameter with k = eta = 1) strictly below midpoint 1 + 3u.
    let m_q = bm(
        [1, 1, 1],
        [1.0, 1.0 - 4.0 * u53, 1.0 - 12.0 * u53],
        1.0,
        1.0,
    );
    let s_q = state0(&m_q, vec![[1.0 - 13.0 * u53, 0.0, 0.0]]);
    let d_q = s_q.diagnostics().unwrap();
    assert_eq!(d_q.max_magnetic_field, 1.0 + 2.0 * u53);
    assert_eq!(d_q.hall_parameter, Some(1.0 + 2.0 * u53));
    assert_eq!(
        s_q.field_view().unwrap().cell_magnetic_field[0][0],
        1.0 + 2.0 * u53
    );
    // Exact Ohmic power rounding just below f64::MAX overflow midpoint on [1, 1, 2].
    let m_oh = bm([1, 1, 2], [1.0; 3], 0.0, p2(1023));
    let s_oh = state0(&m_oh, vec![[1.0, p2(-27), 0.0], [p2(-54), p2(-81), 0.0]]);
    assert_eq!(s_oh.diagnostics().unwrap().ohmic_power, f64::MAX);
    assert_eq!(s_oh.evaluate().unwrap().diagnostics.ohmic_power, f64::MAX);

    // Analytic anisotropic physical-unit verification: [1, 1, 2], h = [2, 3, 4], eta = 2,
    // B_x = [1, 0] => J_y = [+0.25, -0.25], max |J| = 0.25, P_ohmic = 2 * (24/16 + 24/16) = 6.
    let m_aniso = bm([1, 1, 2], [2.0, 3.0, 4.0], 0.0, 2.0);
    let s_aniso = state0(&m_aniso, vec![[12.0, 0.0, 0.0], [0.0, 0.0, 0.0]]);
    let ev_aniso = s_aniso.evaluate().unwrap();
    assert_eq!(ev_aniso.diagnostics, s_aniso.diagnostics().unwrap());
    assert_eq!(ev_aniso.fields, s_aniso.field_view().unwrap());
    assert_eq!(
        ev_aniso.fields.edge_current_density,
        vec![[0.0, 0.25, 0.0], [0.0, -0.25, 0.0]]
    );
    assert_eq!(ev_aniso.fields.edge_current_magnitude, vec![0.25, 0.25]);
    assert_eq!(ev_aniso.diagnostics.max_current_density, 0.25);
    assert_eq!(ev_aniso.diagnostics.ohmic_power, 6.0);

    // Restoring at u64::MAX - 1 advances once to u64::MAX, exports and restores cleanly
    // as a terminal snapshot, and refuses further stepping with InvalidTimestep.
    let mut penult_snap = state0(&m_unit1, vec![[0.0; 3]]).snapshot().unwrap();
    penult_snap.step = u64::MAX - 1;
    let mut penult_state =
        HallCtState::from_snapshot(penult_snap, HallCtGridLimits { max_sites: 8 }, 0.0).unwrap();
    let mut term_ws = HallCtWorkspace::for_model(&m_unit1).unwrap();
    let mut term_budget = HallCtBudget::new(1000);
    let term_limits = HallCtLimits {
        max_iterations: NonZeroU32::new(8).unwrap(),
        faraday_residual: 1e-12,
        divergence: 1e-12,
        energy_balance: 1e-12,
        relaxation: 0.8,
    };
    let last_rcpt = penult_state
        .advance(
            1.0,
            HallCtControl::default(),
            term_limits,
            &mut term_ws,
            &mut term_budget,
        )
        .unwrap();
    assert_eq!(last_rcpt.step(), u64::MAX);
    let term_snap = penult_state.snapshot().unwrap();
    assert_eq!(term_snap.step, u64::MAX);
    let mut restored_term =
        HallCtState::from_snapshot(term_snap, HallCtGridLimits { max_sites: 8 }, 0.0).unwrap();
    assert_eq!(restored_term.step(), u64::MAX);
    assert!(matches!(
        restored_term.advance(
            1.0,
            HallCtControl::default(),
            term_limits,
            &mut term_ws,
            &mut term_budget,
        ),
        Err(HallCtError::InvalidTimestep)
    ));

    // Snapshot round-trip preserves spec, flux, time, and step count.
    let snap = state.snapshot().unwrap();
    let restored =
        HallCtState::from_snapshot(snap.clone(), HallCtGridLimits { max_sites: 512 }, 1e-13)
            .unwrap();
    assert_eq!(restored.step(), state.step());
    assert_eq!(restored.time(), state.time());
    assert_eq!(restored.flux(), state.flux());
    assert_eq!(restored.diagnostics().unwrap(), eval.diagnostics);

    // Corrupt snapshot (NaN flux or mismatched flux shape) rejected cleanly before model build.
    let mut bad_shape = snap.clone();
    bad_shape.flux.clear();
    assert!(matches!(
        HallCtState::from_snapshot(bad_shape, HallCtGridLimits { max_sites: 512 }, 1e-13),
        Err(HallCtError::FieldShape {
            expected: 32,
            actual: 0
        })
    ));
    let mut bad_snap: HallCtSnapshot = snap.clone();
    bad_snap.spec.spacing[0] = 0.0;
    bad_snap.flux[0][0] = f64::NAN;
    assert!(matches!(
        HallCtState::from_snapshot(bad_snap, HallCtGridLimits { max_sites: 512 }, 1e-13),
        Err(HallCtError::NonFinite(super::HallCtStage::Input))
    ));
    let mut bad_div: HallCtSnapshot = snap;
    bad_div.spec.spacing[0] = 0.0;
    bad_div.flux[0][0] += 1.0;
    assert!(matches!(
        HallCtState::from_snapshot(bad_div, HallCtGridLimits { max_sites: 512 }, 0.0),
        Err(HallCtError::DivergenceExceeded { .. })
    ));
}

#[test]
fn scaled_anderson_acceleration_converges_faster_and_handles_extremes() {
    // Moderately stiff Hall whistler wave where plain Picard takes many iterations.
    let m = bm([2, 2, 16], [1.0, 1.0, 0.5], 0.5, 0.02);
    let init = whistler_flux(&m, 1.0, 0.08, 2);
    let dt = 0.08;

    let limits = HallCtLimits {
        max_iterations: NonZeroU32::new(64).unwrap(),
        faraday_residual: 1e-13,
        divergence: 1e-13,
        energy_balance: 1e-12,
        relaxation: 0.7,
    };

    let mut s_picard = HallCtState::new(Arc::clone(&m), init.clone(), 0.0, 1e-13).unwrap();
    let mut s_aa = HallCtState::new(Arc::clone(&m), init.clone(), 0.0, 1e-13).unwrap();
    let mut ws_picard = HallCtWorkspace::for_model(&m).unwrap();
    let mut ws_aa = HallCtWorkspace::for_model_with_anderson(&m, 4).unwrap();
    assert_eq!(ws_picard.anderson_capacity(), 0);
    assert_eq!(ws_picard.anderson_depth(), 0);
    assert_eq!(ws_aa.anderson_capacity(), 4);
    assert_eq!(ws_aa.anderson_depth(), 4);
    assert_eq!(ws_aa.midpoint_flux().unwrap(), None);
    assert!(!ws_aa.write_midpoint_flux(&mut []).unwrap());

    // Dynamic depth adjustment and bounds validation.
    assert!(matches!(
        ws_picard.set_anderson_depth(1),
        Err(HallCtError::InvalidLimits)
    ));
    assert!(matches!(
        ws_aa.set_anderson_depth(5),
        Err(HallCtError::InvalidLimits)
    ));
    ws_aa.set_anderson_depth(0).unwrap();
    assert_eq!(ws_aa.anderson_depth(), 0);
    ws_aa.set_anderson_depth(4).unwrap();
    assert_eq!(ws_aa.anderson_depth(), 4);
    assert!(matches!(
        HallCtWorkspace::for_model_with_anderson(&m, MAX_ANDERSON_DEPTH + 1),
        Err(HallCtError::InvalidLimits)
    ));

    let mut b_p = HallCtBudget::new(2_000_000);
    let mut b_a = HallCtBudget::new(2_000_000);
    let r_p = s_picard
        .advance(
            dt,
            HallCtControl::default(),
            limits,
            &mut ws_picard,
            &mut b_p,
        )
        .unwrap();
    let r_a = s_aa
        .advance(dt, HallCtControl::default(), limits, &mut ws_aa, &mut b_a)
        .unwrap();

    // Anderson converges in strictly fewer iterations to the same physical endpoint.
    assert!(
        r_a.iterations() < r_p.iterations(),
        "expected Anderson ({}) < Picard ({})",
        r_a.iterations(),
        r_p.iterations()
    );
    assert!(r_a.max_faraday_residual() <= 1e-13);
    assert!(r_a.max_divergence() <= 1e-13);
    assert!(r_a.energy_defect().abs() <= 1e-12);
    let diff = s_aa
        .flux()
        .iter()
        .zip(s_picard.flux().iter())
        .flat_map(|(a, b)| [0, 1, 2].map(|i| (a[i] - b[i]).abs()))
        .fold(0.0_f64, f64::max);
    assert!(
        diff <= 1e-12,
        "Anderson vs Picard max endpoint diff = {diff}"
    );

    // Exported midpoint matches (b0 + b1) / 2 to machine precision after accepted step.
    let mid = ws_aa.midpoint_flux().unwrap().expect("accepted midpoint");
    assert_eq!(mid.len(), m.site_count());
    let mut mid_buf = vec![[0.0; 3]; m.site_count()];
    assert!(ws_aa.write_midpoint_flux(&mut mid_buf).unwrap());
    assert_eq!(mid, mid_buf);
    for site in 0..m.site_count() {
        for a in 0..3 {
            let expected = 0.5 * (init[site][a] + s_aa.flux()[site][a]);
            assert!((mid[site][a] - expected).abs() <= 1e-14);
        }
    }
    assert!(matches!(
        ws_aa.write_midpoint_flux(&mut mid_buf[..1]),
        Err(HallCtError::FieldShape { .. })
    ));

    // Early refusals (zero timestep or pre-cancelled budget) on a previously successful
    // workspace clear midpoint_flux() immediately.
    let mut b_early = HallCtBudget::new(2_000_000);
    assert!(matches!(
        s_aa.prepare(
            0.0,
            HallCtControl::default(),
            limits,
            &mut ws_aa,
            &mut b_early
        ),
        Err(HallCtError::InvalidTimestep)
    ));
    assert_eq!(ws_aa.midpoint_flux().unwrap(), None);
    assert!(!ws_aa.write_midpoint_flux(&mut []).unwrap());
    assert!(!ws_aa.write_midpoint_flux(&mut mid_buf).unwrap());
    let _ = s_aa
        .advance(
            dt,
            HallCtControl::default(),
            limits,
            &mut ws_aa,
            &mut b_early,
        )
        .unwrap();
    assert!(ws_aa.midpoint_flux().unwrap().is_some());
    let tok = CancelToken::new();
    tok.cancel();
    let mut b_canc = HallCtBudget::with_cancellation(2_000_000, tok);
    assert!(matches!(
        s_aa.prepare(
            dt,
            HallCtControl::default(),
            limits,
            &mut ws_aa,
            &mut b_canc
        ),
        Err(HallCtError::Cancelled)
    ));
    assert_eq!(b_canc.spent(), 0);
    assert_eq!(ws_aa.midpoint_flux().unwrap(), None);
    assert!(!ws_aa.write_midpoint_flux(&mut []).unwrap());
    assert!(!ws_aa.write_midpoint_flux(&mut mid_buf).unwrap());

    // Cancelling or dropping a PreparedHallStep leaves midpoint_flux() as None.
    let mut b_cancel_prep = HallCtBudget::new(2_000_000);
    let prep = s_aa
        .prepare(
            dt,
            HallCtControl::default(),
            limits,
            &mut ws_aa,
            &mut b_cancel_prep,
        )
        .unwrap();
    prep.cancel();
    assert_eq!(ws_aa.midpoint_flux().unwrap(), None);
    assert!(!ws_aa.write_midpoint_flux(&mut []).unwrap());
    assert!(!ws_aa.write_midpoint_flux(&mut mid_buf).unwrap());

    // A refused attempt after entering the solver also invalidates midpoint_flux().
    let mut b_ref = HallCtBudget::new(2_000_000);
    let tight_lim = HallCtLimits {
        max_iterations: NonZeroU32::new(1).unwrap(),
        faraday_residual: 0.0,
        ..limits
    };
    assert!(matches!(
        s_aa.prepare(
            dt,
            HallCtControl::default(),
            tight_lim,
            &mut ws_aa,
            &mut b_ref
        ),
        Err(HallCtError::DidNotConverge { .. })
    ));
    assert_eq!(ws_aa.midpoint_flux().unwrap(), None);
    assert!(!ws_aa.write_midpoint_flux(&mut []).unwrap());
    assert!(!ws_aa.write_midpoint_flux(&mut mid_buf).unwrap());

    // Regression: 4+ retained independent Anderson columns (9+ pairs -> 18+ ScaledVals)
    // must never overflow fixed sum buffers.
    let m8 = bm([1, 1, 8], [1.0; 3], 0.0, 1.0);
    let f8 = fx(&[1.0, 2.0, 4.0, 8.0, 0.0, 3.0, 5.0, 7.0]);
    let lim8 = HallCtLimits {
        max_iterations: NonZeroU32::new(32).unwrap(),
        faraday_residual: 1e-12,
        divergence: 1e-13,
        energy_balance: 1e-12,
        relaxation: 1.0,
    };
    for depth in [4usize, MAX_ANDERSON_DEPTH] {
        let mut s8 = state0(&m8, f8.clone());
        let mut ws8 = HallCtWorkspace::for_model_with_anderson(&m8, depth).unwrap();
        let mut b8 = HallCtBudget::new(500_000);
        let r8 = s8
            .advance(0.125, HallCtControl::default(), lim8, &mut ws8, &mut b8)
            .unwrap();
        assert!(r8.max_faraday_residual() <= 1e-12);
        assert!(r8.energy_defect().abs() <= 1e-12);
    }

    // Regression: budget exhaustion inside Anderson MGS2 reorthogonalization bills
    // accurately per scan and leaves installed state untouched.
    let mut s_qr = state0(&m8, f8.clone());
    let mut ws_qr = HallCtWorkspace::for_model_with_anderson(&m8, 4).unwrap();
    let mut b_qr = HallCtBudget::new(220);
    let qr_res = s_qr.advance(0.125, HallCtControl::default(), lim8, &mut ws_qr, &mut b_qr);
    assert!(matches!(qr_res, Err(HallCtError::BudgetExhausted { .. })));
    assert!(b_qr.spent() > 160 && b_qr.spent() <= 220);
    assert_eq!((s_qr.step(), s_qr.flux()), (0, f8.as_slice()));

    // Regression: subnormal relaxation * QR coefficient must multiply in scaled arithmetic
    // before binary64 rounding so extreme dt = 2^1000 does not distort the Anderson update.
    let m_sr = bm([1, 1, 2], [1.0; 3], 0.0, 3.0 * p2(71));
    let ext_sr = ey(&[0.0, 1.0]);
    let lim_sr = HallCtLimits {
        max_iterations: NonZeroU32::new(3).unwrap(),
        faraday_residual: 5.0 / 64.0 * p2(1000),
        divergence: 0.0,
        energy_balance: p2(1020),
        relaxation: f64::from_bits(1),
    };
    let mut s_sr = state0(&m_sr, vec![[0.0; 3]; 2]);
    let mut ws_sr = HallCtWorkspace::for_model_with_anderson(&m_sr, 2).unwrap();
    let mut b_sr = HallCtBudget::new(200_000);
    let r_sr = s_sr
        .advance(
            p2(1000),
            HallCtControl {
                external_emf: Some(&ext_sr),
            },
            lim_sr,
            &mut ws_sr,
            &mut b_sr,
        )
        .unwrap();
    assert!(r_sr.max_faraday_residual() <= lim_sr.faraday_residual);

    // Extreme-exponent scaling (2^-500) works cleanly with Anderson without underflow.
    let m_ext = bm([1, 1, 4], [1.0; 3], 0.0, 0.2);
    let scale = p2(-500);
    let f_ext = vec![
        [scale, 0.0, 0.0],
        [0.0, 0.0, 0.0],
        [-scale, 0.0, 0.0],
        [0.0, 0.0, 0.0],
    ];
    let mut s_ext = state0(&m_ext, f_ext);
    let mut ws_ext = HallCtWorkspace::for_model_with_anderson(&m_ext, 3).unwrap();
    let mut b_ext = HallCtBudget::new(200_000);
    let lim_ext = HallCtLimits {
        max_iterations: NonZeroU32::new(32).unwrap(),
        faraday_residual: scale * 1e-12,
        divergence: 0.0,
        energy_balance: scale * scale * 1e-11,
        relaxation: 0.8,
    };
    let r_ext = s_ext
        .advance(
            0.1,
            HallCtControl::default(),
            lim_ext,
            &mut ws_ext,
            &mut b_ext,
        )
        .unwrap();
    assert!(r_ext.max_faraday_residual() <= lim_ext.faraday_residual);

    // Regression: Anderson proposal whose f64 rounding under a large guide flux violates
    // limits.divergence falls back cleanly to divergence-free Picard.
    let m_chk = bm([2, 2, 1], [1.0; 3], 0.0, 1.0);
    let guide_y = p2(49);
    let f_chk: Vec<[f64; 3]> = (0..4)
        .map(|site| {
            let (x, y) = (site % 2, site / 2);
            let s = if (x + y) % 2 == 0 { 1.0 } else { -1.0 };
            [s, guide_y - s, 0.0]
        })
        .collect();
    let mut s_chk = state0(&m_chk, f_chk);
    let mut ws_chk = HallCtWorkspace::for_model_with_anderson(&m_chk, 2).unwrap();
    let mut b_chk = HallCtBudget::new(200_000);
    let lim_chk = HallCtLimits {
        max_iterations: NonZeroU32::new(3).unwrap(),
        faraday_residual: 1.0 / 32.0,
        divergence: 0.0,
        energy_balance: 1.0,
        relaxation: 1.0,
    };
    let r_chk = s_chk
        .advance(
            1.0 / 16.0,
            HallCtControl::default(),
            lim_chk,
            &mut ws_chk,
            &mut b_chk,
        )
        .unwrap();
    assert_eq!(r_chk.max_divergence(), 0.0);
    assert!(r_chk.max_faraday_residual() <= lim_chk.faraday_residual);

    // Regression: rounded Anderson proposal repeating the preceding iterate breaks
    // the 2-cycle by resetting Anderson history and falling back to Picard.
    let m_cyc = bm([1, 1, 2], [1.0; 3], 0.0, 1.0);
    let base_x = p2(52);
    let mut s_cyc = state0(&m_cyc, vec![[base_x, 0.0, 0.0], [base_x + 21.0, 0.0, 0.0]]);
    let mut ws_cyc = HallCtWorkspace::for_model_with_anderson(&m_cyc, 1).unwrap();
    let mut b_cyc = HallCtBudget::new(200_000);
    let lim_cyc = HallCtLimits {
        max_iterations: NonZeroU32::new(16).unwrap(),
        faraday_residual: 7.0 / 8.0,
        divergence: 0.0,
        energy_balance: p2(60),
        relaxation: 5.0 / 16.0,
    };
    let r_cyc = s_cyc
        .advance(
            23.0 / 32.0,
            HallCtControl::default(),
            lim_cyc,
            &mut ws_cyc,
            &mut b_cyc,
        )
        .unwrap();
    assert_eq!(r_cyc.max_divergence(), 0.0);
    assert!(r_cyc.max_faraday_residual() <= lim_cyc.faraday_residual);

    // Regression: Anderson normalization preserves subnormal rounding at shift -1075.
    let m_mix = bm([1, 1, 4], [1.0; 3], 0.0, 1.0);
    let big_a = p2(100);
    let tiny_a = 3.0 * p2(-976);
    let f_mix = vec![
        [big_a, tiny_a, 0.0],
        [-big_a, -tiny_a, 0.0],
        [big_a, tiny_a, 0.0],
        [-big_a, -tiny_a, 0.0],
    ];
    let mut s_mix = state0(&m_mix, f_mix);
    let mut ws_mix = HallCtWorkspace::for_model_with_anderson(&m_mix, 1).unwrap();
    let mut b_mix = HallCtBudget::new(200_000);
    let lim_mix = HallCtLimits {
        max_iterations: NonZeroU32::new(3).unwrap(),
        faraday_residual: p2(-974),
        divergence: 0.0,
        energy_balance: p2(200),
        relaxation: 1.0,
    };
    let r_mix = s_mix
        .advance(
            0.5,
            HallCtControl::default(),
            lim_mix,
            &mut ws_mix,
            &mut b_mix,
        )
        .unwrap();
    assert!(r_mix.max_faraday_residual() <= lim_mix.faraday_residual);

    // Regression: preserving prev_x across Anderson resets breaks a 2-cycle in the
    // damped Picard fallback by triggering the undamped retry.
    let m_cyc4 = bm([1, 1, 4], [1.0; 3], 0.0, 1.0);
    let f_cyc4 = vec![
        [base_x + 105.0, 0.0, 0.0],
        [base_x + 120.0, 0.0, 0.0],
        [base_x + 101.0, 0.0, 0.0],
        [base_x + 132.0, 0.0, 0.0],
    ];
    let mut s_cyc4 = state0(&m_cyc4, f_cyc4);
    let mut ws_cyc4 = HallCtWorkspace::for_model_with_anderson(&m_cyc4, 1).unwrap();
    let mut b_cyc4 = HallCtBudget::new(200_000);
    let lim_cyc4 = HallCtLimits {
        max_iterations: NonZeroU32::new(16).unwrap(),
        faraday_residual: 15.0 / 16.0,
        divergence: 0.0,
        energy_balance: p2(60),
        relaxation: 7.0 / 16.0,
    };
    let r_cyc4 = s_cyc4
        .advance(
            7.0 / 8.0,
            HallCtControl::default(),
            lim_cyc4,
            &mut ws_cyc4,
            &mut b_cyc4,
        )
        .unwrap();
    assert_eq!(r_cyc4.max_divergence(), 0.0);
    assert!(r_cyc4.max_faraday_residual() <= lim_cyc4.faraday_residual);

    // Regression: undamped Picard fallback returning to a pre-Anderson iterate resets
    // Anderson history and continues instead of falsely terminating as a Picard 2-cycle.
    let m_und = bm([1, 1, 3], [1.0; 3], 0.0, 1.0);
    let f_und = vec![
        [base_x + 107.0, 0.0, 0.0],
        [base_x + 29.0, 0.0, 0.0],
        [base_x + 46.0, 0.0, 0.0],
    ];
    let mut s_und = state0(&m_und, f_und);
    let mut ws_und = HallCtWorkspace::for_model_with_anderson(&m_und, 1).unwrap();
    let mut b_und = HallCtBudget::new(200_000);
    let lim_und = HallCtLimits {
        max_iterations: NonZeroU32::new(8).unwrap(),
        faraday_residual: 0.625,
        divergence: 0.0,
        energy_balance: p2(60),
        relaxation: 1.0,
    };
    let r_und = s_und
        .advance(
            15.0 / 64.0,
            HallCtControl::default(),
            lim_und,
            &mut ws_und,
            &mut b_und,
        )
        .unwrap();
    assert_eq!(r_und.max_divergence(), 0.0);
    assert!(r_und.max_faraday_residual() <= lim_und.faraday_residual);

    // Regression: preserving compensated residual limbs in Anderson history recovers
    // sub-ulp residual differences under tiny relaxation (2^-60) in one update.
    let m_sub = bm([1, 1, 2], [1.0; 3], 0.0, 0.5);
    let mut s_sub = state0(&m_sub, vec![[0.0; 3]; 2]);
    let mut ws_sub = HallCtWorkspace::for_model_with_anderson(&m_sub, 1).unwrap();
    let mut b_sub = HallCtBudget::new(200_000);
    let emf_sub = [[0.0, 0.0, 0.0], [0.0, 1.0, 0.0]];
    let lim_sub = HallCtLimits {
        max_iterations: NonZeroU32::new(3).unwrap(),
        faraday_residual: 1e-12,
        divergence: 0.0,
        energy_balance: 1e-12,
        relaxation: p2(-60),
    };
    let r_sub = s_sub
        .advance(
            1.0,
            HallCtControl {
                external_emf: Some(&emf_sub),
            },
            lim_sub,
            &mut ws_sub,
            &mut b_sub,
        )
        .unwrap();
    assert_eq!(r_sub.max_divergence(), 0.0);
    assert!(r_sub.max_faraday_residual() <= lim_sub.faraday_residual);
    assert!((s_sub.flux()[0][0] - 0.5).abs() <= 1e-12);
    assert!((s_sub.flux()[1][0] + 0.5).abs() <= 1e-12);

    // Regression: returning to prev_x under a relaxed step immediately after an undamped
    // retry uses a distinct map and must not be discarded as a relaxed two-cycle.
    let m_mix6 = bm([1, 1, 6], [1.0; 3], 0.0, 1.0);
    let f_mix6 = [64.0, 79.0, 95.0, 25.0, 8.0, 106.0]
        .into_iter()
        .map(|d| [base_x + d, 0.0, 0.0])
        .collect();
    let mut s_mix6 = state0(&m_mix6, f_mix6);
    let mut ws_mix6 = HallCtWorkspace::for_model_with_anderson(&m_mix6, 1).unwrap();
    let mut b_mix6 = HallCtBudget::new(200_000);
    let lim_mix6 = HallCtLimits {
        max_iterations: NonZeroU32::new(9).unwrap(),
        faraday_residual: 15.0 / 16.0,
        divergence: 0.0,
        energy_balance: p2(60),
        relaxation: 9.0 / 16.0,
    };
    let r_mix6 = s_mix6
        .advance(
            29.0 / 32.0,
            HallCtControl::default(),
            lim_mix6,
            &mut ws_mix6,
            &mut b_mix6,
        )
        .unwrap();
    assert_eq!(r_mix6.max_divergence(), 0.0);
    assert!(r_mix6.max_faraday_residual() <= lim_mix6.faraday_residual);
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(32))]
    #[test]
    fn forward_curl_is_identically_divergence_free_and_hall_emf_is_skew_symmetric(
        hx in 1u8..=4, hy in 1u8..=4, hz in 1u8..=4,
        raw_field in prop::collection::vec((-100i16..=100, -100i16..=100, -100i16..=100), 27..=27),
        raw_k in prop::collection::vec(-10i16..=10, 27..=27),
    ) {
        let spec = HallCtSpec {
            extents: [3, 3, 3],
            spacing: [f64::from(hx), f64::from(hy), f64::from(hz)],
            hall_coefficient: raw_k.into_iter().map(|v| f64::from(v) * 0.125).collect(),
            resistivity: 0.0,
        };
        let model = HallCtModel::new(spec, HallCtGridLimits { max_sites: 64 }).unwrap();
        let field: Vec<_> = raw_field.into_iter().map(|(x, y, z)| [f64::from(x) * 0.0625, f64::from(y) * 0.0625, f64::from(z) * 0.0625]).collect();
        let mut curled_t = vec![[[0.0; 4]; 3]; model.site_count()];
        forward_curl_f64_terms(&model, &field, &mut curled_t);
        let curled: Vec<_> = curled_t.iter().map(|r| r.map(|t| t[0] + t[1] + t[2] + t[3])).collect();
        prop_assert!(max_divergence(&model, &curled).unwrap() <= 1e-12 * max_abs(&field).max(1.0));
        let (current, edge_emf) = eval_emf(&model, &field);
        let v_ex = model_volume_exact(&model);
        let v2_ex = v_ex.mul_exact(v_ex);
        let (mut power, mut abs_p, mut max_e) = (0.0_f64, 0.0_f64, 0.0_f64);
        for (j, e) in current.iter().zip(edge_emf.iter()) {
            for a in 0..3 {
                let (jf, ef) = (j[a].hi.to_f64(), e[a].div_exact(v2_ex).hi.to_f64());
                power += jf * ef;
                abs_p += (jf * ef).abs();
                max_e = max_e.max(ef.abs());
            }
        }
        let b_norm = max_abs(&field);
        prop_assert!(power.abs() <= 1e-11 * abs_p.max(1.0));
        prop_assert!(max_e <= hall_emf_bilinear_bound(&model) * b_norm * b_norm * (1.0 + 1e-12) + 1e-15);
    }
}

mod arith;
mod directional;
mod foundations;
mod layer;
mod newton;
mod temporal;
