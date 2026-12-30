use std::{
    array,
    f64::consts::TAU,
    num::{NonZeroU8, NonZeroU16, NonZeroU32, NonZeroU64, NonZeroU128},
    sync::Arc,
};

use crate::{
    hall_ct::{
        CancelToken, HallCtBudget, HallCtControl, HallCtError, HallCtGridLimits, HallCtLimits,
        HallCtModel, HallCtSpec, HallCtState, HallCtWorkspace,
        arith::{ScaledPairErr, ScaledVal},
        operator::{
            EmfScratch, evaluate_hall_emf_num, evaluate_resistive_curl_dt, forward_curl_exact,
            model_volume_exact,
        },
    },
    signed_current_replay::native_ct::helicity::{
        Checkpoint, Duration, Grid, GuideHistory, Input,
        branch::{
            BranchError, BranchVerifier, CenterId, PointAttachmentEvidence, PointWorkEvidence,
            QuadraticSlabEvidence, ReadoutSign,
        },
    },
};

use super::{
    BranchCertifyConfig, CertifyError, IntegerHistoryAnchor, LiveBranchStep,
    LiveIntegerMidpointStep, ceil_scaled_u64, ceil_scaled_u128, certify_live_integer_midpoint,
    certify_midpoint_branch, certify_resistive_midpoint_coercivity,
    compute_exact_hall_emf_numerators, exact_f64_equals_ratio, finalize_branch_certification,
    one_minus_down, sqrt_scaled_up, u64_to_scaled_down, u64_to_scaled_pair, u64_to_scaled_up,
    u128_to_scaled_up, verify_exact_integer_midpoint,
};

fn build_model(extents: [usize; 3], spacing: [f64; 3], k: f64, eta: f64) -> Arc<HallCtModel> {
    let gl = HallCtGridLimits { max_sites: 512 };
    HallCtSpec::uniform(extents, spacing, k, eta, gl)
        .expect("spec")
        .build(gl)
        .expect("model")
}

fn default_solver_limits() -> HallCtLimits {
    HallCtLimits {
        max_iterations: NonZeroU32::new(64).expect("nonzero"),
        faraday_residual: 1e-13,
        divergence: 1e-13,
        energy_balance: 1e-12,
        relaxation: 1.0,
    }
}

fn whistler_flux(model: &HallCtModel, b0: f64, amp: f64, mode_z: usize) -> Vec<[f64; 3]> {
    let ([_, _, nz], [hx, hy, hz]) = (model.extents(), model.spacing());
    let area = [hy * hz, hz * hx, hx * hy];
    (0..model.site_count())
        .map(|site| {
            let z = model.coordinates(site).expect("coords")[2] as f64;
            let phase = TAU * (mode_z as f64) * z / (nz as f64);
            [
                amp * phase.cos() * area[0],
                amp * phase.sin() * area[1],
                b0 * area[2],
            ]
        })
        .collect()
}

/// Evaluate the exact resistive + Hall midpoint residual F(m) = m - b0 + (dt/2) curl(E_Hall + E_res)
/// for finite-difference Jacobian verification in tests.
fn eval_midpoint_residual(
    model: &HallCtModel,
    b0: &[[f64; 3]],
    m: &[[f64; 3]],
    dt: f64,
) -> Vec<[f64; 3]> {
    let sites = model.site_count();
    let m_sc: Vec<[ScaledPairErr; 3]> = m.iter().map(|r| r.map(ScaledPairErr::from_f64)).collect();
    let mut cur = vec![[ScaledPairErr::ZERO; 3]; sites];
    let mut fg = vec![[ScaledPairErr::ZERO; 3]; sites];
    let mut pair = vec![[ScaledPairErr::ZERO; 3]; sites];
    let mut cell = vec![[ScaledPairErr::ZERO; 3]; sites];
    let mut edge = vec![[ScaledPairErr::ZERO; 3]; sites];
    let mut curl_h = vec![[ScaledPairErr::ZERO; 3]; sites];
    {
        let mut scratch = EmfScratch {
            current: &mut cur,
            face_gather: &mut fg,
            pairing: &mut pair,
            cell_emf: &mut cell,
            edge_emf: &mut edge,
        };
        evaluate_hall_emf_num(model, &m_sc, &mut scratch);
    }
    forward_curl_exact(model, &edge, &mut curl_h);

    let mut curl_r = vec![[ScaledPairErr::ZERO; 3]; sites];
    if model.resistivity() > 0.0 {
        evaluate_resistive_curl_dt(model, &m_sc, 0.5 * dt, &mut curl_r);
    }

    let v = model_volume_exact(model);
    let v2 = v.mul_exact(v);
    let half_dt = ScaledPairErr::from_f64(0.5 * dt);

    let mut out = vec![[0.0; 3]; sites];
    for site in 0..sites {
        for a in 0..3 {
            let hall = curl_h[site][a].mul_exact(half_dt).div_exact(v2);
            let total = ScaledPairErr::sum_slice(&[
                m_sc[site][a],
                ScaledPairErr::from_f64(b0[site][a]).neg(),
                hall,
                curl_r[site][a],
            ]);
            out[site][a] = total.hi.to_f64() + total.lo.to_f64();
        }
    }
    out
}

/// Jacobi eigensolver for a small symmetric `n x n` matrix returning all real eigenvalues.
fn symmetric_eigenvalues(mut mat: Vec<Vec<f64>>) -> Vec<f64> {
    let n = mat.len();
    for _ in 0..(8 * n * n) {
        let (mut p, mut q, mut best) = (0, 1, 0.0_f64);
        for (i, row) in mat.iter().enumerate() {
            for (j, &entry) in row.iter().enumerate().skip(i + 1) {
                let v = entry.abs();
                if v > best {
                    best = v;
                    p = i;
                    q = j;
                }
            }
        }
        if best < 1e-15 {
            break;
        }
        let app = mat[p][p];
        let aqq = mat[q][q];
        let apq = mat[p][q];
        let tau = (aqq - app) / (2.0 * apq);
        let t = if tau >= 0.0 {
            1.0 / (tau + (1.0 + tau * tau).sqrt())
        } else {
            -1.0 / (-tau + (1.0 + tau * tau).sqrt())
        };
        let c = 1.0 / (1.0 + t * t).sqrt();
        let s = t * c;
        mat[p][p] = app - t * apq;
        mat[q][q] = aqq + t * apq;
        mat[p][q] = 0.0;
        mat[q][p] = 0.0;
        // Each rotation writes both mat[r][_] and mat[_][r].
        #[allow(clippy::needless_range_loop)]
        for r in 0..n {
            if r != p && r != q {
                let arp = mat[r][p];
                let arq = mat[r][q];
                mat[r][p] = c * arp - s * arq;
                mat[p][r] = mat[r][p];
                mat[r][q] = s * arp + c * arq;
                mat[q][r] = mat[r][q];
            }
        }
    }
    (0..n).map(|i| mat[i][i]).collect()
}

// The field hardly moves, so the residual is far below one unit of `coord_den`. The verifier still
// sees one whole unit. At a contraction bound of 31/32 this needs a radius of at least 32 units, but
// the coarse scales have no room for more than 18 units at 111/128.
#[test]
fn a_steady_field_is_certified_close_to_the_contraction_limit() {
    let model = build_model([1, 1, 4], [1.0; 3], 0.5, 0.0);
    let limits = default_solver_limits();
    let certify = |dt: f64, slabs: u32, scales: Option<[u64; 2]>| {
        let init = whistler_flux(&model, 0.25, 1e-14, 1);
        let mut state = HallCtState::new(Arc::clone(&model), init, 0.0, 1e-13).expect("state");
        let mut ws = HallCtWorkspace::for_model(&model).expect("ws");
        let mut budget = HallCtBudget::new(10_000_000);
        state
            .advance(dt, HallCtControl::default(), limits, &mut ws, &mut budget)
            .expect("step");
        let solved_midpoint = ws.midpoint_flux().expect("midpoint").expect("valid");
        let slabs = NonZeroU32::new(slabs).expect("nonzero");
        let mut config = BranchCertifyConfig::from_exact_f64(dt, slabs, limits).expect("config");
        if let Some(scales) = scales {
            [config.coord_den, config.contraction_den] =
                scales.map(|den| NonZeroU64::new(den).expect("nonzero"));
        }
        let step = LiveBranchStep {
            live_state: &state,
            solved_midpoint: &solved_midpoint,
        };
        certify_midpoint_branch(step, config, &mut ws, &mut budget)
    };
    for slabs in [1, 2, 7, 64] {
        let cert =
            certify(31.0 / 128.0, slabs, None).unwrap_or_else(|err| panic!("{slabs}: {err:?}"));
        assert!(cert.attached_point().is_some());
        assert!(cert.physical_endpoint_l2_error() < 1e-9);
    }
    certify(111.0 / 512.0, 1, Some([1024, 16])).expect("coarse scales");
    // Here 16 units fail the inclusion check, and the larger radius fails the contraction check.
    let refused = certify(119.0 / 512.0, 1, Some([2048, 64])).expect_err("no radius fits");
    assert!(
        matches!(
            refused,
            CertifyError::Branch(BranchError::InclusionMarginFailed)
        ),
        "{refused:?}"
    );
}

#[test]
fn pure_hall_branch_certifies_single_and_multi_slab_preserves_workspace_and_binds_endpoint() {
    let model = build_model([2, 2, 4], [0.8, 1.1, 1.25], 0.2, 0.0);
    let init = whistler_flux(&model, 0.25, 0.05, 1);
    // Exact dyadic timestep dt = 1 / 128 = 0.0078125.
    let dt = 1.0 / 128.0;

    let mut state = HallCtState::new(Arc::clone(&model), init.clone(), 0.0, 1e-13).expect("state");
    let mut ws = HallCtWorkspace::for_model(&model).expect("ws");
    let mut budget = HallCtBudget::new(2_000_000);
    let prepared = state
        .prepare(
            dt,
            HallCtControl::default(),
            default_solver_limits(),
            &mut ws,
            &mut budget,
        )
        .expect("prepare");
    let _receipt = prepared.commit();
    let solved_midpoint = ws
        .midpoint_flux()
        .expect("midpoint")
        .expect("valid midpoint");
    let installed_endpoint = state.flux().to_vec();

    let live_step = LiveBranchStep {
        live_state: &state,
        solved_midpoint: &solved_midpoint,
    };

    // 1. Single-slab strict rational certification at exact h = 1 / 128 on a genuinely
    // nonstationary [2, 2, 4] whistler step (b_1 != b_0).
    let committed_mid: Vec<[f64; 3]> = init
        .iter()
        .zip(installed_endpoint.iter())
        .map(|(b0, b1)| {
            [
                0.5 * b0[0] + 0.5 * b1[0],
                0.5 * b0[1] + 0.5 * b1[1],
                0.5 * b0[2] + 0.5 * b1[2],
            ]
        })
        .collect();
    assert_ne!(installed_endpoint, init);
    assert_ne!(committed_mid, init);

    let cfg_one = BranchCertifyConfig::strict_rational(
        NonZeroU64::new(1).expect("nonzero"),
        NonZeroU64::new(128).expect("nonzero"),
        NonZeroU32::new(1).expect("nonzero"),
        default_solver_limits(),
    );
    // Single-slab nonzero-Hall with point attachment bills exact cell passes:
    // midpoint validation (1) + setup (4, reusing workspace's 7 compensated buffers)
    // + committed midpoint (1) + slab eval (1 fill + 5 Hall EMF + 1 curl + 1 res + 1 norm + 1 chord = 10)
    // + frontier Phase A (1 fill + 5 Hall EMF + 1 curl + 1 res + 1 norm + 1 gap = 10)
    // + frontier Phase B (5) = 31.
    // Verify admission at exact budget and refusal one credit below it.
    let exact_nz_cost = (model.site_count() as u64) * 31;
    let mut one_below_nz = HallCtBudget::new(exact_nz_cost - 1);
    assert!(matches!(
        certify_midpoint_branch(live_step, cfg_one, &mut ws, &mut one_below_nz),
        Err(CertifyError::Solver(HallCtError::BudgetExhausted { .. }))
    ));
    let mut exact_nz_budget = HallCtBudget::new(exact_nz_cost);
    let cert_one = certify_midpoint_branch(live_step, cfg_one, &mut ws, &mut exact_nz_budget)
        .expect("single-slab certification at exact budget");
    assert_eq!(exact_nz_budget.spent(), exact_nz_cost);
    let pt_one = cert_one.attached_point().expect("attached point");
    assert_eq!(pt_one.tick(), 1);
    assert_ne!(
        cert_one.frontier_center(),
        cert_one.initial_center(),
        "final slab must end at the committed midpoint center, not initial_center"
    );
    assert_eq!(cert_one.midpoint_center(), pt_one.point_center());
    assert!(cert_one.matches_model(&model));
    assert!(cert_one.matches_initial_flux(&init));
    assert!(cert_one.matches_certified_midpoint(&solved_midpoint));
    assert_eq!(cert_one.extents(), model.extents());
    assert_eq!(cert_one.spacing(), model.spacing());
    assert_eq!(cert_one.hall_coefficient(), model.hall_coefficient());
    assert_eq!(cert_one.timestep(), dt);
    assert_eq!(cert_one.initial_flux(), init.as_slice());
    assert_eq!(cert_one.certified_midpoint(), solved_midpoint.as_slice());
    assert_eq!(cert_one.installed_endpoint(), installed_endpoint.as_slice());
    assert!(cert_one.matches_endpoint(&installed_endpoint));
    assert_eq!(
        cert_one.base_endpoint_error_num(),
        pt_one.point_physical_error()
    );
    assert_eq!(
        cert_one.total_endpoint_error_num(),
        cert_one.base_endpoint_error_num() + cert_one.endpoint_mismatch_num()
    );
    assert!(cert_one.physical_endpoint_l2_error() < 1e-9);
    assert_eq!(cert_one.frontier_tick(), 1);
    assert_eq!(cert_one.slab_count(), 1);

    // Nonstationary final-slab fallback: even when point attachment is refused on a corrupted
    // midpoint estimate, the final slab's own continuous linear center curve ends at the
    // committed midpoint `0.5 * (b_0 + b_1) != b_0` and delivers a tight endpoint bound.
    let mut bad_ns_mid = solved_midpoint.clone();
    bad_ns_mid[0][0] += 5.0;
    let ns_fb = certify_midpoint_branch(
        LiveBranchStep {
            live_state: &state,
            solved_midpoint: &bad_ns_mid,
        },
        cfg_one,
        &mut ws,
        &mut budget,
    )
    .expect("nonstationary fallback must use final slab centered at committed midpoint");
    assert!(ns_fb.attached_point().is_none());
    assert_eq!(ns_fb.midpoint_center(), ns_fb.frontier_center());
    assert_ne!(ns_fb.midpoint_center(), ns_fb.initial_center());
    assert!(ns_fb.matches_certified_midpoint(&committed_mid));
    assert!(!ns_fb.matches_certified_midpoint(&init));
    assert!(ns_fb.physical_endpoint_l2_error() < 1e-9);
    let fb_work = PointWorkEvidence {
        subject: ns_fb.subject_declaration(),
        scale: ns_fb.scale(),
        point_center: ns_fb.midpoint_center(),
        work_center: 1_000_000,
        slope_bound: 100,
        quad_bound: 10,
    };
    let fb_readout = ns_fb
        .enclose_midpoint_readout(fb_work)
        .expect("fallback readout uses frontier slab");
    assert_eq!(
        fb_readout,
        ns_fb
            .enclose_frontier_readout(fb_work)
            .expect("frontier readout matches fallback midpoint readout")
    );

    // 2. Multi-slab (4 slabs) strict certification must preserve workspace.midpoint_flux()
    // bit-for-bit, end its final slab at the committed midpoint, and mint fresh opaque IDs.
    let cfg_four = BranchCertifyConfig::strict_rational(
        NonZeroU64::new(1).expect("nonzero"),
        NonZeroU64::new(128).expect("nonzero"),
        NonZeroU32::new(4).expect("nonzero"),
        default_solver_limits(),
    );
    let cert_four = certify_midpoint_branch(live_step, cfg_four, &mut ws, &mut budget)
        .expect("multi-slab certification");
    assert_ne!(cert_one.subject_id(), cert_four.subject_id());
    assert_ne!(cert_one.initial_center(), cert_four.initial_center());
    assert_ne!(cert_one.midpoint_center(), cert_four.midpoint_center());
    assert_ne!(cert_one.endpoint_center(), cert_four.endpoint_center());
    assert_ne!(cert_four.frontier_center(), cert_four.initial_center());
    assert_eq!(cert_four.attached_point().expect("attached").tick(), 4);
    assert_eq!(cert_four.final_slab().frontier_tick, 4);
    assert_eq!(cert_four.slab_count(), 4);
    assert!(cert_four.physical_endpoint_l2_error() < 1e-9);
    assert_eq!(
        ws.midpoint_flux().expect("ws mid").expect("still valid"),
        solved_midpoint,
        "multi-slab certification must preserve caller workspace midpoint"
    );

    // 3. Budget refusal before 9-buffer setup allocation: 1 pass/site passes midpoint scan
    // and fails at setup charge before allocating scratch buffers.
    let mut setup_short_budget = HallCtBudget::new(model.site_count() as u64);
    assert!(matches!(
        certify_midpoint_branch(live_step, cfg_one, &mut ws, &mut setup_short_budget),
        Err(CertifyError::Solver(HallCtError::BudgetExhausted { .. }))
    ));
    assert_eq!(setup_short_budget.spent(), model.site_count() as u64);

    // 4. Failing multi-slab call AFTER entering slab 0's intermediate `prepare` (which invalidates
    // and overwrites workspace.midpoint before exhausting credits) must restore workspace.midpoint_flux().
    // Cost to reach inside slab 0 prepare: init (1) + multi-slab setup (6)
    // + slab 0 state setup (3) + prepare entry & 1st iteration (10) = 20 passes/site.
    let mut mid_solve_budget = HallCtBudget::new((model.site_count() as u64) * 20);
    let err = certify_midpoint_branch(live_step, cfg_four, &mut ws, &mut mid_solve_budget)
        .expect_err("mid-solve budget must fail inside slab 0 prepare");
    assert!(matches!(
        err,
        CertifyError::Solver(HallCtError::BudgetExhausted { .. })
    ));
    assert!(
        mid_solve_budget.spent() > (model.site_count() as u64) * 10,
        "failure must occur after entering slab 0 prepare"
    );
    assert_eq!(
        ws.midpoint_flux()
            .expect("ws mid after err")
            .expect("still valid after err"),
        solved_midpoint,
        "failed multi-slab certification must restore caller workspace midpoint"
    );

    // 5. Endpoint reconstruction mismatch is added outward into total_endpoint_error_num,
    // and collision-free matches_endpoint rejects distinct endpoints.
    let mut perturbed_end = installed_endpoint.clone();
    perturbed_end[0][0] += 1e-6;
    assert!(!cert_one.matches_endpoint(&perturbed_end));
    let mut perturbed_mid = solved_midpoint.clone();
    perturbed_mid[0][0] += 1e-7;
    let perturbed_step = LiveBranchStep {
        live_state: &state,
        solved_midpoint: &perturbed_mid,
    };
    let cert_pert = certify_midpoint_branch(perturbed_step, cfg_one, &mut ws, &mut budget)
        .expect("perturbed midpoint reflects endpoint reconstruction mismatch");
    // Perturbing m_cert by 1e-7 shifts 2 * m_cert - b_0 by 2e-7 relative to installed b_1
    // and induces a strictly positive attached point coordinate error.
    assert!(cert_pert.endpoint_mismatch_num() >= 200_000);
    assert!(cert_pert.physical_endpoint_l2_error() >= 2e-7);
    let pert_pt = cert_pert
        .attached_point()
        .expect("perturbed midpoint attaches");
    assert!(pert_pt.point_coord_error() > 0);

    // Regression: a separate verifier constructed with the exact same SubjectId, scale, policy,
    // frontier_center, frontier_tick, and slab_count can mint a forged AttachedPointReceipt
    // claiming zero point_coord_error for the same point_center, yet BranchCertification seals
    // its internal verifier so `enclose_midpoint_readout` exclusively uses its own stored receipt.
    let mut forged_verifier = BranchVerifier::anchor(
        cert_pert.subject_declaration(),
        cert_pert.scale(),
        cert_pert.policy(),
        cert_pert.initial_center(),
        0,
        NonZeroU128::new(1).expect("nz"),
    )
    .expect("forged anchor");
    let _ = forged_verifier
        .push_quadratic_slab(QuadraticSlabEvidence {
            subject: cert_pert.subject_id(),
            scale: cert_pert.scale(),
            start_tick: 0,
            end_tick: cert_pert.frontier_tick(),
            prev_center: cert_pert.initial_center(),
            end_center: cert_pert.frontier_center(),
            beta_num: 0,
            z0_num: 0,
            z1_rho_num: 0,
            radius_num: NonZeroU128::new(10).expect("nz"),
            endpoint_residual_num: 0,
            seam_center_gap_num: 0,
        })
        .expect("forged slab");
    let forged_attached = forged_verifier
        .attach_frontier_point(PointAttachmentEvidence {
            subject: cert_pert.subject_declaration().id,
            scale: cert_pert.scale(),
            tick: cert_pert.frontier_tick(),
            frontier_center: cert_pert.frontier_center(),
            point_center: cert_pert.midpoint_center(),
            center_gap_num: 0,
            point_coord_error_num: 0,
            point_uniqueness_radius_num: NonZeroU128::new(10).expect("nz"),
        })
        .expect("forged attached point");
    assert_eq!(forged_attached.point_coord_error(), 0);
    let readout_work = PointWorkEvidence {
        subject: cert_pert.subject_declaration(),
        scale: cert_pert.scale(),
        point_center: cert_pert.midpoint_center(),
        work_center: 10_000_000,
        slope_bound: 1_000_000_000,
        quad_bound: 1_000,
    };
    let forged_interval = forged_verifier
        .enclose_attached_point_readout(&forged_attached, readout_work)
        .expect("forged readout collapses to zero-width");
    assert_eq!(forged_interval.lower, forged_interval.upper);
    let genuine_interval = cert_pert
        .enclose_midpoint_readout(readout_work)
        .expect("certificate readout uses sealed attached point");
    assert!(
        genuine_interval.lower < genuine_interval.upper,
        "sealed readout must reflect genuine nonzero point_coord_error, got {:?}",
        genuine_interval
    );
    // Work targeting any distinct CenterId is rejected with CenterMismatch.
    let bad_center_work = PointWorkEvidence {
        point_center: CenterId(cert_pert.midpoint_center().0.wrapping_add(1)),
        ..readout_work
    };
    assert!(matches!(
        cert_pert.enclose_midpoint_readout(bad_center_work),
        Err(CertifyError::Branch(BranchError::CenterMismatch { .. }))
    ));

    // 6. Non-dyadic binary64 0.01_f64 fails exact 1/100 rational, but succeeds with from_exact_f64.
    let dt_dec = 0.01_f64;
    let mut dec_state =
        HallCtState::new(Arc::clone(&model), init.clone(), 0.0, 1e-13).expect("dec state");
    let mut dec_ws = HallCtWorkspace::for_model(&model).expect("dec ws");
    let dec_prep = dec_state
        .prepare(
            dt_dec,
            HallCtControl::default(),
            default_solver_limits(),
            &mut dec_ws,
            &mut budget,
        )
        .expect("dec prepare");
    let _ = dec_prep.commit();
    let dec_mid = dec_ws.midpoint_flux().expect("mid").expect("valid");
    let dec_step = LiveBranchStep {
        live_state: &dec_state,
        solved_midpoint: &dec_mid,
    };
    let wrong_rat_cfg = BranchCertifyConfig::strict_rational(
        NonZeroU64::new(1).expect("nz"),
        NonZeroU64::new(100).expect("nz"),
        NonZeroU32::new(1).expect("nz"),
        default_solver_limits(),
    );
    assert!(matches!(
        certify_midpoint_branch(dec_step, wrong_rat_cfg, &mut dec_ws, &mut budget),
        Err(CertifyError::TimestepMismatch)
    ));
    let exact_dec_cfg = BranchCertifyConfig::from_exact_f64(
        dt_dec,
        NonZeroU32::new(2).expect("nz"),
        default_solver_limits(),
    )
    .expect("exact binary64 config");
    let cert_dec = certify_midpoint_branch(dec_step, exact_dec_cfg, &mut dec_ws, &mut budget)
        .expect("exact binary64 0.01 certification");
    assert!(cert_dec.physical_endpoint_l2_error() < 1e-9);
    assert_eq!(
        dec_ws.midpoint_flux().expect("mid").expect("valid"),
        dec_mid
    );
    // Regression: `from_exact_f64(0.01, 1, ...)` sets step_den = 2^59 and coord_den = 10^12 so
    // `step_den * coord_den^2` overflows `i128` whenever coordinate error and quadratic work
    // bound are both nonzero. Both `enclose_midpoint_readout` and `enclose_frontier_readout`
    // must still succeed with exact outward intervals instead of failing with ArithmeticLimit.
    let exact_dec_one_cfg = BranchCertifyConfig::from_exact_f64(
        dt_dec,
        NonZeroU32::new(1).expect("nz"),
        default_solver_limits(),
    )
    .expect("single-slab 0.01 config");
    let mut dec_mid_pert = dec_mid.clone();
    dec_mid_pert[0][0] += 1e-8;
    let cert_dec_pert = certify_midpoint_branch(
        LiveBranchStep {
            live_state: &dec_state,
            solved_midpoint: &dec_mid_pert,
        },
        exact_dec_one_cfg,
        &mut dec_ws,
        &mut budget,
    )
    .expect("0.01 single-slab certification with perturbed midpoint");
    assert_eq!(cert_dec_pert.scale().step_den.get(), 1_u64 << 59);
    assert!(
        cert_dec_pert
            .attached_point()
            .expect("attached")
            .point_coord_error()
            > 0
    );
    let dec_mid_readout = cert_dec_pert
        .enclose_midpoint_readout(PointWorkEvidence {
            subject: cert_dec_pert.subject_declaration(),
            scale: cert_dec_pert.scale(),
            point_center: cert_dec_pert.midpoint_center(),
            work_center: 1_000_000_000,
            slope_bound: 1_000_000,
            quad_bound: 10_000,
        })
        .expect("0.01 readout with nonzero coord_eps and quad_bound must not hit ArithmeticLimit");
    assert_eq!(dec_mid_readout.sign, ReadoutSign::Positive);
    assert!(dec_mid_readout.lower > 19_999_000 && dec_mid_readout.lower <= 20_000_000);
    assert!(dec_mid_readout.upper >= 20_000_001 && dec_mid_readout.upper < 20_001_000);
    let dec_frontier_readout = cert_dec_pert
        .enclose_frontier_readout(PointWorkEvidence {
            subject: cert_dec_pert.subject_declaration(),
            scale: cert_dec_pert.scale(),
            point_center: cert_dec_pert.frontier_center(),
            work_center: 1_000_000_000,
            slope_bound: 1_000_000,
            quad_bound: 10_000,
        })
        .expect("0.01 frontier readout with nonzero quad_bound must not hit ArithmeticLimit");
    assert_eq!(dec_frontier_readout.sign, ReadoutSign::Positive);
    assert!(dec_frontier_readout.lower <= 20_000_000 && dec_frontier_readout.upper >= 20_000_001);

    // 7. Zero-Hall model certifies identically with hall_coeff_sup == 0 and explicit all-zero control.
    let zero_model = build_model([2, 2, 2], [1.0, 1.0, 1.0], 0.0, 0.0);
    let zero_init = whistler_flux(&zero_model, 0.5, 0.1, 1);
    let zero_ext = vec![[0.0; 3]; zero_model.site_count()];
    let mut zero_state =
        HallCtState::new(Arc::clone(&zero_model), zero_init.clone(), 0.0, 1e-13).expect("state");
    let mut zero_ws = HallCtWorkspace::for_model(&zero_model).expect("ws");
    let zero_prep = zero_state
        .prepare(
            dt,
            HallCtControl {
                external_emf: Some(&zero_ext),
            },
            default_solver_limits(),
            &mut zero_ws,
            &mut budget,
        )
        .expect("zero prepare");
    let _ = zero_prep.commit();
    assert!(zero_state.last_step_unforced());
    let zero_mid = zero_ws.midpoint_flux().expect("mid").expect("valid");
    let zero_step = LiveBranchStep {
        live_state: &zero_state,
        solved_midpoint: &zero_mid,
    };
    // Zero-Hall single-slab with point attachment bills 25 passes/site (reusing workspace's 7
    // compensated buffers, and 2 Hall EMF passes instead of 5 in both slab and frontier).
    // Verify admission at exact budget and refusal one credit below it.
    let exact_zero_cost = (zero_model.site_count() as u64) * 25;
    let mut one_below_zero = HallCtBudget::new(exact_zero_cost - 1);
    assert!(matches!(
        certify_midpoint_branch(zero_step, cfg_one, &mut zero_ws, &mut one_below_zero),
        Err(CertifyError::Solver(HallCtError::BudgetExhausted { .. }))
    ));
    let mut exact_zero_budget = HallCtBudget::new(exact_zero_cost);
    let cert_zero =
        certify_midpoint_branch(zero_step, cfg_one, &mut zero_ws, &mut exact_zero_budget)
            .expect("zero-Hall certification at exact budget");
    assert_eq!(exact_zero_budget.spent(), exact_zero_cost);
    assert_eq!(
        cert_zero
            .attached_point()
            .expect("attached")
            .subject_declaration()
            .hall_coeff_sup,
        0
    );
    assert_eq!(cert_zero.endpoint_mismatch_num(), 0);
    assert_eq!(cert_zero.physical_endpoint_l2_error(), 0.0);

    // 8. Two subjects with identical geometry, spacing, hall_coeff_sup, and stationary endpoint
    // are still unambiguously distinguished by `matches_model`, `matches_initial_flux`, and
    // `matches_certified_midpoint`.
    let gl = HallCtGridLimits { max_sites: 64 };
    let model_a = HallCtSpec {
        extents: [2, 2, 2],
        spacing: [1.0, 1.0, 1.0],
        hall_coefficient: vec![0.5, 0.25, 0.5, 0.25, 0.5, 0.25, 0.5, 0.25],
        resistivity: 0.0,
    }
    .build(gl)
    .expect("model_a");
    let model_b = HallCtSpec {
        extents: [2, 2, 2],
        spacing: [1.0, 1.0, 1.0],
        hall_coefficient: vec![-0.5, 0.25, 0.5, 0.25, 0.5, 0.25, 0.5, 0.25],
        resistivity: 0.0,
    }
    .build(gl)
    .expect("model_b");
    assert_eq!(model_a.hall_coeff_sup(), model_b.hall_coeff_sup());
    let uniform_flux = vec![[0.2, 0.0, 0.5]; 8];
    let mut state_a =
        HallCtState::new(Arc::clone(&model_a), uniform_flux.clone(), 0.0, 1e-13).expect("state_a");
    let mut state_b =
        HallCtState::new(Arc::clone(&model_b), uniform_flux.clone(), 0.0, 1e-13).expect("state_b");
    let mut ws_ab = HallCtWorkspace::for_model(&model_a).expect("ws_ab");
    let _ = state_a
        .advance(
            dt,
            HallCtControl::default(),
            default_solver_limits(),
            &mut ws_ab,
            &mut budget,
        )
        .expect("step a");
    let _ = state_b
        .advance(
            dt,
            HallCtControl::default(),
            default_solver_limits(),
            &mut ws_ab,
            &mut budget,
        )
        .expect("step b");
    assert_eq!(state_a.flux(), state_b.flux());
    let cert_a = certify_midpoint_branch(
        LiveBranchStep {
            live_state: &state_a,
            solved_midpoint: &uniform_flux,
        },
        cfg_one,
        &mut ws_ab,
        &mut budget,
    )
    .expect("cert_a");
    assert!(cert_a.matches_endpoint(state_b.flux()));
    assert!(cert_a.matches_model(&model_a));
    assert!(!cert_a.matches_model(&model_b));
    assert!(cert_a.matches_initial_flux(&uniform_flux));
    assert!(cert_a.matches_certified_midpoint(&uniform_flux));
    let mut other_flux = uniform_flux.clone();
    other_flux[0][0] += 0.1;
    assert!(!cert_a.matches_initial_flux(&other_flux));
    assert!(!cert_a.matches_certified_midpoint(&other_flux));

    // 9. Point-attachment fallback: on a 1x1x1 unit grid with k = 1, b0 = [1, 0, 0], dt = 1/64,
    // the final slab encloses the exact root; supplying a far-away finite midpoint [3, 0, 0]
    // (whose point derivative bound is 1.5 >= 0.99) falls back cleanly to `final_slab` paired
    // with the slab's own center instead of discarding the verified slab.
    let one_cell = build_model([1, 1, 1], [1.0, 1.0, 1.0], 1.0, 0.0);
    let one_init = vec![[1.0, 0.0, 0.0]];
    let mut one_state =
        HallCtState::new(Arc::clone(&one_cell), one_init.clone(), 0.0, 1e-13).expect("one_state");
    let mut one_ws = HallCtWorkspace::for_model(&one_cell).expect("one_ws");
    let dt_64 = 1.0 / 64.0;
    let _ = one_state
        .advance(
            dt_64,
            HallCtControl::default(),
            default_solver_limits(),
            &mut one_ws,
            &mut budget,
        )
        .expect("one_cell step");
    let cfg_64 = BranchCertifyConfig::strict_rational(
        NonZeroU64::new(1).expect("nz"),
        NonZeroU64::new(64).expect("nz"),
        NonZeroU32::new(1).expect("nz"),
        default_solver_limits(),
    );
    let bad_point_mid = vec![[3.0, 0.0, 0.0]];
    let spent_fb_before = budget.spent();
    let fb_cert = certify_midpoint_branch(
        LiveBranchStep {
            live_state: &one_state,
            solved_midpoint: &bad_point_mid,
        },
        cfg_64,
        &mut one_ws,
        &mut budget,
    )
    .expect("point-attachment refusal must fall back to verified final slab");
    // Fallback skips center-gap (1) and certified-midpoint copy (1): 31 - 2 = 29 passes/site.
    assert_eq!(budget.spent() - spent_fb_before, 29);
    assert!(fb_cert.attached_point().is_none());
    assert_eq!(fb_cert.midpoint_center(), fb_cert.frontier_center());
    assert!(fb_cert.matches_certified_midpoint(&one_init));
    assert!(!fb_cert.matches_certified_midpoint(&bad_point_mid));
    assert_eq!(
        fb_cert.base_endpoint_error_num(),
        fb_cert.final_slab().endpoint_physical_error
    );
    assert_eq!(fb_cert.endpoint_mismatch_num(), 0);
    assert_eq!(
        fb_cert.total_endpoint_error_num(),
        fb_cert.final_slab().endpoint_physical_error
    );

    // Independently established physical work on the one-cell fixture (where E_Hall == 0
    // identically) yields the exact zero enclosure [0, 0] under `enclose_midpoint_readout`.
    let one_m_sc = [fb_cert.certified_midpoint()[0].map(ScaledPairErr::from_f64)];
    let (mut c1, mut fg1, mut p1, mut ce1, mut ee1) = (
        [[ScaledPairErr::ZERO; 3]; 1],
        [[ScaledPairErr::ZERO; 3]; 1],
        [[ScaledPairErr::ZERO; 3]; 1],
        [[ScaledPairErr::ZERO; 3]; 1],
        [[ScaledPairErr::ZERO; 3]; 1],
    );
    evaluate_hall_emf_num(
        &one_cell,
        &one_m_sc,
        &mut EmfScratch {
            current: &mut c1,
            face_gather: &mut fg1,
            pairing: &mut p1,
            cell_emf: &mut ce1,
            edge_emf: &mut ee1,
        },
    );
    assert!(
        ee1[0]
            .iter()
            .all(|v| v.hi.to_f64() == 0.0 && v.lo.to_f64() == 0.0)
    );
    let zero_phys_readout = fb_cert
        .enclose_midpoint_readout(PointWorkEvidence {
            subject: fb_cert.subject_declaration(),
            scale: fb_cert.scale(),
            point_center: fb_cert.midpoint_center(),
            work_center: 0,
            slope_bound: 0,
            quad_bound: 0,
        })
        .expect("physical zero work readout");
    assert_eq!(zero_phys_readout.lower, 0);
    assert_eq!(zero_phys_readout.upper, 0);
    assert_eq!(zero_phys_readout.sign, ReadoutSign::Zero);

    // Independently establish exact, nonzero physical center work on a nonstationary 6-cell
    // dyadic Hall step where the exact helicity exchange is known analytically without rounding,
    // and attach a distinct perturbed midpoint so `certified_midpoint()` and `frontier_midpoint()`
    // differ while `enclose_frontier_readout` encloses the exact positive exchange.
    let strip_6 = HallCtSpec {
        extents: [1, 1, 6],
        spacing: [1.0, 1.0, 1.0],
        hall_coefficient: vec![1.0, 1.0, 2.0, 2.0, 1.0, 1.0],
        resistivity: 0.0,
    }
    .build(gl)
    .expect("strip_6");
    let x6 = [1.0_f64, -1.0, 0.0, 0.0, 0.0, 0.0];
    let ex6 = [0.0_f64, -2.0, 1.0, 2.0, 0.0, 1.0];
    let curl6 = |s: usize| ex6[(s + 1) % 6] - ex6[s];
    // Dyadic scaling s = 1/8, dt = 1/16: exact midpoint m = [x/8, 0, 1/8], Z_0 = 0.5 < 1,
    // exact physical <E_Hall(m), g> = 1 / 4096 = 2^-12, and exact helicity exchange
    // 2 * dt * <E_Hall(m), g> = 1 / 32768 = 1_000_000 in declared work scale W = 32_768_000_000.
    let b0_6: Vec<[f64; 3]> = (0..6)
        .map(|s| [x6[s] / 8.0, curl6(s) / 8192.0, 0.125])
        .collect();
    let b1_6_expected: Vec<[f64; 3]> = (0..6)
        .map(|s| [x6[s] / 8.0, -curl6(s) / 8192.0, 0.125])
        .collect();
    let m6_exact: Vec<[f64; 3]> = (0..6).map(|s| [x6[s] / 8.0, 0.0, 0.125]).collect();
    let mut state_6 =
        HallCtState::new(Arc::clone(&strip_6), b0_6.clone(), 0.0, 0.0).expect("state_6");
    let mut ws_6 = HallCtWorkspace::for_model(&strip_6).expect("ws_6");
    let exact_zero_limits = HallCtLimits {
        max_iterations: NonZeroU32::new(64).expect("nz"),
        faraday_residual: 0.0,
        divergence: 0.0,
        energy_balance: 0.0,
        relaxation: 1.0,
    };
    let rec_6 = state_6
        .advance(
            1.0 / 16.0,
            HallCtControl::default(),
            exact_zero_limits,
            &mut ws_6,
            &mut budget,
        )
        .expect("exact 6-cell dyadic step");
    assert_eq!(rec_6.max_faraday_residual(), 0.0);
    assert_eq!(state_6.flux(), b1_6_expected.as_slice());

    // Confirm independently via evaluate_hall_emf_num that <E_Hall(m6_exact), g> == 1 / 4096 exactly.
    let m6_sc: Vec<[ScaledPairErr; 3]> = m6_exact
        .iter()
        .map(|r| r.map(ScaledPairErr::from_f64))
        .collect();
    let (mut c6, mut fg6, mut p6, mut ce6, mut ee6) = (
        vec![[ScaledPairErr::ZERO; 3]; 6],
        vec![[ScaledPairErr::ZERO; 3]; 6],
        vec![[ScaledPairErr::ZERO; 3]; 6],
        vec![[ScaledPairErr::ZERO; 3]; 6],
        vec![[ScaledPairErr::ZERO; 3]; 6],
    );
    evaluate_hall_emf_num(
        &strip_6,
        &m6_sc,
        &mut EmfScratch {
            current: &mut c6,
            face_gather: &mut fg6,
            pairing: &mut p6,
            cell_emf: &mut ce6,
            edge_emf: &mut ee6,
        },
    );
    let exact_phys_work: f64 = ee6
        .iter()
        .map(|row| (row[2].hi.to_f64() + row[2].lo.to_f64()) * 0.125)
        .sum();
    assert_eq!(exact_phys_work, 1.0 / 4096.0);

    // Attach a slightly perturbed midpoint (distinct from m6_exact) so `certified_midpoint()`
    // and `frontier_midpoint()` are distinct fields.
    let mut m6_pert = m6_exact.clone();
    m6_pert[0][0] += 1e-8;
    let cfg_6 = BranchCertifyConfig::strict_rational(
        NonZeroU64::new(1).expect("nz"),
        NonZeroU64::new(16).expect("nz"),
        NonZeroU32::new(1).expect("nz"),
        default_solver_limits(),
    );
    let cert_6 = certify_midpoint_branch(
        LiveBranchStep {
            live_state: &state_6,
            solved_midpoint: &m6_pert,
        },
        cfg_6,
        &mut ws_6,
        &mut budget,
    )
    .expect("cert_6 with distinct attached and frontier midpoints");
    assert!(cert_6.attached_point().is_some());
    assert!(cert_6.matches_certified_midpoint(&m6_pert));
    assert!(!cert_6.matches_certified_midpoint(&m6_exact));
    assert!(cert_6.matches_frontier_midpoint(&m6_exact));
    assert!(!cert_6.matches_frontier_midpoint(&m6_pert));
    assert_eq!(cert_6.frontier_midpoint().expect("frontier mid"), m6_exact);
    let mut frontier_buf = vec![[0.0; 3]; 6];
    cert_6
        .write_frontier_midpoint(&mut frontier_buf)
        .expect("write frontier mid");
    assert_eq!(frontier_buf, m6_exact);
    assert!(matches!(
        cert_6.write_frontier_midpoint(&mut frontier_buf[..4]),
        Err(CertifyError::FieldShape {
            expected: 6,
            actual: 4
        })
    ));

    // In declared work scale W = 32_768_000_000:
    //   work_center = (1 / 4096) * W = 8_000_000 (exact integer),
    //   slope_bound = 2 * C_E * (sum |g|_1) * ||m||_inf * W = 3 * W = 98_304_000_000,
    //   quad_bound  = C_E * (sum |g|_1) * W = 12 * W = 393_216_000_000,
    //   exact helicity exchange = 2 * (1 / 16) * 8_000_000 = 1_000_000 (strictly positive).
    let work_scale: u128 = 32_768_000_000;
    let exact_exchange: i128 = 1_000_000;
    let frontier_interval = cert_6
        .enclose_frontier_readout(PointWorkEvidence {
            subject: cert_6.subject_declaration(),
            scale: cert_6.scale(),
            point_center: cert_6.frontier_center(),
            work_center: 8_000_000,
            slope_bound: 3 * work_scale,
            quad_bound: 12 * work_scale,
        })
        .expect("exact positive frontier readout");
    assert_eq!(frontier_interval.sign, ReadoutSign::Positive);
    assert!(frontier_interval.lower > 0);
    assert!(
        frontier_interval.lower <= exact_exchange && exact_exchange <= frontier_interval.upper,
        "exact exchange {exact_exchange} must lie inside [{}, {}]",
        frontier_interval.lower,
        frontier_interval.upper
    );
    // Exact unperturbed midpoint attachment encloses exact_exchange identically as [1_000_000, 1_000_000].
    let cert_6_exact = certify_midpoint_branch(
        LiveBranchStep {
            live_state: &state_6,
            solved_midpoint: &m6_exact,
        },
        cfg_6,
        &mut ws_6,
        &mut budget,
    )
    .expect("exact unperturbed 6-cell cert");
    let exact_mid_interval = cert_6_exact
        .enclose_midpoint_readout(PointWorkEvidence {
            subject: cert_6_exact.subject_declaration(),
            scale: cert_6_exact.scale(),
            point_center: cert_6_exact.midpoint_center(),
            work_center: 8_000_000,
            slope_bound: 3 * work_scale,
            quad_bound: 12 * work_scale,
        })
        .expect("exact positive midpoint readout");
    assert_eq!(exact_mid_interval.sign, ReadoutSign::Positive);
    assert_eq!(exact_mid_interval.lower, exact_exchange);
    assert_eq!(exact_mid_interval.upper, exact_exchange);
    assert!(
        cert_6_exact
            .is_exactly_divergence_free()
            .expect("div check")
    );

    // Regression: loose-tolerance commit on the divergence-free 6-cell fixture leaves
    // `installed_endpoint == b0_6` (zero installed helicity change), while attaching `m6_exact`
    // encloses the exact branch's positive increment `[1_000_000, 1_000_000]` and surfaces the
    // mismatch to `installed_endpoint` in `endpoint_mismatch_num()`.
    let mut loose_6_state =
        HallCtState::new(Arc::clone(&strip_6), b0_6.clone(), 0.0, 0.0).expect("loose_6_state");
    let loose_6_limits = HallCtLimits {
        max_iterations: NonZeroU32::new(4).expect("nz"),
        faraday_residual: 1.0,
        divergence: 0.0,
        energy_balance: 1.0,
        relaxation: 1.0,
    };
    let _ = loose_6_state
        .advance(
            1.0 / 16.0,
            HallCtControl::default(),
            loose_6_limits,
            &mut ws_6,
            &mut budget,
        )
        .expect("loose stationary 6-cell commit");
    assert_eq!(loose_6_state.flux(), b0_6.as_slice());
    let loose_6_cert = certify_midpoint_branch(
        LiveBranchStep {
            live_state: &loose_6_state,
            solved_midpoint: &m6_exact,
        },
        cfg_6,
        &mut ws_6,
        &mut budget,
    )
    .expect("loose-tolerance 6-cell branch certifies with exact midpoint");
    assert_eq!(loose_6_cert.installed_endpoint(), b0_6.as_slice());
    assert!(loose_6_cert.endpoint_mismatch_num() > 0);
    let loose_branch_interval = loose_6_cert
        .enclose_midpoint_readout(PointWorkEvidence {
            subject: loose_6_cert.subject_declaration(),
            scale: loose_6_cert.scale(),
            point_center: loose_6_cert.midpoint_center(),
            work_center: 8_000_000,
            slope_bound: 3 * work_scale,
            quad_bound: 12 * work_scale,
        })
        .expect("readout encloses exact branch increment");
    assert_eq!(loose_branch_interval.sign, ReadoutSign::Positive);
    assert_eq!(loose_branch_interval.lower, exact_exchange);
    assert_eq!(loose_branch_interval.upper, exact_exchange);

    // Regression: when a slab's contraction-capped radius cannot exceed the preceding slab's
    // endpoint coordinate error (while z0 < 1.0), certify_midpoint_branch reports
    // SlabRadiusSelectionFailed rather than misreporting ContractionBoundFailed.
    let coarse_2slab_cfg = BranchCertifyConfig {
        coord_den: NonZeroU64::new(40).expect("nz"),
        ..BranchCertifyConfig::strict_rational(
            NonZeroU64::new(1).expect("nz"),
            NonZeroU64::new(16).expect("nz"),
            NonZeroU32::new(2).expect("nz"),
            HallCtLimits {
                faraday_residual: 1e-2,
                ..default_solver_limits()
            },
        )
    };
    assert!(matches!(
        certify_midpoint_branch(
            LiveBranchStep {
                live_state: &state_6,
                solved_midpoint: &m6_exact,
            },
            coarse_2slab_cfg,
            &mut ws_6,
            &mut budget,
        ),
        Err(CertifyError::SlabRadiusSelectionFailed {
            slab: 1,
            proposed_radius,
            previous_endpoint_error,
        }) if proposed_radius <= previous_endpoint_error && previous_endpoint_error > 0.0
    ));

    // Regression: an admitted divergent [2, 1, 1] state (x-normal face fluxes 0 and 1, zero Hall
    // current, admitted with divergence tolerance 1.0) certifies its branch and signed guide work
    // `[0, 0]`, while `is_exactly_divergence_free()` reports `false` so callers do not misread
    // signed guide work as a periodic fluctuation helicity increment.
    let div_model = build_model([2, 1, 1], [1.0, 1.0, 1.0], 1.0, 0.0);
    let div_init = vec![[0.0, 0.0, 0.0], [1.0, 0.0, 0.0]];
    let mut div_state =
        HallCtState::new(Arc::clone(&div_model), div_init.clone(), 0.0, 1.0).expect("div_state");
    let mut div_ws = HallCtWorkspace::for_model(&div_model).expect("div_ws");
    let div_limits = HallCtLimits {
        divergence: 1.0,
        ..default_solver_limits()
    };
    let _ = div_state
        .advance(
            dt_64,
            HallCtControl::default(),
            div_limits,
            &mut div_ws,
            &mut budget,
        )
        .expect("divergent stationary step");
    let div_cert = certify_midpoint_branch(
        LiveBranchStep {
            live_state: &div_state,
            solved_midpoint: &div_init,
        },
        cfg_64,
        &mut div_ws,
        &mut budget,
    )
    .expect("divergent state still certifies branch");
    assert!(!div_cert.is_exactly_divergence_free().expect("div check"));
    let div_work_interval = div_cert
        .enclose_midpoint_readout(PointWorkEvidence {
            subject: div_cert.subject_declaration(),
            scale: div_cert.scale(),
            point_center: div_cert.midpoint_center(),
            work_center: 0,
            slope_bound: 0,
            quad_bound: 0,
        })
        .expect("signed guide work on divergent state");
    assert_eq!(div_work_interval.lower, 0);
    assert_eq!(div_work_interval.upper, 0);
    assert_eq!(div_work_interval.sign, ReadoutSign::Zero);

    // Regression: exact u128 ceiling quantization with `k = 2^64`, `dt = 2^-63`, and
    // `coord_den = u64::MAX` (`2^64 * (2^64 - 1) = 2^128 - 2^64` fits in u128) must succeed
    // without false QuantizationOverflow from rounding `coord_den` up to `2^64`.
    let huge_k_model = build_model([1, 1, 1], [1.0, 1.0, 1.0], 2.0_f64.powi(64), 0.0);
    let zero_flux_1 = vec![[0.0, 0.0, 0.0]];
    let mut huge_k_state =
        HallCtState::new(Arc::clone(&huge_k_model), zero_flux_1.clone(), 0.0, 0.0)
            .expect("huge_k_state");
    let mut huge_k_ws = HallCtWorkspace::for_model(&huge_k_model).expect("huge_k_ws");
    let _ = huge_k_state
        .advance(
            2.0_f64.powi(-63),
            HallCtControl::default(),
            default_solver_limits(),
            &mut huge_k_ws,
            &mut budget,
        )
        .expect("huge_k zero-flux step");
    let huge_k_cfg = BranchCertifyConfig {
        coord_den: NonZeroU64::new(u64::MAX).expect("nz"),
        ..BranchCertifyConfig::strict_rational(
            NonZeroU64::new(1).expect("nz"),
            NonZeroU64::new(1_u64 << 63).expect("nz"),
            NonZeroU32::new(1).expect("nz"),
            default_solver_limits(),
        )
    };
    let huge_k_cert = certify_midpoint_branch(
        LiveBranchStep {
            live_state: &huge_k_state,
            solved_midpoint: &zero_flux_1,
        },
        huge_k_cfg,
        &mut huge_k_ws,
        &mut budget,
    )
    .expect("k = 2^64 with coord_den = u64::MAX must not falsely overflow u128");
    assert_eq!(
        huge_k_cert.subject_declaration().hall_coeff_sup,
        (1_u128 << 64) * u128::from(u64::MAX)
    );
    assert_eq!(huge_k_cert.physical_endpoint_l2_error(), 0.0);

    // Regression: adjacent binary64 endpoints `1.0` and `1.0_f64.next_up()` round tie-to-even
    // to `1.0` when constructing the final slab frontier center (matching workspace export).
    let adj_model = HallCtSpec {
        extents: [1, 1, 6],
        spacing: [1.0, 1.0, 1.0],
        hall_coefficient: vec![0.03125, 0.03125, 0.0625, 0.0625, 0.03125, 0.03125],
        resistivity: 0.0,
    }
    .build(gl)
    .expect("adj_model");
    let adj_init: Vec<[f64; 3]> = (0..6)
        .map(|s| [x6[s] * 2.0_f64.powi(-21), 1.0, 2.0_f64.powi(-22)])
        .collect();
    let mut adj_state =
        HallCtState::new(Arc::clone(&adj_model), adj_init, 0.0, 1e-13).expect("adj_state");
    let mut adj_ws = HallCtWorkspace::for_model(&adj_model).expect("adj_ws");
    let adj_limits = HallCtLimits {
        max_iterations: NonZeroU32::new(16).expect("nz"),
        faraday_residual: 1e-20,
        divergence: 1e-20,
        energy_balance: 1e-20,
        relaxation: 1.0,
    };
    let _ = adj_state
        .advance(
            0.25,
            HallCtControl::default(),
            adj_limits,
            &mut adj_ws,
            &mut budget,
        )
        .expect("adjacent-float step");
    // At site 5, curl6(5) == -1 shifts b_y by +2^-52 from 1.0 to 1.0_f64.next_up().
    assert_eq!(adj_state.flux()[5][1], 1.0_f64.next_up());
    let adj_mid = adj_ws.midpoint_flux().expect("adj mid").expect("valid");
    assert_eq!(adj_mid[5][1], 1.0);
    let adj_cfg = BranchCertifyConfig::strict_rational(
        NonZeroU64::new(1).expect("nz"),
        NonZeroU64::new(4).expect("nz"),
        NonZeroU32::new(1).expect("nz"),
        default_solver_limits(),
    );
    let adj_cert = certify_midpoint_branch(
        LiveBranchStep {
            live_state: &adj_state,
            solved_midpoint: &adj_mid,
        },
        adj_cfg,
        &mut adj_ws,
        &mut budget,
    )
    .expect("adjacent-float branch certifies");
    let adj_frontier = adj_cert.frontier_midpoint().expect("adj frontier");
    assert_eq!(adj_frontier[5][1], 1.0);
    assert!(adj_cert.matches_frontier_midpoint(&adj_mid));
    assert!(!adj_cert.matches_frontier_midpoint(adj_state.flux()));

    // 10. Subnormal fallback regression: smallest positive subnormal `5e-324` must not underflow
    // to 0 when constructing the final slab's committed midpoint center, so point-attachment
    // fallback yields zero residual and zero endpoint reconstruction mismatch.
    let sub_val = f64::from_bits(1);
    let sub_init = vec![[sub_val, 0.0, 0.0]];
    let mut sub_state =
        HallCtState::new(Arc::clone(&one_cell), sub_init.clone(), 0.0, 1e-13).expect("sub_state");
    let _ = sub_state
        .advance(
            dt_64,
            HallCtControl::default(),
            default_solver_limits(),
            &mut one_ws,
            &mut budget,
        )
        .expect("subnormal stationary step");
    assert_eq!(
        one_ws.midpoint_flux().expect("mid").expect("valid"),
        sub_init
    );
    let sub_fb = certify_midpoint_branch(
        LiveBranchStep {
            live_state: &sub_state,
            solved_midpoint: &bad_point_mid,
        },
        cfg_64,
        &mut one_ws,
        &mut budget,
    )
    .expect("subnormal fallback must preserve subnormal committed midpoint");
    assert!(sub_fb.attached_point().is_none());
    assert!(sub_fb.matches_certified_midpoint(&sub_init));
    assert_eq!(sub_fb.endpoint_mismatch_num(), 0);
    assert_eq!(sub_fb.physical_endpoint_l2_error(), 0.0);

    // 11. Near-unit contraction boundary: on the same 1x1x1 unit grid with k = 1, b0 = [1, 0, 0],
    // dt = 127 / 4096 gives Z_0 = 0.9921875 < 1.0 with zero residual. Both the slab and point
    // attachment must succeed instead of being rejected by a conservative 0.99 cutoff.
    let mut near_state =
        HallCtState::new(Arc::clone(&one_cell), one_init.clone(), 0.0, 1e-13).expect("near_state");
    let dt_near = 127.0 / 4096.0;
    let _ = near_state
        .advance(
            dt_near,
            HallCtControl::default(),
            default_solver_limits(),
            &mut one_ws,
            &mut budget,
        )
        .expect("near_unit step");
    let near_cfg = BranchCertifyConfig::strict_rational(
        NonZeroU64::new(127).expect("nz"),
        NonZeroU64::new(4096).expect("nz"),
        NonZeroU32::new(1).expect("nz"),
        default_solver_limits(),
    );
    let near_cert = certify_midpoint_branch(
        LiveBranchStep {
            live_state: &near_state,
            solved_midpoint: &one_init,
        },
        near_cfg,
        &mut one_ws,
        &mut budget,
    )
    .expect("Z_0 = 0.9921875 < 1 must certify both slab and attached point");
    assert!(near_cert.attached_point().is_some());
    assert_eq!(near_cert.endpoint_mismatch_num(), 0);
    assert_eq!(near_cert.physical_endpoint_l2_error(), 0.0);

    // 11. Final cancellation cutoff immediately before returning BranchCertification must fail
    // with Cancelled even after all work has been charged.
    let late_cancel = CancelToken::new();
    let mut late_budget = HallCtBudget::with_cancellation(10_000, late_cancel.clone());
    late_budget.charge(1).expect("charge");
    late_cancel.cancel();
    assert!(matches!(
        finalize_branch_certification(&late_budget, cert_one),
        Err(CertifyError::Solver(HallCtError::Cancelled))
    ));
    assert_eq!(late_budget.spent(), 1);
}

#[test]
fn resistive_coercivity_bounds_exact_hodge_jacobian_spectrum_and_threshold() {
    let gl = HallCtGridLimits { max_sites: 64 };
    // Use extents [3, 3, 2] so two active axes have length >= 3 and (I + S)(I - S^{-1}) != 0,
    // making both the Hall whistler term M_1 and the Hall shear term M_2 genuinely nonzero.
    let extents = [3, 3, 2];
    let spacing = [0.7, 1.1, 1.5];
    let sites = extents[0] * extents[1] * extents[2];
    let k_cells: Vec<f64> = (0..sites)
        .map(|s| {
            let sign = if s % 2 == 0 { 1.0 } else { -1.0 };
            sign * (0.12 + 0.03 * ((s % 5) as f64))
        })
        .collect();
    let eta = 0.8;
    let model = HallCtSpec {
        extents,
        spacing,
        hall_coefficient: k_cells.clone(),
        resistivity: eta,
    }
    .build(gl)
    .expect("model");
    let pure_hall_model = HallCtSpec {
        extents,
        spacing,
        hall_coefficient: k_cells.clone(),
        resistivity: 0.0,
    }
    .build(gl)
    .expect("pure hall model");

    // Non-uniform divergence-free midpoint flux built from an edge vector potential with
    // multi-harmonic spatial variation along the length-3 axes.
    let pot: Vec<[f64; 3]> = (0..sites)
        .map(|s| {
            let [x, y, z] = model.coordinates(s).expect("coords");
            let px = TAU * (x as f64) / (extents[0] as f64);
            let py = TAU * (y as f64) / (extents[1] as f64);
            let pz = TAU * (z as f64) / (extents[2] as f64);
            [
                0.35 * py.sin() + 0.20 * (px + py).cos(),
                0.30 * px.cos() - 0.15 * (py + pz).sin(),
                0.40 * px.sin() * py.cos() + 0.18 * pz.cos(),
            ]
        })
        .collect();
    let mid = model
        .flux_from_potential(&pot, [0.4, -0.3, 0.6])
        .expect("div-free flux");
    let dt = 0.25;

    // Independently calculate L = (1/4) max_q (|k_q| / V^2 * ||diag(h) (T_+ C^*(H_2 mid))[q]||_2)
    // directly from raw coordinates without calling `operator::*`.
    let idx = |x: usize, y: usize, z: usize| -> usize {
        (x % extents[0]) + extents[0] * ((y % extents[1]) + extents[1] * (z % extents[2]))
    };
    let shift = |s: usize, axis: usize, delta: isize| -> usize {
        let [x, y, z] = model.coordinates(s).expect("coords");
        let c = [x, y, z];
        let mut next = c;
        let len = extents[axis] as isize;
        next[axis] = (c[axis] as isize + delta).rem_euclid(len) as usize;
        idx(next[0], next[1], next[2])
    };
    let v = spacing[0] * spacing[1] * spacing[2];
    let mut j_raw_indep = vec![[0.0_f64; 3]; sites];
    for (s, j_row) in j_raw_indep.iter_mut().enumerate() {
        for (a, slot) in j_row.iter_mut().enumerate() {
            let b = (a + 1) % 3;
            let c = (a + 2) % 3;
            let sm_b = shift(s, b, -1);
            let sm_c = shift(s, c, -1);
            let hb2 = spacing[b] * spacing[b];
            let hc2 = spacing[c] * spacing[c];
            *slot = hc2 * (mid[s][c] - mid[sm_b][c]) - hb2 * (mid[s][b] - mid[sm_c][b]);
        }
    }
    let mut expected_shear_bound = 0.0_f64;
    for (s, &k_q) in k_cells.iter().enumerate() {
        let mut norm_sq = 0.0_f64;
        for a in 0..3 {
            let b = (a + 1) % 3;
            let c = (a + 2) % 3;
            let s_b = shift(s, b, 1);
            let s_c = shift(s, c, 1);
            let s_bc = shift(s_b, c, 1);
            let t_plus = j_raw_indep[s][a]
                + j_raw_indep[s_b][a]
                + j_raw_indep[s_c][a]
                + j_raw_indep[s_bc][a];
            let scaled = spacing[a] * t_plus;
            norm_sq += scaled * scaled;
        }
        let l_q = 0.25 * k_q.abs() * norm_sq.sqrt() / (v * v);
        expected_shear_bound = expected_shear_bound.max(l_q);
    }
    assert!(
        expected_shear_bound > 0.05,
        "anisotropic [3,3,2] fixture must have substantial nonzero Hall shear, got {expected_shear_bound}"
    );

    let cert = certify_resistive_midpoint_coercivity(&model, &mid, dt)
        .expect("resistive coercivity certificate");
    assert!(
        cert.shear_bound >= expected_shear_bound,
        "certified shear bound {} must majorize independent L = {expected_shear_bound}",
        cert.shear_bound
    );
    assert!(
        cert.shear_bound <= expected_shear_bound * (1.0 + 1e-11),
        "certified shear bound {} should closely match independent L = {expected_shear_bound}",
        cert.shear_bound
    );
    assert!(cert.coercivity_deficit > 0.0 && cert.coercivity_deficit < 1.0);
    assert!(cert.coercivity_margin > 0.0 && cert.coercivity_margin < 1.0);
    assert!(cert.hodge_inverse_bound >= 1.0 / cert.coercivity_margin);
    assert!(cert.euclidean_inverse_bound >= (1.5 / 0.7) / cert.coercivity_margin);

    // Construct the exact 54x54 finite-difference Jacobian J = dF(mid) for both the resistive
    // Hall model and the pure-Hall model (isolating the Hall Jacobian J_hall = dF_hall - I).
    let n = 3 * sites;
    let eps = 1e-6_f64;
    let d2 = [
        spacing[0] / v.sqrt(),
        spacing[1] / v.sqrt(),
        spacing[2] / v.sqrt(),
    ];
    let mut jac = vec![vec![0.0_f64; n]; n];
    let mut jac_hall = vec![vec![0.0_f64; n]; n];
    let mut m_plus = mid.clone();
    let mut m_minus = mid.clone();
    for col in 0..n {
        let (s, a) = (col / 3, col % 3);
        let orig = mid[s][a];
        m_plus[s][a] = orig + eps;
        m_minus[s][a] = orig - eps;
        let fp = eval_midpoint_residual(&model, &mid, &m_plus, dt);
        let fm = eval_midpoint_residual(&model, &mid, &m_minus, dt);
        let hp = eval_midpoint_residual(&pure_hall_model, &mid, &m_plus, dt);
        let hm = eval_midpoint_residual(&pure_hall_model, &mid, &m_minus, dt);
        m_plus[s][a] = orig;
        m_minus[s][a] = orig;
        for row in 0..n {
            let (rs, ra) = (row / 3, row % 3);
            jac[row][col] = (fp[rs][ra] - fm[rs][ra]) / (2.0 * eps);
            let h_deriv = (hp[rs][ra] - hm[rs][ra]) / (2.0 * eps);
            jac_hall[row][col] = h_deriv - if row == col { 1.0 } else { 0.0 };
        }
    }

    let mut a_mat = vec![vec![0.0_f64; n]; n];
    let mut a_hall = vec![vec![0.0_f64; n]; n];
    let mut max_hall_entry = 0.0_f64;
    for r in 0..n {
        for c in 0..n {
            a_mat[r][c] = d2[r % 3] * jac[r][c] / d2[c % 3];
            a_hall[r][c] = d2[r % 3] * jac_hall[r][c] / d2[c % 3];
            max_hall_entry = max_hall_entry.max(a_hall[r][c].abs());
        }
    }
    assert!(
        max_hall_entry > 1e-3,
        "Hall Jacobian must be genuinely nonzero on [3,3,2], got max |A_hall| = {max_hall_entry}"
    );

    let mut sym_a = vec![vec![0.0_f64; n]; n];
    let mut sym_hall = vec![vec![0.0_f64; n]; n];
    let mut ata = vec![vec![0.0_f64; n]; n];
    for r in 0..n {
        for c in 0..n {
            sym_a[r][c] = 0.5 * (a_mat[r][c] + a_mat[c][r]);
            sym_hall[r][c] = 0.5 * (a_hall[r][c] + a_hall[c][r]);
            ata[r][c] = a_mat.iter().map(|row| row[r] * row[c]).sum();
        }
    }
    // Because M_1 is strictly skew-symmetric in the Hodge metric, nonzero eigenvalues of
    // Sym(A_hall) prove that the Hall shear term M_2 is genuinely active and destabilizing.
    let min_hall_shear_eig = symmetric_eigenvalues(sym_hall)
        .into_iter()
        .fold(f64::INFINITY, f64::min);
    assert!(
        min_hall_shear_eig < -1e-4,
        "Hall shear symmetric part Sym(A_hall) must have a strictly negative eigenvalue, got {min_hall_shear_eig}"
    );
    let min_sym_eig = symmetric_eigenvalues(sym_a)
        .into_iter()
        .fold(f64::INFINITY, f64::min);
    let min_sigma = symmetric_eigenvalues(ata)
        .into_iter()
        .fold(f64::INFINITY, f64::min)
        .sqrt();
    assert!(
        min_sym_eig + 1e-8 >= cert.coercivity_margin,
        "min eig(Sym(A)) = {min_sym_eig} fell below certified margin {}",
        cert.coercivity_margin
    );
    assert!(
        min_sigma + 1e-8 >= cert.coercivity_margin,
        "sigma_min(A) = {min_sigma} fell below certified margin {}",
        cert.coercivity_margin
    );
    assert!(1.0 / min_sigma <= cert.hodge_inverse_bound + 1e-8);

    // Threshold refusal: pushing dt past 8 * eta / L^2 triggers CoercivityBoundFailed.
    let dt_fail = 1.05 * (8.0 * eta) / (cert.shear_bound * cert.shear_bound);
    let err = certify_resistive_midpoint_coercivity(&model, &mid, dt_fail)
        .expect_err("oversized dt must fail coercivity");
    assert!(matches!(
        err,
        CertifyError::CoercivityBoundFailed {
            coercivity_deficit,
            ..
        } if coercivity_deficit >= 1.0
    ));

    // Spatially uniform guide field has zero current -> zero Hall shear even at huge dt.
    let uniform_mid = vec![[12.0, -7.0, 25.0]; sites];
    let uniform_cert = certify_resistive_midpoint_coercivity(&model, &uniform_mid, 1e6)
        .expect("uniform field unconditionally coercive");
    assert_eq!(uniform_cert.shear_bound, 0.0);
    assert_eq!(uniform_cert.coercivity_deficit, 0.0);
    assert_eq!(uniform_cert.coercivity_margin, 1.0);
    assert_eq!(uniform_cert.hodge_inverse_bound, 1.0);

    // Purely resistive (k == 0) certifies margin == 1.0 with anisotropic Euclidean bound.
    let res_only = build_model(extents, spacing, 0.0, eta);
    let res_cert = certify_resistive_midpoint_coercivity(&res_only, &mid, 1e6)
        .expect("purely resistive coercive");
    assert_eq!(res_cert.shear_bound, 0.0);
    assert_eq!(res_cert.coercivity_margin, 1.0);
    assert!(res_cert.euclidean_inverse_bound >= 1.5 / 0.7);
}

#[test]
fn live_and_standalone_exact_integer_midpoint_certification_and_origin_chaining() {
    // 1. Standalone replay helper matches Tier-1 verify_midpoint bit-for-bit.
    let grid = Grid::new(
        [1, 1, 6],
        [
            NonZeroU8::new(1).expect("nz"),
            NonZeroU8::new(1).expect("nz"),
            NonZeroU8::new(1).expect("nz"),
        ],
        4096,
    )
    .expect("grid");
    let guide = [0_i16, 0, 1];
    let coeff = [1_i16, 1, 2, 2, 1, 1];
    let x = [1_i16, -1, 0, 0, 0, 0];
    let ay = [0_i16, -1, 0, 0, 0, 0];
    let ex_quarters = [0_i16, -2, 1, 2, 0, 1];
    let ez_eighths = [1_i16, -1, 2, 0, 0, -1];
    let step_curl = |site: usize| ex_quarters[(site + 1) % 6] - ex_quarters[site];
    let before_flux: [[i16; 3]; 6] = array::from_fn(|s| [x[s], step_curl(s), 1]);
    let after_flux: [[i16; 3]; 6] = array::from_fn(|s| [x[s], -step_curl(s), 1]);
    let before_pot: [[i16; 3]; 6] = array::from_fn(|s| [ex_quarters[s], ay[s], 0]);
    let after_pot: [[i16; 3]; 6] = array::from_fn(|s| [-ex_quarters[s], ay[s], 0]);
    let dur = Duration::new(
        NonZeroU16::new(16).expect("nz"),
        NonZeroU16::new(2).expect("nz"),
    );

    let (ledger, emf_nums) = verify_exact_integer_midpoint(
        grid,
        guide,
        &coeff,
        dur,
        Checkpoint {
            flux: &before_flux,
            potential: &before_pot,
            history: GuideHistory::from_sixteenths(37),
        },
        Checkpoint {
            flux: &after_flux,
            potential: &after_pot,
            history: GuideHistory::from_sixteenths(21),
        },
    )
    .expect("standalone exact integer midpoint");
    assert_eq!(ledger.guide_exchange_eighths, 16);
    for site in 0..6 {
        assert_eq!(
            emf_nums[site],
            [
                512 * i128::from(ex_quarters[site]),
                0,
                256 * i128::from(ez_eighths[site]),
            ]
        );
    }

    // 2. Live origin-anchored 2-step chain bound to one HallCtState run identity.
    let gl = HallCtGridLimits { max_sites: 64 };
    let chain_model = HallCtSpec {
        extents: [1, 1, 4],
        spacing: [1.0, 1.0, 1.0],
        hall_coefficient: vec![0.0, 1.0, 0.0, -1.0],
        resistivity: 0.0,
    }
    .build(gl)
    .expect("chain model");
    // B_x = [-1, 0, 1, 0] + guide [1, 0, 1] gives constant nonzero E_x = 1024 and E_z = -1024
    // (curl E == 0), so HallCtState::advance solves each step exactly in 1 iteration.
    let chain_pot: [[i16; 3]; 4] = [[0, 0, 0], [0, 1, 0], [0, 1, 0], [0, 0, 0]];
    let chain_flux_i16: [[i16; 3]; 4] = [[0, 0, 1], [1, 0, 1], [2, 0, 1], [1, 0, 1]];
    let chain_flux_f64: Vec<[f64; 3]> = chain_flux_i16
        .iter()
        .map(|r| [f64::from(r[0]), f64::from(r[1]), f64::from(r[2])])
        .collect();
    let chain_dur = Duration::new(
        NonZeroU16::new(1).expect("nz"),
        NonZeroU16::new(1).expect("nz"),
    );
    let exact_limits = HallCtLimits {
        max_iterations: NonZeroU32::new(8).expect("nz"),
        faraday_residual: 0.0,
        divergence: 0.0,
        energy_balance: 0.0,
        relaxation: 1.0,
    };

    let mut live_state =
        HallCtState::new(Arc::clone(&chain_model), chain_flux_f64.clone(), 0.0, 0.0)
            .expect("live state");
    let mut live_ws = HallCtWorkspace::for_model(&chain_model).expect("live ws");
    let mut live_budget = HallCtBudget::new(100_000);

    // Unstepped state (step == 0, no committed duration) is rejected with UncommittedStep.
    assert!(matches!(
        certify_live_integer_midpoint(LiveIntegerMidpointStep {
            live_state: &live_state,
            duration: chain_dur,
            guide: [1, 0, 1],
            before_flux: &chain_flux_f64,
            before_potential: &chain_pot,
            after_potential: &chain_pot,
            history_anchor: IntegerHistoryAnchor::RunOrigin,
            after_history: GuideHistory::from_sixteenths(0),
        }),
        Err(CertifyError::UncommittedStep)
    ));

    // Commit step 1 on live_state and certify from RunOrigin.
    let before0 = live_state.flux().to_vec();
    let r0 = live_state
        .advance(
            1.0,
            HallCtControl::default(),
            exact_limits,
            &mut live_ws,
            &mut live_budget,
        )
        .expect("step 1");
    assert_eq!(r0.max_faraday_residual(), 0.0);
    let chain_step0 = certify_live_integer_midpoint(LiveIntegerMidpointStep {
        live_state: &live_state,
        duration: chain_dur,
        guide: [1, 0, 1],
        before_flux: &before0,
        before_potential: &chain_pot,
        after_potential: &chain_pot,
        history_anchor: IntegerHistoryAnchor::RunOrigin,
        after_history: GuideHistory::from_sixteenths(0),
    })
    .expect("origin-anchored step 1");
    assert_eq!(chain_step0.step_after(), 1);
    assert_eq!(
        chain_step0.after_history(),
        GuideHistory::from_sixteenths(0)
    );
    assert_eq!(chain_step0.coefficient(), &[0, 1, 0, -1]);
    assert_eq!(chain_step0.terminal_flux(), &chain_flux_i16);
    assert_eq!(chain_step0.terminal_potential(), &chain_pot);
    assert_eq!(
        chain_step0.emf_numerators(),
        &[
            [1024, 0, 0],
            [1024, 0, -2048],
            [1024, 0, 0],
            [1024, 0, -2048],
        ]
    );

    // Uncommitted clone (before advancing) fails with UncommittedStep; advancing the clone
    // to step 2 fails cross-branch predecessor grafting with HistoryOriginMismatch because Clone
    // mints a fresh run_id.
    let mut cloned_state = live_state.clone();
    assert!(matches!(
        certify_live_integer_midpoint(LiveIntegerMidpointStep {
            live_state: &cloned_state,
            duration: chain_dur,
            guide: [1, 0, 1],
            before_flux: &chain_flux_f64,
            before_potential: &chain_pot,
            after_potential: &chain_pot,
            history_anchor: IntegerHistoryAnchor::Predecessor(&chain_step0),
            after_history: GuideHistory::from_sixteenths(0),
        }),
        Err(CertifyError::UncommittedStep)
    ));
    let _ = cloned_state
        .advance(
            1.0,
            HallCtControl::default(),
            exact_limits,
            &mut live_ws,
            &mut live_budget,
        )
        .expect("cloned step 2");
    assert!(matches!(
        certify_live_integer_midpoint(LiveIntegerMidpointStep {
            live_state: &cloned_state,
            duration: chain_dur,
            guide: [1, 0, 1],
            before_flux: &chain_flux_f64,
            before_potential: &chain_pot,
            after_potential: &chain_pot,
            history_anchor: IntegerHistoryAnchor::Predecessor(&chain_step0),
            after_history: GuideHistory::from_sixteenths(0),
        }),
        Err(CertifyError::HistoryOriginMismatch)
    ));

    // A separate independent run at step 2 with identical fluxes also cannot graft onto chain_step0.
    let mut other_run =
        HallCtState::new(Arc::clone(&chain_model), chain_flux_f64.clone(), 0.0, 0.0)
            .expect("other run");
    let _ = other_run
        .advance(
            2.0,
            HallCtControl::default(),
            exact_limits,
            &mut live_ws,
            &mut live_budget,
        )
        .expect("other step 1");
    let _ = other_run
        .advance(
            1.0,
            HallCtControl::default(),
            exact_limits,
            &mut live_ws,
            &mut live_budget,
        )
        .expect("other step 2");
    assert!(matches!(
        certify_live_integer_midpoint(LiveIntegerMidpointStep {
            live_state: &other_run,
            duration: chain_dur,
            guide: [1, 0, 1],
            before_flux: &chain_flux_f64,
            before_potential: &chain_pot,
            after_potential: &chain_pot,
            history_anchor: IntegerHistoryAnchor::Predecessor(&chain_step0),
            after_history: GuideHistory::from_sixteenths(0),
        }),
        Err(CertifyError::HistoryOriginMismatch)
    ));

    // Commit step 2 on the original live_state and chain onto chain_step0.
    let before1 = live_state.flux().to_vec();
    let _ = live_state
        .advance(
            1.0,
            HallCtControl::default(),
            exact_limits,
            &mut live_ws,
            &mut live_budget,
        )
        .expect("step 2");
    // RunOrigin rejected at step 2.
    assert!(matches!(
        certify_live_integer_midpoint(LiveIntegerMidpointStep {
            live_state: &live_state,
            duration: chain_dur,
            guide: [1, 0, 1],
            before_flux: &before1,
            before_potential: &chain_pot,
            after_potential: &chain_pot,
            history_anchor: IntegerHistoryAnchor::RunOrigin,
            after_history: GuideHistory::from_sixteenths(0),
        }),
        Err(CertifyError::HistoryOriginMismatch)
    ));
    // Valid predecessor chain succeeds on the same run_id.
    let chain_step1 = certify_live_integer_midpoint(LiveIntegerMidpointStep {
        live_state: &live_state,
        duration: chain_dur,
        guide: [1, 0, 1],
        before_flux: &before1,
        before_potential: &chain_pot,
        after_potential: &chain_pot,
        history_anchor: IntegerHistoryAnchor::Predecessor(&chain_step0),
        after_history: GuideHistory::from_sixteenths(0),
    })
    .expect("chained step 2");
    assert_eq!(chain_step1.step_after(), 2);

    // Wrong declared duration vs live_state's committed dt = 1.0 fails TimestepMismatch.
    let wrong_dur = Duration::new(
        NonZeroU16::new(2).expect("nz"),
        NonZeroU16::new(1).expect("nz"),
    );
    assert!(matches!(
        certify_live_integer_midpoint(LiveIntegerMidpointStep {
            live_state: &live_state,
            duration: wrong_dur,
            guide: [1, 0, 1],
            before_flux: &before1,
            before_potential: &chain_pot,
            after_potential: &chain_pot,
            history_anchor: IntegerHistoryAnchor::Predecessor(&chain_step0),
            after_history: GuideHistory::from_sixteenths(0),
        }),
        Err(CertifyError::TimestepMismatch)
    ));

    // Forced live step (nonzero constant external_emf -> curl == 0) is rejected as NonzeroExternalEmf.
    let mut forced_state =
        HallCtState::new(Arc::clone(&chain_model), chain_flux_f64.clone(), 0.0, 0.0)
            .expect("forced state");
    let const_ext = vec![[1.0, 0.0, 0.0]; chain_model.site_count()];
    let _ = forced_state
        .advance(
            1.0,
            HallCtControl {
                external_emf: Some(&const_ext),
            },
            exact_limits,
            &mut live_ws,
            &mut live_budget,
        )
        .expect("forced step");
    assert!(matches!(
        certify_live_integer_midpoint(LiveIntegerMidpointStep {
            live_state: &forced_state,
            duration: chain_dur,
            guide: [1, 0, 1],
            before_flux: &chain_flux_f64,
            before_potential: &chain_pot,
            after_potential: &chain_pot,
            history_anchor: IntegerHistoryAnchor::RunOrigin,
            after_history: GuideHistory::from_sixteenths(0),
        }),
        Err(CertifyError::NonzeroExternalEmf)
    ));

    // Regression (P1): Stationary live commit starting at 6-cell `after_flux` with loose
    // Faraday tolerance cannot forge a transition from distinct `before_flux`.
    let strip_model = HallCtSpec {
        extents: [1, 1, 6],
        spacing: [1.0, 1.0, 1.0],
        hall_coefficient: coeff.iter().map(|&c| f64::from(c)).collect(),
        resistivity: 0.0,
    }
    .build(gl)
    .expect("strip model");
    let before_f64: Vec<[f64; 3]> = before_flux
        .iter()
        .map(|r| [f64::from(r[0]), f64::from(r[1]), f64::from(r[2])])
        .collect();
    let after_f64: Vec<[f64; 3]> = after_flux
        .iter()
        .map(|r| [f64::from(r[0]), f64::from(r[1]), f64::from(r[2])])
        .collect();
    assert_ne!(before_f64, after_f64);

    // Genuine nonstationary live integer midpoint step: scaling `x` and `ay` by 128 while
    // dividing `dt` by 128 (`dt = 8 / 128 = 1 / 16`) preserves `b_y` transitions exactly while
    // shrinking the linearized Hall spectral radius by 128x into the strict contraction regime.
    let ns_before_i16: [[i16; 3]; 6] = array::from_fn(|s| [128 * x[s], step_curl(s), 1]);
    let ns_after_i16: [[i16; 3]; 6] = array::from_fn(|s| [128 * x[s], -step_curl(s), 1]);
    let ns_before_pot: [[i16; 3]; 6] = array::from_fn(|s| [ex_quarters[s], 128 * ay[s], 0]);
    let ns_after_pot: [[i16; 3]; 6] = array::from_fn(|s| [-ex_quarters[s], 128 * ay[s], 0]);
    let ns_before_f64: Vec<[f64; 3]> = ns_before_i16
        .iter()
        .map(|r| [f64::from(r[0]), f64::from(r[1]), f64::from(r[2])])
        .collect();
    let ns_after_f64: Vec<[f64; 3]> = ns_after_i16
        .iter()
        .map(|r| [f64::from(r[0]), f64::from(r[1]), f64::from(r[2])])
        .collect();
    assert_ne!(ns_before_f64, ns_after_f64);
    let ns_dur = Duration::new(
        NonZeroU16::new(1).expect("nz"),
        NonZeroU16::new(16).expect("nz"),
    );
    let ns_after_history = GuideHistory::from_sixteenths(-16 * 128);

    let mut nonstat_state =
        HallCtState::new(Arc::clone(&strip_model), ns_before_f64.clone(), 0.0, 0.0)
            .expect("nonstat state");
    let mut strip_ws = HallCtWorkspace::for_model(&strip_model).expect("strip ws");
    let nonstat_limits = HallCtLimits {
        max_iterations: NonZeroU32::new(64).expect("nz"),
        faraday_residual: 0.0,
        divergence: 0.0,
        energy_balance: 0.0,
        relaxation: 1.0,
    };
    let nonstat_receipt = nonstat_state
        .advance(
            1.0 / 16.0,
            HallCtControl::default(),
            nonstat_limits,
            &mut strip_ws,
            &mut live_budget,
        )
        .expect("nonstationary 6-cell exact step");
    assert_eq!(nonstat_receipt.max_faraday_residual(), 0.0);
    assert_eq!(nonstat_state.flux(), ns_after_f64.as_slice());
    let nonstat_cert = certify_live_integer_midpoint(LiveIntegerMidpointStep {
        live_state: &nonstat_state,
        duration: ns_dur,
        guide,
        before_flux: &ns_before_f64,
        before_potential: &ns_before_pot,
        after_potential: &ns_after_pot,
        history_anchor: IntegerHistoryAnchor::RunOrigin,
        after_history: ns_after_history,
    })
    .expect("nonstationary live integer midpoint certifies from RunOrigin");
    assert_eq!(nonstat_cert.step_after(), 1);
    assert_eq!(nonstat_cert.terminal_flux(), &ns_after_i16);
    assert_eq!(nonstat_cert.after_history(), ns_after_history);
    // Passing `ns_after_f64` as `before_flux` on the nonstationary commit is rejected.
    assert!(matches!(
        certify_live_integer_midpoint(LiveIntegerMidpointStep {
            live_state: &nonstat_state,
            duration: ns_dur,
            guide,
            before_flux: &ns_after_f64,
            before_potential: &ns_before_pot,
            after_potential: &ns_after_pot,
            history_anchor: IntegerHistoryAnchor::RunOrigin,
            after_history: ns_after_history,
        }),
        Err(CertifyError::HistoryOriginMismatch)
    ));

    let mut loose_state =
        HallCtState::new(Arc::clone(&strip_model), after_f64.clone(), 0.0, 0.0).expect("loose");
    let mut loose_ws = strip_ws;
    let loose_limits = HallCtLimits {
        max_iterations: NonZeroU32::new(4).expect("nz"),
        faraday_residual: 32.0,
        divergence: 0.0,
        energy_balance: 1.0,
        relaxation: 1.0,
    };
    let _ = loose_state
        .advance(
            8.0,
            HallCtControl::default(),
            loose_limits,
            &mut loose_ws,
            &mut live_budget,
        )
        .expect("loose stationary commit");
    assert_eq!(loose_state.flux(), after_f64.as_slice());
    assert!(matches!(
        certify_live_integer_midpoint(LiveIntegerMidpointStep {
            live_state: &loose_state,
            duration: dur,
            guide,
            before_flux: &before_f64,
            before_potential: &before_pot,
            after_potential: &after_pot,
            history_anchor: IntegerHistoryAnchor::RunOrigin,
            after_history: GuideHistory::from_sixteenths(-16),
        }),
        Err(CertifyError::HistoryOriginMismatch)
    ));

    // Fractional spacing or fractional before_flux is rejected with ExactCorrespondence.
    let frac_model = build_model([1, 1, 4], [1.5, 1.0, 1.0], 0.0, 0.0);
    let mut frac_state =
        HallCtState::new(Arc::clone(&frac_model), chain_flux_f64.clone(), 0.0, 0.0)
            .expect("frac state");
    let mut frac_ws = HallCtWorkspace::for_model(&frac_model).expect("frac ws");
    let _ = frac_state
        .advance(
            1.0,
            HallCtControl::default(),
            exact_limits,
            &mut frac_ws,
            &mut live_budget,
        )
        .expect("frac step");
    assert!(matches!(
        certify_live_integer_midpoint(LiveIntegerMidpointStep {
            live_state: &frac_state,
            duration: chain_dur,
            guide: [1, 0, 1],
            before_flux: &chain_flux_f64,
            before_potential: &chain_pot,
            after_potential: &chain_pot,
            history_anchor: IntegerHistoryAnchor::RunOrigin,
            after_history: GuideHistory::from_sixteenths(0),
        }),
        Err(CertifyError::ExactCorrespondence)
    ));
    let frac_flux = vec![[0.25, 0.0, 1.0]; 4];
    let mut frac_flux_state =
        HallCtState::new(Arc::clone(&chain_model), frac_flux.clone(), 0.0, 0.0)
            .expect("frac flux state");
    let _ = frac_flux_state
        .advance(
            1.0,
            HallCtControl::default(),
            exact_limits,
            &mut live_ws,
            &mut live_budget,
        )
        .expect("frac flux step");
    assert!(matches!(
        certify_live_integer_midpoint(LiveIntegerMidpointStep {
            live_state: &frac_flux_state,
            duration: chain_dur,
            guide: [0, 0, 1],
            before_flux: &frac_flux,
            before_potential: &chain_pot,
            after_potential: &chain_pot,
            history_anchor: IntegerHistoryAnchor::RunOrigin,
            after_history: GuideHistory::from_sixteenths(0),
        }),
        Err(CertifyError::ExactCorrespondence)
    ));

    // Mismatched coefficient length on standalone helper returns Helicity(CountMismatch).
    let err = compute_exact_hall_emf_numerators(grid, &coeff[..5], &before_flux, &after_flux)
        .expect_err("short coeff");
    assert!(matches!(
        err,
        CertifyError::Helicity(
            crate::signed_current_replay::native_ct::helicity::Error::CountMismatch {
                input: Input::Coefficient,
                expected: 6,
                actual: 5,
            }
        )
    ));
}

#[test]
fn certify_rejection_paths_cancellation_budget_and_outward_quantization_invariants() {
    let pure = build_model([2, 2, 2], [1.0, 1.0, 1.0], 0.5, 0.0);
    let res = build_model([2, 2, 2], [1.0, 1.0, 1.0], 0.5, 0.2);
    let init = whistler_flux(&pure, 0.3, 0.1, 1);
    let mut ws = HallCtWorkspace::for_model(&pure).expect("ws");
    let mut budget = HallCtBudget::new(200_000);
    let dt = 1.0 / 128.0;
    let cfg = BranchCertifyConfig::strict_rational(
        NonZeroU64::new(1).expect("nz"),
        NonZeroU64::new(128).expect("nz"),
        NonZeroU32::new(1).expect("nz"),
        default_solver_limits(),
    );

    // Advance a genuine unforced pure-Hall state.
    let mut pure_state =
        HallCtState::new(Arc::clone(&pure), init.clone(), 0.0, 1e-13).expect("pure state");
    let prepared = pure_state
        .prepare(
            dt,
            HallCtControl::default(),
            default_solver_limits(),
            &mut ws,
            &mut budget,
        )
        .expect("pure prepare");
    let _ = prepared.commit();
    let pure_mid = ws.midpoint_flux().expect("mid").expect("valid");
    let base_step = LiveBranchStep {
        live_state: &pure_state,
        solved_midpoint: &pure_mid,
    };

    // Uncommitted fresh state and cloned state (which clears committed step metadata)
    // must both be rejected with UncommittedStep.
    let fresh_state =
        HallCtState::new(Arc::clone(&pure), init.clone(), 0.0, 1e-13).expect("fresh state");
    assert!(matches!(
        certify_midpoint_branch(
            LiveBranchStep {
                live_state: &fresh_state,
                solved_midpoint: &pure_mid,
            },
            cfg,
            &mut ws,
            &mut budget,
        ),
        Err(CertifyError::UncommittedStep)
    ));
    let cloned_state = pure_state.clone();
    assert!(matches!(
        certify_midpoint_branch(
            LiveBranchStep {
                live_state: &cloned_state,
                solved_midpoint: &pure_mid,
            },
            cfg,
            &mut ws,
            &mut budget,
        ),
        Err(CertifyError::UncommittedStep)
    ));

    // Pre-cancelled flag rejected on entry with zero charged credits.
    let cancel = CancelToken::new();
    cancel.cancel();
    let mut cancelled_budget = HallCtBudget::with_cancellation(100_000, cancel);
    assert!(matches!(
        certify_midpoint_branch(base_step, cfg, &mut ws, &mut cancelled_budget),
        Err(CertifyError::Solver(HallCtError::Cancelled))
    ));
    assert_eq!(cancelled_budget.spent(), 0);

    // Zero-credit budget rejected before scanning solved_midpoint elements (even with NaN).
    let mut nan_probe = pure_mid.clone();
    nan_probe[0][0] = f64::NAN;
    let mut zero_budget = HallCtBudget::new(0);
    assert!(matches!(
        certify_midpoint_branch(
            LiveBranchStep {
                live_state: &pure_state,
                solved_midpoint: &nan_probe,
            },
            cfg,
            &mut ws,
            &mut zero_budget
        ),
        Err(CertifyError::Solver(HallCtError::BudgetExhausted { .. }))
    ));

    // Nonzero curl-free constant external EMF committed on a live state produces identical fluxes
    // to an unforced step, yet live_state provenance still rejects pure-Hall certification!
    let nonzero_ext = vec![[1.0, 0.0, 0.0]; pure.site_count()];
    let mut forced_state =
        HallCtState::new(Arc::clone(&pure), init.clone(), 0.0, 1e-13).expect("forced state");
    let forced_prep = forced_state
        .prepare(
            dt,
            HallCtControl {
                external_emf: Some(&nonzero_ext),
            },
            default_solver_limits(),
            &mut ws,
            &mut budget,
        )
        .expect("forced prepare");
    let _ = forced_prep.commit();
    assert!(!forced_state.last_step_unforced());
    assert!(matches!(
        certify_midpoint_branch(
            LiveBranchStep {
                live_state: &forced_state,
                solved_midpoint: &pure_mid,
            },
            cfg,
            &mut ws,
            &mut budget,
        ),
        Err(CertifyError::NonzeroExternalEmf)
    ));

    // Nonzero resistivity rejected by pure-Hall branch certifier, and resistive states do not
    // allocate or retain a prior-flux buffer before or after committing.
    let mut res_state =
        HallCtState::new(Arc::clone(&res), init.clone(), 0.0, 1e-13).expect("res state");
    assert!(res_state.previous_flux().is_none());
    let res_prep = res_state
        .prepare(
            dt,
            HallCtControl::default(),
            default_solver_limits(),
            &mut ws,
            &mut budget,
        )
        .expect("res prepare");
    let _ = res_prep.commit();
    assert!(res_state.previous_flux().is_none());
    assert!(res_state.clone().previous_flux().is_none());
    assert!(matches!(
        certify_midpoint_branch(
            LiveBranchStep {
                live_state: &res_state,
                solved_midpoint: &pure_mid,
            },
            cfg,
            &mut ws,
            &mut budget,
        ),
        Err(CertifyError::NonzeroResistivity)
    ));
    // Zero resistivity rejected by resistive coercivity certifier.
    assert!(matches!(
        certify_resistive_midpoint_coercivity(&pure, &init, 0.1),
        Err(CertifyError::ZeroResistivity)
    ));
    // Non-positive or non-finite timestep rejected.
    for bad_dt in [0.0, -0.1, f64::NAN, f64::INFINITY] {
        assert!(matches!(
            certify_resistive_midpoint_coercivity(&res, &init, bad_dt),
            Err(CertifyError::InvalidTimestep)
        ));
    }
    // Wrong field shape rejected.
    assert!(matches!(
        certify_midpoint_branch(
            LiveBranchStep {
                live_state: &pure_state,
                solved_midpoint: &pure_mid[..4],
            },
            cfg,
            &mut ws,
            &mut budget
        ),
        Err(CertifyError::FieldShape {
            expected: 8,
            actual: 4
        })
    ));
    assert!(matches!(
        certify_resistive_midpoint_coercivity(&res, &init[..4], 0.1),
        Err(CertifyError::FieldShape {
            expected: 8,
            actual: 4
        })
    ));
    // NaN / Inf field entries rejected on solved_midpoint and coercivity input.
    let mut nan_field = pure_mid.clone();
    nan_field[3][1] = f64::NAN;
    assert!(matches!(
        certify_midpoint_branch(
            LiveBranchStep {
                live_state: &pure_state,
                solved_midpoint: &nan_field,
            },
            cfg,
            &mut ws,
            &mut budget
        ),
        Err(CertifyError::NonFiniteField)
    ));
    assert!(matches!(
        certify_resistive_midpoint_coercivity(&res, &nan_field, 0.1),
        Err(CertifyError::NonFiniteField)
    ));
    // Oversized step fails sufficient contraction bound.
    let loose_limits = HallCtLimits {
        max_iterations: NonZeroU32::new(4).expect("nz"),
        faraday_residual: 1e6,
        divergence: 1e6,
        energy_balance: 1e6,
        relaxation: 1.0,
    };
    let mut big_state =
        HallCtState::new(Arc::clone(&pure), init.clone(), 0.0, 1e-13).expect("big state");
    let big_prep = big_state
        .prepare(
            100.0,
            HallCtControl::default(),
            loose_limits,
            &mut ws,
            &mut budget,
        )
        .expect("big prepare");
    let _ = big_prep.commit();
    let big_cfg = BranchCertifyConfig::strict_rational(
        NonZeroU64::new(100).expect("nz"),
        NonZeroU64::new(1).expect("nz"),
        NonZeroU32::new(1).expect("nz"),
        default_solver_limits(),
    );
    assert!(matches!(
        certify_midpoint_branch(
            LiveBranchStep {
                live_state: &big_state,
                solved_midpoint: &pure_mid,
            },
            big_cfg,
            &mut ws,
            &mut budget
        ),
        Err(CertifyError::ContractionBoundFailed { .. })
    ));
    // Overflowing step_den * slabs fails QuantizationOverflow.
    let mut ovf_state =
        HallCtState::new(Arc::clone(&pure), init.clone(), 0.0, 1e-13).expect("ovf state");
    let ovf_prep = ovf_state
        .prepare(
            2.0_f64.powi(-63),
            HallCtControl::default(),
            default_solver_limits(),
            &mut ws,
            &mut budget,
        )
        .expect("ovf prepare");
    let _ = ovf_prep.commit();
    let ovf_cfg = BranchCertifyConfig::strict_rational(
        NonZeroU64::new(1).expect("nz"),
        NonZeroU64::new(1_u64 << 63).expect("nz"),
        NonZeroU32::new(2).expect("nz"),
        default_solver_limits(),
    );
    assert!(matches!(
        certify_midpoint_branch(
            LiveBranchStep {
                live_state: &ovf_state,
                solved_midpoint: &pure_mid,
            },
            ovf_cfg,
            &mut ws,
            &mut budget
        ),
        Err(CertifyError::QuantizationOverflow)
    ));
    // Workspace geometry mismatch rejected upfront even when slabs == 1.
    let other_model = build_model([2, 2, 4], [1.0, 1.0, 1.0], 0.5, 0.0);
    let mut wrong_ws = HallCtWorkspace::for_model(&other_model).expect("other ws");
    assert!(matches!(
        certify_midpoint_branch(base_step, cfg, &mut wrong_ws, &mut budget),
        Err(CertifyError::Solver(HallCtError::ModelMismatch {
            expected: [2, 2, 2],
            actual: [2, 2, 4],
        }))
    ));
    // Heavily corrupted midpoint falls back cleanly to the already-verified final slab
    // (paired with the slab's own center) instead of discarding a certified slab.
    let mut bad_mid = pure_mid.clone();
    bad_mid[0][0] += 5.0;
    let fallback_cert = certify_midpoint_branch(
        LiveBranchStep {
            live_state: &pure_state,
            solved_midpoint: &bad_mid,
        },
        cfg,
        &mut ws,
        &mut budget,
    )
    .expect("corrupted midpoint should fall back to final slab");
    assert!(fallback_cert.attached_point().is_none());
    assert_eq!(
        fallback_cert.midpoint_center(),
        fallback_cert.frontier_center()
    );
    assert!(fallback_cert.matches_certified_midpoint(&init));
    assert!(!fallback_cert.matches_certified_midpoint(&bad_mid));
    assert_eq!(
        fallback_cert.base_endpoint_error_num(),
        fallback_cert.final_slab().endpoint_physical_error
    );

    // Exact binary64-to-rational equality and overflow invariants (including 2^64 + 4096).
    let over_u64 = 2.0_f64.powi(64) + 4096.0;
    assert!(matches!(
        BranchCertifyConfig::from_exact_f64(
            over_u64,
            NonZeroU32::new(1).expect("nz"),
            default_solver_limits()
        ),
        Err(CertifyError::TimestepMismatch)
    ));
    assert!(!exact_f64_equals_ratio(over_u64, 4096, 1));
    assert!(!exact_f64_equals_ratio(2.0_f64.powi(-65), 1_u64 << 63, 1));
    assert!(exact_f64_equals_ratio(1.0 / 128.0, 1, 128));
    assert!(exact_f64_equals_ratio(0.375, 3, 8));
    assert!(exact_f64_equals_ratio(0.375, 9, 24));
    assert!(!exact_f64_equals_ratio(0.01_f64, 1, 100));
    assert!(!exact_f64_equals_ratio(0.1_f64, 1, 10));

    // Exact outward-rounding helper invariants.
    let p_max = u64_to_scaled_pair(u64::MAX);
    assert_eq!(p_max.err, ScaledVal::ZERO);
    let up_max = u64_to_scaled_up(u64::MAX);
    let dn_max = u64_to_scaled_down(u64::MAX);
    assert!(up_max.to_f64() >= dn_max.to_f64());
    let edge_n = (1_u64 << 54) - 1;
    assert!((u64_to_scaled_down(edge_n).to_f64() as u128) <= u128::from(edge_n));
    assert!((u64_to_scaled_up(edge_n).to_f64() as u128) >= u128::from(edge_n));
    assert_eq!(ceil_scaled_u128(ScaledVal::new(1.0, -200), 1).unwrap(), 1);
    assert_eq!(ceil_scaled_u128(ScaledVal::new(1.5, 1), 1).unwrap(), 3);
    assert_eq!(
        ceil_scaled_u128(ScaledVal::new(1.0, 64), u64::MAX).unwrap(),
        (1_u128 << 64) * u128::from(u64::MAX)
    );
    assert!(matches!(
        ceil_scaled_u128(
            ScaledVal::new(1.0, 64).mul_abs_up(ScaledVal::new(1.0, 64)),
            1
        ),
        Err(CertifyError::QuantizationOverflow)
    ));
    assert_eq!(
        ceil_scaled_u64(ScaledVal::new(1.0, 63), 1).unwrap(),
        1_u64 << 63
    );
    assert!(matches!(
        ceil_scaled_u64(ScaledVal::new(1.0, 64), 1),
        Err(CertifyError::QuantizationOverflow)
    ));
    assert!(u128_to_scaled_up(u128::MAX).to_f64() >= u128::MAX as f64);
    let tiny = 2.0_f64.powi(-54);
    assert!(one_minus_down(tiny).unwrap() < 1.0);
    assert!(one_minus_down(1.0_f64.next_down()).unwrap() > 0.0);
    assert_eq!(one_minus_down(0.0).unwrap(), 1.0);
    let r = sqrt_scaled_up(ScaledVal::new(1.5, 200)).unwrap();
    assert!(r >= (1.5_f64).sqrt() * 2.0_f64.powi(100));
    let r_neg_odd = sqrt_scaled_up(ScaledVal::new(1.5, -1)).unwrap();
    assert!(r_neg_odd * r_neg_odd >= 0.75);
}

proptest::proptest! {
    #[test]
    fn square_charge_is_the_least_upper_integer(
        m in 0..(1_u64 << 53),
        lag in proptest::prop_oneof![0..40_u32, proptest::num::u32::ANY],
        sum in proptest::num::u128::ANY,
    ) {
        let square = u128::from(m).pow(2);
        let charge = if lag > 42 { u128::from(m != 0) }
            else { square.div_ceil(1_u128 << (42 + 2 * lag)) };
        proptest::prop_assert_eq!(super::square::add_square(sum, m, lag), sum.checked_add(charge));
    }
}

#[test]
fn square_boundary_and_overflow() {
    use super::square::add_square;
    let max = (1_u64 << 53) - 1;
    assert_eq!(add_square(0, max + 1, 0), None);
    assert_eq!(add_square(u128::MAX, 0, u32::MAX), Some(u128::MAX));
    assert_eq!(add_square(u128::MAX, 1, u32::MAX), None);
    assert_eq!(add_square(0, max, 31), Some(4));
    assert_eq!(add_square(0, max, 32), Some(1));
    assert_eq!(add_square(0, 1 << 52, 0), Some(1 << 62));
}

#[test]
fn steady_field_contraction_limit_policy_and_fallback_boundaries() {
    use crate::signed_current_replay::native_ct::helicity::branch::MarginPolicy;

    let one_cell = build_model([1, 1, 1], [1.0, 1.0, 1.0], 1.0, 0.0);
    let one_init = vec![[1.0, 0.0, 0.0]];
    let mut ws = HallCtWorkspace::for_model(&one_cell).expect("ws");
    let mut budget = HallCtBudget::new(10_000_000);

    // 1. Exact contraction ceiling z0 == 1.0 (dt = 1/32 on 1x1x1 unit grid with k = 1, |b| = 1)
    //    must fail closed with ContractionBoundFailed under both Strict and Closed policies.
    let mut at_limit_state =
        HallCtState::new(Arc::clone(&one_cell), one_init.clone(), 0.0, 1e-13).expect("state");
    let _ = at_limit_state
        .advance(
            1.0 / 32.0,
            HallCtControl::default(),
            default_solver_limits(),
            &mut ws,
            &mut budget,
        )
        .expect("advance at z0 == 1");
    for policy in [MarginPolicy::Strict, MarginPolicy::Closed] {
        let cfg = BranchCertifyConfig {
            policy,
            ..BranchCertifyConfig::strict_rational(
                NonZeroU64::new(1).expect("nz"),
                NonZeroU64::new(32).expect("nz"),
                NonZeroU32::new(1).expect("nz"),
                default_solver_limits(),
            )
        };
        assert!(matches!(
            certify_midpoint_branch(
                LiveBranchStep {
                    live_state: &at_limit_state,
                    solved_midpoint: &one_init,
                },
                cfg,
                &mut ws,
                &mut budget,
            ),
            Err(CertifyError::ContractionBoundFailed { slab: 0, bound }) if bound >= 1.0
        ));
    }

    // 2. Just below the contraction ceiling (dt = 1023/32768 -> z0 = 1023/1024 = 0.9990234375):
    //    both Strict and Closed policies certify and attach the exact steady midpoint.
    let mut near_state =
        HallCtState::new(Arc::clone(&one_cell), one_init.clone(), 0.0, 1e-13).expect("state");
    let _ = near_state
        .advance(
            1023.0 / 32768.0,
            HallCtControl::default(),
            default_solver_limits(),
            &mut ws,
            &mut budget,
        )
        .expect("advance near z0");
    for policy in [MarginPolicy::Strict, MarginPolicy::Closed] {
        let cfg = BranchCertifyConfig {
            policy,
            ..BranchCertifyConfig::strict_rational(
                NonZeroU64::new(1023).expect("nz"),
                NonZeroU64::new(32768).expect("nz"),
                NonZeroU32::new(1).expect("nz"),
                default_solver_limits(),
            )
        };
        let cert = certify_midpoint_branch(
            LiveBranchStep {
                live_state: &near_state,
                solved_midpoint: &one_init,
            },
            cfg,
            &mut ws,
            &mut budget,
        )
        .expect("z0 = 1023/1024 must certify steady field");
        assert!(cert.attached_point().is_some());
        assert_eq!(cert.endpoint_mismatch_num(), 0);
        assert_eq!(cert.physical_endpoint_l2_error(), 0.0);
    }

    // 3. Near the contraction limit, a slightly perturbed midpoint attaches with bounded endpoint
    //    mismatch, while a far-perturbed midpoint falls back cleanly to the verified final slab.
    let near_cfg = BranchCertifyConfig::strict_rational(
        NonZeroU64::new(1023).expect("nz"),
        NonZeroU64::new(32768).expect("nz"),
        NonZeroU32::new(1).expect("nz"),
        default_solver_limits(),
    );
    let tiny_pert = vec![[1.0 + 1e-8, 0.0, 0.0]];
    let cert_pert = certify_midpoint_branch(
        LiveBranchStep {
            live_state: &near_state,
            solved_midpoint: &tiny_pert,
        },
        near_cfg,
        &mut ws,
        &mut budget,
    )
    .expect("small perturbation attaches near contraction limit");
    assert!(cert_pert.attached_point().is_some());
    assert!(cert_pert.endpoint_mismatch_num() > 0);
    assert!(cert_pert.physical_endpoint_l2_error() >= 2e-8);

    let far_pert = vec![[3.0, 0.0, 0.0]];
    let cert_fb = certify_midpoint_branch(
        LiveBranchStep {
            live_state: &near_state,
            solved_midpoint: &far_pert,
        },
        near_cfg,
        &mut ws,
        &mut budget,
    )
    .expect("far perturbation near contraction limit must fall back to final slab");
    assert!(cert_fb.attached_point().is_none());
    assert_eq!(cert_fb.midpoint_center(), cert_fb.frontier_center());
    assert!(cert_fb.matches_certified_midpoint(&one_init));
    assert_eq!(cert_fb.endpoint_mismatch_num(), 0);

    // 4. Zero-Hall steady field certifies even at large dt = 100 under both policies.
    let zero_hall = build_model([1, 1, 1], [1.0, 1.0, 1.0], 0.0, 0.0);
    let mut zero_state =
        HallCtState::new(Arc::clone(&zero_hall), one_init.clone(), 0.0, 1e-13).expect("zero state");
    let _ = zero_state
        .advance(
            100.0,
            HallCtControl::default(),
            default_solver_limits(),
            &mut ws,
            &mut budget,
        )
        .expect("zero-hall advance");
    for policy in [MarginPolicy::Strict, MarginPolicy::Closed] {
        let cfg = BranchCertifyConfig {
            policy,
            ..BranchCertifyConfig::strict_rational(
                NonZeroU64::new(100).expect("nz"),
                NonZeroU64::new(1).expect("nz"),
                NonZeroU32::new(1).expect("nz"),
                default_solver_limits(),
            )
        };
        let cert = certify_midpoint_branch(
            LiveBranchStep {
                live_state: &zero_state,
                solved_midpoint: &one_init,
            },
            cfg,
            &mut ws,
            &mut budget,
        )
        .expect("zero-Hall steady field certifies at large dt");
        assert!(cert.attached_point().is_some());
        assert_eq!(cert.physical_endpoint_l2_error(), 0.0);
    }
}
