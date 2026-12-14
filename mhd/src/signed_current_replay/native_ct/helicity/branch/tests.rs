use std::num::{NonZeroU64, NonZeroU128};

use proptest::prelude::*;

use super::{
    BranchError as Be, FoldObstructionEvidence as Foe, PointAttachmentEvidence as Pae,
    QueryDisposition as Qd, *,
};

fn nz64(v: u64) -> NonZeroU64 {
    NonZeroU64::new(v).expect("nonzero u64")
}

fn nz128(v: u128) -> NonZeroU128 {
    NonZeroU128::new(v).expect("nonzero u128")
}

fn active_subject(id: u64) -> BranchSubject {
    BranchSubject {
        id: SubjectId(id),
        hall_coeff_sup: 2,
    }
}

fn mk_scale(step: u64, coord: u64, contr: u64, lift: u64) -> BranchScale {
    BranchScale {
        step_den: nz64(step),
        coord_den: nz64(coord),
        contraction_den: nz64(contr),
        lift_num: nz64(lift),
        lift_den: nz64(1),
    }
}

fn fold_scale() -> BranchScale {
    // 12 * x bounds ||U x||_2 since sqrt(116) < 12; coordinate unit 10^-9, step unit 10^-8.
    mk_scale(100_000_000, 1_000_000_000, 1_000_000, 12)
}

fn mk_work(
    subject: BranchSubject,
    scale: BranchScale,
    point_center: CenterId,
    work_center: i128,
    slope_bound: u128,
    quad_bound: u128,
) -> PointWorkEvidence {
    PointWorkEvidence {
        subject,
        scale,
        point_center,
        work_center,
        slope_bound,
        quad_bound,
    }
}

fn strict_anchor(decl: BranchSubject, scale: BranchScale, c: CenterId, r: u128) -> BranchVerifier {
    BranchVerifier::anchor(decl, scale, MarginPolicy::Strict, c, 0, nz128(r)).expect("anchor")
}

#[allow(clippy::too_many_arguments)]
fn next_slab(
    v: &BranchVerifier,
    end_tick: u64,
    end_center: CenterId,
    beta_num: u128,
    gamma_num: u64,
    radius_num: u128,
    endpoint_residual_num: u128,
    seam_center_gap_num: u128,
) -> SlabEvidence {
    SlabEvidence {
        subject: v.subject(),
        scale: v.scale(),
        start_tick: v.frontier_tick(),
        end_tick,
        prev_center: v.frontier_center(),
        end_center,
        beta_num,
        gamma_num,
        radius_num: nz128(radius_num),
        endpoint_residual_num,
        seam_center_gap_num,
    }
}

#[allow(clippy::too_many_arguments)]
fn mk_bridge(
    start: u64,
    beta: u128,
    gamma: u64,
    rad: u128,
    res: u128,
    slope: u128,
    gap: u128,
    num: u64,
    den: u64,
) -> FoldAttachment {
    FoldAttachment::MonotoneBridge {
        bridge_start_tick: start,
        bridge_beta_num: beta,
        bridge_gamma_num: gamma,
        bridge_radius_num: nz128(rad),
        frontier_bridge_residual_num: res,
        bridge_slope_lower_num: nz128(slope),
        fold_seam_center_gap_num: gap,
        fold_to_bridge_norm_num: nz64(num),
        fold_to_bridge_norm_den: nz64(den),
    }
}

#[test]
fn regular_prefix_and_fold_obstructs_step_two() {
    let decl = active_subject(0x5251_3434);
    let (s, scale, c0, c1, c2) = (decl.id, fold_scale(), CenterId(0), CenterId(1), CenterId(2));
    let rad0 = 2_000_000_000;
    let mut verifier = strict_anchor(decl, scale, c0, rad0);

    let r1 = verifier
        .push_slab(next_slab(&verifier, 100_000, c1, 100, 145_173, rad0, 8, 0))
        .unwrap();
    assert_eq!((r1.frontier_tick, r1.midpoint_coord_error), (100_000, 10));
    assert_eq!(r1.endpoint_physical_error, 240);
    let r2 = verifier
        .push_slab(next_slab(
            &verifier, 47_500_000, c2, 5_000, 160_068, 15_259, 4, 0,
        ))
        .unwrap();
    assert_eq!((r2.frontier_tick, r2.slab_count), (47_500_000, 2));
    assert_eq!(
        (r2.midpoint_coord_error, r2.endpoint_physical_error),
        (5, 120)
    );
    assert_eq!(
        verifier.query(200_000_000),
        Qd::Unresolved {
            frontier_tick: 47_500_000
        }
    );

    let fold_witness = Foe {
        subject: s,
        scale,
        seam_center: c2,
        attachment: mk_bridge(47_500_000, 6, 527_122, 1_000, 2, 8_434, 1, 1, 1),
        chart_beta_num: 1,
        chart_gamma_num: 1_340,
        left_endpoint_residual_num: 1,
        left_endpoint_lower_tick: 47_566_362,
        left_endpoint_upper_tick: 47_566_366,
        right_endpoint_lower_tick: 47_566_400,
        right_endpoint_upper_tick: 47_566_403,
        slope_scale: nz128(10_000_000_000),
        left_slope_lower_num: nz128(8_442),
        left_slope_upper_num: nz128(8_443),
        right_slope_neg_lower_num: nz128(7_283),
        right_slope_neg_upper_num: nz128(7_284),
        concavity_lower_num: nz128(2_594),
        chart_width_num: nz128(60_000_000_000),
        seam_center_gap_num: 5,
        full_state_seam_gap_num: 10,
        state_projection_num: nz64(1),
        state_projection_den: nz64(1),
        lipschitz_num: 1_200,
        lipschitz_den: nz64(1_000),
        target_radius_num: nz128(10_000),
    };
    let mut earlier = strict_anchor(decl, scale, c0, rad0);
    let s_e = next_slab(&earlier, 100_000, c2, 100, 145_173, rad0, 8, 0);
    earlier.push_slab(s_e).unwrap();
    let earlier_snap = earlier.clone();
    let e_disc = Be::FoldAttachmentTickMismatch {
        expected_frontier: 100_000,
        actual_start: 47_500_000,
        actual_end: 47_566_362,
    };
    assert_eq!(earlier.attach_fold(fold_witness), Err(e_disc));
    assert!(e_disc.to_string().contains("fold attachment"));
    assert_eq!(earlier, earlier_snap);

    let v_snap = verifier.clone();
    let mut bad = fold_witness;
    bad.attachment = mk_bridge(47_500_000, 6, 527_122, 1_000, 2, 8_444, 1, 1, 1);
    assert_eq!(verifier.attach_fold(bad), Err(Be::InvalidFoldBracket));
    bad.attachment = mk_bridge(47_500_000, 0, 0, 3, 0, 8_434, 0, 2, 1);
    (
        bad.chart_gamma_num,
        bad.left_endpoint_residual_num,
        bad.seam_center_gap_num,
    ) = (0, 2, 0);
    assert_eq!(verifier.attach_fold(bad), Err(Be::SeamGluingFailed));
    assert_eq!(verifier, v_snap);

    let f = verifier.attach_fold(fold_witness).expect("bridge + fold");
    assert_eq!(f.attached_frontier_tick, 47_500_000);
    assert_eq!(
        (f.fold_lower_tick, f.fold_upper_tick),
        (47_566_400, 47_566_504)
    );
    assert_eq!(
        verifier.query(200_000_000),
        Qd::Obstructed {
            fold_upper_tick: 47_566_504
        }
    );
    assert_eq!(
        verifier.query(40_000_000),
        Qd::InsideCertifiedPrefix {
            frontier_tick: 47_500_000
        }
    );
    assert_eq!(
        verifier.query(47_566_400),
        Qd::InsideCertifiedPrefix {
            frontier_tick: 47_566_400
        }
    );
    assert_eq!(
        verifier.query(47_566_501),
        Qd::Unresolved {
            frontier_tick: 47_566_400
        }
    );
    assert_eq!(
        verifier.query(47_500_000),
        Qd::CertifiedEndpoint {
            tick: 47_500_000,
            midpoint_coord_error: r2.midpoint_coord_error,
            endpoint_physical_error: r2.endpoint_physical_error,
        }
    );
}

#[test]
fn h1_box_overlap_without_root_containment_is_rejected_without_mutating_state() {
    let decl = active_subject(1);
    let (scale, c0, c1, c2) = (fold_scale(), CenterId(0), CenterId(1), CenterId(2));
    let mut verifier =
        BranchVerifier::anchor(decl, scale, MarginPolicy::Closed, c0, 50, nz128(100)).unwrap();

    // First slab settles with endpoint error 100.
    let s1 = next_slab(&verifier, 100, c1, 50, 500_000, 100, 50, 0);
    verifier.push_slab(s1).expect("first slab");
    let snapshot = verifier.clone();

    // Overlapping boxes (gap 90 + prev_eps 100 = 190 > next_radius 150) MUST refuse and roll back.
    let s2 = next_slab(&verifier, 200, c2, 10, 100_000, 150, 10, 90);
    assert_eq!(verifier.push_slab(s2), Err(Be::SeamGluingFailed));
    assert_eq!(verifier, snapshot);

    // Tightening the seam gap to 50 satisfies 50 + 100 = 150 <= 150 under Closed policy.
    let s2_ok = next_slab(&verifier, 200, c2, 10, 100_000, 150, 10, 50);
    assert_eq!(verifier.push_slab(s2_ok).unwrap().frontier_tick, 200);
}

#[test]
fn h2_strict_vs_closed_zero_slack_and_gamma_one_refusal() {
    let decl = active_subject(2);
    let (scale, c0, c1) = (fold_scale(), CenterId(0), CenterId(1));
    let mut strict = strict_anchor(decl, scale, c0, 100);
    let boundary = next_slab(&strict, 10, c1, 50, 500_000, 100, 50, 0);
    assert_eq!(strict.push_slab(boundary), Err(Be::InclusionMarginFailed));
    let mut closed =
        BranchVerifier::anchor(decl, scale, MarginPolicy::Closed, c0, 0, nz128(100)).unwrap();
    assert_eq!(
        closed.push_slab(boundary).unwrap().midpoint_coord_error,
        100
    );

    // gamma = 1 is ALWAYS refused even with beta = 0 and Closed policy.
    let mut nc =
        BranchVerifier::anchor(decl, scale, MarginPolicy::Closed, c0, 0, nz128(100)).unwrap();
    let bad = next_slab(&nc, 10, c1, 0, 1_000_000, 100, 0, 0);
    assert_eq!(nc.push_slab(bad), Err(Be::NotContractive));
}

#[test]
fn knot_70_broad_vs_refined_readout_sign_resolution() {
    let decl = active_subject(70);
    let scale = mk_scale(1_000_000, 1_000_000, 1_000_000, 12);
    let (c0, c1) = (CenterId(0), CenterId(70));
    let broad = kernel::outward_direct_readout(
        -1_650_000, 1_050_000, 100_000, 4_000_000, 1_000_000, 5_030, 1_000_000,
    )
    .expect("broad readout");
    assert!(broad.sign == ReadoutSign::Unresolved && broad.lower < 0 && broad.upper > 0);

    let mut verifier = strict_anchor(decl, scale, c0, 4_000_000);
    let s_k = next_slab(&verifier, 5_030, c1, 100_000, 392_384, 4_000_000, 1, 0);
    verifier.push_slab(s_k).unwrap();
    let refined = verifier
        .enclose_frontier_readout(mk_work(decl, scale, c1, -1_650_000, 1_050_000, 100_000))
        .expect("refined readout");
    assert!(refined.sign == ReadoutSign::Negative && refined.upper < 0);

    // Fractional error (1/4) at h = 1, work_center = 1, slope = 1, quad = 0 -> [1, 3] Positive.
    let frac = kernel::outward_direct_readout(1, 1, 0, 1, 4, 1, 1).expect("fractional readout");
    assert_eq!(
        (frac.lower, frac.upper, frac.sign),
        (1, 3, ReadoutSign::Positive)
    );
}

#[test]
fn subject_scale_center_mismatch_discontinuity_and_overflow_fail_closed() {
    let decl = active_subject(10);
    let (scale, c0, c1) = (fold_scale(), CenterId(0), CenterId(1));
    let s = SubjectId(10);
    let mut verifier = strict_anchor(decl, scale, c0, 100);
    let base = next_slab(&verifier, 10, c1, 1, 100, 100, 1, 0);
    let want_sub = Err(Be::SubjectMismatch {
        expected: s,
        actual: SubjectId(11),
    });
    assert_eq!(
        verifier.push_slab(SlabEvidence {
            subject: SubjectId(11),
            ..base
        }),
        want_sub
    );
    let (fine_scale, coarse_scale) = (
        mk_scale(100, 1_000_000_000, 1_000_000, 12),
        mk_scale(1, 1_000_000_000, 1_000_000, 12),
    );
    let mut coarse = strict_anchor(decl, coarse_scale, c0, 100);
    let scale_err = Err(Be::ScaleMismatch {
        expected: coarse_scale,
        actual: fine_scale,
    });
    assert_eq!(
        coarse.push_slab(SlabEvidence {
            scale: fine_scale,
            end_tick: 100,
            ..base
        }),
        scale_err
    );
    let q_bad = QuadraticSlabEvidence {
        subject: s,
        scale: fine_scale,
        start_tick: 0,
        end_tick: 100,
        prev_center: c0,
        end_center: c1,
        beta_num: 1,
        z0_num: 0,
        z1_rho_num: 100,
        radius_num: nz128(100),
        endpoint_residual_num: 1,
        seam_center_gap_num: 0,
    };
    assert_eq!(coarse.push_quadratic_slab(q_bad), scale_err);
    let want_c = Err(Be::CenterMismatch {
        expected: c0,
        actual: CenterId(99),
    });
    assert_eq!(
        verifier.push_slab(SlabEvidence {
            prev_center: CenterId(99),
            ..base
        }),
        want_c
    );
    let want_d = Err(Be::DiscontinuousParameter {
        expected_start: 0,
        actual_start: 5,
        actual_end: 10,
    });
    assert_eq!(
        verifier.push_slab(SlabEvidence {
            start_tick: 5,
            ..base
        }),
        want_d
    );
    let s_ov = next_slab(&verifier, 10, c1, u128::MAX, 100, u128::MAX, 0, 0);
    assert_eq!(verifier.push_slab(s_ov), Err(Be::ArithmeticLimit));
    assert_eq!(verifier.frontier_tick(), 0);
}

#[test]
fn regression_cross_verifier_attached_point_receipt_center_binding_and_bidirectional_containment() {
    let decl = active_subject(46);
    let subject = decl.id;
    let c0 = CenterId(0);
    let c1 = CenterId(1);
    let (p_center, other_center) = (CenterId(4601), CenterId(4602));
    let fine_scale = mk_scale(100, 1_000, 1_000, 1);
    let coarse_scale = mk_scale(1, 1_000, 1_000, 1);
    let mut fine = strict_anchor(decl, fine_scale, c0, 100);
    let fs = next_slab(&fine, 100, c1, 10, 500, 100, 15, 0);
    fine.push_slab(fs).unwrap();

    let pt_att = Pae {
        subject,
        scale: fine_scale,
        tick: 100,
        frontier_center: c1,
        point_center: p_center,
        center_gap_num: 30,
        point_coord_error_num: 1,
        point_uniqueness_radius_num: nz128(5),
    };
    let attached = fine.attach_frontier_point(pt_att).expect("narrow point");
    assert_eq!(
        (
            attached.tick(),
            attached.point_center(),
            attached.point_coord_error(),
            attached.point_physical_error()
        ),
        (100, p_center, 1, 2)
    );
    let valid_work = mk_work(decl, fine_scale, p_center, 1, 0, 0);
    let vr = fine
        .enclose_attached_point_readout(&attached, valid_work)
        .unwrap();
    assert_eq!((vr.lower, vr.upper), (2, 2));

    let zero_decl = BranchSubject {
        id: SubjectId(999),
        hall_coeff_sup: 0,
    };
    let zero_h = BranchSubject {
        id: decl.id,
        hall_coeff_sup: 0,
    };
    let zv = strict_anchor(zero_decl, fine_scale, c1, 100);
    let r_z = zv.enclose_frontier_readout(mk_work(decl, fine_scale, c1, 1, 0, 0));
    assert_eq!(
        r_z,
        Err(Be::SubjectMismatch {
            expected: zero_decl.id,
            actual: decl.id
        })
    );
    let r_h = fine
        .enclose_attached_point_readout(&attached, mk_work(zero_h, fine_scale, p_center, 1, 0, 0));
    assert_eq!(
        r_h,
        Err(Be::HallCoeffMismatch {
            expected: 2,
            actual: 0
        })
    );
    let r_d = fine.enclose_attached_point_readout(
        &attached,
        mk_work(zero_decl, fine_scale, p_center, 1, 0, 0),
    );
    assert_eq!(
        r_d,
        Err(Be::SubjectMismatch {
            expected: decl.id,
            actual: zero_decl.id
        })
    );

    let zero_pt = Pae {
        subject: zero_decl.id,
        tick: 0,
        center_gap_num: 0,
        point_coord_error_num: 0,
        point_uniqueness_radius_num: nz128(10),
        ..pt_att
    };
    let za = zv.attach_frontier_point(zero_pt).unwrap();
    let stale_pt = Pae { tick: 10, ..pt_att };
    let e_pt = Be::PointTickMismatch {
        expected_tick: 100,
        actual_tick: 10,
    };
    assert_eq!(fine.attach_frontier_point(stale_pt), Err(e_pt));
    assert!(e_pt.to_string().contains("point tick 10"));
    let bad_zw = Err(Be::InconsistentZeroHallWork);
    assert_eq!(
        zv.enclose_frontier_readout(mk_work(zero_decl, fine_scale, c1, 1, 0, 0)),
        bad_zw
    );
    assert_eq!(
        zv.enclose_attached_point_readout(&za, mk_work(zero_decl, fine_scale, p_center, 1, 0, 0)),
        bad_zw
    );
    let zf = zv
        .enclose_frontier_readout(mk_work(zero_decl, fine_scale, c1, 0, 0, 0))
        .unwrap();
    assert_eq!((zf.sign, zf.lower, zf.upper), (ReadoutSign::Zero, 0, 0));
    let zr = zv
        .enclose_attached_point_readout(&za, mk_work(zero_decl, fine_scale, p_center, 0, 0, 0))
        .unwrap();
    assert_eq!(zr.sign, ReadoutSign::Zero);

    let w_wrong = mk_work(decl, fine_scale, other_center, -100, 0, 0);
    let e_c = Err(Be::CenterMismatch {
        expected: p_center,
        actual: other_center,
    });
    assert_eq!(fine.enclose_attached_point_readout(&attached, w_wrong), e_c);
    let mut closed =
        BranchVerifier::anchor(decl, fine_scale, MarginPolicy::Closed, c0, 0, nz128(100)).unwrap();
    closed.push_slab(fs).unwrap();
    let tight_pt = Pae {
        center_gap_num: 99,
        point_uniqueness_radius_num: nz128(10),
        ..pt_att
    };
    assert_eq!(
        fine.attach_frontier_point(tight_pt),
        Err(Be::SeamGluingFailed)
    );
    let closed_rcpt = closed.attach_frontier_point(tight_pt).unwrap();
    assert_eq!(closed_rcpt.policy(), MarginPolicy::Closed);
    let e_pol = Err(Be::PolicyMismatch {
        expected: MarginPolicy::Strict,
        actual: MarginPolicy::Closed,
    });
    assert_eq!(
        fine.enclose_attached_point_readout(&closed_rcpt, valid_work),
        e_pol
    );

    let mut two_slab = strict_anchor(decl, fine_scale, c0, 100);
    let mid = CenterId(50);
    let ts1 = next_slab(&two_slab, 50, mid, 10, 500, 100, 15, 0);
    two_slab.push_slab(ts1).unwrap();
    let ts2 = next_slab(&two_slab, 100, c1, 10, 500, 100, 15, 0);
    two_slab.push_slab(ts2).unwrap();
    let e_cnt = Err(Be::SlabCountMismatch {
        expected: 2,
        actual: 1,
    });
    assert_eq!(
        two_slab.enclose_attached_point_readout(&attached, valid_work),
        e_cnt
    );
    let ts3 = next_slab(&two_slab, 120, c1, 10, 500, 100, 15, 0);
    two_slab.push_slab(ts3).unwrap();
    let e_st = Err(Be::PointTickMismatch {
        expected_tick: 120,
        actual_tick: 100,
    });
    assert_eq!(
        two_slab.enclose_attached_point_readout(&attached, valid_work),
        e_st
    );

    let mut coarse = strict_anchor(decl, coarse_scale, c0, 100);
    let cs = next_slab(&coarse, 100, c1, 10, 500, 100, 15, 0);
    coarse.push_slab(cs).unwrap();
    let e_sc = Err(Be::ScaleMismatch {
        expected: coarse_scale,
        actual: fine_scale,
    });
    assert_eq!(
        coarse.enclose_attached_point_readout(&attached, valid_work),
        e_sc
    );
}

#[test]
fn regression_zero_coefficient_forged_fold_and_parabola_bracket_derivation() {
    let zero_decl = BranchSubject {
        id: SubjectId(0),
        hall_coeff_sup: 0,
    };
    let scale = mk_scale(4, 1_000, 1_000, 1);
    let c0 = CenterId(0);
    let mut zero_verifier = strict_anchor(zero_decl, scale, c0, 100);

    let forged = Foe {
        subject: zero_decl.id,
        scale,
        seam_center: c0,
        attachment: FoldAttachment::DirectAtFrontier,
        chart_beta_num: 0,
        chart_gamma_num: 100,
        left_endpoint_residual_num: 1,
        left_endpoint_lower_tick: 0,
        left_endpoint_upper_tick: 0,
        right_endpoint_lower_tick: 0,
        right_endpoint_upper_tick: 0,
        slope_scale: nz128(1_000),
        left_slope_lower_num: nz128(1_000),
        left_slope_upper_num: nz128(1_000),
        right_slope_neg_lower_num: nz128(1_000),
        right_slope_neg_upper_num: nz128(1_000),
        concavity_lower_num: nz128(2_000),
        chart_width_num: nz128(1_000),
        seam_center_gap_num: 0,
        full_state_seam_gap_num: 0,
        state_projection_num: nz64(1),
        state_projection_den: nz64(1),
        lipschitz_num: 0,
        lipschitz_den: nz64(1),
        target_radius_num: nz128(100),
    };
    assert_eq!(
        zero_verifier.attach_fold(forged),
        Err(Be::FoldImpossibleForZeroHall)
    );
    assert_eq!(zero_verifier.query(3), Qd::Unresolved { frontier_tick: 0 });

    let with_ticks = |f: Foe, l, r| Foe {
        left_endpoint_lower_tick: l,
        left_endpoint_upper_tick: l,
        right_endpoint_lower_tick: r,
        right_endpoint_upper_tick: r,
        ..f
    };
    let active_decl = active_subject(77);
    let c40 = CenterId(40);
    let mut v = strict_anchor(active_decl, scale, c0, 100);
    let mut parabola_fold = with_ticks(
        Foe {
            subject: active_decl.id,
            ..forged
        },
        40,
        40,
    );
    let want_d = Err(Be::FoldAttachmentTickMismatch {
        expected_frontier: 0,
        actual_start: 40,
        actual_end: 40,
    });
    assert_eq!(v.attach_fold(parabola_fold), want_d);

    let s40 = next_slab(&v, 40, c40, 1, 100, 100, 1, 0);
    v.push_slab(s40).unwrap();
    parabola_fold.seam_center = c40;

    let mut_fold = |mut f: Foe, edit: fn(&mut Foe)| {
        edit(&mut f);
        f
    };
    let v_snapshot = v.clone();
    for edit in [
        (|f: &mut Foe| {
            f.left_endpoint_residual_num = 0;
            f.full_state_seam_gap_num = 100;
        }) as fn(&mut Foe),
        |f| {
            f.left_endpoint_residual_num = 9;
            f.state_projection_num = nz64(10);
        },
        |f| {
            f.left_endpoint_residual_num = 108;
            f.target_radius_num = nz128(1_000);
            f.lipschitz_num = 1;
        },
    ] {
        assert_eq!(
            v.attach_fold(mut_fold(parabola_fold, edit)),
            Err(Be::SeamGluingFailed)
        );
    }
    let zero_g = mut_fold(parabola_fold, |f| f.chart_gamma_num = 0);
    assert_eq!(
        v.attach_fold(mut_fold(zero_g, |f| f.chart_beta_num = 101)),
        Err(Be::InclusionMarginFailed)
    );
    assert_eq!(
        v.attach_fold(mut_fold(zero_g, |f| f.left_endpoint_residual_num = 101)),
        Err(Be::EndpointOutsideTube)
    );
    assert_eq!(v, v_snapshot);

    // Tight integrated tangent forces h'' == -a identically (12 - 10 == 3 - 1 forces right slope +1 != -1).
    let unit_scale = mk_scale(1, 1_000, 1_000, 1);
    let mut v_unit = strict_anchor(active_decl, unit_scale, c0, 100);
    let us = next_slab(&v_unit, 10, c40, 1, 100, 100, 1, 0);
    v_unit.push_slab(us).unwrap();
    let mut tight = with_ticks(parabola_fold, 10, 12);
    tight.scale = unit_scale;
    (tight.left_slope_lower_num, tight.left_slope_upper_num) = (nz128(3_000), nz128(3_000));
    assert_eq!(v_unit.attach_fold(tight), Err(Be::InvalidFoldBracket));

    // Exact parabola h(s) = 10 + 3s - 2s^2 on [0, 1] at step_den = 1 -> fold bracket [11, 12].
    let mut rising_in = with_ticks(tight, 10, 11);
    rising_in.concavity_lower_num = nz128(4_000);
    let rising = v_unit.attach_fold(rising_in).expect("rising parabola");
    assert_eq!((rising.fold_lower_tick, rising.fold_upper_tick), (11, 12));
    assert!(matches!(
        v_unit.query(10),
        Qd::CertifiedEndpoint { tick: 10, .. }
    ));
    assert_eq!(
        v_unit.query(11),
        Qd::InsideCertifiedPrefix { frontier_tick: 11 }
    );
    assert_eq!(v_unit.query(12), Qd::Unresolved { frontier_tick: 11 });
    assert_eq!(
        v_unit.query(13),
        Qd::Obstructed {
            fold_upper_tick: 12
        }
    );

    // Integrated concavity tangent contradiction: endpoints 0 and 1 at step_den = 8 with slopes +1, -1.
    let t_scale = mk_scale(8, 1_000, 1_000, 1);
    let mut v_tan = strict_anchor(active_decl, t_scale, c0, 100);
    let mut tan_fold = with_ticks(parabola_fold, 0, 1);
    (tan_fold.scale, tan_fold.seam_center) = (t_scale, c0);
    assert_eq!(v_tan.attach_fold(tan_fold), Err(Be::InvalidFoldBracket));

    // h = 0 and positive-tick zero-guide readouts with coord_eps = 2^64 must not overflow.
    let big_err = 1_u128 << 64;
    let mut big_a = BranchVerifier::anchor(
        active_decl,
        unit_scale,
        MarginPolicy::Strict,
        c0,
        big_err,
        nz128(big_err + 1),
    )
    .unwrap();
    let z0 = big_a
        .enclose_frontier_readout(mk_work(active_decl, unit_scale, c0, 123, 456, 789))
        .unwrap();
    assert_eq!((z0.lower, z0.upper, z0.sign), (0, 0, ReadoutSign::Zero));
    let bs = next_slab(&big_a, 1, c40, 0, 0, big_err + 1, big_err, 0);
    big_a.push_slab(bs).unwrap();
    let zp = big_a
        .enclose_frontier_readout(mk_work(active_decl, unit_scale, c40, 0, 0, 0))
        .unwrap();
    assert_eq!((zp.lower, zp.upper, zp.sign), (0, 0, ReadoutSign::Zero));

    let receipt = v.attach_fold(parabola_fold).unwrap();
    assert_eq!((receipt.fold_lower_tick, receipt.fold_upper_tick), (40, 41));
    assert_eq!(
        v.query(42),
        Qd::Obstructed {
            fold_upper_tick: 41
        }
    );

    // Regression: exact rational seam transfer 4/3 * 4/3 = 16/9 < 2 succeeds on BOTH direct
    // and monotone-bridge fold transfers without premature double-rounding to 3 > 2.
    let sc4 = mk_scale(4, 1_000, 4, 1);
    let mut v_dir = strict_anchor(active_decl, sc4, c0, 2);
    let mut v_br = strict_anchor(active_decl, sc4, c0, 2);
    let mut f16_9 = with_ticks(parabola_fold, 0, 0);
    (f16_9.scale, f16_9.seam_center) = (sc4, c0);
    (
        f16_9.chart_beta_num,
        f16_9.chart_gamma_num,
        f16_9.left_endpoint_residual_num,
    ) = (1, 1, 1);
    (
        f16_9.state_projection_num,
        f16_9.state_projection_den,
        f16_9.target_radius_num,
    ) = (nz64(4), nz64(3), nz128(2));
    assert!(v_dir.attach_fold(f16_9).is_ok());
    f16_9.attachment = mk_bridge(0, 1, 1, 2, 1, 1_000, 0, 4, 3);
    assert!(v_br.attach_fold(f16_9).is_ok());
}

proptest! {
    #[test]
    fn prop_verify_slab_soundness(
        den in 2_u64..10_000, gamma_ratio in 0_u64..9_999, beta in 0_u128..1_000_000,
        radius in 1_u128..2_000_000, res in 0_u128..1_000_000, strict in any::<bool>(),
    ) {
        let g = gamma_ratio % den;
        let out = kernel::verify_slab(beta, g, den, radius, res, strict);
        let (lhs, rhs) = (beta * u128::from(den) + u128::from(g) * radius, radius * u128::from(den));
        let margin_ok = if strict { lhs < rhs } else { lhs <= rhs };
        let omg = u128::from(den - g);
        let num = res * u128::from(den);
        let expected_eps = if num == 0 { 0 } else { (num - 1) / omg + 1 };
        if !margin_ok {
            prop_assert_eq!(out, Err(kernel::SlabKernelError::InclusionMargin));
        } else if expected_eps > radius {
            prop_assert_eq!(out, Err(kernel::SlabKernelError::EndpointOutsideTube));
        } else {
            let eps = out.expect("valid slab accepted");
            prop_assert!(eps == expected_eps && eps * omg >= num && eps <= radius);
        }
    }

    #[test]
    fn prop_chart_change_gluing_matches_exact_inequality(
        gap in 0_u128..1_000_000, err in 0_u128..1_000_000, lip_num in 0_u64..10_000,
        lip_den in 1_u64..10_000, radius in 1_u128..2_000_000, strict in any::<bool>(),
    ) {
        let ok = kernel::glues_chart_change(gap, err, lip_num, lip_den, radius, strict).unwrap();
        let lhs = gap * u128::from(lip_den) + (u128::from(lip_den) + u128::from(lip_num)) * err;
        let rhs = radius * u128::from(lip_den);
        prop_assert_eq!(ok, if strict { lhs < rhs } else { lhs <= rhs });
    }

    #[test]
    fn prop_outward_direct_readout_encloses_true_value(
        center in -1_000_000_i128..1_000_000_i128, slope in 0_u128..10_000, quad in 0_u128..10_000,
        eps in 0_u128..1_000, cden in 1_u64..1_000, step_num in 0_u64..1_000, step_den in 1_u64..1_000,
    ) {
        let iv = kernel::outward_direct_readout(center, slope, quad, eps, cden, step_num, step_den).unwrap();
        prop_assert!(iv.lower <= iv.upper);
        let (sden, cden_i, step_i) = (i128::from(step_den), i128::from(cden), i128::from(step_num));
        let cden_sq = cden_i * cden_i;
        let den = sden * cden_sq;
        let pert = i128::try_from(slope * eps).unwrap() * cden_i + i128::try_from(quad * eps * eps).unwrap();
        let (lo_ex, hi_ex) = (2 * step_i * (center * cden_sq - pert), 2 * step_i * (center * cden_sq + pert));
        prop_assert!(iv.lower * den <= lo_ex && lo_ex < (iv.lower + 1) * den);
        prop_assert!((iv.upper - 1) * den < hi_ex && hi_ex <= iv.upper * den);
        match iv.sign {
            ReadoutSign::Positive => prop_assert!(iv.lower > 0),
            ReadoutSign::Negative => prop_assert!(iv.upper < 0),
            ReadoutSign::Zero => prop_assert!(iv.lower == 0 && iv.upper == 0),
            ReadoutSign::Unresolved => prop_assert!(iv.lower <= 0 && iv.upper >= 0 && (iv.lower < 0 || iv.upper > 0)),
        }
    }
}

#[test]
fn quadratic_slab_accepts_where_linear_self_map_is_too_tight() {
    let decl = active_subject(0x5251_3436);
    let (subject, scale) = (decl.id, fold_scale());
    let (c0, c1, p_center) = (CenterId(0), CenterId(1), CenterId(101));
    let mut v = strict_anchor(decl, scale, c0, 1_000);
    let s0 = next_slab(&v, 100, c1, 500, 800_000, 1_000, 100, 0);
    assert_eq!(v.push_slab(s0), Err(Be::InclusionMarginFailed));

    let q0 = QuadraticSlabEvidence {
        subject,
        scale,
        start_tick: 0,
        end_tick: 100,
        prev_center: c0,
        end_center: c1,
        beta_num: 500,
        z0_num: 0,
        z1_rho_num: 800_000,
        radius_num: nz128(1_000),
        endpoint_residual_num: 100,
        seam_center_gap_num: 0,
    };
    assert_eq!(v.push_quadratic_slab(q0).unwrap().midpoint_coord_error, 500);
    // Regression: when endpoint_residual / (1 - gamma) = 25 > radius = 10, the quadratic
    // self-map (5 + 0.4 * 10 = 9 < 10) still certifies the root inside radius 10.
    let mut v_cap = strict_anchor(decl, scale, c0, 10);
    let q_cap = QuadraticSlabEvidence {
        beta_num: 5,
        radius_num: nz128(10),
        endpoint_residual_num: 5,
        ..q0
    };
    assert_eq!(
        v_cap
            .push_quadratic_slab(q_cap)
            .unwrap()
            .midpoint_coord_error,
        10
    );

    let att = v
        .attach_frontier_point(Pae {
            subject,
            scale,
            tick: 100,
            frontier_center: c1,
            point_center: p_center,
            center_gap_num: 100,
            point_coord_error_num: 2,
            point_uniqueness_radius_num: nz128(1_000),
        })
        .expect("frontier root nests inside point ball");
    assert_eq!(
        (att.point_coord_error(), att.point_physical_error()),
        (2, 48)
    );
    let work = mk_work(decl, scale, p_center, 1_000_000, 100, 10);
    let r = v.enclose_attached_point_readout(&att, work).unwrap();
    assert_eq!(r.sign, ReadoutSign::Positive);
    // Nonidentity lift P = 3I anchor + readout test: physical z_0 = 3 has chart root x_0 = 1;
    // anchoring c_0 = 1.1 at coord_den = 10 has chart error 1 (2 * 3 * 1 = 6 physical error).
    let lift_scale = mk_scale(1, 10, 10, 3);
    let a_lift =
        BranchVerifier::anchor(decl, lift_scale, MarginPolicy::Strict, c0, 1, nz128(2)).unwrap();
    assert_eq!(
        a_lift.query(0),
        Qd::CertifiedEndpoint {
            tick: 0,
            midpoint_coord_error: 1,
            endpoint_physical_error: 6,
        }
    );
    assert_eq!(
        BranchVerifier::anchor(decl, lift_scale, MarginPolicy::Strict, c0, 2, nz128(2)),
        Err(Be::AnchorOutsideTube)
    );
    // Physical work w(m) = 100 + 2m + m^2 lifted to w(P x) = 100 + 6x + 9x^2 at c = 1 gives 115, 24, 9.
    let mut v_lift = strict_anchor(decl, lift_scale, c0, 10);
    let sl_ex = next_slab(&v_lift, 1, c1, 0, 0, 10, 0, 0);
    v_lift.push_slab(sl_ex).unwrap();
    let w_lift = mk_work(decl, lift_scale, c1, 115, 24, 9);
    let r_exact = v_lift.enclose_frontier_readout(w_lift).unwrap();
    assert_eq!(
        (r_exact.lower, r_exact.upper, r_exact.sign),
        (230, 230, ReadoutSign::Positive)
    );
    let mut v_pert = strict_anchor(decl, lift_scale, c0, 10);
    let pert_slab = next_slab(&v_pert, 1, c1, 1, 0, 10, 1, 0);
    assert_eq!(
        v_pert.push_slab(pert_slab).unwrap().endpoint_physical_error,
        6
    );
    let r_pert = v_pert.enclose_frontier_readout(w_lift).unwrap();
    // True 2 * w(P(1 + 0.1)) = 234.98 lies inside [225, 235] (un-lifted bounds would miss it).
    assert_eq!(
        (r_pert.lower, r_pert.upper, r_pert.sign),
        (225, 235, ReadoutSign::Positive)
    );
}

#[test]
fn woodbury_neumann_and_block_split_reducers() {
    let nc = Err(Be::NotContractive);
    assert_eq!(neumann_inverse_bound(10, 2, nz64(10)), Ok(13));
    assert_eq!(neumann_inverse_bound(10, 10, nz64(10)), nc);
    assert_eq!(block_split_contractive(0, 5, 19, 0, nz64(10)), Ok(true));
    assert_eq!(block_split_contractive(0, 10, 10, 0, nz64(10)), Ok(false));
    assert_eq!(block_split_contractive(10, 0, 0, 0, nz64(10)), Ok(false));

    let mk_w = |a, u, v0, eps, r, d, s| WoodburyEvidence {
        alpha: nz128(a),
        norm_u: u,
        norm_v0: v0,
        residual_eps: eps,
        norm_r: r,
        core_defect: d,
        norm_scale: nz128(s),
    };
    let base_w = mk_w(1_000, 2_000, 1_000, 10, 2_000, 100, 1_000);
    assert_eq!(woodbury_inverse_bound(base_w), Ok(5_698));
    let w_bad = WoodburyEvidence {
        residual_eps: 250,
        ..base_w
    };
    assert_eq!(woodbury_inverse_bound(w_bad), nc);
    // Regression: integer-scale scalar A=3, U=1, V0=0, R=1, alpha=4, eps=1, core_defect=0, S=1.
    assert_eq!(woodbury_inverse_bound(mk_w(4, 1, 0, 1, 1, 0, 1)), Ok(1));
    // Fine-scale S = 10^8 regressions: A=I, U=0 -> 10^8 and A=I, U=V0=R=I -> 2*10^8 without S^5 overflow.
    let s8 = 100_000_000;
    assert_eq!(woodbury_inverse_bound(mk_w(s8, 0, 0, 0, s8, 0, s8)), Ok(s8));
    assert_eq!(
        woodbury_inverse_bound(mk_w(s8, s8, s8, 0, s8, 0, s8)),
        Ok(2 * s8)
    );
}
