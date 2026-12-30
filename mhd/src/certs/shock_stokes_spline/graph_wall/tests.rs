use super::{
    CUT_PARAM_CAP, CertError, CertReject, CurvedWedgeGateParams, CurvedWedgeVerdict,
    EntropyStepVerdict, GraphBoundaryMode, I256, LogPrecision, NonlocalCutParams,
    NonlocalCutVerdict, OrientedHeatEdge, PairwiseThermalStepParams, SonicObstructionParams,
    SonicObstructionVerdict, TwoTempCellState, WeightedGraphEdge, audit_1d_native_slab_wall_defect,
    verify_1d_wall_sbp_work, verify_1d_wall_staggered_work, verify_2t_closed_entropy_step,
    verify_2t_pairwise_thermal_entropy_step, verify_2t_sonic_obstruction_all_lambda,
    verify_curved_wedge_real_root_gate, verify_graph_all_step_monotone,
    verify_homogeneous_chain_monotone, verify_nonlocal_subshock_cut,
    verify_profile_order_from_residual_barrier,
};

#[test]
fn graph_order_metzler_tails_homogeneous_chains_and_sharp_counterexamples() {
    // 1. Filled monotone-decay radius-2 chain (7 nodes, g_1 = 2 >= g_2 = 1): CERTIFIED on both modes.
    let caps7 = [1_u64; 7];
    let mut filled_r2 = Vec::new();
    for u in 0..7_usize {
        if u + 1 < 7 {
            filled_r2.push(WeightedGraphEdge::new(u, u + 1, 2).expect("edge"));
        }
        if u + 2 < 7 {
            filled_r2.push(WeightedGraphEdge::new(u, u + 2, 1).expect("edge"));
        }
    }
    let rec_closed =
        verify_graph_all_step_monotone(&caps7, &filled_r2, GraphBoundaryMode::ClosedNeumann)
            .expect("filled radius-2 chain g=(2,1) is all-step monotone on closed chain");
    assert_eq!(rec_closed.summary().nodes, 7);
    assert_eq!(rec_closed.summary().checked_tail_inequalities, 6 * 5);
    assert_eq!(rec_closed.capacities(), &caps7[..]);

    let rec_dir = verify_graph_all_step_monotone(
        &caps7,
        &filled_r2,
        GraphBoundaryMode::FixedDirichletEndpoints,
    )
    .expect("filled radius-2 chain g=(2,1) is all-step monotone with fixed Dirichlet ends");
    assert_eq!(
        rec_dir.summary().boundary,
        GraphBoundaryMode::FixedDirichletEndpoints
    );

    // 2. Closed 3-node TVD/entropy non-monotone witness: g_01=1, g_12=1, g_02=2 => REJECTED.
    let caps3 = [1_u64; 3];
    let bad3 = [
        WeightedGraphEdge::new(0, 1, 1).expect("01"),
        WeightedGraphEdge::new(0, 2, 2).expect("02"),
        WeightedGraphEdge::new(1, 2, 1).expect("12"),
    ];
    assert_eq!(
        verify_graph_all_step_monotone(&caps3, &bad3, GraphBoundaryMode::ClosedNeumann),
        Err(CertError::OrderViolated)
    );
    // Yet with fixed Dirichlet endpoints on 3 nodes, node 0 and node 2 are frozen, so interior
    // node 1 is trivially monotone (`g_01, g_12 >= 0`), demonstrating the boundary distinction.
    verify_graph_all_step_monotone(&caps3, &bad3, GraphBoundaryMode::FixedDirichletEndpoints)
        .expect("3-node fixed-endpoint graph has 1 interior node, trivially order-preserving");

    // 3. 4-node Dirichlet radius-2 witness: g_1 = 1, g_2 = 3 => OrderViolated on BOTH modes,
    //    whereas equal-moment g_1 = 5, g_2 = 1 is Certified!
    let caps4 = [1_u64; 4];
    let bad4 = [
        WeightedGraphEdge::new(0, 1, 1).expect("01"),
        WeightedGraphEdge::new(0, 2, 3).expect("02"),
        WeightedGraphEdge::new(1, 2, 1).expect("12"),
        WeightedGraphEdge::new(1, 3, 3).expect("13"),
        WeightedGraphEdge::new(2, 3, 1).expect("23"),
    ];
    assert_eq!(
        verify_graph_all_step_monotone(&caps4, &bad4, GraphBoundaryMode::FixedDirichletEndpoints),
        Err(CertError::OrderViolated)
    );
    let good4 = [
        WeightedGraphEdge::new(0, 1, 5).expect("01"),
        WeightedGraphEdge::new(0, 2, 1).expect("02"),
        WeightedGraphEdge::new(1, 2, 5).expect("12"),
        WeightedGraphEdge::new(1, 3, 1).expect("13"),
        WeightedGraphEdge::new(2, 3, 5).expect("23"),
    ];
    verify_graph_all_step_monotone(&caps4, &good4, GraphBoundaryMode::FixedDirichletEndpoints)
        .expect("monotone radius-2 weights g=(5,1) pass Dirichlet Metzler tail check");

    // 4. Missing-g2 radius-3 impossibility: even g_1 = 1000, g_2 = 0, g_3 = 1 fails!
    let caps5 = [1_u64; 5];
    let missing_g2 = [
        WeightedGraphEdge::new(0, 1, 1000).expect("01"),
        WeightedGraphEdge::new(0, 3, 1).expect("03"),
        WeightedGraphEdge::new(1, 2, 1000).expect("12"),
        WeightedGraphEdge::new(1, 4, 1).expect("14"),
        WeightedGraphEdge::new(2, 3, 1000).expect("23"),
        WeightedGraphEdge::new(3, 4, 1000).expect("34"),
    ];
    assert_eq!(
        verify_graph_all_step_monotone(&caps5, &missing_g2, GraphBoundaryMode::ClosedNeumann),
        Err(CertError::OrderViolated)
    );
    assert_eq!(
        verify_graph_all_step_monotone(
            &caps5,
            &missing_g2,
            GraphBoundaryMode::FixedDirichletEndpoints
        ),
        Err(CertError::OrderViolated)
    );

    // 5. Complete graph K_3 (all-step monotone despite NOT being totally nonnegative!).
    let k3 = [
        WeightedGraphEdge::new(0, 1, 1).expect("01"),
        WeightedGraphEdge::new(0, 2, 1).expect("02"),
        WeightedGraphEdge::new(1, 2, 1).expect("12"),
    ];
    verify_graph_all_step_monotone(&caps3, &k3, GraphBoundaryMode::ClosedNeumann)
        .expect("K_3 is all-step order-preserving despite negative minor -1/16");

    // 5b. Non-uniform capacities test cross-multiplied tail check `C_{i+1} sum g_{i,j} >= C_i sum g_{i+1,j}`:
    //     On 3 nodes with g_01=1, g_12=2, g_02=1:
    //     - C = [1, 1, 1] passes (Q(1,2)=2 >= Q(0,2)=1 and Q(1,0)=1 >= Q(2,0)=1).
    //     - C = [1, 3, 1] fails (Q(1,0)=1/3 < Q(2,0)=1 and Q(1,2)=2/3 < Q(0,2)=1).
    let asym3 = [
        WeightedGraphEdge::new(0, 1, 1).expect("01"),
        WeightedGraphEdge::new(0, 2, 1).expect("02"),
        WeightedGraphEdge::new(1, 2, 2).expect("12"),
    ];
    verify_graph_all_step_monotone(&[1, 1, 1], &asym3, GraphBoundaryMode::ClosedNeumann)
        .expect("unit capacities satisfy asymmetric tail check");
    assert_eq!(
        verify_graph_all_step_monotone(&[1, 3, 1], &asym3, GraphBoundaryMode::ClosedNeumann),
        Err(CertError::OrderViolated)
    );

    // 5c. Asymmetric tail-direction regression witnesses on closed 3-node unit-capacity graphs:
    //     - upper-tail-only violation: g01=2, g02=1, g12=0 fails upper tail Q(1,2)=0 < Q(0,2)=1
    //       while passing lower tail Q(1,0)=2 >= Q(2,0)=1.
    //     - lower-tail-only violation: g02=1, g12=2, g01=0 fails lower tail Q(1,0)=0 < Q(2,0)=1
    //       while passing upper tail Q(1,2)=2 >= Q(0,2)=1.
    let upper_only_bad = [
        WeightedGraphEdge::new(0, 1, 2).expect("01"),
        WeightedGraphEdge::new(0, 2, 1).expect("02"),
    ];
    assert_eq!(
        verify_graph_all_step_monotone(&caps3, &upper_only_bad, GraphBoundaryMode::ClosedNeumann),
        Err(CertError::OrderViolated)
    );
    let lower_only_bad = [
        WeightedGraphEdge::new(0, 2, 1).expect("02"),
        WeightedGraphEdge::new(1, 2, 2).expect("12"),
    ];
    assert_eq!(
        verify_graph_all_step_monotone(&caps3, &lower_only_bad, GraphBoundaryMode::ClosedNeumann),
        Err(CertError::OrderViolated)
    );

    // 5d. Cumulative-tail compensation witness on closed 4-node unit-capacity graph:
    //     (g01, g02, g03, g12, g13, g23) = (2, 2, 1, 1, 2, 2) violates individual-edge comparisons
    //     (g12 = 1 < g02 = 2 and g12 = 1 < g13 = 2) yet passes because cumulative 2-edge tails tie
    //     (g12 + g13 = 3 >= g02 + g03 = 3, g02 + g12 = 3 >= g03 + g13 = 3); removing g12 fails.
    let cum4 = [
        WeightedGraphEdge::new(0, 1, 2).expect("01"),
        WeightedGraphEdge::new(0, 2, 2).expect("02"),
        WeightedGraphEdge::new(0, 3, 1).expect("03"),
        WeightedGraphEdge::new(1, 2, 1).expect("12"),
        WeightedGraphEdge::new(1, 3, 2).expect("13"),
        WeightedGraphEdge::new(2, 3, 2).expect("23"),
    ];
    verify_graph_all_step_monotone(&caps4, &cum4, GraphBoundaryMode::ClosedNeumann)
        .expect("cumulative two-edge tails pass despite unequal individual terms");
    let cum4_no12 = [
        WeightedGraphEdge::new(0, 1, 2).expect("01"),
        WeightedGraphEdge::new(0, 2, 2).expect("02"),
        WeightedGraphEdge::new(0, 3, 1).expect("03"),
        WeightedGraphEdge::new(1, 3, 2).expect("13"),
        WeightedGraphEdge::new(2, 3, 2).expect("23"),
    ];
    assert_eq!(
        verify_graph_all_step_monotone(&caps4, &cum4_no12, GraphBoundaryMode::ClosedNeumann),
        Err(CertError::OrderViolated)
    );

    // 6. Homogeneous chain O(s) shortcut for s = 50 filled vs sparse chains.
    let mut filled50 = [0_u64; 50];
    for (d, slot) in filled50.iter_mut().enumerate() {
        *slot = (50 - d) as u64;
    }
    assert_eq!(verify_homogeneous_chain_monotone(103, &filled50), Ok(50));
    let mut sparse50 = [0_u64; 50];
    sparse50[0] = 1;
    sparse50[49] = 1;
    assert_eq!(
        verify_homogeneous_chain_monotone(103, &sparse50),
        Err(CertReject::OrderViolated)
    );

    // 7. Duplicate or unsorted edges fail closed with BadEdgeOrder.
    let dup = [
        WeightedGraphEdge::new(0, 1, 1).expect("01"),
        WeightedGraphEdge::new(0, 1, 1).expect("dup 01"),
    ];
    assert_eq!(
        verify_graph_all_step_monotone(&caps3, &dup, GraphBoundaryMode::ClosedNeumann),
        Err(CertError::BadEdgeOrder)
    );

    // 8. 2*eps residual-barrier order check: gap = 2/10 passes at eps = 1/10, fails at 1/10 + 1e-1,
    //    and extreme full-range i64 gap with u64::MAX ratio components does not overflow.
    let prof = [100_i64, 102, 105];
    assert_eq!(
        verify_profile_order_from_residual_barrier(&prof, 1, 1),
        Ok(2)
    );
    assert_eq!(
        verify_profile_order_from_residual_barrier(&prof, 11, 10),
        Err(CertReject::BarrierGapInsufficient)
    );
    assert_eq!(
        verify_profile_order_from_residual_barrier(&[10_i64, 9], 0, 1),
        Err(CertReject::BarrierGapInsufficient)
    );
    assert_eq!(
        verify_profile_order_from_residual_barrier(&[i64::MIN, i64::MAX], u64::MAX, u64::MAX),
        Ok(1)
    );
}

#[test]
fn nonlocal_subshock_cut_reproduces_five_node_witness_and_three_valued_verdicts() {
    // Exact 5-node bypassing-edge witness:
    //   I = {1, 2}, T = (1, 2, 2, 4, 3), edges:
    //   (0,2, H=-3), (0,4, H=-10) [bypassing], (1,2, H=0) [internal],
    //   (1,4, H=-2), (2,3, H=-2).
    // Exact q_left = -13, q_right = -14, [q] = -1, crossing_abs_sum = 3 + 2 + 2 = 7.
    let edges = [
        OrientedHeatEdge::new(0, 2, -3).expect("02"),
        OrientedHeatEdge::new(0, 4, -10).expect("04"),
        OrientedHeatEdge::new(1, 2, 0).expect("12"),
        OrientedHeatEdge::new(1, 4, -2).expect("14"),
        OrientedHeatEdge::new(2, 3, -2).expect("23"),
    ];

    // Case A (Certified): T_* = 2, eps = 0, [q]/T_* = -1/2, S_e^Q = -2 => LHS = +3/2 = 1.5,
    // m R_e = 1, r_sub = 2 => RHS = ln(2) ~ 0.693 < 1.5 => Certified!
    let p_cert = NonlocalCutParams {
        num_nodes: 5,
        layer_start: 1,
        layer_end: 2,
        t_star_num: 2,
        t_star_den: 1,
        eps_num: 0,
        eps_den: 1,
        source_num: -2,
        source_den: 1,
        mass_flux_num: 1,
        mass_flux_den: 1,
        r_sub_num: 2,
        r_sub_den: 1,
        precision: LogPrecision::Bits96,
    };
    let rec = verify_nonlocal_subshock_cut(p_cert, &edges)
        .expect("5-node nonlocal cut witness evaluates cleanly");
    assert_eq!(rec.summary().verdict, NonlocalCutVerdict::Certified);
    assert_eq!(rec.summary().q_left, -13);
    assert_eq!(rec.summary().q_right, -14);
    assert_eq!(rec.summary().q_jump, -1);
    assert_eq!(rec.summary().crossing_abs_sum, 7);

    // Case B (Inconclusive due to trace deviation eps):
    // With T_* = 2, eps = 1/2, |R_I| <= [(1/2) / (2 * 3/2)] * 7 = 7/6 ~ 1.167.
    // Base LHS = 3/2 = 1.5, so LHS interval is [1/3, 8/3], which straddles ln(2) ~ 0.693!
    let mut p_inc = p_cert;
    p_inc.eps_num = 1;
    p_inc.eps_den = 2;
    let rec_inc = verify_nonlocal_subshock_cut(p_inc, &edges).expect("inconclusive evaluates");
    assert_eq!(rec_inc.summary().verdict, NonlocalCutVerdict::Inconclusive);

    // Case C (Refuted): S_e^Q = 0 => base LHS = -1/2, eps = 1/4 => |R_I| <= (1/14)*7 = 1/2?
    // Actually eps = 1/8 => |R_I| <= [(1/8)/(2 * 15/8)] * 7 = 7/30 < 0.24, so LHS <= -1/2 + 7/30
    // = -8/30 < 0 < ln(2) => Refuted!
    let mut p_ref = p_cert;
    p_ref.source_num = 0;
    p_ref.eps_num = 1;
    p_ref.eps_den = 8;
    let rec_ref = verify_nonlocal_subshock_cut(p_ref, &edges).expect("refuted evaluates");
    assert_eq!(rec_ref.summary().verdict, NonlocalCutVerdict::Refuted);

    // Case C2 (Fractional source_den / non-unit denominators flip verdict):
    // Reusing the 5-node witness with source_num = -2, source_den = 2, eps = 0 gives
    // LHS = -1/2 - (-2/2) = +1/2 < ln(2) => Refuted (dropping source_den would falsely certify).
    let mut p_frac_src = p_cert;
    p_frac_src.source_den = 2;
    let rec_frac_src = verify_nonlocal_subshock_cut(p_frac_src, &edges)
        .expect("fractional source_den evaluates cleanly");
    assert_eq!(rec_frac_src.summary().verdict, NonlocalCutVerdict::Refuted);

    // Non-unit denominators across all rational fields: T_* = 3/2, m R_e = 1/2, r_sub = 3/2.
    let mut p_all_frac = NonlocalCutParams {
        num_nodes: 5,
        layer_start: 1,
        layer_end: 2,
        t_star_num: 3,
        t_star_den: 2,
        eps_num: 0,
        eps_den: 1,
        source_num: -2,
        source_den: 3,
        mass_flux_num: 1,
        mass_flux_den: 2,
        r_sub_num: 3,
        r_sub_den: 2,
        precision: LogPrecision::Bits96,
    };
    assert_eq!(
        verify_nonlocal_subshock_cut(p_all_frac, &edges)
            .expect("all-fractional refuted evaluates")
            .summary()
            .verdict,
        NonlocalCutVerdict::Refuted
    );
    p_all_frac.source_num = -4;
    assert_eq!(
        verify_nonlocal_subshock_cut(p_all_frac, &edges)
            .expect("all-fractional certified evaluates")
            .summary()
            .verdict,
        NonlocalCutVerdict::Certified
    );

    // Case D (Domain rejects): eps >= T_* and non-compressive r_sub <= 1 fail closed with Domain.
    let mut p_bad = p_cert;
    p_bad.eps_num = 2;
    p_bad.eps_den = 1;
    assert_eq!(
        verify_nonlocal_subshock_cut(p_bad, &edges),
        Err(CertError::Domain)
    );
    let mut p_eq1 = p_cert;
    p_eq1.source_num = 0;
    p_eq1.r_sub_num = 5;
    p_eq1.r_sub_den = 5;
    assert_eq!(
        verify_nonlocal_subshock_cut(p_eq1, &[]),
        Err(CertError::Domain)
    );
    let mut p_lt1 = p_cert;
    p_lt1.r_sub_num = 3;
    p_lt1.r_sub_den = 4;
    assert_eq!(
        verify_nonlocal_subshock_cut(p_lt1, &edges),
        Err(CertError::Domain)
    );

    // Case E (Bits128 headroom check at near-cap parameters): no overflow at Bits128!
    let p_wide = NonlocalCutParams {
        num_nodes: 5,
        layer_start: 1,
        layer_end: 2,
        t_star_num: CUT_PARAM_CAP,
        t_star_den: CUT_PARAM_CAP - 1,
        eps_num: 1,
        eps_den: CUT_PARAM_CAP,
        source_num: -(CUT_PARAM_CAP as i64),
        source_den: 1,
        mass_flux_num: CUT_PARAM_CAP,
        mass_flux_den: CUT_PARAM_CAP - 1,
        r_sub_num: 100,
        r_sub_den: 1,
        precision: LogPrecision::Bits128,
    };
    let rec_wide = verify_nonlocal_subshock_cut(p_wide, &edges)
        .expect("near-cap parameters do not overflow I256 even at Bits128");
    assert_eq!(rec_wide.summary().verdict, NonlocalCutVerdict::Certified);

    // Case F (Duplicate / unsorted edge rejection):
    // With T_* = 2, eps = 0, source = 0, m R_e = 1, r_sub = 2, a single right-cut edge (2, 3, +1)
    // yields 1/2 < ln(2) => Refuted; repeating it would double LHS to 1 > ln(2) if not rejected.
    let mut p_dup = p_cert;
    p_dup.source_num = 0;
    let single_edge = [OrientedHeatEdge::new(2, 3, 1).expect("23")];
    let rec_single = verify_nonlocal_subshock_cut(p_dup, &single_edge)
        .expect("single right-cut edge evaluates cleanly");
    assert_eq!(rec_single.summary().verdict, NonlocalCutVerdict::Refuted);
    let dup_edges = [
        OrientedHeatEdge::new(2, 3, 1).expect("23"),
        OrientedHeatEdge::new(2, 3, 1).expect("dup 23"),
    ];
    assert_eq!(
        verify_nonlocal_subshock_cut(p_dup, &dup_edges),
        Err(CertError::BadEdgeOrder)
    );
    let unsorted_edges = [
        OrientedHeatEdge::new(2, 3, 1).expect("23"),
        OrientedHeatEdge::new(0, 2, -3).expect("02"),
    ];
    assert_eq!(
        verify_nonlocal_subshock_cut(p_dup, &unsorted_edges),
        Err(CertError::BadEdgeOrder)
    );
}

#[test]
fn two_temp_closed_entropy_step_certifies_refutes_and_checks_mass_eos() {
    // Helper to build a monatomic 2T cell (`2 * e_i = 3 * rho * t_i`, `2 * e_e = 3 * rho * t_e`).
    // Uses even `rho` so thermal energies are exact integers.
    let make_cell = |rho: u64, ti: u64, te: u64, mag: i64, mx: i64| -> TwoTempCellState {
        let ei = (3 * (rho as u128) * (ti as u128) / 2) as u64;
        let ee = (3 * (rho as u128) * (te as u128) / 2) as u64;
        let kin = ((mx as i128) * (mx as i128) / (2 * (rho as i128))) as i64;
        TwoTempCellState {
            volume: 1,
            rho,
            t_i: ti,
            t_e: te,
            e_i: ei,
            e_e: ee,
            mag_energy: mag,
            total_energy: (ei as i64) + (ee as i64) + mag + kin,
            momentum: [mx, 0, 0],
        }
    };

    // 1. Certified conductive equilibration (two-cell test):
    //    (T_e = 2, 6) -> (3, 5) at fixed rho = 2, T_i = 4, momentum (4, 0, 0) (kin = 16 / 4 = 4):
    //    Total mass = 4, total energy = (12+6+4) + (12+18+4) = 56 conserved identically,
    //    Delta S = 3 * 2 * (ln(15) - ln(12)) > 0 => Certified!
    let old_ok = [make_cell(2, 4, 2, 0, 4), make_cell(2, 4, 6, 0, 4)];
    let new_ok = [make_cell(2, 4, 3, 0, 4), make_cell(2, 4, 5, 0, 4)];
    let rec = verify_2t_closed_entropy_step(&old_ok, &new_ok, LogPrecision::Bits96)
        .expect("2-cell conductive equilibration certifies Delta S > 0");
    assert_eq!(rec.summary().verdict, EntropyStepVerdict::Certified);
    assert_eq!(rec.summary().total_mass, [4, 0, 0, 0]);
    assert_eq!(rec.summary().total_energy, I256::from_i128(56));
    assert!(!rec.summary().delta_2s_lo.is_negative());

    // 2. Refuted energy-matched entropy-decreasing step (counterexample:
    //    T_e = (4, 8) -> (3, 7) with magnetic energy gain W_B = (0, 0) -> (3, 3) conserving
    //    total energy 60 = 60 identically, yet product 21 < 32 => ln(21/32) < 0 => Refuted!).
    let old_dec = [make_cell(2, 4, 4, 0, 0), make_cell(2, 4, 8, 0, 0)];
    let new_dec = [make_cell(2, 4, 3, 3, 0), make_cell(2, 4, 7, 3, 0)];
    let rec_ref = verify_2t_closed_entropy_step(&old_dec, &new_dec, LogPrecision::Bits96)
        .expect("energy-conserving entropy-decreasing step evaluates cleanly as Refuted");
    assert_eq!(rec_ref.summary().verdict, EntropyStepVerdict::Refuted);
    assert_eq!(rec_ref.summary().total_energy, I256::from_i128(60));
    assert!(rec_ref.summary().delta_2s_hi.is_negative());

    // 3. Exact steady step (old == new) certifies Delta S == 0 with exact [0, 0]!
    let rec_eq = verify_2t_closed_entropy_step(&old_ok, &old_ok, LogPrecision::Bits128)
        .expect("identical state has exact Delta S == 0");
    assert_eq!(rec_eq.summary().verdict, EntropyStepVerdict::Certified);
    assert!(rec_eq.summary().delta_2s_lo.is_zero());
    assert!(rec_eq.summary().delta_2s_hi.is_zero());

    // 4. Non-trivial zero-entropy swap (cell 0 and cell 1 swapped) triggers Inconclusive because
    //    outward log intervals widen around exact 0 when per-cell states change.
    let swapped = [old_ok[1], old_ok[0]];
    let rec_swap = verify_2t_closed_entropy_step(&old_ok, &swapped, LogPrecision::Bits64)
        .expect("cell swap evaluates cleanly");
    assert_eq!(rec_swap.summary().verdict, EntropyStepVerdict::Inconclusive);
    assert!(rec_swap.summary().delta_2s_lo.is_negative());
    assert!(!rec_swap.summary().delta_2s_hi.is_negative());

    // 4b. Nonuniform-volume density redistribution at fixed T_i = T_e = 1:
    //     Volumes [1, 2], densities [6, 6] -> [2, 8] conserve mass 18 and energy 54 identically,
    //     yet 2 * Delta S_tot = -4 * ln(2^32 / 3^18) < 0 => Refuted (dropping the volume factor
    //     or the density-log term would reverse or zero the sign).
    let mut old_redist = [make_cell(6, 1, 1, 0, 0), make_cell(6, 1, 1, 0, 0)];
    let mut new_redist = [make_cell(2, 1, 1, 0, 0), make_cell(8, 1, 1, 0, 0)];
    old_redist[0].volume = 1;
    old_redist[1].volume = 2;
    new_redist[0].volume = 1;
    new_redist[1].volume = 2;
    let rec_redist = verify_2t_closed_entropy_step(&old_redist, &new_redist, LogPrecision::Bits96)
        .expect("nonuniform-volume density redistribution evaluates cleanly");
    assert_eq!(rec_redist.summary().verdict, EntropyStepVerdict::Refuted);
    assert_eq!(rec_redist.summary().total_mass, [18, 0, 0, 0]);
    assert_eq!(rec_redist.summary().total_energy, I256::from_i128(54));
    assert!(rec_redist.summary().delta_2s_hi.is_negative());

    // 5. Mutation: total mass mismatch rejected with ConservationFailed.
    let bad_mass = [make_cell(4, 4, 3, 0, 0), make_cell(2, 4, 5, 0, 0)];
    assert_eq!(
        verify_2t_closed_entropy_step(&old_ok, &bad_mass, LogPrecision::Bits64),
        Err(CertError::ConservationFailed)
    );

    // 6. Mutation: total energy mismatch rejected with ConservationFailed (even with valid per-cell EOS).
    let bad_energy = [make_cell(2, 4, 3, 1, 4), make_cell(2, 4, 5, 0, 4)];
    assert_eq!(
        verify_2t_closed_entropy_step(&old_ok, &bad_energy, LogPrecision::Bits64),
        Err(CertError::ConservationFailed)
    );

    // 7. Mutation: corrupted thermal EOS (t_e inflated without matching e_e) rejected with ConservationFailed.
    let mut bad_eos = new_ok;
    bad_eos[0].t_e += 1;
    assert_eq!(
        verify_2t_closed_entropy_step(&old_ok, &bad_eos, LogPrecision::Bits64),
        Err(CertError::ConservationFailed)
    );

    // 8. Mutation: corrupted kinetic-energy identity via transverse momentum components (my, mz)
    //    without changing total_energy is rejected with ConservationFailed.
    let mut bad_my = new_ok;
    bad_my[0].momentum[1] = 1;
    assert_eq!(
        verify_2t_closed_entropy_step(&old_ok, &bad_my, LogPrecision::Bits64),
        Err(CertError::ConservationFailed)
    );
    let mut bad_mz = new_ok;
    bad_mz[0].momentum[2] = 1;
    assert_eq!(
        verify_2t_closed_entropy_step(&old_ok, &bad_mz, LogPrecision::Bits64),
        Err(CertError::ConservationFailed)
    );

    // 9. Mutation: fixed-mesh pairwise volume mismatch rejected with Shape.
    let mut old_vol = old_ok;
    let mut new_vol = old_ok;
    old_vol[0].volume = 1;
    old_vol[1].volume = 2;
    new_vol[0].volume = 2;
    new_vol[1].volume = 1;
    assert_eq!(
        verify_2t_closed_entropy_step(&old_vol, &new_vol, LogPrecision::Bits64),
        Err(CertError::Shape)
    );
}

#[test]
fn one_d_positive_mass_wall_closures_and_native_slab_defect_match_staggered_witness() {
    // 1. Exact staggered dual-velocity witness:
    //    b = (1, -2, 3, 4), u = (0, 2, -1, 3, 0).
    //    force_scaled2 = [-(4-1), -(9-4), -(16-9)] = [-3, -5, -7] (sum = -15 = 1^2 - 4^2).
    //    b_dot_scaled2 = [2, -1, -22, 21].
    let b_stag = [1_i64, -2, 3, 4];
    let u_stag = [0_i64, 2, -1, 3, 0];
    let f_stag = [-3_i128, -5, -7];
    let bdot_stag = [2_i128, -1, -22, 21];
    let rec_stag = verify_1d_wall_staggered_work(&b_stag, &u_stag, &f_stag, &bdot_stag)
        .expect("1D staggered wall witness certifies exact pressure and zero work");
    assert_eq!(rec_stag.force(), &f_stag[..]);
    assert_eq!(rec_stag.b_dot(), &bdot_stag[..]);
    assert_eq!(rec_stag.summary().power_scale, 2);
    assert_eq!(
        rec_stag.summary().wall_pressure_diff_scaled2,
        I256::from_i128(-15)
    );
    // Exact 2 * P_kin = 2*(-3) + (-1)*(-5) + 3*(-7) = -22 (physical P_kin = -11).
    assert_eq!(
        rec_stag.summary().kinetic_power_scaled,
        I256::from_i128(-22)
    );
    assert_eq!(
        rec_stag.summary().magnetic_power_scaled,
        I256::from_i128(22)
    );

    // Mutations: nonzero wall velocity, perturbed force, or perturbed magnetic rate fail closed.
    let bad_u_stag = [1_i64, 2, -1, 3, 0];
    assert_eq!(
        verify_1d_wall_staggered_work(&b_stag, &bad_u_stag, &f_stag, &bdot_stag),
        Err(CertError::WallIdentityFailed)
    );
    let mut bad_f_stag = f_stag;
    bad_f_stag[1] += 1;
    assert_eq!(
        verify_1d_wall_staggered_work(&b_stag, &u_stag, &bad_f_stag, &bdot_stag),
        Err(CertError::WallIdentityFailed)
    );
    let mut bad_bdot_stag = bdot_stag;
    bad_bdot_stag[2] += 1;
    assert_eq!(
        verify_1d_wall_staggered_work(&b_stag, &u_stag, &f_stag, &bad_bdot_stag),
        Err(CertError::WallIdentityFailed)
    );

    // 2. Exact 1D positive-mass diagonal-SBP split-form closure on b = (1, -2, 3, 4, 2), u = (0, 2, -1, 3, 0).
    //    force_scaled4: [-2*(4-1), -(9-1), -(16-4), -(4-9), -2*(4-16)] = [-6, -8, -12, 5, 24].
    //    b_dot_scaled4:
    //      i=0: -2 * ((-4 - 0) + 0 + 1*2) = +4
    //      i=1: -((-3 - 0) + 2*(3 - 1) + (-2)*(-1)) = -(-3 + 4 + 2) = -3
    //      i=2: -((12 - (-4)) + (-1)*(4 - (-2)) + 3*(3 - 2)) = -(16 - 6 + 3) = -13
    //      i=3: -((0 - (-3)) + 3*(2 - 3) + 4*(0 - (-1))) = -(3 - 3 + 4) = -4
    //      i=4: -2 * ((0 - 12) + 0 + 2*(-3)) = -2 * (-18) = +36
    let b_sbp = [1_i64, -2, 3, 4, 2];
    let u_sbp = [0_i64, 2, -1, 3, 0];
    let f_sbp = [-6_i128, -8, -12, 5, 24];
    let bdot_sbp = [4_i128, -3, -13, -4, 36];
    let rec_sbp = verify_1d_wall_sbp_work(&b_sbp, &u_sbp, &f_sbp, &bdot_sbp)
        .expect("1D diagonal-SBP split-form closure certifies exact pressure and zero work");
    assert_eq!(rec_sbp.summary().power_scale, 8);
    assert_eq!(
        rec_sbp.summary().wall_pressure_diff_scaled2,
        I256::from_i128(1 - 4)
    );
    // Exact 8 * P_kin = 1*0*(-6) + 2*2*(-8) + 2*(-1)*(-12) + 2*3*5 + 1*0*24 = -32 + 24 + 30 = 22.
    assert_eq!(rec_sbp.summary().kinetic_power_scaled, I256::from_i128(22));
    assert_eq!(
        rec_sbp.summary().magnetic_power_scaled,
        I256::from_i128(-22)
    );

    // Mutations: corrupted force or magnetic rate entries fail closed.
    let mut bad_f_sbp = f_sbp;
    bad_f_sbp[2] += 1;
    assert_eq!(
        verify_1d_wall_sbp_work(&b_sbp, &u_sbp, &bad_f_sbp, &bdot_sbp),
        Err(CertError::WallIdentityFailed)
    );
    let mut bad_bdot_sbp = bdot_sbp;
    bad_bdot_sbp[2] += 1;
    assert_eq!(
        verify_1d_wall_sbp_work(&b_sbp, &u_sbp, &f_sbp, &bad_bdot_sbp),
        Err(CertError::WallIdentityFailed)
    );

    // 3. Exact native CT slab wall-defect audit on reversal witness b = (1, -2, 1, 0, 0):
    //    4 * F_nat = -1 (i.e. -1/4), 4 * F_phys = +2 (i.e. +1/2), 4 * r_wall = -3 (i.e. -3/4).
    let audit = audit_1d_native_slab_wall_defect(&[1, -2, 1, 0, 0]).expect("slab audit");
    assert_eq!(audit.native_resultant_scaled4, I256::from_i128(-1));
    assert_eq!(audit.physical_pressure_scaled4, I256::from_i128(2));
    assert_eq!(audit.wall_defect_scaled4, I256::from_i128(-3));
}

#[test]
fn two_temp_sonic_obstruction_trichotomy_and_curved_wedge_gate() {
    // 1. Weak-material s = 2 (a = 1/2, alpha = 5/2, J = 13/10, d = 3/8):
    //    Regime 1 interior minimum gives all-lambda exclusion (gap = 69/16384 > 0).
    let sonic_s2 = SonicObstructionParams {
        a_num: 1,
        a_den: 2,
        alpha_num: 5,
        alpha_den: 2,
        j_num: 13,
        j_den: 10,
        d_num: 3,
        d_den: 8,
    };
    assert_eq!(
        verify_2t_sonic_obstruction_all_lambda(sonic_s2),
        Ok(SonicObstructionVerdict::ExcludedAllLambdaInteriorMin)
    );
    // `d` is the full jump 1 - 5/8. Half of it misses the exclusion.
    assert_eq!(
        verify_2t_sonic_obstruction_all_lambda(SonicObstructionParams {
            d_den: 16,
            ..sonic_s2
        }),
        Ok(SonicObstructionVerdict::SonicMarginOpen)
    );

    // Sub-threshold s = 6/5 (J = 3/2, d = 1/8) stays open.
    let sonic_s65 = SonicObstructionParams {
        j_num: 3,
        j_den: 2,
        d_num: 1,
        d_den: 8,
        ..sonic_s2
    };
    assert_eq!(
        verify_2t_sonic_obstruction_all_lambda(sonic_s65),
        Ok(SonicObstructionVerdict::SonicMarginOpen)
    );

    // 2. Regime 2 (a = 1/10, alpha = 1 => a*alpha = 1/10 <= 3/22):
    //    boundary condition 48*(1/10)*d^2 > (3 - 16/10)*J^2 <=> 48 d^2 > 14 J^2.
    let reg2_excl = SonicObstructionParams {
        a_num: 1,
        a_den: 10,
        alpha_num: 1,
        alpha_den: 1,
        j_num: 10,
        j_den: 1,
        d_num: 6,
        d_den: 1,
    };
    assert_eq!(
        verify_2t_sonic_obstruction_all_lambda(reg2_excl),
        Ok(SonicObstructionVerdict::ExcludedAllLambdaBoundaryMin)
    );

    // 3. Regime 3 small-a collapse: a = 3/67, alpha = 5/2 collapses for ALL s > 1 (d < 3J/4).
    let reg3_collapse = SonicObstructionParams {
        a_num: 3,
        a_den: 67,
        alpha_num: 5,
        alpha_den: 2,
        j_num: 100,
        j_den: 1,
        d_num: 74,
        d_den: 1,
    };
    assert_eq!(
        verify_2t_sonic_obstruction_all_lambda(reg3_collapse),
        Ok(SonicObstructionVerdict::CollapsedSmallAForAllShocks)
    );
    // The collapse does not need Regime 2: a = 1/50, alpha = 7 has a*alpha = 7/50 > 3/22.
    assert_eq!(
        verify_2t_sonic_obstruction_all_lambda(SonicObstructionParams {
            a_num: 1,
            a_den: 50,
            alpha_num: 7,
            alpha_den: 1,
            ..sonic_s2
        }),
        Ok(SonicObstructionVerdict::CollapsedSmallAForAllShocks)
    );

    // 4. Curved-wedge real-root gate at s = 19/15 (d = 3/19), v = 4/7:
    //    u = 124/133, J = 28/19, p = 2*(9/133)*(12/133) = 216/17689,
    //    theta = (124/133)*(72/133)/2 = 4464/17689 => exact critical a = 1/5!
    let wedge_19_15 = CurvedWedgeGateParams {
        a_num: 1,
        a_den: 5,
        u_num: 124,
        u_den: 133,
        p_num: 216,
        p_den: 17_689,
        theta_num: 4_464,
        theta_den: 17_689,
    };
    assert_eq!(
        verify_curved_wedge_real_root_gate(wedge_19_15),
        Ok(CurvedWedgeVerdict::RealCurveAdmissible)
    );
    let mut wedge_obstructed = wedge_19_15;
    wedge_obstructed.a_num = 199;
    wedge_obstructed.a_den = 1_000;
    assert_eq!(
        verify_curved_wedge_real_root_gate(wedge_obstructed),
        Ok(CurvedWedgeVerdict::ObstructedNoRealRoot)
    );
    // At s = 6/5 (d = 1/8), v = 1/2: u = 15/16, p = 1/128, theta = 135/512 => a_crit = 16/135 > 1/10.
    let wedge_6_5_a10 = CurvedWedgeGateParams {
        a_num: 1,
        a_den: 10,
        u_num: 15,
        u_den: 16,
        p_num: 1,
        p_den: 128,
        theta_num: 135,
        theta_den: 512,
    };
    assert_eq!(
        verify_curved_wedge_real_root_gate(wedge_6_5_a10),
        Ok(CurvedWedgeVerdict::ObstructedNoRealRoot)
    );

    // Zero parameter fails closed with Domain.
    let mut bad_zero = sonic_s2;
    bad_zero.a_num = 0;
    assert_eq!(
        verify_2t_sonic_obstruction_all_lambda(bad_zero),
        Err(CertError::Domain)
    );

    // 5. Exact regime boundary 22 * a * alpha == 3 enters Regime 2 (not Regime 1), while
    //    exact exclusion equality stays open and exact Regime 3 equality a*(27 + 16*alpha) == 3 collapses.
    //    At a = 3/22, alpha = 1: 48 * (3/22) * d^2 == (3 - 48/22) * J^2 <=> 144 * d^2 == 18 * J^2 <=> 8 * d^2 == J^2.
    //    Take d = 1, J = 3 (8 < 9 => open) vs d = 2, J = 5 (32 > 25 => Regime 2 excluded).
    let reg2_edge = SonicObstructionParams {
        a_num: 3,
        a_den: 22,
        alpha_num: 1,
        alpha_den: 1,
        j_num: 5,
        j_den: 1,
        d_num: 2,
        d_den: 1,
    };
    assert_eq!(
        verify_2t_sonic_obstruction_all_lambda(reg2_edge),
        Ok(SonicObstructionVerdict::ExcludedAllLambdaBoundaryMin)
    );
    // Exact Regime 2 equality: a = 1/12, alpha = 1 => 48*(1/12)*d^2 == (3 - 4/3)*J^2 <=> 4 d^2 == (5/3) J^2.
    // Even simpler: a = 3/48 = 1/16, alpha = 1 => 3 d^2 == 2 J^2; or a = 1/16, alpha = 2 => 3 d^2 == 1 J^2;
    // a = 3/32, alpha = 1 => (9/2) d^2 == (3/2) J^2 <=> 3 d^2 == J^2;
    // a = 1/24, alpha = 1 => 2 d^2 == (7/3) J^2; a = 1/16, alpha = 3/2 => 3 d^2 == (3/2) J^2;
    // a = 3/40, alpha = 5/2 => a*alpha = 3/16 > 3/22. Pick a = 3/32, alpha = 1/2 (a*alpha = 3/64 <= 3/22):
    // 48 * (3/32) * d^2 == (3 - 16 * 3/64) * J^2 <=> (9/2) d^2 == (9/4) J^2 <=> 2 d^2 == J^2.
    // Pick a = 1/8, alpha = 1 (a*alpha = 1/8 <= 3/22): 6 d^2 == J^2.
    // Pick a = 3/32, alpha = 4/3 (a*alpha = 1/8 <= 3/22): (9/2) d^2 == J^2 => d = 2, J = 3 => 18 == 9? Wait: 9/2 * 4 = 18.
    // With a = 1/12, alpha = 3/2 (a*alpha = 1/8 <= 3/22): 48*(1/12)*d^2 = 4*d^2 == (3 - 2)*J^2 = J^2!
    // At d = 1, J = 2: 4*1 == 4 EXACT EQUALITY (and a*(27 + 24) = 51/12 > 3, so not collapsed).
    let reg2_eq = SonicObstructionParams {
        a_num: 1,
        a_den: 12,
        alpha_num: 3,
        alpha_den: 2,
        j_num: 2,
        j_den: 1,
        d_num: 1,
        d_den: 1,
    };
    assert_eq!(
        verify_2t_sonic_obstruction_all_lambda(reg2_eq),
        Ok(SonicObstructionVerdict::SonicMarginOpen)
    );
    // Exact Regime 3 collapse equality: a = 3/43, alpha = 1 => a*(27 + 16) == 3.
    let reg3_eq = SonicObstructionParams {
        a_num: 3,
        a_den: 43,
        alpha_num: 1,
        alpha_den: 1,
        j_num: 10,
        j_den: 1,
        d_num: 1,
        d_den: 1,
    };
    assert_eq!(
        verify_2t_sonic_obstruction_all_lambda(reg3_eq),
        Ok(SonicObstructionVerdict::CollapsedSmallAForAllShocks)
    );
    assert_eq!(
        verify_2t_sonic_obstruction_all_lambda(SonicObstructionParams {
            a_den: 42,
            ..reg3_eq
        }),
        Ok(SonicObstructionVerdict::SonicMarginOpen)
    );

    // 6. Word-edge u64::MAX parameters stay within U512 (<= 455 bits) and evaluate exact
    //    verdicts in both Regime 1 and Regime 2 without wrapping or spurious Overflow.
    let reg1_edge_excl = SonicObstructionParams {
        a_num: u64::MAX,
        a_den: 1,
        alpha_num: u64::MAX,
        alpha_den: u64::MAX,
        j_num: u64::MAX,
        j_den: u64::MAX,
        d_num: u64::MAX,
        d_den: u64::MAX,
    };
    assert_eq!(
        verify_2t_sonic_obstruction_all_lambda(reg1_edge_excl),
        Ok(SonicObstructionVerdict::ExcludedAllLambdaInteriorMin)
    );
    assert_eq!(
        verify_2t_sonic_obstruction_all_lambda(SonicObstructionParams {
            d_num: 1,
            j_den: 1,
            ..reg1_edge_excl
        }),
        Ok(SonicObstructionVerdict::SonicMarginOpen)
    );
    let reg2_edge_col = SonicObstructionParams {
        a_num: 1,
        a_den: u64::MAX,
        alpha_num: 1,
        alpha_den: u64::MAX,
        j_num: u64::MAX,
        j_den: u64::MAX,
        d_num: u64::MAX,
        d_den: u64::MAX,
    };
    assert_eq!(
        verify_2t_sonic_obstruction_all_lambda(reg2_edge_col),
        Ok(SonicObstructionVerdict::CollapsedSmallAForAllShocks)
    );
    // Scaled Regime 2 boundary check near u64::MAX: a = 1/10, alpha = 1, J = 10, d = 6 -> excluded.
    let k59 = 1_u64 << 59;
    assert_eq!(
        verify_2t_sonic_obstruction_all_lambda(SonicObstructionParams {
            a_num: k59,
            a_den: 10 * k59,
            alpha_num: k59,
            alpha_den: k59,
            j_num: 10 * k59,
            j_den: k59,
            d_num: 6 * k59,
            d_den: k59,
        }),
        Ok(SonicObstructionVerdict::ExcludedAllLambdaBoundaryMin)
    );
}

#[test]
fn pairwise_thermal_entropy_step_and_negative_controls() {
    // Valid positive 2T thermal/exchange step with rho = [2, 2] so 2 * e == 3 * rho * T <=> e == 3 * T:
    // heat flows L -> R (Te_L^+ = 35 > Te_R^+ = 32, q_lr = 15 > 0),
    // ions cool to electrons in L (Ti_L^+ = 40 > Te_L^+ = 35, ei_L: 135 -> 120) and
    // warm in R (Ti_R^+ = 28 < Te_R^+ = 32, ei_R: 72 -> 84).
    let valid = PairwiseThermalStepParams {
        rho: [2, 2],
        ei_old: [135, 72],
        ee_old: [105, 93],
        ei_new: [120, 84],
        ee_new: [105, 96],
        ti_new: [40, 28],
        te_new: [35, 32],
        q_lr: 15,
        nu_exch_num: 1,
    };
    verify_2t_pairwise_thermal_entropy_step(valid)
        .expect("dissipative conservative 2T thermal step passes");

    // Broken energy balance fails closed.
    let mut bad_energy = valid;
    bad_energy.ee_new[1] += 3;
    bad_energy.te_new[1] += 1;
    assert_eq!(
        verify_2t_pairwise_thermal_entropy_step(bad_energy),
        Err(CertError::ConservationFailed)
    );

    // Regression (P1): post-step temperatures decoupled from monatomic 2T EOS fail closed.
    let forged_eos = PairwiseThermalStepParams {
        rho: [2, 2],
        ei_old: [6, 6],
        ee_old: [6, 6],
        ei_new: [9, 6],
        ee_new: [3, 6],
        ti_new: [1, 2],
        te_new: [3, 2],
        q_lr: 0,
        nu_exch_num: 1,
    };
    assert_eq!(
        verify_2t_pairwise_thermal_entropy_step(forged_eos),
        Err(CertError::ConservationFailed)
    );

    // Uphill heat conduction fails closed (keep EOS exact: rho = [2, 2], e = 3*T).
    let uphill_cond = PairwiseThermalStepParams {
        rho: [2, 2],
        ei_old: [120, 90],
        ee_old: [105, 90],
        ei_new: [120, 90],
        ee_new: [90, 105],
        ti_new: [40, 30],
        te_new: [30, 35],
        q_lr: 15,
        nu_exch_num: 1,
    };
    assert_eq!(
        verify_2t_pairwise_thermal_entropy_step(uphill_cond),
        Err(CertError::OrderViolated)
    );

    // Anti-relaxation ion-electron exchange fails closed (EOS exact: ei rises while Ti^+ > Te^+).
    let anti_exch = PairwiseThermalStepParams {
        rho: [2, 2],
        ei_old: [105, 90],
        ee_old: [105, 90],
        ei_new: [120, 90],
        ee_new: [90, 90],
        ti_new: [40, 30],
        te_new: [30, 30],
        q_lr: 0,
        nu_exch_num: 1,
    };
    assert_eq!(
        verify_2t_pairwise_thermal_entropy_step(anti_exch),
        Err(CertError::OrderViolated)
    );

    // Regression (P1): u64::MAX-scale anti-relaxation must fail closed without i128 overflow.
    // Pick exact multiples of 3 near u64::MAX with rho = 2 (2 * e == 3 * 2 * T <=> e == 3 * T).
    let t_hi = u64::MAX / 3;
    let e_hi = t_hi * 3;
    let max_anti_exch = PairwiseThermalStepParams {
        rho: [2, 2],
        ei_old: [e_hi, 3],
        ee_old: [3, 3],
        ei_new: [3, 3],
        ee_new: [e_hi, 3],
        ti_new: [1, 1],
        te_new: [t_hi, 1],
        q_lr: 0,
        nu_exch_num: 1,
    };
    assert_eq!(
        verify_2t_pairwise_thermal_entropy_step(max_anti_exch),
        Err(CertError::OrderViolated)
    );

    // Zero exchange coefficient requires unchanged ion internal energy.
    let mut zero_nu = valid;
    zero_nu.nu_exch_num = 0;
    assert_eq!(
        verify_2t_pairwise_thermal_entropy_step(zero_nu),
        Err(CertError::ConservationFailed)
    );
}
