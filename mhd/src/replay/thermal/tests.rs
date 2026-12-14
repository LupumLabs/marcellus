use proptest::prelude::*;

use super::{
    BraginskiiTensorSpec, COEFF_LIMIT, MAX_BRAGINSKII_OFFSET, MAX_ENTROPY_FRAC_BITS, STATE_LIMIT,
    ThermalFluxEdge, ThermalGraphEdge, ThermalReject, ThermalReplayError, ThermalReplayWorkspace,
    U256, verify_braginskii_expanded_u256, verify_braginskii_factor_dag_u256,
    verify_thermal_entropy_u256, verify_thermal_flux, verify_thermal_scalar_barrier,
};

#[test]
fn u256_exact_arithmetic_and_overflow_negative_controls() {
    let max = U256 {
        hi: u128::MAX,
        lo: u128::MAX,
    };
    assert_eq!(max.checked_mul(U256::ONE), Some(max));
    assert_eq!(max.checked_mul(U256::from_u128(2)), None);
    assert_eq!(max.checked_add(U256::ONE), None);
    assert_eq!(U256::ZERO.checked_sub(U256::ONE), None);

    // (2^128 - 1)^2 = 2^256 - 2^129 + 1 = (hi = 2^128 - 2, lo = 1).
    let a = U256::from_u128(u128::MAX);
    assert_eq!(
        a.checked_mul(a),
        Some(U256 {
            hi: u128::MAX - 1,
            lo: 1,
        })
    );
    assert_eq!(
        U256::from_u128(1).checked_shl_small(64),
        Some(U256::from_u128(1_u128 << 64))
    );
    assert_eq!(
        U256 {
            hi: 1_u128 << 127,
            lo: 0
        }
        .checked_shl_small(1),
        None
    );
    assert_eq!(U256::ONE.checked_shl_small(65), None);
}

#[test]
fn flux_replay_accepts_exact_and_rejects_duplicates_uphill_and_imbalance() {
    let mut ws = ThermalReplayWorkspace::new(4).unwrap();
    // Exact 2-node BE: C=(1,1), y=(30,15), g=1 => x=(25,20), H_{01}=5, exact residual 0.
    let c = [1_u64, 1];
    let y = [30_u64, 15];
    let x = [25_u64, 20];
    let exact_edge = [ThermalFluxEdge {
        i: 0,
        j: 1,
        conductance: 1,
        heat: 5,
        tol: 0,
    }];
    ws.verify_flux(&c, &y, &x, &exact_edge).unwrap();

    // Positive-tolerance approximate flux acceptance: H = 6 differs from g * dx = 5 by 1 <= tol,
    // still guaranteeing exact DMP, energy conservation, and Delta S >= 0.
    let approx_edge = [ThermalFluxEdge {
        i: 0,
        j: 1,
        conductance: 1,
        heat: 6,
        tol: 1,
    }];
    ws.verify_flux(&c, &[31, 14], &x, &approx_edge).unwrap();

    // Duplicate edge (0, 1) must be rejected (fixes prototype omission).
    let dup_edges = [
        ThermalFluxEdge {
            i: 0,
            j: 1,
            conductance: 1,
            heat: 3,
            tol: 10,
        },
        ThermalFluxEdge {
            i: 0,
            j: 1,
            conductance: 1,
            heat: 2,
            tol: 10,
        },
    ];
    assert_eq!(
        ws.verify_flux(&c, &y, &x, &dup_edges),
        Err(ThermalReplayError::Rejected(
            ThermalReject::DuplicateOrUnsortedEdge(1)
        ))
    );

    // Unsorted edges must be rejected.
    let c3 = [1_u64, 1, 1];
    let y3 = [30_u64, 20, 10];
    let x3 = [25_u64, 20, 15];
    let unsorted = [
        ThermalFluxEdge {
            i: 1,
            j: 2,
            conductance: 1,
            heat: 5,
            tol: 0,
        },
        ThermalFluxEdge {
            i: 0,
            j: 1,
            conductance: 1,
            heat: 5,
            tol: 0,
        },
    ];
    assert_eq!(
        ws.verify_flux(&c3, &y3, &x3, &unsorted),
        Err(ThermalReplayError::Rejected(
            ThermalReject::DuplicateOrUnsortedEdge(1)
        ))
    );

    // downhill-cut obstruction: y=(2,1,3), x=(3,2,1) satisfies DMP and energy
    // conservation, yet forces uphill H_{01} = -1 on the 3-node path.
    let uphill_edges = [
        ThermalFluxEdge {
            i: 0,
            j: 1,
            conductance: 1,
            heat: -1,
            tol: 10,
        },
        ThermalFluxEdge {
            i: 1,
            j: 2,
            conductance: 1,
            heat: -2,
            tol: 10,
        },
    ];
    assert_eq!(
        ws.verify_flux(&[1, 1, 1], &[2, 1, 3], &[3, 2, 1], &uphill_edges),
        Err(ThermalReplayError::Rejected(ThermalReject::UphillHeatFlow(
            0
        )))
    );

    // Zero conductance with nonzero heat must be rejected.
    let zero_g = [ThermalFluxEdge {
        i: 0,
        j: 1,
        conductance: 0,
        heat: 5,
        tol: 10,
    }];
    assert_eq!(
        ws.verify_flux(&c, &y, &x, &zero_g),
        Err(ThermalReplayError::Rejected(
            ThermalReject::ZeroConductanceNonzeroHeat(0)
        ))
    );

    // Constitutive tolerance check rejects excess error.
    let tight_tol = [ThermalFluxEdge {
        i: 0,
        j: 1,
        conductance: 2,
        heat: 5,
        tol: 4,
    }];
    assert_eq!(
        ws.verify_flux(&c, &y, &x, &tight_tol),
        Err(ThermalReplayError::Rejected(
            ThermalReject::ConstitutiveToleranceExceeded(0)
        ))
    );

    // Nonzero nodal balance must be rejected.
    let bad_bal = [ThermalFluxEdge {
        i: 0,
        j: 1,
        conductance: 1,
        heat: 4,
        tol: 2,
    }];
    assert_eq!(
        ws.verify_flux(&c, &y, &x, &bad_bal),
        Err(ThermalReplayError::Rejected(
            ThermalReject::BalanceViolation(0)
        ))
    );

    // State/capacity caps and scratch size checks.
    assert_eq!(
        verify_thermal_flux(&[1], &[STATE_LIMIT], &[1], &[], &mut [0]),
        Err(ThermalReject::StateCapExceeded(0))
    );
    assert_eq!(
        verify_thermal_flux(&[COEFF_LIMIT], &[1], &[1], &[], &mut [0]),
        Err(ThermalReject::CapacityCapExceeded(0))
    );
    assert_eq!(
        verify_thermal_flux(&[1, 1], &[1, 1], &[1, 1], &[], &mut [0]),
        Err(ThermalReject::ScratchTooSmall)
    );
}

#[test]
fn scalar_barrier_and_u256_entropy_margin_fixture() {
    let mut ws = ThermalReplayWorkspace::new(4).unwrap();
    // exact dyadic fixture (scaled by 1024):
    // C = (1, 1), g = 1, y = (2048, 1024), x_tilde = (1707, 1365).
    // Residuals: r_0 = (1707 - 2048) + (1707 - 1365) = -341 + 342 = +1,
    //            r_1 = (1365 - 1024) - 342 = +341 - 342 = -1.
    let c = [1_u64, 1];
    let y = [2048_u64, 1024];
    let x = [1707_u64, 1365];
    let edges = [ThermalGraphEdge {
        i: 0,
        j: 1,
        conductance: 1,
    }];

    // Scalar barrier |r_i| <= 1 * c_i passes, tighter 0 fails.
    ws.verify_scalar_barrier(&c, &y, &x, &edges, 1, 1).unwrap();
    // Both graph verifiers must reject out-of-range endpoints and duplicate edges
    // independently of residual arithmetic (constant state y = x = [10, 10]).
    let oob_edges = [ThermalGraphEdge {
        i: 0,
        j: 2,
        conductance: 1,
    }];
    assert_eq!(
        ws.verify_scalar_barrier(&c, &[10, 10], &[10, 10], &oob_edges, 0, 1),
        Err(ThermalReplayError::Rejected(
            ThermalReject::InvalidNodeIndex(0)
        ))
    );
    assert_eq!(
        ws.verify_entropy_u256(
            &c,
            &[10, 10],
            &[10, 10],
            &oob_edges,
            1,
            &[0, 0],
            &[0],
            &[0, 0],
        ),
        Err(ThermalReplayError::Rejected(
            ThermalReject::InvalidNodeIndex(0)
        ))
    );
    let dup_graph_edges = [
        ThermalGraphEdge {
            i: 0,
            j: 1,
            conductance: 1,
        },
        ThermalGraphEdge {
            i: 0,
            j: 1,
            conductance: 1,
        },
    ];
    assert_eq!(
        ws.verify_scalar_barrier(&c, &[10, 10], &[10, 10], &dup_graph_edges, 0, 1),
        Err(ThermalReplayError::Rejected(
            ThermalReject::DuplicateOrUnsortedEdge(1)
        ))
    );
    assert_eq!(
        ws.verify_entropy_u256(
            &c,
            &[10, 10],
            &[10, 10],
            &dup_graph_edges,
            1,
            &[0, 0],
            &[0, 0],
            &[0, 0],
        ),
        Err(ThermalReplayError::Rejected(
            ThermalReject::DuplicateOrUnsortedEdge(1)
        ))
    );
    assert_eq!(
        ws.verify_scalar_barrier(&c, &y, &x, &edges, 0, 1),
        Err(ThermalReplayError::Rejected(
            ThermalReject::BarrierViolation(0)
        ))
    );
    assert_eq!(
        verify_thermal_scalar_barrier(&c, &y, &x, &edges, 1, 0, &mut [0; 2]),
        Err(ThermalReject::ZeroBarrierDenominator)
    );
    // Nonunit denominator whose left cross-product is exactly 2^128 (> u128::MAX):
    // c = 2^31, y = 1, x = 2^34 + 1 => |r| = 2^65; eps = 1 / 2^63 => |r| * eps_den = 2^128 > 2^31.
    let big_c = [1_u64 << 31];
    let big_y = [1_u64];
    let big_x = [(1_u64 << 34) + 1];
    assert_eq!(
        verify_thermal_scalar_barrier(&big_c, &big_y, &big_x, &[], 1, 1_u64 << 63, &mut [0; 1]),
        Err(ThermalReject::BarrierViolation(0))
    );
    // Exact boundary with nonunit denominator eps = 2^35 / 2 = 2^34 passes:
    // |r| * 2 = 2^66 == 2^35 * 2^31.
    verify_thermal_scalar_barrier(&big_c, &big_y, &big_x, &[], 1_u64 << 35, 2, &mut [0; 1])
        .unwrap();
    // Entropy U256 boundary where cross-products strictly exceed u128::MAX (~2^145):
    // c = 2^31, y = 1, x = 2^41 => den = 2 * 2^41 * 2^41 = 2^83,
    // rhs = 2^32 * 2^31 * (2^41 - 1)^2 = 2^145 - 2^105 + 2^63 > u128::MAX.
    // Largest valid temporal witness is t_max = floor(rhs / 2^83) = 2^62 - 2^22.
    let ent_c = [1_u64 << 31];
    let ent_y = [1_u64];
    let ent_x = [1_u64 << 41];
    let t_max: u128 = (1_u128 << 62) - (1_u128 << 22);
    assert_eq!(
        verify_thermal_entropy_u256(
            &ent_c,
            &ent_y,
            &ent_x,
            &[],
            MAX_ENTROPY_FRAC_BITS,
            &[t_max],
            &[],
            &[0],
            &mut [0; 1],
        ),
        Ok(t_max)
    );
    assert_eq!(
        verify_thermal_entropy_u256(
            &ent_c,
            &ent_y,
            &ent_x,
            &[],
            MAX_ENTROPY_FRAC_BITS,
            &[t_max + 1],
            &[],
            &[0],
            &mut [0; 1],
        ),
        Err(ThermalReject::TemporalEntropyWitnessInvalid(0))
    );
    // Reusing the same workspace after a failed check overwrites all scratch slots cleanly.
    ws.verify_flux(
        &[1, 1],
        &[30, 15],
        &[25, 20],
        &[ThermalFluxEdge {
            i: 0,
            j: 1,
            conductance: 1,
            heat: 5,
            tol: 0,
        }],
    )
    .unwrap();

    // Exact 2^32 dyadic entropy margin witnesses:
    // temporal_lowers = [71_429_095, 134_021_144], spatial_lowers = [215_598_582],
    // residual_uppers = [0 (since r_0 = +1 > 0), 3_146_497 (upper bound on 2^32 / 1365)].
    // Also test with conservative symmetric residual_uppers = [2_516_091, 3_146_497] from report.
    let margin_report = ws
        .verify_entropy_u256(
            &c,
            &y,
            &x,
            &edges,
            MAX_ENTROPY_FRAC_BITS,
            &[71_429_095, 134_021_144],
            &[215_598_582],
            &[2_516_091, 3_146_497],
        )
        .unwrap();
    assert_eq!(margin_report, 415_386_233);

    // Tighter one-sided residual witness (only r_1 < 0 subtracts from Delta S).
    let margin_tight = ws
        .verify_entropy_u256(
            &c,
            &y,
            &x,
            &edges,
            MAX_ENTROPY_FRAC_BITS,
            &[71_429_095, 134_021_144],
            &[215_598_582],
            &[0, 3_146_497],
        )
        .unwrap();
    assert_eq!(margin_tight, 417_902_324);

    // Inflating any lower witness by +1 must be rejected.
    assert_eq!(
        ws.verify_entropy_u256(
            &c,
            &y,
            &x,
            &edges,
            MAX_ENTROPY_FRAC_BITS,
            &[71_429_096, 134_021_144],
            &[215_598_582],
            &[0, 3_146_497],
        ),
        Err(ThermalReplayError::Rejected(
            ThermalReject::TemporalEntropyWitnessInvalid(0)
        ))
    );
    assert_eq!(
        ws.verify_entropy_u256(
            &c,
            &y,
            &x,
            &edges,
            MAX_ENTROPY_FRAC_BITS,
            &[71_429_095, 134_021_144],
            &[215_598_583],
            &[0, 3_146_497],
        ),
        Err(ThermalReplayError::Rejected(
            ThermalReject::SpatialEntropyWitnessInvalid(0)
        ))
    );
    // Deflating negative-residual upper witness by -1 must be rejected.
    assert_eq!(
        ws.verify_entropy_u256(
            &c,
            &y,
            &x,
            &edges,
            MAX_ENTROPY_FRAC_BITS,
            &[71_429_095, 134_021_144],
            &[215_598_582],
            &[0, 3_146_496],
        ),
        Err(ThermalReplayError::Rejected(
            ThermalReject::ResidualEntropyWitnessInvalid(1)
        ))
    );

    // negative-entropy counterexample near equilibrium:
    // y = (16, 16), x = (17, 15), C = (1, 1), g = 1 => r = (3, -3), Delta S = ln(255/256) < 0.
    // Even exact upper bounds on temporal+spatial fail to cover |r_1|/x_1 = 3/15 = 1/5.
    let res = verify_thermal_entropy_u256(
        &[1, 1],
        &[16, 16],
        &[17, 15],
        &edges,
        16,
        &[113, 128],  // <= 2^16 / (2*17*17), 2^16 / (2*15*16)
        &[1028],      // <= 2^16 * 4 / (17*15)
        &[0, 13_108], // >= 2^16 * 3 / 15 = 13107.2
        &mut [0; 2],
    );
    assert_eq!(res, Err(ThermalReject::EntropyMarginViolation));
}

#[test]
fn braginskii_expanded_and_factor_dag_u256_fixtures() {
    // 20/8 expanded 6-moment fixture.
    let expanded = BraginskiiTensorSpec {
        b: [999_983, 314_159, -271_829],
        h: [1, 16, 3],
        kp: 1,
        kl: 1_000_000,
        qk: 1,
        floor: [8000, 157, -725],
    };
    verify_braginskii_expanded_u256(expanded).unwrap();

    // Perturbing the floor by 1 must fail.
    let mut bad_floor = expanded;
    bad_floor.floor[0] = 7999;
    assert_eq!(
        verify_braginskii_expanded_u256(bad_floor),
        Err(ThermalReject::BraginskiiSpecInvalid)
    );

    // 48/24 offset-boundary factor-DAG fixture (unreduced corner denominator > 256 bits).
    let factor = BraginskiiTensorSpec {
        b: [
            281_474_976_710_639,
            140_737_488_355_347,
            -70_368_744_177_657,
        ],
        h: [1_048_575, 16_777_200, 3_145_725],
        kp: 4294,
        kl: 4_294_000_000,
        qk: 4_294_967_295,
        floor: [8000, 250, -667],
    };
    verify_braginskii_factor_dag_u256(factor).unwrap();

    // Coprime 48/24 factor-DAG fixture whose reduced common denominator is 280 bits (> 256 bits).
    let wide_reduced_factor = BraginskiiTensorSpec {
        b: [
            281_474_976_710_597,
            219_902_325_555_131,
            -175_921_860_444_157,
        ],
        h: [8_388_593, 16_777_199, 10_644_169],
        kp: 4294,
        kl: 4_294_000_000,
        qk: 4_294_967_291,
        floor: [1000, 390, -493],
    };
    verify_braginskii_factor_dag_u256(wide_reduced_factor).unwrap();

    // Offset cap overflow on floor + 1 > MAX_BRAGINSKII_OFFSET must fail cleanly.
    let mut bad_offset = factor;
    bad_offset.floor[0] = MAX_BRAGINSKII_OFFSET;
    assert_eq!(
        verify_braginskii_factor_dag_u256(bad_offset),
        Err(ThermalReject::BraginskiiSpecInvalid)
    );
}

proptest! {
    #[test]
    fn flux_replay_enforces_exact_dmp_conservation_and_entropy_on_random_2node_systems(
        c0 in 1_u64..1000,
        c1 in 1_u64..1000,
        x0 in 1_u64..5000,
        x1 in 1_u64..5000,
        g in 1_u64..500,
    ) {
        // Construct exact backward-Euler pair from output (x0, x1):
        // y0 = x0 + (g * (x0 - x1)) / c0 requires divisibility; instead scale by c0*c1!
        let h_flux = (g as i128) * ((x0 as i128) - (x1 as i128));
        let scale = (c0 as i128) * (c1 as i128);
        let x0s = (x0 as i128) * scale;
        let x1s = (x1 as i128) * scale;
        let h_scaled = h_flux * scale;
        let y0s = x0s + h_scaled / (c0 as i128);
        let y1s = x1s - h_scaled / (c1 as i128);
        if y0s > 0 && y1s > 0 && (y0s as u64) < STATE_LIMIT && (y1s as u64) < STATE_LIMIT {
            let mut bal = [0_i128; 2];
            let edges = [ThermalFluxEdge {
                i: 0,
                j: 1,
                conductance: g,
                heat: h_scaled,
                tol: 0,
            }];
            prop_assert_eq!(
                verify_thermal_flux(
                    &[c0, c1],
                    &[y0s as u64, y1s as u64],
                    &[x0s as u64, x1s as u64],
                    &edges,
                    &mut bal,
                ),
                Ok(())
            );
            // Verify DMP, conservation, and Boltzmann entropy non-decrease directly.
            let lo = (y0s.min(y1s)) as u64;
            let hi = (y0s.max(y1s)) as u64;
            prop_assert!(lo <= x0s as u64 && (x0s as u64) <= hi);
            prop_assert!(lo <= x1s as u64 && (x1s as u64) <= hi);
            prop_assert_eq!(
                (c0 as i128) * x0s + (c1 as i128) * x1s,
                (c0 as i128) * y0s + (c1 as i128) * y1s
            );
            let ds = (c0 as f64) * ((x0s as f64) / (y0s as f64)).ln()
                + (c1 as f64) * ((x1s as f64) / (y1s as f64)).ln();
            prop_assert!(ds >= -1e-12);
        }
    }
}
