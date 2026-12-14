use super::{
    FIELD_CAP, I256, NeutralError, OrientationAxis, PeriodicGrid, RationalScale, SCALE_CAP,
    kernel::{u256_add, u256_from_u128, u256_mul},
    verify_global_projector_stage, verify_neutral_stage, verify_three_stage_global_sweep,
};

fn cs4(l: usize) -> i64 {
    [1, 0, -1, 0][l & 3]
}

fn sn4(l: usize) -> i64 {
    [0, 1, 0, -1][l & 3]
}

fn parity(l: usize) -> i64 {
    if (l & 1) != 0 { -1 } else { 1 }
}

fn idx(grid: PeriodicGrid, x: usize, y: usize, z: usize) -> usize {
    grid.checked_index(x, y, z).expect("coordinates in bounds")
}

/// Build the Beltrami + blind state oriented along `axis` in x-fastest order by
/// cyclically permuting `(b, c, a) = ((axis + 1) % 3, (axis + 2) % 3, axis)`:
/// `B_b = 4 (C - S) + blind_factor * (-1)^{x_c}`, `B_c = 4 (-C + S) + blind_factor * (-1)^{x_b}`,
/// `B_a = 8 C` where `C = cos(pi/2 * (x_b + x_c))`, `S = sin(pi/2 * (x_b + x_c))`.
fn beltrami_blind_state_axis(
    grid: PeriodicGrid,
    axis: OrientationAxis,
    blind_factor: i64,
) -> Vec<[i64; 3]> {
    let a = axis as usize;
    let b = (a + 1) % 3;
    let c = (a + 2) % 3;
    let [nx, ny, nz] = grid.extents;
    let mut out = vec![[0_i64; 3]; nx * ny * nz];
    for z in 0..nz {
        for y in 0..ny {
            for x in 0..nx {
                let coords = [x, y, z];
                let cb = coords[b];
                let cc = coords[c];
                let cos_v = cs4(cb + cc);
                let sin_v = sn4(cb + cc);
                let mut v = [0_i64; 3];
                v[b] = 4 * (cos_v - sin_v) + blind_factor * parity(cc);
                v[c] = 4 * (-cos_v + sin_v) + blind_factor * parity(cb);
                v[a] = 8 * cos_v;
                out[idx(grid, x, y, z)] = v;
            }
        }
    }
    out
}

/// Build the exact `axis`-oriented blind EMF `E_a = ((-1)^{x_b} - (-1)^{x_c}) / 2`.
fn electric_axis(grid: PeriodicGrid, axis: OrientationAxis) -> Vec<i64> {
    let a = axis as usize;
    let b = (a + 1) % 3;
    let c = (a + 2) % 3;
    let [nx, ny, nz] = grid.extents;
    let mut out = vec![0_i64; nx * ny * nz];
    for z in 0..nz {
        for y in 0..ny {
            for x in 0..nx {
                let coords = [x, y, z];
                let pb = parity(coords[b]);
                let pc = parity(coords[c]);
                out[idx(grid, x, y, z)] = if pb == pc {
                    0
                } else if pb > pc {
                    1
                } else {
                    -1
                };
            }
        }
    }
    out
}

#[test]
fn i256_u256_and_grid_index_invariants() {
    assert!(I256::ZERO.is_zero());
    assert!(I256::ZERO.is_nonneg());
    assert!(!I256::ZERO.is_negative());
    assert_eq!(I256::ZERO.neg(), I256::ZERO);
    // Negative zero is canonicalized to positive zero.
    assert_eq!(I256::from_sign_mag(true, [0, 0, 0, 0]), I256::ZERO);
    assert!(I256::from_sign_mag(true, [0, 0, 0, 0]).is_nonneg());

    let a = I256::from_i128(i128::MAX);
    let b = I256::from_i128(i128::MIN);
    assert_eq!(a.checked_add(b), Some(I256::from_i128(-1)));
    assert_eq!(b.checked_add(a), Some(I256::from_i128(-1)));
    assert_eq!(a.checked_sub(a), Some(I256::ZERO));
    assert_eq!(b.checked_sub(b), Some(I256::ZERO));

    let big_pos = I256::from_i128(1_i128 << 100);
    let big_neg = I256::from_i128(-(1_i128 << 100));
    let prod = big_pos.checked_mul(big_neg).expect("2^200 fits in I256");
    assert!(prod.is_negative());
    assert_eq!(prod.magnitude(), [0, 0, 0, 1 << 8]);
    assert_eq!(prod.checked_add(prod.neg()), Some(I256::ZERO));

    let max_u = [u64::MAX, u64::MAX, u64::MAX, u64::MAX];
    assert_eq!(u256_add(max_u, [1, 0, 0, 0]), None);
    assert_eq!(u256_mul(max_u, [2, 0, 0, 0]), None);
    assert_eq!(I256::from_u256(max_u).checked_add(I256::from_i128(1)), None);
    assert_eq!(
        I256::from_u256([0, 0, 1, 0]).checked_mul(I256::from_u256([0, 0, 1, 0])),
        None
    );

    let g = PeriodicGrid {
        extents: [3, 4, 2],
        spacing: [1, 2, 3],
    };
    assert_eq!(g.checked_index(2, 3, 1), Some(23));
    assert_eq!(g.checked_index(3, 0, 0), None);
    assert_eq!(g.checked_index(0, 4, 0), None);
    assert_eq!(g.checked_index(0, 0, 2), None);
}

#[test]
fn beltrami_plus_blind_global_projector_certifies_across_all_three_axes() {
    // Nonzero-D (P_a != 0, S != 0) global rank-1 projector witnesses on all three orientation axes:
    // B^- = 4 B_0 + 2 c, B^+ = 4 B_0 + c (exact 3/4 blind energy loss), tau = 1, alpha = 1/4.
    let cases = [
        (OrientationAxis::X, [2, 4, 4]),
        (OrientationAxis::Y, [4, 3, 4]),
        (OrientationAxis::Z, [4, 4, 2]),
        (OrientationAxis::Z, [8, 4, 3]),
    ];
    for (axis, extents) in cases {
        let grid = PeriodicGrid {
            extents,
            spacing: [1, 1, 1],
        };
        let cells = (extents[0] * extents[1] * extents[2]) as u128;
        let before = beltrami_blind_state_axis(grid, axis, 2);
        let after = beltrami_blind_state_axis(grid, axis, 1);
        let emf_a = electric_axis(grid, axis);
        let tau = RationalScale { num: 1, den: 1 };
        let alpha = RationalScale { num: 1, den: 4 };

        let receipt =
            verify_global_projector_stage(grid, axis, tau, alpha, &before, &after, &emf_a)
                .expect("Beltrami+blind global rank-1 projector stage certifies");
        assert_eq!(receipt.grid(), grid);
        assert_eq!(receipt.tau(), tau);
        assert_eq!(receipt.alpha(), Some(alpha));
        let sum = receipt.summary();
        assert_eq!(sum.axis, axis as u8);
        // Exact invariants: loss = 6 * cells, delta_norm = 2 * cells, work = 2 * cells,
        // D = 512 * cells, S = 256 * cells.
        assert_eq!(sum.energy_loss, u256_from_u128(6 * cells));
        assert_eq!(sum.delta_norm_sq, u256_from_u128(2 * cells));
        assert_eq!(sum.work, u256_from_u128(2 * cells));
        assert_eq!(sum.dual_norm_sq, u256_from_u128(512 * cells));
        assert_eq!(
            sum.dual_current_dot,
            I256::from_u256(u256_from_u128(256 * cells))
        );

        // Wrong damping alpha = 1/2 fails ProjectorLawMismatch while general neutral CT accepts.
        assert_eq!(
            verify_global_projector_stage(
                grid,
                axis,
                tau,
                RationalScale { num: 1, den: 2 },
                &before,
                &after,
                &emf_a,
            ),
            Err(NeutralError::ProjectorLawMismatch)
        );
        let gen_rec = verify_neutral_stage(grid, axis, tau, &before, &after, &emf_a)
            .expect("general neutral CT accepts");
        assert_eq!(gen_rec.alpha(), None);
        assert_eq!(gen_rec.summary(), sum);
    }
}

#[test]
fn anisotropic_three_stage_global_sweep_damps_all_three_axes_with_distinct_spacings() {
    // Anisotropic [2, 2, 2] grid with all three spacings distinct: h = [2, 3, 5] (h^2 = [4, 9, 25]).
    // Superpose three independent 2D blind checkerboard modes, each decoupled from the other two axes:
    //   M_x(y, z) = (0, w * (-1)^z, r * (-1)^y)   damped by stage X (axis 0)
    //   M_y(z, x) = (s * (-1)^z, 0, t * (-1)^x)   damped by stage Y (axis 1)
    //   M_z(x, y) = (u * (-1)^y, v * (-1)^x, 0)   damped by stage Z (axis 2)
    // With tau = 1/1, alpha = 1/2, each component amplitude decays from (1 + 2 * h_k^2) to 1:
    //   h_0^2 = 4 -> 9 -> 1,  h_1^2 = 9 -> 19 -> 1,  h_2^2 = 25 -> 51 -> 1.
    // All three stages have P_a = 0 (D == 0 zero-dual branch), nonzero EMF, and positive loss.
    let grid = PeriodicGrid {
        extents: [2, 2, 2],
        spacing: [2, 3, 5],
    };
    let build_state = |mx: (i64, i64), my: (i64, i64), mz: (i64, i64)| -> Vec<[i64; 3]> {
        let mut s = vec![[0_i64; 3]; 8];
        for z in 0..2 {
            for y in 0..2 {
                for x in 0..2 {
                    let (px, py, pz) = (parity(x), parity(y), parity(z));
                    s[idx(grid, x, y, z)] = [
                        my.0 * pz + mz.0 * py,
                        mx.0 * pz + mz.1 * px,
                        mx.1 * py + my.1 * px,
                    ];
                }
            }
        }
        s
    };

    let b0 = build_state((19, 51), (9, 51), (9, 19));
    let b1 = build_state((1, 1), (9, 51), (9, 19));
    let b2 = build_state((1, 1), (1, 1), (9, 19));
    let b3 = build_state((1, 1), (1, 1), (1, 1));

    let mut ex = vec![0_i64; 8];
    let mut ey = vec![0_i64; 8];
    let mut ez = vec![0_i64; 8];
    for z in 0..2 {
        for y in 0..2 {
            for x in 0..2 {
                let q = idx(grid, x, y, z);
                ex[q] = 25 * parity(y) - 9 * parity(z);
                ey[q] = 4 * parity(z) - 25 * parity(x);
                ez[q] = 9 * parity(x) - 4 * parity(y);
            }
        }
    }

    let tau = [RationalScale { num: 1, den: 1 }; 3];
    let alpha = [RationalScale { num: 1, den: 2 }; 3];
    let sweep =
        verify_three_stage_global_sweep(grid, tau, alpha, [&b0, &b1, &b2, &b3], [&ex, &ey, &ez])
            .expect("anisotropic 3-stage global sweep certifies across all three axes");

    // Per-axis exact Hodge losses on 8 cells:
    //   Stage X: 8 * (9 * (19^2 - 1) + 25 * (51^2 - 1)) = 8 * (3240 + 65000) = 545_920
    //   Stage Y: 8 * (4 * (9^2 - 1)  + 25 * (51^2 - 1)) = 8 * (320  + 65000) = 522_560
    //   Stage Z: 8 * (4 * (9^2 - 1)  + 9  * (19^2 - 1)) = 8 * (320  + 3240)  = 28_480
    assert_eq!(sweep.stages()[0].summary().dual_norm_sq, [0, 0, 0, 0]);
    assert_eq!(sweep.stages()[1].summary().dual_norm_sq, [0, 0, 0, 0]);
    assert_eq!(sweep.stages()[2].summary().dual_norm_sq, [0, 0, 0, 0]);
    assert_eq!(
        sweep.stages()[0].summary().energy_loss,
        u256_from_u128(545_920)
    );
    assert_eq!(
        sweep.stages()[1].summary().energy_loss,
        u256_from_u128(522_560)
    );
    assert_eq!(
        sweep.stages()[2].summary().energy_loss,
        u256_from_u128(28_480)
    );
    assert_eq!(
        sweep.total_energy_loss(),
        u256_from_u128(545_920 + 522_560 + 28_480)
    );
    // Cross-check the 1 / (2 * V) normalization against HallCtDiagnostics::magnetic_energy.
    let to_f64 = |rows: &[[i64; 3]]| -> Vec<[f64; 3]> {
        rows.iter()
            .map(|r| [r[0] as f64, r[1] as f64, r[2] as f64])
            .collect()
    };
    let spec = crate::hall_ct::HallCtSpec {
        extents: grid.extents,
        spacing: grid.spacing.map(f64::from),
        hall_coefficient: vec![0.0; 8],
        resistivity: 0.0,
    };
    let model = std::sync::Arc::new(
        crate::hall_ct::HallCtModel::new(spec, crate::hall_ct::HallCtGridLimits { max_sites: 8 })
            .expect("valid HallCtModel"),
    );
    let s0 = crate::hall_ct::HallCtState::new(std::sync::Arc::clone(&model), to_f64(&b0), 0.0, 0.0)
        .expect("valid b0 state");
    let s3 =
        crate::hall_ct::HallCtState::new(model, to_f64(&b3), 0.0, 0.0).expect("valid b3 state");
    let e0 = s0.diagnostics().expect("b0 diagnostics").magnetic_energy;
    let e3 = s3.diagnostics().expect("b3 diagnostics").magnetic_energy;
    let two_vol =
        2.0 * (grid.spacing[0] as f64) * (grid.spacing[1] as f64) * (grid.spacing[2] as f64);
    assert_eq!(
        ((e0 - e3) * two_vol).round() as u128,
        545_920 + 522_560 + 28_480
    );
}

#[test]
fn neutral_replay_fail_closed_rejection_paths() {
    let grid = PeriodicGrid {
        extents: [4, 4, 2],
        spacing: [1, 1, 1],
    };
    let before = beltrami_blind_state_axis(grid, OrientationAxis::Z, 2);
    let after = beltrami_blind_state_axis(grid, OrientationAxis::Z, 1);
    let emf_z = electric_axis(grid, OrientationAxis::Z);
    let tau = RationalScale { num: 1, den: 1 };
    let alpha = RationalScale { num: 1, den: 4 };

    // 1. Nonzero divergence in `before` rejected.
    let mut div_bad = before.clone();
    div_bad[0][0] += 1;
    assert_eq!(
        verify_neutral_stage(grid, OrientationAxis::Z, tau, &div_bad, &after, &emf_z),
        Err(NeutralError::NonZeroDivergence)
    );

    // 2. Active axis B_z modified rejected with AxisNotFrozen.
    let mut unfrozen = after.clone();
    unfrozen[0][2] += 1;
    assert_eq!(
        verify_neutral_stage(grid, OrientationAxis::Z, tau, &before, &unfrozen, &emf_z),
        Err(NeutralError::AxisNotFrozen)
    );

    // 3. Corrupted CT Faraday update rejected with FaradayMismatch.
    let mut bad_after = after.clone();
    bad_after[0][0] += 1;
    assert_eq!(
        verify_neutral_stage(grid, OrientationAxis::Z, tau, &before, &bad_after, &emf_z),
        Err(NeutralError::FaradayMismatch)
    );

    // 4. Non-neutral EMF aligned with P_z satisfies CT Faraday yet fails NotNeutral.
    let mut non_neutral_e = vec![0_i64; 32];
    for z in 0..2 {
        for y in 0..4 {
            for x in 0..4 {
                non_neutral_e[idx(grid, x, y, z)] = sn4(x + y);
            }
        }
    }
    let mut nn_after = before.clone();
    for z in 0..2 {
        for y in 0..4 {
            for x in 0..4 {
                let q = idx(grid, x, y, z);
                let qy = idx(grid, x, (y + 1) % 4, z);
                let qx = idx(grid, (x + 1) % 4, y, z);
                nn_after[q][0] -= non_neutral_e[qy] - non_neutral_e[q];
                nn_after[q][1] -= non_neutral_e[q] - non_neutral_e[qx];
            }
        }
    }
    assert_eq!(
        verify_neutral_stage(
            grid,
            OrientationAxis::Z,
            tau,
            &before,
            &nn_after,
            &non_neutral_e
        ),
        Err(NeutralError::NotNeutral)
    );

    // 5. Reversing the neutral step gives work = -2 * cells < 0 -> NegativeWork.
    let neg_emf_z: Vec<i64> = emf_z.iter().map(|&e| -e).collect();
    assert_eq!(
        verify_neutral_stage(grid, OrientationAxis::Z, tau, &after, &before, &neg_emf_z),
        Err(NeutralError::NegativeWork)
    );

    // 6. Shape and cap rejections (including Shape-before-Cap ordering in projector stage).
    assert_eq!(
        verify_neutral_stage(
            PeriodicGrid {
                extents: [0, 4, 2],
                spacing: [1, 1, 1],
            },
            OrientationAxis::Z,
            tau,
            &before,
            &after,
            &emf_z,
        ),
        Err(NeutralError::Shape)
    );
    assert_eq!(
        verify_global_projector_stage(
            PeriodicGrid {
                extents: [4, 4, 2],
                spacing: [1, 0, 1],
            },
            OrientationAxis::Z,
            tau,
            RationalScale { num: 0, den: 1 },
            &before,
            &after,
            &emf_z,
        ),
        Err(NeutralError::Shape)
    );
    assert_eq!(
        verify_neutral_stage(grid, OrientationAxis::Z, tau, &before[..4], &after, &emf_z),
        Err(NeutralError::Shape)
    );
    assert_eq!(
        verify_neutral_stage(
            grid,
            OrientationAxis::Z,
            RationalScale { num: 0, den: 1 },
            &before,
            &after,
            &emf_z,
        ),
        Err(NeutralError::Cap)
    );
    assert_eq!(
        verify_global_projector_stage(
            grid,
            OrientationAxis::Z,
            tau,
            RationalScale {
                num: SCALE_CAP + 1,
                den: 1,
            },
            &before,
            &after,
            &emf_z,
        ),
        Err(NeutralError::Cap)
    );
    let mut cap_e = emf_z.clone();
    cap_e[0] = FIELD_CAP;
    assert_eq!(
        verify_global_projector_stage(
            grid,
            OrientationAxis::Z,
            tau,
            alpha,
            &before,
            &after,
            &cap_e,
        ),
        Err(NeutralError::Cap)
    );
}

#[test]
fn active_axis_forward_shift_direction_is_distinguished_by_varying_flux_witness() {
    // 9-cell [3, 3, 1] grid where B_x varies along x (generated from z-edge potential
    // psi(0, 0) = 1, else 0), plus B_z at x = 1:
    //   B_x(0, *) = [-1, 0, 1],  B_y(0, 0) = 1, B_y(2, 0) = -1  (exact div B = 0)
    //   B_z^-(1, *) = [1, -3, 1] -> B_z^+(1, *) = [0, -1, 0],  E_x(1, *) = [0, -1, 1].
    // Forward active-axis shift (x, x+1) gives P_0^+(1, *) = [0, 0, 0], so
    // sum P_0^+ * E_x == 0, D = 16, S = 0, and Q_0^glob(J_0(B^+)) == E_x (alpha = 1).
    // Reversing the active-axis shift to (x, x-1) gives P_0^-(1, *) = [0, -2, 2],
    // which has inner product sum P_0^- * E_x = 4 != 0.
    let grid = PeriodicGrid {
        extents: [3, 3, 1],
        spacing: [1, 1, 1],
    };
    let mut before = vec![[0_i64; 3]; 9];
    before[idx(grid, 0, 0, 0)][0] = -1;
    before[idx(grid, 0, 2, 0)][0] = 1;
    before[idx(grid, 0, 0, 0)][1] = 1;
    before[idx(grid, 2, 0, 0)][1] = -1;
    let mut after = before.clone();

    before[idx(grid, 1, 0, 0)][2] = 1;
    before[idx(grid, 1, 1, 0)][2] = -3;
    before[idx(grid, 1, 2, 0)][2] = 1;

    after[idx(grid, 1, 1, 0)][2] = -1;

    let mut emf_x = vec![0_i64; 9];
    emf_x[idx(grid, 1, 1, 0)] = -1;
    emf_x[idx(grid, 1, 2, 0)] = 1;

    // Independently verify that reversing the active-axis shift gives nonzero pairing = 4.
    let mut reversed_pairing = 0_i64;
    for y in 0..3 {
        let ym = (y + 2) % 3;
        for x in 0..3 {
            let xm = (x + 2) % 3;
            let p_rev = 2
                * (after[idx(grid, x, y, 0)][0]
                    + after[idx(grid, x, ym, 0)][0]
                    + after[idx(grid, xm, y, 0)][0]
                    + after[idx(grid, xm, ym, 0)][0]);
            reversed_pairing += p_rev * emf_x[idx(grid, x, y, 0)];
        }
    }
    assert_eq!(reversed_pairing, 4);

    let tau = RationalScale { num: 1, den: 1 };
    let alpha = RationalScale { num: 1, den: 1 };
    let rec = verify_global_projector_stage(
        grid,
        OrientationAxis::X,
        tau,
        alpha,
        &before,
        &after,
        &emf_x,
    )
    .expect("forward-shift active-axis witness certifies");
    assert_eq!(rec.summary().dual_norm_sq, u256_from_u128(16));
    assert_eq!(rec.summary().dual_current_dot, I256::ZERO);
    assert_eq!(rec.summary().work, u256_from_u128(2));
    assert_eq!(rec.summary().energy_loss, u256_from_u128(10));
    assert_eq!(rec.summary().delta_norm_sq, u256_from_u128(6));
}

#[test]
fn non_unit_tau_and_beyond_i128_projector_products_certify_exactly() {
    // Scale the [4, 4, 2] nonzero-dual witness by 2^38 with tau = 2/3, alpha = 3/8,
    // and E_z = (3/2) * 2^38 * electric_z = 3 * 2^37 * electric_z:
    //   D = 512 * 32 * 2^76 = 2^90,
    //   alpha_den * D * |E_z| = 8 * 2^90 * 3 * 2^37 = 3 * 2^130 > i128::MAX,
    //   D * |J_z| reaches 2^132 > i128::MAX.
    let grid = PeriodicGrid {
        extents: [4, 4, 2],
        spacing: [1, 1, 1],
    };
    let scale = 1_i64 << 38;
    let emf_scale = 3_i64 << 37;
    let before: Vec<[i64; 3]> = beltrami_blind_state_axis(grid, OrientationAxis::Z, 2)
        .into_iter()
        .map(|v| [v[0] * scale, v[1] * scale, v[2] * scale])
        .collect();
    let after: Vec<[i64; 3]> = beltrami_blind_state_axis(grid, OrientationAxis::Z, 1)
        .into_iter()
        .map(|v| [v[0] * scale, v[1] * scale, v[2] * scale])
        .collect();
    let emf_z: Vec<i64> = electric_axis(grid, OrientationAxis::Z)
        .into_iter()
        .map(|e| e * emf_scale)
        .collect();

    let tau = RationalScale { num: 2, den: 3 };
    let alpha = RationalScale { num: 3, den: 8 };
    let rec = verify_global_projector_stage(
        grid,
        OrientationAxis::Z,
        tau,
        alpha,
        &before,
        &after,
        &emf_z,
    )
    .expect("scaled non-unit tau witness exceeding i128 certifies in I256");

    let sum = rec.summary();
    // D = 2^90, S = 2^89, loss = 6 * 32 * 2^76 = 3 * 2^82, delta_norm = 2^82, work = 3 * 2^81.
    assert_eq!(sum.dual_norm_sq, u256_from_u128(1_u128 << 90));
    assert_eq!(
        sum.dual_current_dot,
        I256::from_u256(u256_from_u128(1_u128 << 89))
    );
    assert_eq!(sum.energy_loss, u256_from_u128(3_u128 << 82));
    assert_eq!(sum.delta_norm_sq, u256_from_u128(1_u128 << 82));
    assert_eq!(sum.work, u256_from_u128(3_u128 << 81));

    // Perturbing alpha at > i128 projector scale still fails closed cleanly.
    assert_eq!(
        verify_global_projector_stage(
            grid,
            OrientationAxis::Z,
            tau,
            RationalScale { num: 3, den: 7 },
            &before,
            &after,
            &emf_z,
        ),
        Err(NeutralError::ProjectorLawMismatch)
    );
}

#[test]
fn nonzero_guide_flux_total_pairing_neutrality_matches_endpoint_helicity_and_guide_history_signs() {
    // [1, 4, 1] grid with nonzero mean guide flux g = [1, 0, 0]:
    //   Bx = [2, 1, 0, 1] => fluctuation b_x = [1, 0, -1, 0], By = 0,
    //   Bz^- = [0, 9, 0, -9] -> Bz^+ = [0, 1, 0, -1], Ex = [2, 2, -6, -6],
    //   tau = 1, alpha = 5.
    // Total-flux pairing sum P_x(B^+) * E_x == 0, while guide pairing is
    // <E_x, g> = (2 + 2 - 6 - 6) * 1 = -8.
    let grid = PeriodicGrid {
        extents: [1, 4, 1],
        spacing: [1, 1, 1],
    };
    let before = [[2, 0, 0], [1, 0, 9], [0, 0, 0], [1, 0, -9]];
    let after = [[2, 0, 0], [1, 0, 1], [0, 0, 0], [1, 0, -1]];
    let emf_x = [2, 2, -6, -6];
    let tau = RationalScale { num: 1, den: 1 };
    let alpha = RationalScale { num: 5, den: 1 };

    let rec = verify_global_projector_stage(
        grid,
        OrientationAxis::X,
        tau,
        alpha,
        &before,
        &after,
        &emf_x,
    )
    .expect("total-flux neutral nonzero-guide step certifies");
    assert_eq!(rec.summary().energy_loss, u256_from_u128(160));
    assert_eq!(rec.summary().delta_norm_sq, u256_from_u128(128));
    assert_eq!(rec.summary().work, u256_from_u128(16));

    // Exact endpoint primitives A^- and A^+ on [1, 4, 1] satisfying curl(A) = B - g:
    //   (curl A)_x = A_z(y+1) - A_z(y), (curl A)_z = A_x(y) - A_x(y+1).
    let a_before = [[9_i64, 0, 0], [9, 0, 1], [0, 0, 1], [0, 0, 0]];
    let a_after = [[1_i64, 0, 0], [1, 0, 1], [0, 0, 1], [0, 0, 0]];
    let guide_x = 1_i64;
    let fluc_before: Vec<[i64; 3]> = before
        .iter()
        .map(|b| [b[0] - guide_x, b[1], b[2]])
        .collect();
    let fluc_after: Vec<[i64; 3]> = after.iter().map(|b| [b[0] - guide_x, b[1], b[2]]).collect();
    for y in 0..4 {
        let yp = (y + 1) % 4;
        assert_eq!(a_before[yp][2] - a_before[y][2], fluc_before[y][0]);
        assert_eq!(a_before[y][0] - a_before[yp][0], fluc_before[y][2]);
        assert_eq!(a_after[yp][2] - a_after[y][2], fluc_after[y][0]);
        assert_eq!(a_after[y][0] - a_after[yp][0], fluc_after[y][2]);
    }
    // Native 8-point Whitney fluctuation helicity H_fluc = (1/8) * sum_q sum_a A_a[q] * P_a(b)[q].
    // On [1, 4, 1], nx = nz = 1 contributes a factor of 4 to each 8-point sum.
    let fluc_helicity_eighths = |a: &[[i64; 3]; 4], b: &[[i64; 3]]| -> i64 {
        let mut h8 = 0_i64;
        for y in 0..4 {
            let ym = (y + 3) % 4;
            let px = 4 * (b[y][0] + b[ym][0]);
            let pz = 4 * (b[y][2] + b[ym][2]);
            h8 += a[y][0] * px + a[y][2] * pz;
        }
        h8
    };
    let h_before = fluc_helicity_eighths(&a_before, &fluc_before) / 8;
    let h_after = fluc_helicity_eighths(&a_after, &fluc_after) / 8;
    assert_eq!(h_before, 18);
    assert_eq!(h_after, 2);

    let guide_pairing: i64 = emf_x.iter().map(|&e| e * guide_x).sum();
    assert_eq!(guide_pairing, -8);
    // Fluctuation helicity changes by +2 * tau * <E_x, g> = -16;
    // anchored guide-history contribution is -2 * tau * <E_x, g> = +16.
    let fluc_delta = 2 * guide_pairing;
    let history_delta = -fluc_delta;
    assert_eq!(h_after - h_before, fluc_delta);
    assert_eq!(history_delta, 16);
    assert_eq!((h_after - h_before) + history_delta, 0);
}
