//! Exact rational and integer companions for
//! `GlobalOccupationTailAnd3DChaosFrontierHypotheses.lean`.

use navier_arith::hom_poly::{
    HomStatus, ParametricContinuationGateInput,
    check_parametric_continuation_gate as check_pcg_u512,
};
use num_bigint::BigInt;
use num_rational::BigRational;

fn rat(n: i64, d: i64) -> BigRational {
    BigRational::new(BigInt::from(n), BigInt::from(d))
}

#[derive(Clone)]
struct ParametricContinuationGate {
    nu: BigRational,
    g_bound: BigRational,
    radius: BigRational,
    y0: BigRational,
    y_eps: BigRational,
    z0: BigRational,
    z_eps: BigRational,
    z2: BigRational,
    beta0: BigRational,
    beta_r: BigRational,
    beta_eps: BigRational,
}

fn check_parametric_continuation_gate(
    gate: &ParametricContinuationGate,
    n_vert: i64,
    eps: &BigRational,
    quad_coeff: i64,
) -> Result<(), &'static str> {
    let zero = rat(0, 1);
    if gate.nu <= zero || gate.g_bound < zero || gate.radius <= zero || eps < &zero || n_vert <= 0 {
        return Err("invalid_domain_sign");
    }
    if quad_coeff < 5 {
        return Err("weak_quad_coeff");
    }
    if gate.y0 < zero
        || gate.y_eps < zero
        || gate.z0 < zero
        || gate.z_eps < zero
        || gate.z2 < zero
        || gate.beta_r < zero
        || gate.beta_eps < zero
    {
        return Err("negative_bound_parameter");
    }
    // Fraction-free vertical damping check: `nu^2 * N^2 > nu * G + quad_coeff * G^2`.
    let n_rat = rat(n_vert, 1);
    if &gate.nu * &gate.nu * &n_rat * &n_rat
        <= &gate.nu * &gate.g_bound + rat(quad_coeff, 1) * &gate.g_bound * &gate.g_bound
    {
        return Err("vertical_damping_failed");
    }
    let y = &gate.y0 + &gate.y_eps * eps;
    let z = &gate.z0 + &gate.z_eps * eps;
    let rad_gap = &gate.radius - (&y + &z * &gate.radius + &gate.z2 * &gate.radius * &gate.radius);
    let lip_gap = rat(1, 1) - (&z + rat(2, 1) * &gate.z2 * &gate.radius);
    let transverse = &gate.beta0 - &gate.beta_r * &gate.radius - &gate.beta_eps * eps;
    if rad_gap <= zero || lip_gap <= zero || transverse <= zero {
        return Err("contraction_or_transversality_failed");
    }
    Ok(())
}

#[test]
fn h1_laminar_square_completion_and_mixed_shell_non_beltrami_advection() {
    // Square completion `2 * nu * <uS, u> - nu * ||u||^2 = nu * ||uS||^2 - nu * ||u - uS||^2`.
    let nu = rat(3, 5);
    let u = [rat(2, 3), rat(-1, 4), rat(5, 6)];
    let us = [rat(1, 2), rat(1, 3), rat(-1, 5)];
    let mut dot = rat(0, 1);
    let mut u_sq = rat(0, 1);
    let mut us_sq = rat(0, 1);
    let mut diff_sq = rat(0, 1);
    for i in 0..3 {
        dot += &us[i] * &u[i];
        u_sq += &u[i] * &u[i];
        us_sq += &us[i] * &us[i];
        let d = &u[i] - &us[i];
        diff_sq += &d * &d;
    }
    assert_eq!(
        rat(2, 1) * &nu * &dot - &nu * &u_sq,
        &nu * &us_sq - &nu * &diff_sq
    );

    // Mixed-shell non-Beltrami forcing `U_S = a F_1 + b F_2`:
    // At `(0, 0, 0)`, `F_1(0) = F_2(0) = (1, 1, 1)` and `nabla F_2(0) = 2 * nabla F_1(0)`, so
    // `a * b * ((F_1 . nabla) F_2 - (F_2 . nabla) F_1)(0) = a * b * q * (1, 1, 1) = (1/2, 1/2, 1/2) != 0`.
    let (a, b, q) = (rat(1, 1), rat(1, 4), rat(2, 1));
    let f1_0 = [rat(1, 1), rat(1, 1), rat(1, 1)];
    let f2_0 = f1_0.clone();
    let df1_0 = [
        [rat(0, 1), rat(0, 1), q.clone()],
        [q.clone(), rat(0, 1), rat(0, 1)],
        [rat(0, 1), q.clone(), rat(0, 1)],
    ];
    for row in &df1_0 {
        let mut f1_grad_f2 = rat(0, 1);
        let mut f2_grad_f1 = rat(0, 1);
        for j in 0..3 {
            f1_grad_f2 += &f1_0[j] * (rat(2, 1) * &row[j]);
            f2_grad_f1 += &f2_0[j] * &row[j];
        }
        assert_eq!(&a * &b * (&f1_grad_f2 - &f2_grad_f1), &a * &b * &q);
        assert_eq!(&a * &b * (&f1_grad_f2 - &f2_grad_f1), rat(1, 2));
    }
}

#[test]
fn h2_shifted_energy_tail_closure_and_origin_blowup_refutation() {
    // Paired high-mode & low-mode coercivity (`(2*gamma - 1) * nu * kappa^2 >= C*(1 + eps)`,
    // `(2*gamma - 1) * nu * q^2 >= C/eps + C_low`) closes globally across `(r, t) >= 0`.
    let (nu, q, kappa, gamma, c, c_low, eps) = (
        rat(1, 5),
        rat(1, 1),
        rat(5, 1),
        rat(20, 1),
        rat(2, 1),
        rat(1, 2),
        rat(1, 1),
    );
    let coef = (rat(2, 1) * &gamma - rat(1, 1)) * &nu;
    assert!(&coef * &kappa * &kappa >= &c * (rat(1, 1) + &eps));
    assert!(&coef * &q * &q >= &c / &eps + &c_low);
    for (r, t) in [
        (rat(0, 1), rat(1, 1)),
        (rat(3, 2), rat(5, 2)),
        (rat(10, 1), rat(1, 4)),
    ] {
        let dl = &q * &q * &r * &r;
        let dh = &kappa * &kappa * &t * &t;
        let e = &r * &r + &t * &t;
        let one_e = rat(1, 1) + &e;
        let one_r = rat(1, 1) + &r * &r;
        // Test `d = 3`, so `(1 + E)^(d - 1) = (1 + E)^2`.
        let balance = &nu * (&dl + &dh) - rat(2, 1) * &gamma * &one_e * &one_e * &nu * (&dl + &dh)
            + &c * &one_r * &one_r * (&t * &t + rat(2, 1) * &r * &t)
            + &c_low * &one_r * &one_r * &r * &r;
        assert!(balance <= rat(0, 1));
    }

    // Direct-dissipation origin blowup for pure `c_d * E^d` (`d = 2, nu = 1/5, c_d = 10, B = 100`):
    // small `E = 1/80` keeps `2*d*c_d*E <= 1/2` while `N = 300` exceeds `B`.
    let e_small = rat(1, 80);
    let n_high = rat(300, 1);
    let lhs = &nu * (rat(1, 1) - rat(4, 1) * rat(10, 1) * &e_small) * &n_high * &n_high * &e_small;
    assert!(lhs > rat(100, 1));
}

#[test]
fn h3_vertical_damping_sharpening_continuation_sign_guards_and_cfms_eigenvalue() {
    // Synthetic parameters: `nu = 19/500`, `G = 2`:
    // Halving the quadratic term from `10 * G^2 / nu` to `5 * G^2 / nu` approaches a `sqrt(2)`
    // continuous threshold reduction when the quadratic term dominates the linear `G` term;
    // here the exact integer thresholds are `N = 167` vs `N = 118` (`sqrt(13903.05) = 117.91`).
    let base = ParametricContinuationGate {
        nu: rat(19, 500),
        g_bound: rat(2, 1),
        radius: rat(1, 100),
        y0: rat(1, 10_000),
        y_eps: rat(1, 10),
        z0: rat(1, 5),
        z_eps: rat(1, 2),
        z2: rat(1, 1),
        beta0: rat(1, 2),
        beta_r: rat(1, 1),
        beta_eps: rat(1, 1),
    };
    let eps = rat(1, 1024);
    assert_eq!(
        check_parametric_continuation_gate(&base, 166, &eps, 10),
        Err("vertical_damping_failed")
    );
    assert_eq!(
        check_parametric_continuation_gate(&base, 167, &eps, 10),
        Ok(())
    );
    assert_eq!(
        check_parametric_continuation_gate(&base, 117, &eps, 5),
        Err("vertical_damping_failed")
    );
    assert_eq!(
        check_parametric_continuation_gate(&base, 118, &eps, 5),
        Ok(())
    );
    assert_eq!(
        check_parametric_continuation_gate(&base, -167, &eps, 10),
        Err("invalid_domain_sign")
    );
    assert_eq!(
        check_parametric_continuation_gate(&base, 118, &eps, 4),
        Err("weak_quad_coeff")
    );

    // Negative-radius refutation with ALL nonnegativity guards satisfied:
    // `(r = -1, Y0 = 0, Z0 = 3, Z2 = 3/2, eps = 0, beta0 = 1)` satisfies `rad_gap = 1/2 > 0`,
    // `lip_gap = 1 > 0`, `transverse = 1 > 0`, so ONLY `r > 0` catches it.
    let bad_neg = ParametricContinuationGate {
        radius: rat(-1, 1),
        y0: rat(0, 1),
        y_eps: rat(0, 1),
        z0: rat(3, 1),
        z_eps: rat(0, 1),
        z2: rat(3, 2),
        beta0: rat(1, 1),
        beta_r: rat(0, 1),
        beta_eps: rat(0, 1),
        ..base.clone()
    };
    let zero = rat(0, 1);
    let raw_rad_gap = &bad_neg.radius
        - (&bad_neg.y0
            + &bad_neg.z0 * &bad_neg.radius
            + &bad_neg.z2 * &bad_neg.radius * &bad_neg.radius);
    let raw_lip_gap = rat(1, 1) - (&bad_neg.z0 + rat(2, 1) * &bad_neg.z2 * &bad_neg.radius);
    assert_eq!(raw_rad_gap, rat(1, 2));
    assert_eq!(raw_lip_gap, rat(1, 1));
    assert_eq!(
        check_parametric_continuation_gate(&bad_neg, 167, &zero, 10),
        Err("invalid_domain_sign")
    );

    // Independent zero-margin boundary rejections for each of the three continuation inequalities
    // (each satisfies all earlier sign/vertical-damping guards and has the other two margins > 0):
    // 1. `rad_gap == 0`, `lip_gap = 78/100 > 0`, `transverse = 49/100 > 0`.
    let rad_zero = ParametricContinuationGate {
        y0: rat(79, 10_000),
        ..base.clone()
    };
    assert_eq!(
        &rad_zero.radius
            - (&rad_zero.y0
                + &rad_zero.z0 * &rad_zero.radius
                + &rad_zero.z2 * &rad_zero.radius * &rad_zero.radius),
        zero
    );
    assert!(
        rat(1, 1) - (&rad_zero.z0 + rat(2, 1) * &rad_zero.z2 * &rad_zero.radius) > zero
            && &rad_zero.beta0 - &rad_zero.beta_r * &rad_zero.radius > zero
    );
    assert_eq!(
        check_parametric_continuation_gate(&rad_zero, 167, &zero, 10),
        Err("contraction_or_transversality_failed")
    );

    // 2. `lip_gap == 0`, `rad_gap = 25/10_000 > 0`, `transverse = 49/100 > 0`.
    let lip_zero = ParametricContinuationGate {
        y0: rat(0, 1),
        z0: rat(1, 2),
        z2: rat(25, 1),
        ..base.clone()
    };
    assert_eq!(
        rat(1, 1) - (&lip_zero.z0 + rat(2, 1) * &lip_zero.z2 * &lip_zero.radius),
        zero
    );
    assert!(
        &lip_zero.radius
            - (&lip_zero.y0
                + &lip_zero.z0 * &lip_zero.radius
                + &lip_zero.z2 * &lip_zero.radius * &lip_zero.radius)
            > zero
            && &lip_zero.beta0 - &lip_zero.beta_r * &lip_zero.radius > zero
    );
    assert_eq!(
        check_parametric_continuation_gate(&lip_zero, 167, &zero, 10),
        Err("contraction_or_transversality_failed")
    );

    // 3. `transverse == 0`, `rad_gap > 0`, `lip_gap > 0`.
    let trans_zero = ParametricContinuationGate {
        beta0: rat(1, 100),
        ..base
    };
    assert_eq!(
        &trans_zero.beta0 - &trans_zero.beta_r * &trans_zero.radius,
        zero
    );
    assert!(
        &trans_zero.radius
            - (&trans_zero.y0
                + &trans_zero.z0 * &trans_zero.radius
                + &trans_zero.z2 * &trans_zero.radius * &trans_zero.radius)
            > zero
            && rat(1, 1) - (&trans_zero.z0 + rat(2, 1) * &trans_zero.z2 * &trans_zero.radius)
                > zero
    );
    assert_eq!(
        check_parametric_continuation_gate(&trans_zero, 167, &zero, 10),
        Err("contraction_or_transversality_failed")
    );

    // Exact 3D Stokes stretching coefficient at `N = 5, nu = 19/500`.
    let nu = rat(19, 500);
    let stretch_coeff = rat(-1, 1) / (rat(8, 1) * &nu * &nu * rat(5 * 5 + 4, 1));
    assert_eq!(stretch_coeff, rat(-31_250, 10_469));

    // Exact CFMS mode `m = 2, xi = 1/2` two-interface characteristic quadratic:
    // `tr(M) = 1/4`, `det(M) = 1/32`, discriminant `tr^2 - 4*det = -1/16 < 0`, `Re(lambda) = 1/4`.
    let m = rat(2, 1);
    let xi = rat(1, 2);
    let tr_m = (&m - rat(1, 1)) / &m * ((rat(1, 1) - &xi) / (rat(2, 1) * &xi));
    let det_m = (rat(1, 1) - &xi) / (rat(4, 1) * &m * &xi)
        - (rat(1, 1) - &xi * &xi) / (rat(4, 1) * &m * &m * &xi);
    let disc = &tr_m * &tr_m - rat(4, 1) * &det_m;
    assert_eq!(tr_m, rat(1, 4));
    assert_eq!(det_m, rat(1, 32));
    assert_eq!(disc, rat(-1, 16));

    // Exercise production `no_std` U512 kernel `check_parametric_continuation_gate` on dyadic grid `2^-20`.
    let g = 20u32;
    let s = 1u128 << g;
    let pcg = ParametricContinuationGateInput {
        grid_shift: g,
        nu_scaled: 39 * (s / 1024),
        g_bound: 2 * s,
        n_vert: 167,
        quad_coeff: 10,
        eps_scaled: s / 1024,
        radius: s / 128,
        y0: s / 16_384,
        y_eps: s / 16,
        z0: s / 4,
        z_eps: s / 2,
        z2: s,
        beta0: s / 2,
        beta_r: s,
        beta_eps: s,
    };
    assert_eq!(check_pcg_u512(&pcg), HomStatus::Ok);
    assert_eq!(
        check_pcg_u512(&ParametricContinuationGateInput { n_vert: 166, ..pcg }),
        HomStatus::BracketFailed
    );
    assert_eq!(
        check_pcg_u512(&ParametricContinuationGateInput {
            n_vert: 118,
            quad_coeff: 5,
            ..pcg
        }),
        HomStatus::Ok
    );
    assert_eq!(
        check_pcg_u512(&ParametricContinuationGateInput {
            n_vert: 117,
            quad_coeff: 5,
            ..pcg
        }),
        HomStatus::BracketFailed
    );
}
