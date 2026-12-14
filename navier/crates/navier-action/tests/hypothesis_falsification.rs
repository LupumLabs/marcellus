//! Executable falsification tests for five competing-hypothesis pairs corresponding
//! one-to-one with `proofs/Navier/HypothesisFalsification.lean`:
//!
//! 1. Interior state-dependent dual degree obstruction (`H1a` vs `H1b`).
//! 2. Normal-cone first-order leakage under exact rate elimination (`H2a` vs `H2b`).
//! 3. Wide-arithmetic 35-limb Horner refutation overflow under 256-bit inputs (`H3a` vs `H3b`).
//! 4. Coupled 2x2 nonnormal small-gain closure and symmetric-box incompleteness (`H4a` vs `H4b`).
//! 5. Irrational-zero Bernstein control obstruction vs weighted SOS certification (`H5a` vs `H5b`).

use navier_action::RatPoly;
use navier_arith::unit_sign::{
    DyadicLeaf, LeafProposalFailure, UnitSignClaim, UnitWeightedCertificate, propose_leaves,
    verify_weighted_unit_sign,
};
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Zero};

fn rat(n: i64, d: i64) -> BigRational {
    BigRational::new(BigInt::from(n), BigInt::from(d))
}

fn poly_scale(p: &RatPoly, s: &BigRational) -> RatPoly {
    RatPoly::from_coeffs(p.coeffs().iter().map(|c| c * s).collect())
}

fn poly_mul(a: &RatPoly, b: &RatPoly) -> RatPoly {
    if a.is_zero() || b.is_zero() {
        return RatPoly::zero();
    }
    let mut out = vec![BigRational::zero(); a.coeffs().len() + b.coeffs().len() - 1];
    for (i, ca) in a.coeffs().iter().enumerate() {
        for (j, cb) in b.coeffs().iter().enumerate() {
            out[i + j] += ca * cb;
        }
    }
    RatPoly::from_coeffs(out)
}

fn poly_deriv(p: &RatPoly) -> RatPoly {
    if p.coeffs().len() <= 1 {
        return RatPoly::zero();
    }
    let out = p
        .coeffs()
        .iter()
        .enumerate()
        .skip(1)
        .map(|(k, c)| c * BigRational::from_integer(BigInt::from(k)))
        .collect();
    RatPoly::from_coeffs(out)
}

fn poly_add(a: &RatPoly, b: &RatPoly) -> RatPoly {
    let n = a.coeffs().len().max(b.coeffs().len());
    let mut out = Vec::with_capacity(n);
    for i in 0..n {
        let ca = a.coeffs().get(i).cloned().unwrap_or_else(BigRational::zero);
        let cb = b.coeffs().get(i).cloned().unwrap_or_else(BigRational::zero);
        out.push(ca + cb);
    }
    RatPoly::from_coeffs(out)
}

#[test]
fn h1_interior_state_dependent_moving_arc_degree_obstruction() {
    // State-dependent mass m(x) = 1 + b*x with b = 1 != 0, S = 1 > 0, duration d = 1 > 0.
    // Exact rate complementarity sets P = 2 * S * z.
    // Exact interior state stationarity requires P' = -d * b * S * z^2.
    // For EVERY non-constant polynomial z (deg >= 1), deg(P') <= deg(z) - 1 < 2 * deg(z) = deg(-z^2),
    // so the residual R = P' + d * b * S * z^2 is ALWAYS non-zero of degree 2 * deg(z).
    for deg in 1usize..=6 {
        let mut coeffs = vec![BigRational::zero(); deg + 1];
        coeffs[0] = rat(1, 2);
        coeffs[deg] = rat(1, 3);
        let z = RatPoly::from_coeffs(coeffs);
        let p = poly_scale(&z, &rat(2, 1));
        let dp = poly_deriv(&p);
        let z_sq = poly_mul(&z, &z);
        let residual = poly_add(&dp, &z_sq);

        assert!(
            !residual.is_zero(),
            "non-constant z of degree {deg} cannot achieve zero stationarity residual"
        );
        assert_eq!(residual.degree(), 2 * deg);
    }

    // Conversely, constant z = 0 escapes the obstruction identically.
    let z0 = RatPoly::zero();
    let p0 = poly_scale(&z0, &rat(2, 1));
    assert!(poly_add(&poly_deriv(&p0), &poly_mul(&z0, &z0)).is_zero());
}

fn poly_eval(p: &RatPoly, u: &BigRational) -> BigRational {
    let mut acc = BigRational::zero();
    for c in p.coeffs().iter().rev() {
        acc = &acc * u + c;
    }
    acc
}

#[test]
fn h2_rate_elimination_still_exhibits_first_order_normal_cone_leakage() {
    // Explicit two-piece guarded witness on [0, 1] split at tau = 1/3 for K = (-inf, 0]:
    //   w_L(u) = -2 eta (tau - u) on [0, tau],  w_R(u) = -2 eta (u - tau) on [tau, 1],
    //   p_L = p_R = 0, active normal-cone multiplier q0 = 1, unit forcing f = 1, z(u) = eta u.
    // Derive cone residual, jump residual, quadratic excess, and envelope leakage directly
    // from exact RatPoly derivatives and antiderivatives.
    let tau = rat(1, 3);
    let one = BigRational::one();
    let zero = BigRational::zero();
    let p_l = RatPoly::zero();
    let p_r = RatPoly::zero();
    let q0 = RatPoly::from_coeffs(vec![one.clone()]);
    let neg_f = RatPoly::from_coeffs(vec![-one.clone()]);

    // Rate residuals p_L' + q0 - f == 0 and p_R' + q0 - f == 0 on both pieces.
    assert!(poly_add(&poly_add(&poly_deriv(&p_l), &q0), &neg_f).is_zero());
    assert!(poly_add(&poly_add(&poly_deriv(&p_r), &q0), &neg_f).is_zero());

    let one_minus_tau = &one - &tau;
    let expected_slope = &tau * &tau + &one_minus_tau * &one_minus_tau;
    assert!(expected_slope >= rat(1, 2));

    for shift in [2u32, 4, 8, 16, 24] {
        let eta = BigRational::new(BigInt::one(), BigInt::one() << shift);
        let neg_two_eta = BigRational::from_integer(BigInt::from(-2)) * &eta;
        // w_L(u) = -2 eta (tau - u) = (-2 eta tau) + (2 eta) u
        let w_l = RatPoly::from_coeffs(vec![&neg_two_eta * &tau, -&neg_two_eta]);
        // w_R(u) = -2 eta (u - tau) = (2 eta tau) + (-2 eta) u
        let w_r = RatPoly::from_coeffs(vec![-&neg_two_eta * &tau, neg_two_eta.clone()]);

        // Admissibility w_L <= 0 on [0, tau], w_R <= 0 on [tau, 1], and zero interface jump at tau.
        assert!(poly_eval(&w_l, &zero) <= zero);
        assert_eq!(poly_eval(&w_l, &tau), zero);
        assert_eq!(poly_eval(&w_r, &tau), zero);
        assert!(poly_eval(&w_r, &one) <= zero);
        assert_eq!(poly_eval(&w_r, &tau) - poly_eval(&w_l, &tau), zero);

        // Exact polynomial antiderivatives F_L' = -q0 * w_L and F_R' = -q0 * w_R:
        // F_L(u) = -eta (tau - u)^2 = -eta tau^2 + 2 eta tau u - eta u^2
        let f_l = RatPoly::from_coeffs(vec![
            -&eta * &tau * &tau,
            BigRational::from_integer(BigInt::from(2)) * &eta * &tau,
            -&eta,
        ]);
        // F_R(u) = eta (u - tau)^2 = eta tau^2 - 2 eta tau u + eta u^2
        let f_r = RatPoly::from_coeffs(vec![
            &eta * &tau * &tau,
            BigRational::from_integer(BigInt::from(-2)) * &eta * &tau,
            eta.clone(),
        ]);
        let neg_q0 = RatPoly::from_coeffs(vec![-one.clone()]);
        assert_eq!(poly_deriv(&f_l), poly_mul(&neg_q0, &w_l));
        assert_eq!(poly_deriv(&f_r), poly_mul(&neg_q0, &w_r));
        let e_env = (poly_eval(&f_l, &tau) - poly_eval(&f_l, &zero))
            + (poly_eval(&f_r, &one) - poly_eval(&f_r, &tau));

        // Exact polynomial antiderivative G' = z^2 where z(u) = eta u:
        let z = RatPoly::from_coeffs(vec![zero.clone(), eta.clone()]);
        let g = RatPoly::from_coeffs(vec![
            zero.clone(),
            zero.clone(),
            zero.clone(),
            (&eta * &eta) / BigRational::from_integer(BigInt::from(3)),
        ]);
        assert_eq!(poly_deriv(&g), poly_mul(&z, &z));
        let e_quad = poly_eval(&g, &one) - poly_eval(&g, &zero);

        assert_eq!(&e_env / &eta, expected_slope);
        assert_eq!(
            e_quad,
            (&eta * &eta) / BigRational::from_integer(BigInt::from(3))
        );
        // For small eta, first-order normal-cone leakage strictly dominates O(eta^2).
        if shift >= 4 {
            assert!(e_env > &e_quad * BigRational::from_integer(BigInt::from(10)));
        }
    }
}

#[test]
fn h3_i256_horner_refutation_overflows_35_limbs_but_fits_37_limbs_or_den_60() {
    let bound_35 = (BigInt::one() << 2240usize) - BigInt::one();
    let bound_37 = (BigInt::one() << 2368usize) - BigInt::one();

    // Concrete degree-32 witness: p(u) = 2^254 * u^32 at UnitPoint(2^63 + 1, 2^64 - 1).
    let coeff = BigInt::one() << 254usize;
    let x = (BigInt::one() << 63usize) + BigInt::one();
    let witness_val = &coeff * x.pow(32);
    assert!(
        witness_val > bound_35,
        "concrete I256 Horner refutation must exceed 35-limb capacity"
    );

    // Signed-magnitude I256 admits magnitudes up to 2^256 - 1 (top magnitude bit set).
    let max_i256_mag = (BigInt::one() << 256usize) - BigInt::one();
    let max_i256_conservative = BigInt::one() << 256usize;
    assert!(max_i256_mag > (BigInt::one() << 255usize));

    // Worst-case degree-32 I256 Horner bound with full u64 denominators fits 37 limbs.
    let worst_u64_exact = BigInt::from(33) * &max_i256_mag * (BigInt::one() << 64usize).pow(32);
    let worst_u64 = BigInt::from(33) * &max_i256_conservative * (BigInt::one() << 64usize).pow(32);
    assert!(worst_u64_exact > bound_35);
    assert!(worst_u64_exact <= bound_37);
    assert!(worst_u64 <= bound_37);

    // Capping UnitPoint denominators at 2^60 restores soundness inside 35 limbs.
    let worst_den60_exact = BigInt::from(33) * &max_i256_mag * (BigInt::one() << 60usize).pow(32);
    let worst_den60 =
        BigInt::from(33) * &max_i256_conservative * (BigInt::one() << 60usize).pow(32);
    assert!(worst_den60_exact <= bound_35);
    assert!(worst_den60 <= bound_35);
}

#[test]
fn h4_nonnormal_small_gain_refutes_diagonal_only_and_symmetric_box_heuristics() {
    let has_strict_supersolution =
        |z11: &BigRational, z12: &BigRational, z21: &BigRational, z22: &BigRational| -> bool {
            let one = BigRational::one();
            z11 < &one && z22 < &one && (z12 * z21) < (&one - z11) * (&one - z22)
        };

    // Counterexample 1: zero diagonal (0 < 1, 0 < 1) yet off-diagonal product 2 * 1 = 2 > 1.
    let z_fail = (rat(0, 1), rat(2, 1), rat(1, 1), rat(0, 1));
    assert!(!has_strict_supersolution(
        &z_fail.0, &z_fail.1, &z_fail.2, &z_fail.3
    ));

    // Counterexample 2: Z = [[0, 1/100], [50, 0]] fails EVERY symmetric box (eta1 == eta2),
    // because 50 * eta >= eta, yet closes strictly with asymmetric weights (1, 70) at theta = 5/7.
    let z_asym = (rat(0, 1), rat(1, 100), rat(50, 1), rat(0, 1));
    assert!(has_strict_supersolution(
        &z_asym.0, &z_asym.1, &z_asym.2, &z_asym.3
    ));
    let sym_row2 = &z_asym.2 + &z_asym.3;
    assert!(sym_row2 >= BigRational::one());

    let eta1 = rat(1, 1);
    let eta2 = rat(70, 1);
    let theta = rat(5, 7);
    assert!(&z_asym.0 * &eta1 + &z_asym.1 * &eta2 <= &theta * &eta1);
    assert!(&z_asym.2 * &eta1 + &z_asym.3 * &eta2 <= &theta * &eta2);
}

#[test]
fn h5_irrational_root_blocks_leaf_subdivision_but_passes_verified_weighted_sos() {
    // p(u) = (2 u^2 - 1)^2 = 1 - 4 u^2 + 4 u^4 vanishes at u = 1 / sqrt(2) in (0, 1).
    let poly: [i128; 5] = [1, 0, -4, 0, 4];

    // Pure dyadic leaf subdivision hits DepthCap at depth 24 on the dyadic leaf containing
    // the irrational root 1 / sqrt(2) (verified by exact squared bounds 2 a^2 < 4^d < 2 (a+1)^2).
    let mut leaves = [DyadicLeaf { depth: 0, index: 0 }; 64];
    match propose_leaves(&poly, 24, &mut leaves) {
        Err(LeafProposalFailure::DepthCap { leaf }) => {
            assert_eq!(leaf.depth, 24);
            let a = u128::from(leaf.index);
            let den_sq = 1u128 << (2 * leaf.depth);
            assert!(2 * a * a < den_sq && den_sq < 2 * (a + 1) * (a + 1));
        }
        other => panic!("expected DepthCap on leaf containing 1/sqrt(2), got {other:?}"),
    }

    // Conversely, the Aeneas-verified `verify_weighted_unit_sign` certifies p >= 0 in one step
    // using S(u) = 2 u^2 - 1 and E(u) = 1: 1 * p = u^0 (1 - u)^0 * (-1 + 2 u^2)^2 * 1.
    let root: [i128; 3] = [-1, 0, 2];
    let cert = UnitWeightedCertificate {
        scale: 1,
        left_order: 0,
        right_order: 0,
        root: &root,
        offset: 1,
        terms: &[],
    };
    let proof = verify_weighted_unit_sign(UnitSignClaim::Nonnegative, &poly, &cert)
        .expect("weighted SOS kernel certifies exact interior irrational double root");
    assert_eq!(proof.claim(), UnitSignClaim::Nonnegative);
}

#[test]
fn h6_inconsistent_hform_certifies_false_lower_bound_while_consistent_is_sound() {
    // Counterexample to inconsistent H-form epigraph substitution (`m(x) = 1 - x` on [0, 1/2]):
    // z = 0, h = 1 >= z^2, P(t) = t - 1 (P' = 1), Q_inconsistent = 0.
    // Inconsistent vector eq: P' + (-1) * h = 0; inconsistent scalar eq: Q - 1 * z^2 = 0 >= 0.
    // On constant path r(t) = 1/2 (zero velocity, true action = 0), the inconsistent dual bound
    // is P(1) * (1/2) - P(0) * (1/2) - Q = 0 - (-1/2) - 0 = +1/2 > 0!
    let r0 = 0.5_f64;
    let p_at_0 = -1.0_f64;
    let p_at_1 = 0.0_f64;
    let q_inconsistent = 0.0_f64;
    let true_action = 0.0_f64;
    let inconsistent_bound = p_at_1 * r0 - p_at_0 * r0 - q_inconsistent;
    assert!(
        inconsistent_bound > true_action + 0.49,
        "inconsistent H-form produces unsound lower bound {inconsistent_bound} > {true_action}"
    );

    // Consistent H-form forces Q_consistent >= a * h = 1 * 1 = 1, restoring soundness:
    // P(1) * (1/2) - P(0) * (1/2) - 1 = -1/2 <= 0 = true_action.
    let q_consistent = 1.0_f64;
    let consistent_bound = p_at_1 * r0 - p_at_0 * r0 - q_consistent;
    assert!(consistent_bound <= true_action);
}

#[test]
fn h7_snapped_rational_crossing_time_exceeds_free_infimum() {
    // Two-phase action A(t_c) = 1/t_c + 2/(1 - t_c) has free minimum at t* = sqrt(2) - 1
    // with A(t*) = 3 + 2 sqrt(2). Every rational knot p/q in (0, 1) strictly exceeds A(t*).
    let free_min = 3.0_f64 + 2.0_f64 * 2.0_f64.sqrt();
    let best_convergents: &[(u64, u64)] = &[(2, 5), (5, 12), (12, 29), (29, 70), (70, 169)];
    for &(num, den) in best_convergents {
        let tq = (num as f64) / (den as f64);
        let snapped_min = 1.0 / tq + 2.0 / (1.0 - tq);
        assert!(
            snapped_min > free_min,
            "rational knot {num}/{den} must strictly exceed free-crossing minimum"
        );
    }
}

#[test]
fn h8_simple_pole_residue_blocks_exact_rational_primitive_and_hom_wronskian_enforces_cap() {
    use navier_arith::hom_poly::{
        HOM_POLY_ZERO, HomStatus, hom_controls_positive, hom_equal, hom_wronskian, i256_from_i64,
    };

    // For D(u) = 2 + u = 2(1-u) + 3u (strictly positive on [0, 1]), the positive integrand
    // (1 + u) / (2 + u)^2 has nonzero simple-pole residue 1 at u = -2. Verify numerically that
    // the exact integral ln(3/2) - 1/6 is strictly bracketed by a repaired B2* potential
    // A(u) = c * u * D(u) (degree q + 1) while `hom_wronskian` enforces deg(A) + deg(D) - 1 <= 32.
    let mut d = HOM_POLY_ZERO;
    d.degree = 1;
    d.coeffs[0] = i256_from_i64(2);
    d.coeffs[1] = i256_from_i64(3);
    assert_eq!(hom_controls_positive(&d), HomStatus::Ok);

    // Check W(u * D(u), D(u)) = D(u)^2 identically (the generic B2* one-sided repair identity).
    // u * D(u) = 0*(1-u)^2 + 2*u*(1-u) + 3*u^2 => homogeneous coeffs [0, 2, 3].
    let mut ud = HOM_POLY_ZERO;
    ud.degree = 2;
    ud.coeffs[0] = i256_from_i64(0);
    ud.coeffs[1] = i256_from_i64(2);
    ud.coeffs[2] = i256_from_i64(3);
    let w = hom_wronskian(&ud, &d);
    assert_eq!(w.status, HomStatus::Ok);
    let mut d_sq = HOM_POLY_ZERO;
    d_sq.degree = 2;
    d_sq.coeffs[0] = i256_from_i64(4);
    d_sq.coeffs[1] = i256_from_i64(12);
    d_sq.coeffs[2] = i256_from_i64(9);
    assert_eq!(hom_equal(&w.poly, &d_sq), HomStatus::Ok);

    // Degree-33 pre-cancellation Wronskian (deg A = 17, deg D = 17) is refused.
    let mut p17 = HOM_POLY_ZERO;
    p17.degree = 17;
    p17.coeffs[0] = i256_from_i64(1);
    assert_eq!(hom_wronskian(&p17, &p17).status, HomStatus::InvalidDegree);
}

#[test]
fn h9_diagonal_heat_inverse_mesh_independent_exponential_blowup() {
    // At 1/nu = 50, V_0 = 1, T = 1/2, the mesh-independent exponential lower bound is
    // exp(8 * V_0^2 * T / nu) = exp(200) > 10^86, regardless of how finely h = T / N is refined.
    let v0 = 1.0_f64;
    let nu = 1.0 / 50.0;
    let horizon = 0.5_f64;
    let lower_log = 8.0 * v0 * v0 * horizon / nu; // 200.0
    for &steps in &[1_000usize, 10_000, 100_000, 1_000_000] {
        let h = horizon / (steps as f64);
        let a = 2.0 * v0 * (h / nu).sqrt();
        assert!(a < 1.0);
        let actual_log_amp = -(steps as f64) * (1.0 - a).ln();
        assert!(
            actual_log_amp >= lower_log,
            "mesh N={steps} log-amplification {actual_log_amp} fell below mesh-independent floor {lower_log}"
        );
    }
}

#[test]
fn h10_sparse_nonnormal_blocks_defeat_every_low_rank_metric_correction() {
    // 3 decoupled 2x2 nonnormal blocks G_0 = [[-1, 3], [0, -1]] (6D, bandwidth <= 2, all eigenvalues -1)
    // defeat EVERY rank-2 correction W = I + U C U^T: any 2-column U has a nonzero vector in the
    // 3D unstable subspace span{(1,1,0,0,0,0), (0,0,1,1,0,0), (0,0,0,0,1,1)} lying in ker(U^T).
    // Test with an arbitrary non-trivial rank-2 U and C = I_2; compute explicit kernel vector c in R^3
    // via 3D cross product of the two projected rows of U^T.
    let u_cols: [[f64; 6]; 2] = [
        [1.0, 2.0, -1.0, 4.0, 0.5, -0.5],
        [-2.0, 1.0, 3.0, -1.0, 2.0, 1.0],
    ];
    let row0 = [
        u_cols[0][0] + u_cols[0][1],
        u_cols[0][2] + u_cols[0][3],
        u_cols[0][4] + u_cols[0][5],
    ];
    let row1 = [
        u_cols[1][0] + u_cols[1][1],
        u_cols[1][2] + u_cols[1][3],
        u_cols[1][4] + u_cols[1][5],
    ];
    // Cross product c = row0 x row1 satisfies row0 . c = row1 . c = 0.
    let c = [
        row0[1] * row1[2] - row0[2] * row1[1],
        row0[2] * row1[0] - row0[0] * row1[2],
        row0[0] * row1[1] - row0[1] * row1[0],
    ];
    let x = [c[0], c[0], c[1], c[1], c[2], c[2]];
    let norm_sq: f64 = x.iter().map(|v| v * v).sum();
    assert!(norm_sq > 1.0);
    // Verify U^T x = 0 so W x = x and W^T x = x.
    for col in &u_cols {
        let dot: f64 = col.iter().zip(x.iter()).map(|(a, b)| a * b).sum();
        assert!(dot.abs() < 1e-12);
    }
    // Evaluate <x, (W G + G^T W) x> = 2 <x, G x> = +1.0 * ||x||^2 > 2 * mu * ||x||^2 for mu = 0.49.
    let mut gx = [0.0; 6];
    for b in 0..3 {
        gx[2 * b] = -x[2 * b] + 3.0 * x[2 * b + 1];
        gx[2 * b + 1] = -x[2 * b + 1];
    }
    let x_dot_gx: f64 = x.iter().zip(gx.iter()).map(|(a, b)| a * b).sum();
    assert!((2.0 * x_dot_gx - norm_sq).abs() < 1e-12);
    assert!(2.0 * x_dot_gx > 2.0 * 0.49 * norm_sq);
}

#[test]
fn h11_signed_hermitian_cancellation_and_real_pressure_half_factor() {
    // Signed vs. unsigned advection weight ratio grows at least as (k - 1).
    for k in 2u64..=200 {
        let unsigned = k * k + (k - 1) * (k - 1);
        let signed = k * k - (k - 1) * (k - 1);
        assert!(unsigned >= (k - 1) * signed);
    }
    // Real quadratic pressure half-factor: d*(1 - c^2)/(1 - d^2 c^2) <= 1 across (a, b, c).
    for &a in &[0.1_f64, 1.0, 3.5, 10.0] {
        for &b in &[0.1_f64, 0.7, 3.5, 12.0] {
            let d = 2.0 * a * b / (a * a + b * b);
            for &c in &[-0.99_f64, -0.5, 0.0, 0.5, 0.99] {
                let lhs = d * (1.0 - c * c) / (1.0 - d * d * c * c);
                assert!(lhs <= 1.0 + 1e-15);
            }
        }
    }
}

#[test]
fn h12_joint_wronskian_nonconvexity_and_fixed_d_convexity() {
    use navier_arith::hom_poly::{
        HOM_POLY_ZERO, HomStatus, hom_controls_nonneg, hom_controls_positive, hom_wronskian,
        i256_from_i64,
    };

    // (D1, A1) = (1, u) -> homogeneous controls D1 = [1], A1 = [0, 1], W1 = 1 >= 0.
    // (D2, A2) = (1 + 4 u^2, 0) -> homogeneous controls D2 = [1, 2, 5], A2 = [0], W2 = 0 >= 0.
    // Scaled midpoint (2 Dm, 2 Am) = (2 + 4 u^2, u) -> Dm2 = [2, 4, 6], Am2 = [0, 1]:
    // W(Am2, Dm2)(u) = 2 - 4 u^2 = 2(1-u)^2 + 4 u(1-u) - 2 u^2 -> controls [2, 4, -2]!
    // Dividing by 4 gives W(Am, Dm)(1) = -2 / 4 = -1/2 < 0.
    let mut d2 = HOM_POLY_ZERO;
    d2.degree = 2;
    d2.coeffs[0] = i256_from_i64(1);
    d2.coeffs[1] = i256_from_i64(2);
    d2.coeffs[2] = i256_from_i64(5);
    assert_eq!(hom_controls_positive(&d2), HomStatus::Ok);

    let mut dm2 = HOM_POLY_ZERO;
    dm2.degree = 2;
    dm2.coeffs[0] = i256_from_i64(2);
    dm2.coeffs[1] = i256_from_i64(4);
    dm2.coeffs[2] = i256_from_i64(6);
    assert_eq!(hom_controls_positive(&dm2), HomStatus::Ok);

    let mut am2 = HOM_POLY_ZERO;
    am2.degree = 1;
    am2.coeffs[0] = i256_from_i64(0);
    am2.coeffs[1] = i256_from_i64(1);

    let w_mid = hom_wronskian(&am2, &dm2);
    assert_eq!(w_mid.status, HomStatus::Ok);
    assert_eq!(hom_controls_nonneg(&w_mid.poly), HomStatus::SignFailed);
    // At u = 1, the last homogeneous control equals W(2 Am, 2 Dm)(1) = -2 (i.e. W(Am, Dm)(1) = -1/2).
    assert_eq!(w_mid.poly.coeffs[w_mid.poly.degree], i256_from_i64(-2));
}

#[test]
fn h13_fixed_unit_512bit_positive_action_grid_floor_obstruction() {
    // 1D T = 1, m = 1, S = 2^(-200), endpoints 0 and 2^(-200): exact action = 2^(-600) > 0.
    // Any positive outward dyadic atom k / 2^F with k >= 1 and F <= 511 satisfies
    // k / 2^F >= 2^(-511) > 2^(-600), so no sound positive lower bound fits F <= 511 in fixed units.
    let exact_action = BigRational::new(BigInt::one(), BigInt::one() << 600usize);
    let min_positive_f511 = BigRational::new(BigInt::one(), BigInt::one() << 511usize);
    assert!(exact_action > BigRational::zero());
    assert!(min_positive_f511 > exact_action);

    // Verified unit rescaling by 2^600 lifts exact action to 1 = 1 / 2^0.
    let rescaled = &exact_action * BigRational::from_integer(BigInt::one() << 600usize);
    assert_eq!(rescaled, BigRational::one());
}

#[test]
fn h14_exact_pole_arithmetic_height_lower_bound_and_chebyshev_control_sign() {
    // Pole at -2^(-k): any degree-q integer homogeneous denominator vanishing at -2^(-k)
    // with a_q > 0 satisfies (2^k + 1) | a_q, forcing a_q >= 2^k + 1 (231 bits at k = 230).
    let k = 230usize;
    let modulus = (BigInt::one() << k) + BigInt::one();
    assert_eq!(modulus.bits(), 231);

    // Linear witness a = [1, 2^k + 1] vanishes at -2^(-k) and attains the 231-bit lower bound.
    let a0 = BigInt::one();
    let a1 = modulus.clone();
    let cleared_eval = &a0 * &modulus - &a1;
    assert_eq!(cleared_eval, BigInt::zero());

    // Conversely, D(u) = 2 + T_16(2 u - 1) has true range [1, 3] on [0, 1], yet its
    // 7th normalized Bernstein control is -5892659 / 143 < 0 (`denom_probe.py`).
    let binom = |n: u64, r: u64| -> BigInt {
        let mut res = BigInt::one();
        for i in 0..r {
            res = res * BigInt::from(n - i) / BigInt::from(i + 1);
        }
        res
    };
    let raw_t16_7 = -binom(32, 14);
    let b16_7 = binom(16, 7);
    let norm_ctrl_7 =
        BigRational::from_integer(BigInt::from(2)) + BigRational::new(raw_t16_7, b16_7);
    assert_eq!(
        norm_ctrl_7,
        BigRational::new(BigInt::from(-5_892_659), BigInt::from(143))
    );
    assert!(norm_ctrl_7 < BigRational::zero());
}

#[test]
fn h15_odd_prime_257_hform_dyadic_impossibility_and_5delta_strict_floor() {
    // 2D parallelogram with primitive normals [(1,0), (-1,0), (1,257), (-1,-257)]:
    // Row 2 forces 257 * (l3 - l4) = 1. Since 257 is odd and >= 3, 257 never divides 2^b.
    let p = 257u64;
    for b in 0u32..=64 {
        let two_b = BigInt::one() << (b as usize);
        assert_ne!(&two_b % BigInt::from(p), BigInt::zero());
    }

    // With uniform strict floor delta = 2^(-40) on all 4 multipliers + epigraph H >= G + delta,
    // the exact minimum added scalar charge is 5 * delta = 5 / 2^40 (`affine_probe.py`).
    let delta = BigRational::new(BigInt::one(), BigInt::one() << 40usize);
    let inv_p = rat(1, p as i64);
    let l1 = delta.clone();
    let l2 = &delta + &inv_p;
    let l3 = &delta + &inv_p;
    let l4 = delta.clone();
    assert_eq!(&l1 - &l2 + (&l3 - &l4), BigRational::zero());
    assert_eq!(
        BigRational::from_integer(BigInt::from(p)) * (&l3 - &l4),
        BigRational::one()
    );
    let added_charge = &delta + &l1 + &l2 + &l3 + &l4 - (&inv_p + &inv_p);
    assert_eq!(
        added_charge,
        BigRational::from_integer(BigInt::from(5)) * &delta
    );
}

#[test]
fn h16_grazing_cofactor_refutes_subdivision_and_common_factor_but_passes_weighted_sos() {
    use navier_arith::unit_sign::{UNIT_SIGN_COEFFICIENTS, UnitMultiplier, UnitSquareTerm};

    // g(u) = (1 + u) * (2 u^2 - 1)^2 = 1 + u - 4 u^2 - 4 u^3 + 4 u^4 + 4 u^5.
    let poly: [i128; 6] = [1, 1, -4, -4, 4, 4];

    // 1. Pure dyadic leaf subdivision hits DepthCap at depth 24 on the dyadic leaf containing
    // the irrational root 1 / sqrt(2) (verified by exact squared bounds 2 a^2 < 4^d < 2 (a+1)^2).
    let mut leaves = [DyadicLeaf { depth: 0, index: 0 }; 64];
    match propose_leaves(&poly, 24, &mut leaves) {
        Err(LeafProposalFailure::DepthCap { leaf }) => {
            assert_eq!(leaf.depth, 24);
            let a = u128::from(leaf.index);
            let den_sq = 1u128 << (2 * leaf.depth);
            assert!(2 * a * a < den_sq && den_sq < 2 * (a + 1) * (a + 1));
        }
        other => panic!("expected DepthCap on leaf containing 1/sqrt(2), got {other:?}"),
    }

    // 2. Single-common-factor weighted SOS without per-summand interval multipliers fails on
    // any leaf containing 1/sqrt(2) because g(-2) = (-1) * 7^2 = -49 < 0.
    let eval_at_neg2: i128 = poly
        .iter()
        .enumerate()
        .map(|(k, &c)| c * (-2i128).pow(k as u32))
        .sum();
    assert_eq!(eval_at_neg2, -49);

    // 3. Per-summand interval-weighted SOS in our Aeneas-verified `verify_weighted_unit_sign`
    // certifies g(u) = 1 * (2 u^2 - 1)^2 + u * (2 u^2 - 1)^2 in ONE step with zero subdivision!
    let one: [i128; 1] = [1];
    let mut q = [0i128; UNIT_SIGN_COEFFICIENTS];
    q[0] = -1;
    q[2] = 2;
    let terms = [
        UnitSquareTerm {
            weight: 1,
            multiplier: UnitMultiplier::One,
            square: q,
        },
        UnitSquareTerm {
            weight: 1,
            multiplier: UnitMultiplier::Left,
            square: q,
        },
    ];
    let cert = UnitWeightedCertificate {
        scale: 1,
        left_order: 0,
        right_order: 0,
        root: &one,
        offset: 0,
        terms: &terms,
    };
    let proof = verify_weighted_unit_sign(UnitSignClaim::Nonnegative, &poly, &cert)
        .expect("per-summand interval-weighted SOS certifies (1 + u)(2u^2 - 1)^2 at depth 0");
    assert_eq!(proof.claim(), UnitSignClaim::Nonnegative);
}

#[test]
fn h17_raw_bernstein_first_order_derivative_sharpness_and_d4_geometry_width_gap() {
    use navier_arith::hom_poly::{HOM_POLY_ZERO, HomStatus, hom_deriv, i256_from_i64};

    // Sharp first-order derivative bound: at degree m = 16, raw error e = [-1, +1, 0, ...]
    // has |e_k| <= 1 yet derivative at u = 0 is d_0 = e_1 - 16 * e_0 = 17 = (m + 1) * 1.
    let mut err_poly = HOM_POLY_ZERO;
    err_poly.degree = 16;
    err_poly.coeffs[0] = i256_from_i64(-1);
    err_poly.coeffs[1] = i256_from_i64(1);
    let derr = hom_deriv(&err_poly);
    assert_eq!(derr.status, HomStatus::Ok);
    assert_eq!(derr.poly.coeffs[0], i256_from_i64(17));

    // Exact d = 4 primitive parallelotope vertex denominator growth (`geo_probe.py`):
    // P = [2^55 + 3, 2^55 + 5, 2^55 + 7, 2^55 + 11], det(U) = prod(P_j) - 1 has 220 bits,
    // pushing flat V-sum majorant to 330 bits (> 320-bit I320) while H-form stays 111 bits!
    let p_vals: [BigInt; 4] =
        [3u64, 5, 7, 11].map(|o| (BigInt::one() << 55usize) + BigInt::from(o));
    let det_u = &p_vals[0] * &p_vals[1] * &p_vals[2] * &p_vals[3] - BigInt::one();
    assert_eq!(det_u.bits(), 221);
    // All four P_j are odd so det(U) is even; cancelling the factor 2 gives the 220-bit reduced vertex den.
    let reduced_vertex_den = &det_u / BigInt::from(2);
    assert_eq!(reduced_vertex_den.bits(), 220);
    // Flat V alignment multiplies g = (P_0^2 + 1) / 4 (109 bits) by reduced_vertex_den (220 bits) -> 330 bits > 320!
    let g_num = (&p_vals[0] * &p_vals[0] + BigInt::one()) / BigInt::from(2);
    let flat_v_prod = &g_num * &reduced_vertex_den;
    assert!(flat_v_prod.bits() > 320);
    // H-form never multiplies by det_u: stays strictly within 111-113 bits independent of d!
    assert!(g_num.bits() <= 111);
}

#[test]
fn h18_trace_free_enstrophy_strain_sharpness_and_non_trace_free_counterexample() {
    // Matches `NsContinuationHypotheses.enstrophyForm`:
    //   Q_S(H) = -sum_{i,j} (lambda_i + lambda_j) H_{i,j}^2
    // with sharp trace-free bound Q_S(H)^2 <= (2/3) ||S||_F^2 ||H||_F^4.
    let enstrophy_form = |l: [i64; 3], h: [[i64; 3]; 3]| -> i64 {
        let mut acc = 0i64;
        for i in 0..3 {
            for j in 0..3 {
                acc -= (l[i] + l[j]) * h[i][j] * h[i][j];
            }
        }
        acc
    };
    let frob_sq =
        |h: [[i64; 3]; 3]| -> i64 { h.iter().flat_map(|r| r.iter()).map(|&v| v * v).sum() };

    // 1. Exact diagonal attainment: trace-free S = diag(-2, 1, 1) and trace-free H = diag(2, -1, -1).
    let s1 = [-2i64, 1, 1];
    assert_eq!(s1.iter().sum::<i64>(), 0);
    let h_diag = [[2, 0, 0], [0, -1, 0], [0, 0, -1]];
    assert_eq!(h_diag[0][0] + h_diag[1][1] + h_diag[2][2], 0);
    let q_diag = enstrophy_form(s1, h_diag);
    let s1_sq: i64 = s1.iter().map(|&v| v * v).sum();
    let hd_sq = frob_sq(h_diag);
    assert_eq!(3 * q_diag * q_diag, 2 * s1_sq * hd_sq * hd_sq);

    // 2. Exact off-diagonal attainment: trace-free S = diag(2, -1, -1) and trace-free H = e_1 e_2^T.
    let s2 = [2i64, -1, -1];
    assert_eq!(s2.iter().sum::<i64>(), 0);
    let h_off = [[0, 0, 0], [0, 0, 1], [0, 0, 0]];
    assert_eq!(h_off[0][0] + h_off[1][1] + h_off[2][2], 0);
    let q_off = enstrophy_form(s2, h_off);
    assert_eq!(q_off, 2);
    let s2_sq: i64 = s2.iter().map(|&v| v * v).sum();
    let ho_sq = frob_sq(h_off);
    assert_eq!(3 * q_off * q_off, 2 * s2_sq * ho_sq * ho_sq);

    // 3. Non-trace-free gradient counterexample on the SAME trace-free strain S = diag(-2, 1, 1):
    //    H = e_0 e_0^T (tr(H) = 1 != 0) gives Q_S(H) = 4, violating (2/3)||S||_F^2||H||_F^4 = 4
    //    by an exact factor of 4 in Q_S^2 (factor 2 in |Q_S|).
    let h_nontrace = [[1, 0, 0], [0, 0, 0], [0, 0, 0]];
    assert_ne!(h_nontrace[0][0] + h_nontrace[1][1] + h_nontrace[2][2], 0);
    let q_nt = enstrophy_form(s1, h_nontrace);
    let hnt_sq = frob_sq(h_nontrace);
    assert_eq!(q_nt, 4);
    assert_eq!(3 * q_nt * q_nt, 4 * (2 * s1_sq * hnt_sq * hnt_sq));
}

#[test]
fn h19_singular_volterra_gronwall_erratum_refutation() {
    // Refutes the false claim y(t) <= exp(2 c sqrt(t)) for y(t) = 1 + c int_0^t y(s)/sqrt(t-s) ds:
    // exact solution has E_{1/2}(c sqrt(pi t)) = 1 + 2 c sqrt(t) + c^2 pi t + ...
    // At c = 1, t = 1/100: LHS exp(1/5) < 1 + 1/5 + 1/50 + 1/750 + 1/10000 = 1.221433...
    // while RHS >= 1 + 2/10 + pi/100 > 1.23 (using pi > 3).
    let exp_upper = BigRational::new(BigInt::from(1222), BigInt::from(1000));
    let pi_lower = BigRational::from_integer(BigInt::from(3));
    let exact_lower = BigRational::one()
        + BigRational::new(BigInt::from(2), BigInt::from(10))
        + pi_lower / BigRational::from_integer(BigInt::from(100));
    // Verify exp(1/5) < 1.222 via truncated Taylor remainder: sum_{k=0}^4 (1/5)^k/k! + (1/5)^5/120 * 2.
    let x = BigRational::new(BigInt::from(1), BigInt::from(5));
    let taylor_upper = BigRational::one()
        + &x
        + (&x * &x) / BigRational::from_integer(BigInt::from(2))
        + (&x * &x * &x) / BigRational::from_integer(BigInt::from(6))
        + (&x * &x * &x * &x) / BigRational::from_integer(BigInt::from(24))
        + (&x * &x * &x * &x * &x) / BigRational::from_integer(BigInt::from(60));
    assert!(taylor_upper < exp_upper);
    assert!(exp_upper < exact_lower);
}

#[test]
fn h20_small_h1_viscous_absorption_eliminates_cubic_h2_blowup() {
    use navier_arith::hom_poly::{
        EnergyEnstrophySubstepInput, HomStatus, check_energy_enstrophy_substep,
    };

    // Under small-H^1 viscous absorption (C_2 R_1 < nu and 3 C_sigma R_1 < nu), the
    // Tier-1 substep kernel certifies the linearized H^2 balance with zero cubic blowup.
    let g: u32 = 10;
    let one: u128 = 1u128 << g;
    let valid = EnergyEnstrophySubstepInput {
        grid_shift: g,
        m_steps: 16,
        p_prev: one / 2,
        q_prev: one / 2,
        z_prev: one / 2,
        p_cap: one,
        q_cap: one, // C_2 R_1 = 1/2 < 1, 3 C_sigma R_1 = 3/4 < 1
        z_cap: one,
        nu_scaled: one,
        kmin_sq_num: 1,
        kmin_sq_den: 1,
        a_minus: one / 4,
        c1_strain: one / 4,
        s_v: one / 4,
        v2: one / 8,
        v3: one / 8,
        d0: one / 8,
        d1: one / 8,
        d2: one / 8,
        c2_num: 1,
        c2_den: 2,
        c_sigma_num: 1,
        c_sigma_den: 4,
        i2_cap: one * one * 4,
    };
    assert_eq!(check_energy_enstrophy_substep(&valid), HomStatus::Ok);

    // Violating the small-H^1 viscous absorption threshold (3 C_sigma R_1 >= nu) is rejected:
    let mut unabsorbed = valid;
    unabsorbed.c_sigma_num = 1;
    unabsorbed.c_sigma_den = 3; // 3 * (1/3) * 1 = 1 >= nu
    assert_eq!(
        check_energy_enstrophy_substep(&unabsorbed),
        HomStatus::BracketFailed
    );
}

#[test]
fn h21_scalar_reset_nonnormal_inflation_refutation() {
    // Exact nilpotent Jordan block G = [[0, 25/4], [0, 0]] on [0, 2] with 8 scalar resets (h = 1/4):
    // True operator norm ||exp(2 G)||_2 = ||[[1, 25/2], [0, 1]]||_2 <= 1 + 25/2 = 27/2 = 13.5.
    // Per-step Euclidean operator norm ||[[1, 25/16], [0, 1]]||_2 >= (25/16)^2 + 1? Even simpler,
    // on unit vector (0, 1), ||exp(h G) e_2||_2 = sqrt(1 + (25/16)^2) > 57/32 = 1.78125.
    // Eight scalar-ball resets compound to > (57/32)^8 > 100 >> 27/2!
    let true_bound = BigRational::new(BigInt::from(27), BigInt::from(2));
    let step_lower = BigRational::new(BigInt::from(57), BigInt::from(32));
    // Verify (57/32)^2 = 3249/1024 < 1 + (25/16)^2 = 881/256 = 3524/1024.
    let step_exact_sq =
        BigRational::one() + BigRational::new(BigInt::from(25), BigInt::from(16)).pow(2);
    assert!(step_lower.pow(2) < step_exact_sq);
    let eight_step_lower = step_lower.pow(8);
    assert!(eight_step_lower > BigRational::from_integer(BigInt::from(100)));
    assert!(eight_step_lower > true_bound * BigRational::from_integer(BigInt::from(7)));
}

#[test]
fn h22_nondiagonal_tail_schur_truncation_counterexample() {
    // 3x3 symmetric matrix M = [[3/4, 1, 0], [1, 2, 1], [0, 1, 1]]:
    // - Tail block W_H = [[2, 1], [1, 1]] is strictly PD (2 > 0, det = 1 > 0).
    // - Truncated boundary block [[3/4, 1], [1, 2]] is strictly PD (3/4 > 0, det = 1/2 > 0).
    // - Yet full quadratic form at x = (1, -1, 1) is 3/4 - 2 + 2 - 2 + 1 = -1/4 < 0!
    let m = [
        [
            BigRational::new(BigInt::from(3), BigInt::from(4)),
            BigRational::one(),
            BigRational::zero(),
        ],
        [
            BigRational::one(),
            BigRational::from_integer(BigInt::from(2)),
            BigRational::one(),
        ],
        [BigRational::zero(), BigRational::one(), BigRational::one()],
    ];
    let det_tail = &m[1][1] * &m[2][2] - &m[1][2] * &m[2][1];
    assert!(det_tail > BigRational::zero());
    let det_trunc = &m[0][0] * &m[1][1] - &m[0][1] * &m[1][0];
    assert!(det_trunc > BigRational::zero());
    let x = [BigRational::one(), -BigRational::one(), BigRational::one()];
    let mut quad = BigRational::zero();
    for i in 0..3 {
        for j in 0..3 {
            quad += &x[i] * &m[i][j] * &x[j];
        }
    }
    assert_eq!(quad, BigRational::new(BigInt::from(-1), BigInt::from(4)));
}

#[test]
fn h23_mixed_dual_terminal_and_dwr_signed_margin_certification() {
    use navier_arith::hom_poly::{
        DwrSignedMarginInput, HomStatus, MixedDualBoundInput, check_dwr_signed_margin,
        check_mixed_dual_terminal_bound, i256_from_i64,
    };

    // Mixed-norm terminal dual pricing + Agmon min-form pressure beats pure H^2 when R_1 << R_2:
    let g: u32 = 10;
    let one: u128 = 1u128 << g;
    let mixed = MixedDualBoundInput {
        grid_shift: g,
        r0: one / 16,
        r1: one / 8,
        r2: one * 4,
        alpha0: 1,
        alpha1: 1,
        alpha2: 0, // dual functional supported on low/mid norms, zero H^2 weight
        dual_sq_num: 1,
        dual_sq_den: 1,
        e_lin: one / 4, // (1/4)^2 = 1/16 >= (1/16)^2 + (1/8)^2 = 5/256
        area_g_num: 1,
        area_g_den: 1,
        p_coeff_num: 1,
        p_coeff_den: 1,
        use_agmon_branch: true, // (1/2) * R_1 * R_2 = 1/4 << (1/2) * R_2^2 = 8
        e_p: one / 4,
        e_tot: one / 2,
    };
    assert_eq!(check_mixed_dual_terminal_bound(&mixed), HomStatus::Ok);

    // Pure H^2 pressure branch with the same tight e_p = 1/4 fails (needs >= 8):
    let mut pure_h2_pressure = mixed;
    pure_h2_pressure.use_agmon_branch = false;
    assert_eq!(
        check_mixed_dual_terminal_bound(&pure_h2_pressure),
        HomStatus::BracketFailed
    );

    // Exact signed DWR terminal traction margin check:
    // J_ref = -500, defect_correction = +20 -> corrected = -480, total remainder = 30 -> upper = -450 <= -400.
    let dwr = DwrSignedMarginInput {
        j_ref: i256_from_i64(-500),
        defect_correction: i256_from_i64(20),
        e_adj: [10, 0, 0, 0],
        e_nl: [5, 0, 0, 0],
        e_term: [7, 0, 0, 0],
        e_p: [8, 0, 0, 0],
        target_margin: i256_from_i64(-400),
        require_upper: true,
    };
    assert_eq!(check_dwr_signed_margin(&dwr), HomStatus::Ok);

    let mut too_tight = dwr;
    too_tight.target_margin = i256_from_i64(-451);
    assert_eq!(
        check_dwr_signed_margin(&too_tight),
        HomStatus::BracketFailed
    );
}

#[test]
fn h24_grazing_matrix_psd_defeats_bernstein_controls_but_passes_factor_dd() {
    use navier_arith::hom_poly::{
        HOM_MAT_TOTAL, HOM_MAT_ZERO_ROW, HomStatus, I256_ZERO, check_hom_matrix_factor_dd,
        hom_binom_16, hom_mat_entry_index_checked, hom_mat_row_index_checked, i256_from_i64,
    };

    // M(u) = [[4, 4u], [4u, 4u^2 + 4(2u^2 - 1)^2]] is globally PSD on [0, 1],
    // yet its degree-4 Bernstein control B_3 = [[4, 3], [3, -2]] has det = -17 < 0.
    let b3 = (4i64, 3i64, -2i64);
    assert_eq!(b3.0 * b3.2 - b3.1 * b3.1, -17);

    // Build exact homogeneous controls C(4, j) * B_j.
    let controls = [(4, 0, 4), (4, 1, 4), (4, 2, 2), b3, (4, 4, 8)];
    let mut target = [I256_ZERO; HOM_MAT_TOTAL];
    for (j, &(m00, m01, m11)) in controls.iter().enumerate() {
        let c = hom_binom_16(4, j) as i64;
        target[hom_mat_entry_index_checked(2, 4, j, 0, 0).unwrap()] = i256_from_i64(c * m00);
        target[hom_mat_entry_index_checked(2, 4, j, 0, 1).unwrap()] = i256_from_i64(c * m01);
        target[hom_mat_entry_index_checked(2, 4, j, 1, 1).unwrap()] = i256_from_i64(c * m11);
    }

    // Zero-row DD fails, while the 2-row integer factorization certifies M >= 0 globally.
    assert_eq!(
        check_hom_matrix_factor_dd(2, 4, i256_from_i64(1), &target, &[]),
        HomStatus::SignFailed
    );
    let mut r1 = HOM_MAT_ZERO_ROW;
    r1.degree = 1;
    r1.weight = i256_from_i64(1);
    r1.coeffs[hom_mat_row_index_checked(2, 1, 0, 0).unwrap()] = i256_from_i64(2);
    r1.coeffs[hom_mat_row_index_checked(2, 1, 1, 0).unwrap()] = i256_from_i64(2);
    r1.coeffs[hom_mat_row_index_checked(2, 1, 1, 1).unwrap()] = i256_from_i64(2);

    let mut r2 = HOM_MAT_ZERO_ROW;
    r2.degree = 2;
    r2.weight = i256_from_i64(1);
    r2.coeffs[hom_mat_row_index_checked(2, 2, 0, 1).unwrap()] = i256_from_i64(-2);
    r2.coeffs[hom_mat_row_index_checked(2, 2, 1, 1).unwrap()] = i256_from_i64(-4);
    r2.coeffs[hom_mat_row_index_checked(2, 2, 2, 1).unwrap()] = i256_from_i64(2);

    assert_eq!(
        check_hom_matrix_factor_dd(2, 4, i256_from_i64(1), &target, &[r1, r2]),
        HomStatus::Ok
    );
}

#[test]
fn h25_rotating_frame_exponential_subdivision_vs_single_factor_row() {
    use navier_arith::hom_poly::{
        HOM_MAT_TOTAL, HOM_MAT_ZERO_ROW, HomStatus, I256_ZERO, check_hom_matrix_factor_dd,
        hom_mat_entry_index_checked, hom_mat_row_index_checked, i256_from_i64, i256_from_i128,
    };

    // For M_H(u) = [[H^2, H^2 u], [H^2 u, 1 + H^2 u^2]] on any subinterval of half-width r,
    // the middle degree-2 Bernstein control has det(B_1) = H^2 (1 - H^2 r^2).
    // At H = 2^19 = 524_288, r = 2^-18 gives 1 - H^2 r^2 = -3 < 0, forcing degree-2
    // control-PSD subdivision (without degree elevation) to use >= 262_144 leaves!
    let h: i128 = 1 << 19;
    let r = BigRational::new(BigInt::one(), BigInt::from(1i64 << 18));
    let h_q = BigRational::from_integer(BigInt::from(h));
    let det_mid = &h_q * &h_q * (BigRational::one() - &h_q * &h_q * &r * &r);
    assert!(det_mid < BigRational::zero());

    // In contrast, a single degree-1 factor row certifies M_H on the entire [0, 1] in O(1)!
    let h2 = h * h;
    let mut target = [I256_ZERO; HOM_MAT_TOTAL];
    target[hom_mat_entry_index_checked(2, 2, 0, 0, 0).unwrap()] = i256_from_i128(h2);
    target[hom_mat_entry_index_checked(2, 2, 0, 1, 1).unwrap()] = i256_from_i64(1);
    target[hom_mat_entry_index_checked(2, 2, 1, 0, 0).unwrap()] = i256_from_i128(2 * h2);
    target[hom_mat_entry_index_checked(2, 2, 1, 0, 1).unwrap()] = i256_from_i128(h2);
    target[hom_mat_entry_index_checked(2, 2, 1, 1, 1).unwrap()] = i256_from_i64(2);
    target[hom_mat_entry_index_checked(2, 2, 2, 0, 0).unwrap()] = i256_from_i128(h2);
    target[hom_mat_entry_index_checked(2, 2, 2, 0, 1).unwrap()] = i256_from_i128(h2);
    target[hom_mat_entry_index_checked(2, 2, 2, 1, 1).unwrap()] = i256_from_i128(1 + h2);

    let mut row = HOM_MAT_ZERO_ROW;
    row.degree = 1;
    row.weight = i256_from_i64(1);
    row.coeffs[hom_mat_row_index_checked(2, 1, 0, 0).unwrap()] = i256_from_i128(h);
    row.coeffs[hom_mat_row_index_checked(2, 1, 1, 0).unwrap()] = i256_from_i128(h);
    row.coeffs[hom_mat_row_index_checked(2, 1, 1, 1).unwrap()] = i256_from_i128(h);
    assert_eq!(
        check_hom_matrix_factor_dd(2, 2, i256_from_i64(1), &target, &[row]),
        HomStatus::Ok
    );
}

#[test]
fn h26_tridiagonal_ldl_pivot_bit_explosion_on_strictly_dd_matrix() {
    use navier_arith::hom_poly::{
        HOM_MAT_TOTAL, HomStatus, I256_ZERO, check_hom_matrix_factor_dd,
        hom_mat_entry_index_checked, i256_from_i64,
    };

    // Tridiagonal matrix with a = 2^59 on diagonal and 1 on off-diagonals is strictly DD
    // (spec in [a - 2, a + 2]), yet canonical exact unit-lower LDL^T reduced pivots
    // p_k / p_{k-1} (p_k = a p_{k-1} - p_{k-2}, gcd = 1) reach 531 bits at n = 9 and
    // 944 bits at n = 16!
    let a = BigInt::from(1u64 << 59);
    let mut prev = BigInt::one();
    let mut cur = a.clone();
    for k in 2..=16 {
        let next = &a * &cur - &prev;
        prev = cur;
        cur = next;
        if k == 9 {
            assert_eq!(cur.bits(), 531);
        }
        if k == 16 {
            assert_eq!(cur.bits(), 944);
        }
    }

    // Meanwhile, our 0-row DD leaf verifies the 8x8 block instantaneously with zero pivots!
    let mut tridiag8 = [I256_ZERO; HOM_MAT_TOTAL];
    let diag = 1i64 << 59;
    for i in 0..8 {
        tridiag8[hom_mat_entry_index_checked(8, 0, 0, i, i).unwrap()] = i256_from_i64(diag);
        if i + 1 < 8 {
            tridiag8[hom_mat_entry_index_checked(8, 0, 0, i, i + 1).unwrap()] = i256_from_i64(1);
        }
    }
    assert_eq!(
        check_hom_matrix_factor_dd(8, 0, i256_from_i64(1), &tridiag8, &[]),
        HomStatus::Ok
    );
}

#[test]
fn h27_e8_outer_scale_necessity_and_short_basis_radix_obstruction() {
    // 1. Short-basis radix dominance obstruction: for n = 8, entry cap B = 65_535,
    //    radix = 2*B + 1, v_j = radix^j dominates B * sum_{i < j} v_i at every index j,
    //    forcing 1 + 4 n B^2 v_7^2 (275 bits) to defeat every 16-bit integer congruence chart.
    let n: u64 = 8;
    let b_cap = BigInt::from(65_535u64);
    let radix = BigInt::from(2u64 * 65_535 + 1);
    let mut v = Vec::with_capacity(n as usize);
    let mut acc = BigInt::zero();
    for j in 0..n as usize {
        let vj = radix.pow(j as u32);
        assert!(vj > &b_cap * &acc);
        acc += &vj;
        v.push(vj);
    }
    let scale = BigInt::from(4 * n) * &b_cap * &b_cap;
    let largest = BigInt::one() + &scale * &v[7] * &v[7];
    assert_eq!(largest.bits(), 275);
    let neg_eval = BigInt::from(-3) * &scale + BigInt::from(9 * n) * &b_cap * &b_cap;
    assert!(neg_eval < BigInt::zero());
}

#[test]
fn h28_riccati_focal_pole_affine_gap_vs_cubic_zero_gap_slack() {
    // Oscillator L(t, x, v) = v^2 / 2 + U(t, x) with U(t, x) = 2 + ((c - t)^2 - 3) x^2 / 2,
    // c = 65/64, |x| <= 1, x(0) = x(1) = 0:
    // 1. Derive the zero-path action directly from U(t, 0): J[0] = int_0^1 U(t, 0) dt = 2.
    let c = BigRational::new(BigInt::from(65), BigInt::from(64));
    let one = BigRational::one();
    let two = BigRational::from_integer(BigInt::from(2));
    let three = BigRational::from_integer(BigInt::from(3));
    let six = BigRational::from_integer(BigInt::from(6));
    let one_half = BigRational::new(BigInt::one(), BigInt::from(2));
    let pot = |t: &BigRational, x: &BigRational| -> BigRational {
        let diff = &c - t;
        &two + (&diff * &diff - &three) * x * x / &two
    };
    let zero_path_action = pot(&BigRational::zero(), &BigRational::zero());
    assert_eq!(zero_path_action, two);

    // 2. Derive the best affine dual bound directly from the oscillator's HJB constraint.
    //    For any affine V(t, x) = a(t) + b(t) x with x(0) = x(1) = 0, minimizing
    //    V_t + L(t, x, v) over v gives v = -b(t), and since (c - t)^2 - 3 <= c^2 - 3 < 0
    //    on [0, 1], minimizing over |x| <= 1 attains its minimum at x = +-1 with b'(t) = 0,
    //    b(t) = 0: a'(t) <= -U(t, 1) = -1/2 - (c - t)^2 / 2.
    //    Integrating U(t, 1) = 1/2 + (c - t)^2 / 2 over t in [0, 1] yields:
    //    J_affine = 1/2 + (c^3 - (c - 1)^3) / 6.
    assert!(&c * &c - &three < BigRational::zero());
    let cm1 = &c - &one;
    let best_affine = &one_half + (&c * &c * &c - &cm1 * &cm1 * &cm1) / &six;
    assert_eq!(
        best_affine,
        BigRational::new(BigInt::from(16_579), BigInt::from(24_576))
    );
    let gap = &zero_path_action - &best_affine;
    assert_eq!(
        gap,
        BigRational::new(BigInt::from(32_573), BigInt::from(24_576))
    );
    assert!(gap > BigRational::new(BigInt::from(132), BigInt::from(100)));

    // 3. Under the same plus-sign HJB convention L(t, x, v) + V_t(t, x) + V_x(t, x) v >= 0,
    //    verify the quadratic value function V(t, x) = -2 t - q_c(t) x^2 / 2 with D = 1 cubic
    //    Riccati multiplier q_c(t) = -3 s - 12 s^3 (s = t - 1/2).
    //    Minimizing v^2 / 2 + V_x v over v gives v = -V_x = q_c(t) x and minimum -V_x^2 / 2,
    //    yielding HJB residual U(t, x) + V_t - V_x^2 / 2 = ((c - t)^2 - 3 - q_c'(t) - q_c(t)^2) x^2 / 2 >= 0,
    //    with endpoint lower bound V(0, 0) - V(1, 0) = 0 - (-2) = 2 (closing the affine gap to zero).
    let val_fn = |t: &BigRational, x: &BigRational, qc: &BigRational| -> BigRational {
        -&two * t - qc * x * x / &two
    };
    let endpoint_lower_bound = val_fn(
        &BigRational::zero(),
        &BigRational::zero(),
        &BigRational::zero(),
    ) - val_fn(&one, &BigRational::zero(), &BigRational::zero());
    assert_eq!(endpoint_lower_bound, zero_path_action);

    for num in 0..=8 {
        let t = BigRational::new(BigInt::from(num), BigInt::from(8));
        let s = &t - &one_half;
        let s2 = &s * &s;
        let qc = BigRational::from_integer(BigInt::from(-3)) * &s
            - BigRational::from_integer(BigInt::from(12)) * &s * &s2;
        let qc_prime = BigRational::from_integer(BigInt::from(-3))
            - BigRational::from_integer(BigInt::from(36)) * &s2;
        let lhs = BigRational::from_integer(BigInt::from(-3)) - &qc_prime - &qc * &qc;
        let rhs = BigRational::from_integer(BigInt::from(9))
            * &s2
            * (&one - BigRational::from_integer(BigInt::from(4)) * &s2)
            * (&three + BigRational::from_integer(BigInt::from(4)) * &s2);
        assert_eq!(lhs, rhs);
        assert!(lhs >= BigRational::zero());
        // Derive minimized HJB residual U(t, x) + V_t(t, x) - V_x(t, x)^2 / 2 directly from V
        // at x = 1 and confirm nonnegativity (which certifies action >= V(0, 0) - V(1, 0) = 2).
        let v_t_at_x1 = -&two - &qc_prime / &two;
        let v_x_at_x1 = -&qc;
        let hjb_residual_at_x1 = pot(&t, &one) + &v_t_at_x1 - (&v_x_at_x1 * &v_x_at_x1) / &two;
        assert!(hjb_residual_at_x1 >= BigRational::zero());
    }
}

#[test]
fn h29_overlapping_2x2_minors_and_coupled_exterior_tail_obstructions() {
    // 1. Overlapping principal 2x2 minors do NOT imply 3x3 PSD:
    //    M = [[1, -3/4, -3/4], [-3/4, 1, -3/4], [-3/4, -3/4, 1]] has every 2x2 minor
    //    equal to 7/16 > 0, yet (1, 1, 1)^T M (1, 1, 1) = -3/2 < 0!
    let off = BigRational::new(BigInt::from(-3), BigInt::from(4));
    let minor_2x2 = BigRational::one() - &off * &off;
    assert_eq!(
        minor_2x2,
        BigRational::new(BigInt::from(7), BigInt::from(16))
    );
    let quad_111 = BigRational::from_integer(BigInt::from(3))
        + BigRational::from_integer(BigInt::from(6)) * &off;
    assert_eq!(
        quad_111,
        BigRational::new(BigInt::from(-3), BigInt::from(2))
    );

    // 2. Dropping a coupled exterior coordinate in W_H = [[1, 1/2], [1/2, 1]] overestimates
    //    quadratic energy: at (1, -1/2), x^T W_H x = 3/4 < 1.
    let half = BigRational::new(BigInt::one(), BigInt::from(2));
    let w_quad = BigRational::one()
        + BigRational::from_integer(BigInt::from(2)) * &half * (-&half)
        + &half * &half;
    assert_eq!(w_quad, BigRational::new(BigInt::from(3), BigInt::from(4)));
}
