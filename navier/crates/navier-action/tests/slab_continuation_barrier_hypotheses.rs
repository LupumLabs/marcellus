//! Executable exact-arithmetic falsification and positive-bridge tests mirroring
//! `proofs/Navier/SlabContinuationBarrierHypotheses.lean` one-to-one:
//!
//! 1. H1: Riccati blowup / linear-Nagumo refutation and zero-damping exponential inflation vs.
//!    nonlinear Riccati barrier and exact rational integrating-factor geometric slab chaining.
//! 2. H2: Coupled `2 x 2` low-high negative-diagonal Metzler fallacy vs. weighted `l_1`
//!    Lyapunov contraction with explicit positive rational decay rate `mu`.
//! 3. H3: Affine polynomial pole-error lower bound (`delta = 1/16`, error `> 3.34`) vs.
//!    shared-denominator rational slab residual clearing replayed through `navier_arith::hom_poly`.
//! 4. H4: Naive denominator product overflow (`2^300 > 2^256 - 1`) and signed scaling inversion
//!    vs. positive-LCM primitive-content equivalence in `RatPoly::to_primitive_i128_metered`.
//! 5. H5: Dropped or sign-flipped seam jump support breaking weak duality vs. live 2-piece
//!    `verify_dual_arc` replay confirming exact jump-support subtraction.

use navier_action::checker::{DualArcCertificate, DualArcPiece, SignEvidence, verify_dual_arc};
use navier_action::model::{Point2, RatTerm, SlabModel};
use navier_action::poly::RatPoly;
use navier_arith::hom_poly::{
    HOM_MAX_DEGREE, HomPoly, HomStatus, I256, hom_add_aligned, hom_controls_nonneg,
    hom_controls_positive, hom_mul, hom_wronskian,
};
use navier_core::{Verdict, WorkBudget};
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Zero};

fn rat(n: i64, d: i64) -> BigRational {
    BigRational::new(BigInt::from(n), BigInt::from(d))
}

fn i256(v: i128) -> I256 {
    if v < 0 {
        let mag = v.unsigned_abs();
        I256 {
            negative: true,
            limbs: [mag as u64, (mag >> 64) as u64, 0, 0],
        }
    } else {
        let mag = v as u128;
        I256 {
            negative: false,
            limbs: [mag as u64, (mag >> 64) as u64, 0, 0],
        }
    }
}

#[test]
fn h1_riccati_blowup_zero_damping_inflation_and_rational_exp_chaining() {
    // 1. Riccati y' = y^2 with y(0) = 1: forward Euler at h = 1 predicts 2,
    //    yet y(1 - 1/1000) = 1000 > 2.
    let euler_pred = rat(1, 1) + rat(1, 1) * rat(1, 1);
    assert_eq!(euler_pred, rat(2, 1));
    let t_near = rat(999, 1000);
    let y_exact = BigRational::one() / (BigRational::one() - t_near);
    assert_eq!(y_exact, rat(1000, 1));
    assert!(y_exact > euler_pred);

    // 2. Linear Nagumo G <= D * P_cap fails for nonlinear y' = -y + y^2 + 1/2 at P_cap = 1:
    let (d, b, g, p_cap) = (rat(1, 1), rat(1, 1), rat(1, 2), rat(1, 1));
    assert!(g <= &d * &p_cap);
    let drift_at_cap = -&d * &p_cap + &b * &p_cap * &p_cap + &g;
    assert_eq!(drift_at_cap, rat(1, 2));
    assert!(drift_at_cap > BigRational::zero());

    // 3. Nonlinear Riccati barrier condition B * P_cap^2 + G <= D * P_cap holds when D = 2:
    let d_strong = rat(2, 1);
    assert!(&b * &p_cap * &p_cap + &g <= &d_strong * &p_cap);

    // 4. Zero-damping vs. exact rational integrating-factor geometric chain on y' + 2 y = 1, h = 1:
    //    r = 1 / (1 + D h) = 1/3, q = 2 h / (2 + D h) = 2/4 = 1/2, G = 1, P_0 = 1.
    let r = rat(1, 3);
    let q = rat(1, 2);
    let mut p_zero_damp = rat(1, 1);
    let mut p_rational_chain = rat(1, 1);
    let mut r_pow = BigRational::one();
    for _ in 0..8 {
        p_zero_damp = &p_zero_damp + rat(1, 1);
        p_rational_chain = &r * &p_rational_chain + &q;
        r_pow = &r_pow * &r;
    }
    let closed_form =
        &r_pow * rat(1, 1) + ((BigRational::one() - &r_pow) / (BigRational::one() - &r)) * &q;
    assert_eq!(p_rational_chain, closed_form);
    assert!(p_zero_damp == rat(9, 1));
    // Steady-state geometric ceiling is q / (1 - r) = (1/2) / (2/3) = 3/4 < 1!
    assert!(p_rational_chain < rat(1, 1));
}

#[test]
fn h2_metzler_negative_diagonal_fallacy_and_weighted_lyapunov_contraction() {
    // 1. Negative diagonals (-1, -10) with c_LH = 4, c_HL = 3 satisfy c_LH * c_HL = 12 > 10 = d_L * d_H:
    let (d_l, d_h, c_lh, c_hl) = (1.0f64, 10.0f64, 4.0f64, 3.0f64);
    assert!(c_lh * c_hl > d_l * d_h);
    let lam = (-11.0 + 129.0f64.sqrt()) / 2.0;
    assert!(lam > 0.17);
    // Verify eigenvector (4, lam + 1) satisfies M v = lam v to machine precision.
    let v_l = 4.0;
    let v_h = lam + 1.0;
    assert!(((-d_l * v_l + c_lh * v_h) - lam * v_l).abs() < 1e-12);
    assert!(((c_hl * v_l - d_h * v_h) - lam * v_h).abs() < 1e-12);

    // 2. Stable Hurwitz case: d_L = 1, d_H = 10, c_LH = 2, c_HL = 3 -> c_LH * c_HL = 6 < 10.
    //    Valid weight interval is (c_LH / d_H, d_L / c_HL) = (1/5, 1/3); midpoint alpha = 4/15.
    let (dl_r, dh_r, clh_r, chl_r) = (rat(1, 1), rat(10, 1), rat(2, 1), rat(3, 1));
    let alpha = rat(4, 15);
    assert!(&alpha * &chl_r < dl_r);
    assert!(clh_r < &alpha * &dh_r);
    let mu1 = &dl_r - &alpha * &chl_r;
    let mu2 = &dh_r - &clh_r / &alpha;
    assert_eq!(mu1, rat(1, 5));
    assert_eq!(mu2, rat(5, 2));
    let mu = mu1.min(mu2);
    assert_eq!(mu, rat(1, 5));
}

#[test]
fn h3_polynomial_pole_collapse_and_rational_slab_residual_hom_poly_replay() {
    // 1. Exact 3-point alternation lower bound at delta = 1/16:
    //    1 / (4 * (1/16) * (17/16) * (9/8)) = 2048 / 612 = 512 / 153 > 3.34.
    let delta = rat(1, 16);
    let lb = BigRational::one()
        / (rat(4, 1)
            * &delta
            * (BigRational::one() + &delta)
            * (BigRational::one() + rat(2, 1) * &delta));
    assert_eq!(lb, rat(512, 153));
    assert!(lb > rat(334, 100));

    // 2. Shared-denominator rational slab v(u) = P(u) / Q(u) = 1 / (2 - u) on [0, 1]:
    //    Q(u) = 2 - u = 2*(1-u) + 1*u > 0 in homogeneous Bernstein basis (controls [2, 1]).
    //    Satisfies exact Riccati ODE v'(u) - v(u)^2 = 0 (L = 0, B = -1, F = 0) with R_num = 0!
    let mut q_controls = [i256(0); HOM_MAX_DEGREE + 1];
    q_controls[0] = i256(2);
    q_controls[1] = i256(1);
    let q_poly = HomPoly {
        degree: 1,
        coeffs: q_controls,
    };
    assert_eq!(hom_controls_positive(&q_poly), HomStatus::Ok);

    //    With nonzero forcing defect F(u) = 1/4, build the cleared integer residual directly:
    //    `4 R_num(u) = 4 (P'(u) Q(u) - P(u) Q'(u) - P(u)^2) - Q(u)^2` via live `hom_wronskian`,
    //    `hom_mul`, and `hom_add_aligned`, then test `16 * (M_num * Q^4 - M_den * R_num^2)` at:
    //      - M = 1/16 (exact zero slack: nonneg Ok, positive SignFailed),
    //      - M = 1/8  (strict positive slack: positive Ok),
    //      - M = 1/32 (insufficient cap: nonneg SignFailed).
    let mut p_controls = [i256(0); HOM_MAX_DEGREE + 1];
    p_controls[0] = i256(1);
    let p_poly = HomPoly {
        degree: 0,
        coeffs: p_controls,
    };
    let wronsk = hom_wronskian(&p_poly, &q_poly);
    assert_eq!(wronsk.status, HomStatus::Ok);
    let p2 = hom_mul(&p_poly, &p_poly);
    assert_eq!(p2.status, HomStatus::Ok);
    let riccati_defect = hom_add_aligned(&wronsk.poly, i256(1), &p2.poly, i256(-1));
    assert_eq!(riccati_defect.status, HomStatus::Ok);
    assert_eq!(riccati_defect.poly.degree, 0);
    assert_eq!(riccati_defect.poly.coeffs[0], i256(0));

    let q2_res = hom_mul(&q_poly, &q_poly);
    assert_eq!(q2_res.status, HomStatus::Ok);
    // `4 R_num = 4 * (W - P^2) - Q^2 = -Q^2`, so `16 R_num^2 = Q^4`.
    let four_r_num = hom_add_aligned(&riccati_defect.poly, i256(4), &q2_res.poly, i256(-1));
    assert_eq!(four_r_num.status, HomStatus::Ok);
    let sixteen_r_num_sq = hom_mul(&four_r_num.poly, &four_r_num.poly);
    assert_eq!(sixteen_r_num_sq.status, HomStatus::Ok);
    let q4_res = hom_mul(&q2_res.poly, &q2_res.poly);
    assert_eq!(q4_res.status, HomStatus::Ok);
    assert_eq!(q4_res.poly.degree, 4);
    for (idx, val) in [16i128, 32, 24, 8, 1].into_iter().enumerate() {
        assert_eq!(q4_res.poly.coeffs[idx], i256(val));
        assert_eq!(sixteen_r_num_sq.poly.coeffs[idx], i256(val));
    }

    // M = 1/16: 16 * (1 * Q^4 - 16 * R_num^2) = 16 * Q^4 - 16 * (16 R_num^2) / 16 = Q^4 - 16 R_num^2 = 0.
    let slack_eq = hom_add_aligned(&q4_res.poly, i256(1), &sixteen_r_num_sq.poly, i256(-1));
    assert_eq!(slack_eq.status, HomStatus::Ok);
    assert_eq!(hom_controls_nonneg(&slack_eq.poly), HomStatus::Ok);
    assert_eq!(hom_controls_positive(&slack_eq.poly), HomStatus::SignFailed);

    // M = 1/8: 16 * (1/8 * Q^4 - R_num^2) = 2 * Q^4 - 16 * R_num^2 = Q^4 > 0.
    let slack_pos = hom_add_aligned(&q4_res.poly, i256(2), &sixteen_r_num_sq.poly, i256(-1));
    assert_eq!(slack_pos.status, HomStatus::Ok);
    assert_eq!(hom_controls_nonneg(&slack_pos.poly), HomStatus::Ok);
    assert_eq!(hom_controls_positive(&slack_pos.poly), HomStatus::Ok);

    // M = 1/32: 32 * (1/32 * Q^4 - R_num^2) = Q^4 - 2 * (16 * R_num^2) = -Q^4 < 0.
    let slack_neg = hom_add_aligned(&q4_res.poly, i256(1), &sixteen_r_num_sq.poly, i256(-2));
    assert_eq!(slack_neg.status, HomStatus::Ok);
    assert_eq!(hom_controls_nonneg(&slack_neg.poly), HomStatus::SignFailed);
    assert_eq!(
        hom_controls_positive(&slack_neg.poly),
        HomStatus::SignFailed
    );

    //    Negative/boundary checks on live sign checkers:
    //    zero-endpoint polynomial fails strict positivity; interior-negative fails both.
    let mut zero_end_controls = [i256(0); HOM_MAX_DEGREE + 1];
    zero_end_controls[0] = i256(2);
    zero_end_controls[1] = i256(0);
    let zero_end = HomPoly {
        degree: 1,
        coeffs: zero_end_controls,
    };
    assert_eq!(hom_controls_nonneg(&zero_end), HomStatus::Ok);
    assert_eq!(hom_controls_positive(&zero_end), HomStatus::SignFailed);

    let mut neg_mid_controls = [i256(0); HOM_MAX_DEGREE + 1];
    neg_mid_controls[0] = i256(2);
    neg_mid_controls[1] = i256(-1);
    let neg_mid = HomPoly {
        degree: 1,
        coeffs: neg_mid_controls,
    };
    assert_eq!(hom_controls_nonneg(&neg_mid), HomStatus::SignFailed);
    assert_eq!(hom_controls_positive(&neg_mid), HomStatus::SignFailed);
}

#[test]
fn h4_naive_denom_product_overflow_and_positive_lcm_primitive_equivalence() {
    // 1. 10 shared denominators 2^30: product = 2^300 > 2^256 - 1, while lcm = 2^30 fits in i128.
    let d_shared = BigInt::from(1u64) << 30u32;
    let naive_prod = d_shared.pow(10);
    let i256_max = (BigInt::from(1u64) << 256u32) - BigInt::from(1u64);
    assert!(naive_prod > i256_max);

    // 2. Live `RatPoly::to_primitive_i128_metered` clears shared denominator 2^30 via LCM and
    //    divides out nontrivial common content 3 (odd, so uncancelled by 2^30) while preserving sign.
    let den_pow30 = 1i64 << 30;
    let coeffs_pos: Vec<BigRational> = (0..10).map(|k| rat(3 * (k + 1), den_pow30)).collect();
    // Confirm the reduced first coefficient retains numerator 3 (nontrivial content path).
    assert_eq!(coeffs_pos[0].numer(), &BigInt::from(3));
    let poly_pos = RatPoly::from_coeffs(coeffs_pos);
    let prim_pos = poly_pos
        .to_primitive_i128_metered(16, |_| Ok::<(), ()>(()))
        .expect("positive LCM primitive reduction should succeed");
    // Common content 3 is divided out: [1, 2, ..., 10].
    let expected_pos: Vec<i128> = (1..=10).collect();
    assert_eq!(prim_pos, expected_pos);

    let poly_neg = RatPoly::from_coeffs(vec![rat(-1, 1), rat(-1, 1)]);
    let prim_neg = poly_neg
        .to_primitive_i128_metered(16, |_| Ok::<(), ()>(()))
        .expect("negative polynomial reduction preserves sign");
    assert_eq!(prim_neg, vec![-1, -1]);
}

#[test]
fn h5_dropped_or_flipped_jump_penalty_vs_live_verify_dual_arc() {
    // Build the exact 2-piece constant-trajectory witness from `dropped_or_flipped_jump_penalty_breaks_duality`
    // and replay it live through `verify_dual_arc`!
    let p_one = Point2::new(rat(1, 1), rat(0, 1));
    let p_two = Point2::new(rat(2, 1), rat(0, 1));
    let p_mid = Point2::new(rat(3, 2), rat(0, 1));
    let model = SlabModel {
        terms: vec![RatTerm {
            s11: rat(1, 1),
            s12: rat(0, 1),
            s22: rat(1, 1),
            base: rat(1, 1),
            slope: Point2::new(rat(0, 1), rat(0, 1)),
        }],
        start: p_one.clone(),
        finish: p_one.clone(),
        contact: rat(1, 2),
        horizon: rat(1, 1),
        first: vec![p_one.clone()],
        second: vec![p_one.clone()],
        // Keep slab vertices at (1, 0) and place the unique maximizer (2, 0) strictly between
        // two smaller vertices (1, 0) and (3/2, 0) so neither first nor last is the maximum.
        touch: vec![p_one.clone(), p_two.clone(), p_mid.clone()],
    };

    // Piece 0: P_0 = (0, 0), z = (0, 0), Q = 0 -> rate = 0 >= 0, vertex = 0 >= 0.
    // Piece 1: P_1 = (1, 0), z = (1/2, 0) so 2 S z - P_1 = (0, 0) >= 0,
    //          Q = 1/4 so d_1 Q - P_1' . w - d_1 m(w) z^T S z = (1/2)*(1/4) - 0 - (1/2)*(1)*(1/4) = 0 >= 0.
    // Exact dual price accounting:
    //   end_term   = P_1(1) . finish = 1
    //   start_term = P_0(0) . start  = 0
    //   integral   = (1/2) * 0 + (1/2) * (1/4) = 1/8
    //   jump_sum   = sup_{touch} (P_1(0) - P_0(1)) . x = max(1, 2) = 2
    //   exact price = 1 - 0 - 1/8 - 2 = -9/8 <= 0 = A(r)!
    //   Using slab vertices or only the first touch vertex would give -1/8 != -9/8;
    //   dropping jump_sum gives 7/8 > 0 = A(r) (UNSOUND!).
    let zero_ev = SignEvidence::zero_nonnegative();
    let cert = DualArcCertificate {
        cut: 1,
        pieces: vec![
            DualArcPiece {
                stop: rat(1, 2),
                costate: [RatPoly::zero(), RatPoly::zero()],
                tests: vec![[RatPoly::zero(), RatPoly::zero()]],
                envelope: RatPoly::zero(),
                rate_evidence: [zero_ev.clone(), zero_ev.clone()],
                vertex_evidence: vec![zero_ev.clone()],
            },
            DualArcPiece {
                stop: rat(1, 1),
                costate: [RatPoly::constant(rat(1, 1)), RatPoly::zero()],
                tests: vec![[RatPoly::constant(rat(1, 2)), RatPoly::zero()]],
                envelope: RatPoly::constant(rat(1, 4)),
                rate_evidence: [zero_ev.clone(), zero_ev.clone()],
                vertex_evidence: vec![zero_ev],
            },
        ],
    };

    let checked = verify_dual_arc(&model, &cert, WorkBudget::UNBOUNDED);
    match checked.verdict {
        Verdict::Certified(bound) => {
            // Exact certified price includes `-jump_sum = -2`, giving `-9/8 <= 0 = A(r)`.
            assert_eq!(*bound.price(), rat(-9, 8));
            assert!(*bound.price() <= BigRational::zero());
            // Without `-jump_sum`, the false bound would be `7/8 > 0 = A(r)`.
            assert!(bound.price() + rat(2, 1) > BigRational::zero());
        }
        other => panic!("expected Certified dual bound, got {other:?}"),
    }
    // Replay with the maximizing touch vertex placed first and last as well to verify order invariance.
    for touch_order in [
        vec![p_two.clone(), p_mid.clone(), p_one.clone()],
        vec![p_mid, p_one, p_two],
    ] {
        let mut model_perm = model.clone();
        model_perm.touch = touch_order;
        match verify_dual_arc(&model_perm, &cert, WorkBudget::UNBOUNDED).verdict {
            Verdict::Certified(bound_perm) => assert_eq!(*bound_perm.price(), rat(-9, 8)),
            other => panic!("expected Certified dual bound under permuted touch, got {other:?}"),
        }
    }

    // 4-piece live replay (`cut = 2`) with nonconstant linear costates on EVERY piece, distinct
    // support sets, and distinct jump magnitudes before (`first`), at (`touch`), and after
    // (`second`) the contact seam:
    //   first  = [(1, 0)] (v = 1), touch = [(2, 0)], second = [(3, 0)] (v = 3), d_j = 1/4
    //   Piece 0 ([0, 1/4]):   P_0(u) = (2u, 0)       -> P_0(0) = 0,  P_0(1) = 2
    //   Piece 1 ([1/4, 1/2]): P_1(u) = (3 + 4u, 0)   -> P_1(0) = 3,  P_1(1) = 7   (first jump  = 3 - 2 = 1,   val = 1)
    //   Piece 2 ([1/2, 3/4]): P_2(u) = (11 + 6u, 0)  -> P_2(0) = 11, P_2(1) = 17  (touch jump  = 11 - 7 = 4,  val = 8)
    //   Piece 3 ([3/4, 1]):   P_3(u) = (33 + 8u, 0)  -> P_3(0) = 33, P_3(1) = 41  (second jump = 33 - 17 = 16, val = 48)
    // Setting z_j(u) = (P_j(u) / 2, 0) and Q_j(u) = 4 b_j v_j + (a_j + b_j u)^2 / 4 makes both
    // the rate residual 2 z_j - P_j and the vertex residual d_j Q_j - P'_j . w - d_j z_j^2 vanish
    // identically. Because every piece has nonzero slope b_j, evaluating either side of ANY seam
    // at the wrong endpoint strictly alters the jump sum and certified price.
    // Exact means: 25/3, 271/12, 487/4, 5275/12 -> integral_sum = (1/4) * (2369/4) = 2369/16.
    // Exact price = P_3(1).finish - P_0(0).start - integral_sum - jump_sum
    //             = 41 - 0 - 2369/16 - (1 + 8 + 48) = -2625/16.
    let p_three = Point2::new(rat(3, 1), rat(0, 1));
    let model4 = SlabModel {
        terms: vec![RatTerm {
            s11: rat(1, 1),
            s12: rat(0, 1),
            s22: rat(1, 1),
            base: rat(1, 1),
            slope: Point2::new(rat(0, 1), rat(0, 1)),
        }],
        start: Point2::new(rat(1, 1), rat(0, 1)),
        finish: Point2::new(rat(1, 1), rat(0, 1)),
        contact: rat(1, 2),
        horizon: rat(1, 1),
        first: vec![Point2::new(rat(1, 1), rat(0, 1))],
        touch: vec![Point2::new(rat(2, 1), rat(0, 1))],
        second: vec![p_three],
    };
    let zev = SignEvidence::zero_nonnegative();
    let make_linear_piece = |stop: BigRational, a: i64, b: i64, v: i64| -> DualArcPiece {
        let p_x = RatPoly::from_coeffs(vec![rat(a, 1), rat(b, 1)]);
        let z_x = RatPoly::from_coeffs(vec![rat(a, 2), rat(b, 2)]);
        // Q(u) = (4 b v + a^2 / 4) + (a b / 2) u + (b^2 / 4) u^2.
        let q = RatPoly::from_coeffs(vec![
            rat(16 * b * v + a * a, 4),
            rat(a * b, 2),
            rat(b * b, 4),
        ]);
        DualArcPiece {
            stop,
            costate: [p_x, RatPoly::zero()],
            tests: vec![[z_x, RatPoly::zero()]],
            envelope: q,
            rate_evidence: [zev.clone(), zev.clone()],
            vertex_evidence: vec![zev.clone()],
        }
    };
    let cert4 = DualArcCertificate {
        cut: 2,
        pieces: vec![
            make_linear_piece(rat(1, 4), 0, 2, 1),
            make_linear_piece(rat(1, 2), 3, 4, 1),
            make_linear_piece(rat(3, 4), 11, 6, 3),
            make_linear_piece(rat(1, 1), 33, 8, 3),
        ],
    };
    let checked4 = verify_dual_arc(&model4, &cert4, WorkBudget::UNBOUNDED);
    match checked4.verdict {
        Verdict::Certified(bound4) => {
            assert_eq!(*bound4.price(), rat(-2625, 16));
            // Verify that swapping either endpoint (left at 0 vs. 1, or right at 1 vs. 0) at ANY
            // of the three seams changes the jump sum and therefore cannot match -2625/16.
            let seam_specs = [
                (0usize, 1usize, rat(1, 1)),
                (1usize, 2usize, rat(2, 1)),
                (2usize, 3usize, rat(3, 1)),
            ];
            let eval_x = |idx: usize, u: i64| -> BigRational {
                cert4.pieces[idx].costate[0]
                    .try_eval(&rat(u, 1))
                    .expect("valid rational endpoint")
            };
            let true_jump: BigRational = seam_specs
                .iter()
                .map(|(l, r, w)| (eval_x(*r, 0) - eval_x(*l, 1)) * w)
                .sum();
            assert_eq!(true_jump, rat(57, 1));
            for bad_seam in 0..3 {
                for &(left_u, right_u) in &[(0, 0), (1, 1), (0, 1)] {
                    let wrong_jump: BigRational = seam_specs
                        .iter()
                        .enumerate()
                        .map(|(idx, (l, r, w))| {
                            let (lu, ru) = if idx == bad_seam {
                                (left_u, right_u)
                            } else {
                                (1, 0)
                            };
                            (eval_x(*r, ru) - eval_x(*l, lu)) * w
                        })
                        .sum();
                    assert_ne!(wrong_jump, true_jump);
                }
            }
        }
        other => panic!("expected Certified 4-piece dual bound, got {other:?}"),
    }
}
