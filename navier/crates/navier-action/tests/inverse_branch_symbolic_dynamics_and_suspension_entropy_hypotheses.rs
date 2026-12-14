//! Exact rational and fixed-width kernel companions for
//! `InverseBranchSymbolicDynamicsAndSuspensionEntropyHypotheses.lean`.

use navier_arith::hom_poly::{
    HomStatus, WeightedMatrix2x2Input, check_radii_polynomial_contraction,
    check_u512_product_lt_shifted, check_weighted_matrix_contraction_2x2,
};
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Signed, Zero};

fn rat(n: i64, d: i64) -> BigRational {
    BigRational::new(BigInt::from(n), BigInt::from(d))
}

fn u256(v: u64) -> [u64; 4] {
    [v, 0, 0, 0]
}

fn square_phase(t: &BigRational) -> (BigRational, BigRational) {
    let floor_int = if t.is_negative() && !(t.numer() % t.denom()).is_zero() {
        t.numer() / t.denom() - BigInt::one()
    } else {
        t.numer() / t.denom()
    };
    let u = t - BigRational::from_integer(floor_int);
    let q1 = rat(1, 4);
    let q2 = rat(1, 2);
    let q3 = rat(3, 4);
    let four = rat(4, 1);
    let one = BigRational::one();
    let zero = BigRational::zero();
    if u <= q1 {
        (&four * &u, zero)
    } else if u <= q2 {
        (one, &four * &u - BigRational::one())
    } else if u <= q3 {
        (rat(3, 1) - &four * &u, one)
    } else {
        (zero, four - rat(4, 1) * &u)
    }
}

#[test]
fn h1_autonomous_duration_schur_elimination_and_neutral_obstruction() {
    // Neutral difference obstruction: D theta = 1 forces theta_N - theta_{-N} = 2N.
    for n in [1i64, 4, 32, 256] {
        let sum: i64 = (-n..n).map(|_| 1).sum();
        assert_eq!(sum, 2 * n);
    }

    // Exact free-duration Schur elimination: d_k = p_{k+1} - p_k - h_k restores
    // a strictly local bounded inverse with ||d||_inf <= 2 ||p||_inf + ||h||_inf.
    let p: Vec<BigRational> = (-8i64..=9)
        .map(|k| rat((k * k).rem_euclid(7) - 3, 5))
        .collect();
    let h: Vec<BigRational> = (-8i64..=8)
        .map(|k| rat((3 * k).rem_euclid(5) - 2, 7))
        .collect();
    let d: Vec<BigRational> = (0..h.len())
        .map(|idx| &p[idx + 1] - &p[idx] - &h[idx])
        .collect();
    for idx in 0..h.len() {
        assert_eq!(&p[idx + 1] - &p[idx] - &d[idx], h[idx]);
    }
    let p_sup = p.iter().map(Signed::abs).max().unwrap();
    let h_sup = h.iter().map(Signed::abs).max().unwrap();
    let d_sup = d.iter().map(Signed::abs).max().unwrap();
    assert!(d_sup <= rat(2, 1) * &p_sup + &h_sup);
}

#[test]
fn h2_mixed_gain_horseshoe_and_negative_controls_via_aeneas_kernel() {
    // Two-strip mixed-gain horseshoe:
    // R0(x, y) = (6x + 9/2 + y/4, x/4 + y/16), R1(x, y) = (6x - 9/2 + y/4, x/4 + y/16).
    // Mixed-gain contraction matrix M = [[1/6, 1/24], [1/4, 1/16]] = (1/48) [[8, 2], [12, 3]].
    let input = WeightedMatrix2x2Input {
        k00: u256(8),
        k01: u256(2),
        k10: u256(12),
        k11: u256(3),
        v0: u256(1),
        v1: u256(1),
        denom: u256(48),
    };
    assert_eq!(check_weighted_matrix_contraction_2x2(&input), HomStatus::Ok);

    // Weighted mixed-gain constants: 1/m + L/(mc) = 5/24 <= 5/16 and cp + q = 5/16 < 1.
    let (m, l, p, q, c) = (rat(6, 1), rat(1, 4), rat(1, 4), rat(1, 16), rat(1, 1));
    assert!(&l * &p < (&m - BigRational::one()) * (BigRational::one() - &q));
    let kappa = (BigRational::one() / &m + &l / (&m * &c)).max(&c * &p + &q);
    assert_eq!(kappa, rat(5, 16));

    // Synthetic dwell threshold n = 7 passes radii polynomial while n = 6 fails:
    // At n = 7: K = 128/117, Y = 1/128, CN = 2, r = 1/64 -> K(Y + 2 r^2) = 17/1872 <= 1/64,
    // and 2 K CN r = 8/117 < 1.
    assert_eq!(
        check_u512_product_lt_shifted(u256(17), u256(64), 0, u256(1), u256(1872), 0, true),
        HomStatus::Ok
    );
    assert_eq!(
        check_u512_product_lt_shifted(u256(8), u256(1), 0, u256(117), u256(1), 0, true),
        HomStatus::Ok
    );
    // At n = 6: 33/1696 > 1/64 -> BracketFailed.
    assert_eq!(
        check_u512_product_lt_shifted(u256(33), u256(64), 0, u256(1), u256(1696), 0, false),
        HomStatus::BracketFailed
    );
    // Outward dyadic radii certificate for n = 7 on grid 2^12:
    // Y_eff = ceil(128/117 * (1/128) * 4096) = 36, Z1 = 0, Z2 = ceil(256/117 * 4096) = 8963, r = 64.
    assert_eq!(
        check_radii_polynomial_contraction(36, 0, 8963, 64, 12),
        HomStatus::Ok
    );

    // Negative control H2-CE1: F(x, y) = (3x + y, (8/11)(4x^3 - 3x)) has 3 fixed points
    // despite strict unstable covering and q = 0 stable-fiber contraction.
    for (x, y) in [
        (rat(0, 1), rat(0, 1)),
        (rat(1, 4), rat(-1, 2)),
        (rat(-1, 4), rat(1, 2)),
    ] {
        assert_eq!(rat(3, 1) * &x + &y, x);
        assert_eq!(rat(8, 11) * (rat(4, 1) * &x * &x * &x - rat(3, 1) * &x), y);
    }

    // Negative control H2-CE2: R_0(x, y) = (4x + 12/5, 0), R_1(x, y) = (4x - 12/5, 0)
    // collapse two distinct pasts onto the same central state (-4/5, 0).
    let x_fix = rat(-4, 5);
    let x_alt_past = rat(2, 5);
    assert_eq!(rat(4, 1) * &x_fix + rat(12, 5), x_fix);
    assert_eq!(rat(4, 1) * &x_alt_past - rat(12, 5), x_fix);
}

#[test]
fn h3_and_h4_quarter_turn_marker_collar_and_rational_entropy_bound() {
    // Quarter-turn lemma across 33 rational breakpoints: ||P(t +- 1/4) - P(t)||_inf >= 1/2.
    let half = rat(1, 2);
    let qtr = rat(1, 4);
    for j in -16i64..=16 {
        let t = rat(j, 8);
        let p0 = square_phase(&t);
        let pp = square_phase(&(&t + &qtr));
        let pm = square_phase(&(&t - &qtr));
        let dp = (&pp.0 - &p0.0).abs().max((&pp.1 - &p0.1).abs());
        let dm = (&pm.0 - &p0.0).abs().max((&pm.1 - &p0.1).abs());
        assert!(dp >= half);
        assert!(dm >= half);
    }

    // Marker collar and two-dwell duration gap guards checked via U512 kernel:
    // r_core = 1/16, r_Sigma = 1/4, V = 2, h = 1/32, delta = 1/128, eps = 1/1024,
    // aStar = 1/2, L_ell = 2, P = 1, r_tau = 1/64 ->
    // r_core + eps + V*h = 129/1024 < 1/4, L_ell*eps = 1/512 < 1/256 = aStar*delta,
    // 2*delta = 1/64 < 31/32 = P - 2*r_tau.
    assert_eq!(
        check_u512_product_lt_shifted(u256(129), u256(4), 0, u256(1), u256(1024), 0, true),
        HomStatus::Ok
    );
    assert_eq!(
        check_u512_product_lt_shifted(u256(2), u256(256), 0, u256(1), u256(1024), 0, true),
        HomStatus::Ok
    );
    // Boundary negative control: L_ell*eps = 4/1024 = 1/256 = aStar*delta violates strict guard.
    assert_eq!(
        check_u512_product_lt_shifted(u256(4), u256(256), 0, u256(1), u256(1024), 0, true),
        HomStatus::BracketFailed
    );
    assert_eq!(
        check_u512_product_lt_shifted(u256(1), u256(32), 0, u256(64), u256(31), 0, true),
        HomStatus::Ok
    );

    // Rational 4-term series lower bound for log(2):
    // 2 * sum_{j=0..3} 1 / ((2j + 1) * 3^(2j + 1)) = 53056 / 76545.
    let mut log2_lo = BigRational::zero();
    for j in 0u32..4 {
        let deg = 2 * j + 1;
        let denom = BigInt::from(deg) * BigInt::from(3u32).pow(deg);
        log2_lo += BigRational::new(BigInt::from(2), denom);
    }
    assert_eq!(log2_lo, rat(53_056, 76_545));
    let tau_plus = rat(769, 64);
    let entropy_lo = &log2_lo / &tau_plus;
    assert!(entropy_lo > BigRational::zero());
}
