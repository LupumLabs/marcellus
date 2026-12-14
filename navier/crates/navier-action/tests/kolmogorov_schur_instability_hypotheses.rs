//! Executable exact-rational and live `check_fraction_reduction` verification companion to
//! `proofs/Navier/KolmogorovSchurInstabilityHypotheses.lean`.

use navier_arith::hom_poly::{HomStatus, I256, I256_ZERO, check_fraction_reduction};
use num_bigint::{BigInt, Sign};
use num_integer::Integer;
use num_rational::BigRational;
use num_traits::{One, Zero};

fn rat(n: i64, d: i64) -> BigRational {
    BigRational::new(BigInt::from(n), BigInt::from(d))
}

fn bigint_to_mag4(v: &BigInt) -> [u64; 4] {
    let (sign, digits) = v.to_u64_digits();
    assert_ne!(sign, Sign::Minus, "expected nonnegative magnitude");
    assert!(digits.len() <= 4, "magnitude exceeds 256 bits");
    let mut out = [0u64; 4];
    for (i, &d) in digits.iter().enumerate() {
        out[i] = d;
    }
    out
}

fn bigint_to_i256(v: &BigInt) -> I256 {
    if v.is_zero() {
        return I256_ZERO;
    }
    let (sign, digits) = v.to_u64_digits();
    assert!(
        digits.len() <= 4,
        "signed integer exceeds 256-bit magnitude"
    );
    let mut limbs = [0u64; 4];
    for (i, &d) in digits.iter().enumerate() {
        limbs[i] = d;
    }
    I256 {
        negative: sign == Sign::Minus,
        limbs,
    }
}

/// Certifies every raw rational fraction reduction `(raw_num / raw_den) -> (red_num / red_den)`
/// through the live Aeneas-captured fixed-width `check_fraction_reduction` kernel.
fn certified_reduce(raw_num: &BigInt, raw_den: &BigInt) -> BigRational {
    assert!(raw_den > &BigInt::zero());
    let g = raw_num.gcd(raw_den);
    let red_num = raw_num / &g;
    let red_den = raw_den / &g;
    assert!(
        raw_num.bits() <= 255 && raw_den.bits() <= 255,
        "raw fraction exceeded I256 width ({} / {} bits)",
        raw_num.bits(),
        raw_den.bits()
    );
    let status = check_fraction_reduction(
        bigint_to_i256(raw_num),
        bigint_to_mag4(raw_den),
        bigint_to_i256(&red_num),
        bigint_to_mag4(&red_den),
        bigint_to_mag4(&g),
    );
    assert_eq!(status, HomStatus::Ok);
    BigRational::new(red_num, red_den)
}

fn certified_add(x: &BigRational, y: &BigRational) -> BigRational {
    let raw_num = x.numer() * y.denom() + y.numer() * x.denom();
    let raw_den = x.denom() * y.denom();
    certified_reduce(&raw_num, &raw_den)
}

fn certified_mul(x: &BigRational, y: &BigRational) -> BigRational {
    let raw_num = x.numer() * y.numer();
    let raw_den = x.denom() * y.denom();
    certified_reduce(&raw_num, &raw_den)
}

fn schur_char_interval(lam: &BigRational, depth: usize) -> (BigRational, BigRational, u64) {
    let diag = |n: usize| -> i64 { 1 + 4 * (n as i64) * (n as i64) };
    let weight = |n: usize| -> BigRational { rat(diag(n) - 4, diag(n)) };
    let diag_entry = |n: usize| -> BigRational { certified_add(lam, &rat(diag(n), 10)) };

    let mut max_bits = 0u64;
    let mut track = |v: &BigRational| {
        max_bits = max_bits.max(v.numer().bits()).max(v.denom().bits());
    };

    let init = diag_entry(depth).recip();
    let mut lo = BigRational::zero();
    let mut hi = init;
    track(&hi);

    for n in (1..depth).rev() {
        let coupling = certified_mul(&rat(1, 4), &certified_mul(&weight(n), &weight(n + 1)));
        let d_n = diag_entry(n);
        let next_lo = certified_add(&d_n, &certified_mul(&coupling, &hi)).recip();
        let next_hi = certified_add(&d_n, &certified_mul(&coupling, &lo)).recip();
        lo = next_lo;
        hi = next_hi;
        track(&lo);
        track(&hi);
    }

    let d0 = diag_entry(0);
    let f_lo = certified_add(&d0, &certified_mul(&rat(-3, 10), &hi));
    let f_hi = certified_add(&d0, &certified_mul(&rat(-3, 10), &lo));
    track(&f_lo);
    track(&f_hi);
    (f_lo, f_hi, max_bits)
}

#[test]
fn h1_kolmogorov_schur_depth2_and_depth5_certified_via_live_fraction_reduction() {
    // Independent extremal-tail evaluator: propagates a single scalar tail value `g_depth`
    // backwards to `F(lam) = lam + 1/10 - (3/10) * g_1` so we can verify both exact interval
    // endpoints (lo <= hi) and reject any reversed interval.
    let eval_from_tail = |lam: &BigRational, depth: usize, tail_val: BigRational| -> BigRational {
        let diag = |n: usize| -> i64 { 1 + 4 * (n as i64) * (n as i64) };
        let weight = |n: usize| -> BigRational { rat(diag(n) - 4, diag(n)) };
        let mut g = tail_val;
        for n in (1..depth).rev() {
            let coupling = rat(1, 4) * weight(n) * weight(n + 1);
            g = (lam + rat(diag(n), 10) + coupling * g).recip();
        }
        lam + rat(1, 10) - rat(3, 10) * g
    };
    let extremal_f_pair = |lam: &BigRational, depth: usize| -> (BigRational, BigRational) {
        let init_hi = (lam + rat(1 + 4 * (depth as i64) * (depth as i64), 10)).recip();
        let f_zero = eval_from_tail(lam, depth, BigRational::zero());
        let f_hi = eval_from_tail(lam, depth, init_hi);
        if f_zero <= f_hi {
            (f_zero, f_hi)
        } else {
            (f_hi, f_zero)
        }
    };

    // 1. Depth 2 certifies exact endpoints on (1/4, 1/2):
    //    F(1/4) in [-1/20, -25/628] < 0 and F(1/2) in [3/10, 1161/3805] > 0.
    let lam_l2 = rat(1, 4);
    let lam_r2 = rat(1, 2);
    let (left_lo_2, left_hi_2, bits_l2) = schur_char_interval(&lam_l2, 2);
    let (right_lo_2, right_hi_2, bits_r2) = schur_char_interval(&lam_r2, 2);
    assert_eq!(
        (left_lo_2.clone(), left_hi_2.clone()),
        (rat(-1, 20), rat(-25, 628))
    );
    assert_eq!(
        (right_lo_2.clone(), right_hi_2.clone()),
        (rat(3, 10), rat(1161, 3805))
    );
    assert_eq!(
        (left_lo_2.clone(), left_hi_2.clone()),
        extremal_f_pair(&lam_l2, 2)
    );
    assert_eq!(
        (right_lo_2.clone(), right_hi_2.clone()),
        extremal_f_pair(&lam_r2, 2)
    );
    assert!(left_lo_2 < left_hi_2 && left_hi_2 < BigRational::zero());
    assert!(BigRational::zero() < right_lo_2 && right_lo_2 < right_hi_2);
    assert!(bits_l2.max(bits_r2) <= 64);

    // 2. Depth 5 certifies the 6-digit scalar characteristic-function sign change on
    //    (276943/10^6, 276944/10^6) (matching the conditional scalar root enclosure in Lean),
    //    matching both exact extremal-tail endpoints (with lo < hi) and fitting in <= 149 bits.
    let lam_l5 = rat(276_943, 1_000_000);
    let lam_r5 = rat(276_944, 1_000_000);
    let (left_lo_5, left_hi_5, bits_l5) = schur_char_interval(&lam_l5, 5);
    let (right_lo_5, right_hi_5, bits_r5) = schur_char_interval(&lam_r5, 5);
    assert_eq!(
        (left_lo_5.clone(), left_hi_5.clone()),
        extremal_f_pair(&lam_l5, 5)
    );
    assert_eq!(
        (right_lo_5.clone(), right_hi_5.clone()),
        extremal_f_pair(&lam_r5, 5)
    );
    assert!(left_lo_5 < left_hi_5 && left_hi_5 < BigRational::zero());
    assert!(BigRational::zero() < right_lo_5 && right_lo_5 < right_hi_5);
    assert!(bits_l5.max(bits_r5) <= 149);

    // 3. Negative and boundary tests on live `check_fraction_reduction`:
    //    (a) tampering with factor_g is rejected;
    //    (b) sign mismatch between raw_num and red_num is rejected;
    //    (c) numerator-magnitude mismatch with valid denominator/factor and matching signs is rejected;
    //    (d) zero factor_g or zero red_den returns InvalidScale.
    let bad_factor = check_fraction_reduction(
        bigint_to_i256(&BigInt::from(6)),
        bigint_to_mag4(&BigInt::from(10)),
        bigint_to_i256(&BigInt::from(3)),
        bigint_to_mag4(&BigInt::from(5)),
        bigint_to_mag4(&BigInt::from(3)),
    );
    assert_eq!(bad_factor, HomStatus::EqualityFailed);

    let bad_sign = check_fraction_reduction(
        bigint_to_i256(&BigInt::from(-6)),
        bigint_to_mag4(&BigInt::from(10)),
        bigint_to_i256(&BigInt::from(3)),
        bigint_to_mag4(&BigInt::from(5)),
        bigint_to_mag4(&BigInt::from(2)),
    );
    assert_eq!(bad_sign, HomStatus::EqualityFailed);

    let bad_num_pos = check_fraction_reduction(
        bigint_to_i256(&BigInt::from(6)),
        bigint_to_mag4(&BigInt::from(10)),
        bigint_to_i256(&BigInt::from(4)),
        bigint_to_mag4(&BigInt::from(5)),
        bigint_to_mag4(&BigInt::from(2)),
    );
    assert_eq!(bad_num_pos, HomStatus::EqualityFailed);

    let bad_num_neg = check_fraction_reduction(
        bigint_to_i256(&BigInt::from(-6)),
        bigint_to_mag4(&BigInt::from(10)),
        bigint_to_i256(&BigInt::from(-4)),
        bigint_to_mag4(&BigInt::from(5)),
        bigint_to_mag4(&BigInt::from(2)),
    );
    assert_eq!(bad_num_neg, HomStatus::EqualityFailed);

    let zero_factor = check_fraction_reduction(
        bigint_to_i256(&BigInt::from(6)),
        bigint_to_mag4(&BigInt::from(10)),
        bigint_to_i256(&BigInt::from(3)),
        bigint_to_mag4(&BigInt::from(5)),
        bigint_to_mag4(&BigInt::from(0)),
    );
    assert_eq!(zero_factor, HomStatus::InvalidScale);

    let zero_red_den = check_fraction_reduction(
        bigint_to_i256(&BigInt::from(6)),
        bigint_to_mag4(&BigInt::from(10)),
        bigint_to_i256(&BigInt::from(3)),
        bigint_to_mag4(&BigInt::from(0)),
        bigint_to_mag4(&BigInt::from(2)),
    );
    assert_eq!(zero_red_den, HomStatus::InvalidScale);
}

#[test]
fn h2_gronwall_free_tg_dissipation_window_exact_rationals() {
    // Period-2*pi torus normalization ([0, 2*pi]^3, Laplacian eigenvalue |k|^2 = 3,
    // dissipation coefficient 6*nu) at dimensionless nu = 1/100, T = 1/10.
    let nu = rat(1, 100);
    let t = rat(1, 10);
    let s = BigRational::one() + rat(3, 1) * &nu;
    let corr = BigRational::one() - &s * &t;
    let lower = rat(6, 1) * &nu * (&t - &s * &t * &t + &s * &s * &t * &t * &t * rat(1, 3));
    let upper = BigRational::one() - &corr * &corr;

    assert_eq!(lower, rat(2_701_609, 500_000_000));
    assert_eq!(upper, rat(195_391, 1_000_000));
    assert!(BigRational::zero() < lower && lower < upper && upper < rat(1, 5));
}

#[test]
fn h3_dissipative_adjoint_diag_and_unit_energy_shear_refutations() {
    // 1. Symmetric diag(2, 1/2)^100 computed via repeated matrix-vector multiplication on e_1, e_2:
    //    primal/adjoint unstable gain = 2^100, stable output gain = 2^-100.
    let step = |v: [BigRational; 2]| -> [BigRational; 2] { [rat(2, 1) * &v[0], rat(1, 2) * &v[1]] };
    let mut v_unstable = [BigRational::one(), BigRational::zero()];
    let mut v_stable = [BigRational::zero(), BigRational::one()];
    for _ in 0..100 {
        v_unstable = step(v_unstable);
        v_stable = step(v_stable);
    }
    let unstable = &v_unstable[0];
    let stable = &v_stable[1];
    assert_eq!(v_unstable[1], BigRational::zero());
    assert_eq!(v_stable[0], BigRational::zero());
    assert_eq!(unstable * stable, BigRational::one());
    assert!(*unstable > BigRational::from_integer(BigInt::from(1_000_000)));
    assert!(*stable < rat(1, 1_000_000));

    // 2. Unit-energy shear family u_n(y) = sqrt(2) sin(n y) has Fourier squared-magnitude modes
    //    `[(n, 1/2), (-n, 1/2)]`; derive Parseval energy = sum |u_hat(k)|^2 = 1 and enstrophy =
    //    sum k^2 |u_hat(k)|^2 = n^2 directly from the mode array.
    for n in [1_i64, 10, 100, 1000] {
        let modes = [(n, rat(1, 2)), (-n, rat(1, 2))];
        let energy: BigRational = modes.iter().map(|(_, mag_sq)| mag_sq.clone()).sum();
        let enstrophy: BigRational = modes.iter().map(|(k, mag_sq)| rat(k * k, 1) * mag_sq).sum();
        assert_eq!(energy, BigRational::one());
        assert_eq!(enstrophy, BigRational::from_integer(BigInt::from(n * n)));
    }
}
