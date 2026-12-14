//! Executable exact-arithmetic falsification and live-kernel verification tests mirroring
//! `proofs/Navier/ResidualSymmetryHandoffHypotheses.lean`:
//!
//! 1. H1: Full-output NTT padding (`L > 4 N` vs. aliasing to zero at `L = 4 N` and `L = 3 N + 1`
//!    over every prime `p`), intra-prime Hermitian Gaussian extraction (`a + iota b`, `a - iota b`)
//!    vs. unchecked Gaussian kernel, non-solenoidal divergence-form factor-2 defect, and 3-prime
//!    62-bit Garner CRT exactness into `I256`.
//! 2. H2: Complex Lagrange curl-Leray identity `|k x A|^2 = |k|^2 |A|^2 - |k . A|^2 = |k|^2 |P_k A|^2`
//!    vs. zero-mode curl blindness, `B_q = 52` worst-case half-ULP `H^3` modal rounding cliff for
//!    independently specified pressure coefficients on `[-128, 128]^3` (`> 3e-4 >> 1e-10`), and
//!    upward dyadic reciprocal inflation bounds `2^J <= K b_K < 2^J + K`.
//! 3. H3: Exact degree-`4 m` scalar aggregation (`m <= 8`, `HOM_MAX_DEGREE = 32`) vs. modewise
//!    factor-2 supremum loss, conditional `U512` pre-shift overflow for `N_num >= 2^460` at `J = 40`,
//!    and positive-basis ceiling shift sandwich (`U512 -> I256`) verified against live
//!    `navier_arith::hom_poly`.
//! 4. H4: Taylor-Green and Kida-Pelz constructive-interference pointwise lower bounds refuting
//!    `1 / sqrt(|G|)` scaling, sharper KP witness at `(0, 1/6, 1/6)`, TG advection exiting the
//!    solenoidal velocity support at `(+-2, 0, 0)`, and finite-group Reynolds-average
//!    orthogonality on `T_1^3`.
//! 5. H5: Derivative-free orthogonal-pair Wiener sharpness `2 / (3 sqrt 3)` (three SOS
//!    polynomial identities, integer orthogonal-triad witness `p = (1, 1, 0), q = (0, 0, 1),
//!    a = (1, -1, 0), b = (1, 1, 0)`, wide-integer `U512` arithmetic check of `4 W^2 < 27 nu^2`)
//!    vs. unsymmetrized `sqrt(2 / 3)` refutation and cyclic-shear scalar threshold comparison
//!    (conditional on a general-angle Hermitian-paired estimate for full-basin conclusions).
//! 6. H6: Gauss-Legendre collocation endpoint superconvergence vs. exact `Theta(h^m)` continuous
//!    residual floor on `y'(t) = t^m`.

use navier_arith::hom_poly::{
    HOM_MAX_DEGREE, HOM_POLY_ZERO, HomPoly, HomStatus, I256, U512, hom_add_aligned,
    hom_controls_nonneg, hom_controls_positive, hom_mul, i256_from_i128, mul_mag4_full, u512_add,
    u512_cmp,
};
use num_bigint::{BigInt, BigUint};
use num_rational::BigRational;
use num_traits::{One, Signed, Zero};

const P1: u64 = 4_611_685_941_117_976_577; // 2^62 - 18 * 2^32 + 1 (2^33 | p - 1)
const P2: u64 = 4_611_685_692_009_873_409; // 2^62 - 76 * 2^32 + 1 (2^34 | p - 1)
const P3: u64 = 4_611_685_606_110_527_489; // 2^62 - 96 * 2^32 + 1 (2^37 | p - 1)

fn mod_pow(mut base: u128, mut exp: u64, modulus: u128) -> u128 {
    let mut acc: u128 = 1;
    base %= modulus;
    while exp > 0 {
        if exp & 1 == 1 {
            acc = (acc * base) % modulus;
        }
        base = (base * base) % modulus;
        exp >>= 1;
    }
    acc
}

fn find_sqrt_neg_one(p: u64) -> u64 {
    assert_eq!(p % 4, 1);
    let exp = (p - 1) / 4;
    for g in 2u64..1000 {
        let iota = mod_pow(g as u128, exp, p as u128);
        if (iota * iota) % (p as u128) == (p as u128) - 1 {
            return iota as u64;
        }
    }
    panic!("failed to find sqrt(-1) mod {p}");
}

fn u512_from_biguint(x: &BigUint) -> U512 {
    let digits = x.to_u64_digits();
    assert!(digits.len() <= 8, "BigUint exceeds U512");
    let mut limbs = [0u64; 8];
    for (i, &d) in digits.iter().enumerate() {
        limbs[i] = d;
    }
    U512 { limbs }
}

fn try_i256_from_bigint(x: &BigInt) -> Option<I256> {
    let negative = x.is_negative();
    let mag = x.magnitude();
    let digits = mag.to_u64_digits();
    if digits.len() > 4 {
        return None;
    }
    let mut limbs = [0u64; 4];
    for (i, &d) in digits.iter().enumerate() {
        limbs[i] = d;
    }
    Some(I256 {
        negative: negative && !mag.is_zero(),
        limbs,
    })
}

fn i256_from_bigint(x: &BigInt) -> I256 {
    try_i256_from_bigint(x).expect("BigInt exceeds I256")
}

#[test]
fn h1_ntt_padding_hermitian_extraction_divergence_defect_and_crt() {
    // 1a & 1b: Explicit nonzero real-field Hermitian frequency witnesses (pure-imaginary
    // conjugate pairs `c(-k) = conj(c(k))`) before folding that alias identically to zero in BOTH
    // real and imaginary coordinates modulo X^L - 1.
    //   - L = 4 N (all N >= 1): 2-mode Hermitian witness {+2 N: +i, -2 N: -i}.
    //   - L = 3 N + 1 (all N >= 2): 4-mode Hermitian witness
    //     {+2 N: +i, -2 N: -i, +(N+1): +i, -(N+1): -i}
    //     (at N = 1, 3 N + 1 = 4 = 4 N is already covered by the 2-mode L = 4 witness).
    let fold_and_check_hermitian_zero = |l: i64, modes: &[(i64, (i64, i64))]| {
        let mut by_freq: std::collections::HashMap<i64, (i64, i64)> =
            std::collections::HashMap::new();
        for &(k, (re, im)) in modes {
            assert!(
                re != 0 || im != 0,
                "witness amplitude must be nonzero before folding"
            );
            assert!(
                by_freq.insert(k, (re, im)).is_none(),
                "witness frequencies must be pairwise distinct before folding (k={k}, L={l})"
            );
        }
        // Assert exact real-field Hermitian conjugacy: c(-k) == conj(c(k)) = (re, -im).
        for (&k, &(re, im)) in &by_freq {
            let neg = by_freq
                .get(&(-k))
                .copied()
                .expect("Hermitian witness must contain negated frequency -k");
            assert_eq!(
                neg,
                (re, -im),
                "Hermitian conjugacy failed at k={k}: got {neg:?}, expected ({re}, {})",
                -im
            );
        }
        let mut buckets: std::collections::HashMap<i64, (i64, i64)> =
            std::collections::HashMap::new();
        for &(k, (re, im)) in modes {
            let entry = buckets.entry(k.rem_euclid(l)).or_insert((0, 0));
            entry.0 += re;
            entry.1 += im;
        }
        assert!(
            buckets.values().all(|&(re, im)| re == 0 && im == 0),
            "expected complete cancellation of both coordinates after folding mod {l}, got {buckets:?}"
        );
    };

    for n in [1i64, 2, 4, 16, 32, 64] {
        let l_4n = 4 * n;
        fold_and_check_hermitian_zero(l_4n, &[(2 * n, (0, 1)), (-2 * n, (0, -1))]);

        if n >= 2 {
            let l_3n1 = 3 * n + 1;
            fold_and_check_hermitian_zero(
                l_3n1,
                &[
                    (2 * n, (0, 1)),
                    (-2 * n, (0, -1)),
                    (n + 1, (0, 1)),
                    (-(n + 1), (0, -1)),
                ],
            );
        }

        // Positive bridge 1a: L > 4 N makes [-2 N, 2 N] injective modulo L.
        let l_safe = ((4 * n + 1) as u64).next_power_of_two() as i64;
        assert!(l_safe > 4 * n);
        let mut seen = std::collections::HashSet::new();
        for k in (-2 * n)..=(2 * n) {
            assert!(
                seen.insert(k.rem_euclid(l_safe)),
                "bucket collision at N={n}, L={l_safe}, k={k}"
            );
        }
    }

    // 1c & Positive bridge 1b: Unchecked Gaussian embedding has nontrivial kernel (-iota, 1),
    // whereas intra-prime Hermitian extraction recovers exact (a, b) mod p for all three
    // 62-bit Montgomery primes.
    for &p in &[P1, P2, P3] {
        assert!(p < (1u64 << 62));
        assert_eq!((p - 1) % (1u64 << 32), 0);
        let iota = find_sqrt_neg_one(p);
        let pm = p as u128;

        // Nontrivial kernel without Hermitian extraction: (-iota) + iota * 1 == 0 (mod p).
        let neg_iota = pm - (iota as u128);
        assert_eq!((neg_iota + (iota as u128)) % pm, 0);

        // Intra-prime Hermitian recovery from s_pos = a + iota*b and s_neg = a - iota*b.
        let inv2 = mod_pow(2, p - 2, pm);
        let inv2iota = mod_pow((2 * (iota as u128)) % pm, p - 2, pm);
        for &(a_raw, b_raw) in &[
            (0u64, 0u64),
            (1, 0),
            (0, 1),
            (123456789, p - 987654321),
            (p - 1, p - 2),
        ] {
            let a = a_raw as u128;
            let b = b_raw as u128;
            let s_pos = (a + (iota as u128) * b) % pm;
            let s_neg = (a + pm - (((iota as u128) * b) % pm)) % pm;
            let a_rec = ((s_pos + s_neg) % pm * inv2) % pm;
            let b_rec = ((s_pos + pm - s_neg) % pm * inv2iota) % pm;
            assert_eq!(a_rec, a);
            assert_eq!(b_rec, b);
        }
    }

    // 1d: Non-solenoidal divergence-form defect: on v = sin(x) e_1,
    // div(v (x) v) = d/dx(sin^2 x) = 2 sin(x) cos(x) = 2 * (v . nabla) v.
    let x = std::f64::consts::FRAC_PI_4;
    let adv = x.sin() * x.cos();
    let div_stress = 2.0 * x.sin() * x.cos();
    assert!((div_stress - 2.0 * adv).abs() < 1e-15);
    assert!((div_stress - adv).abs() > 0.49);

    // Positive bridge 1c: 3-prime Garner CRT recovers exact signed integers with |x| < P/2
    // (width >= 186 bits, so any nonlinear coefficient stream with independently bounded
    // height 2 * H < P reconstructs without aliasing; for example, a quadratic 3D convolution
    // of N^3 <= 64^3 modes and m <= 16 time terms with |coeff| <= 2^64 satisfies
    // 2 * H = 2 * 64^3 * 16 * (2^64)^2 = 2^151 < P).
    let p1 = BigInt::from(P1);
    let p2 = BigInt::from(P2);
    let p3 = BigInt::from(P3);
    let big_p = &p1 * &p2 * &p3;
    assert!(big_p.bits() >= 186);
    let max_conv_height = BigInt::from(2u64)
        * BigInt::from(64u64).pow(3)
        * BigInt::from(16u64)
        * (BigInt::from(1u8) << 128u32);
    assert!(max_conv_height < big_p);

    let inv_p1_mod_p2 = BigInt::from(mod_pow(P1 as u128, P2 - 2, P2 as u128));
    let inv_p1p2_mod_p3 = BigInt::from(mod_pow(
        ((P1 as u128) * (P2 as u128)) % (P3 as u128),
        P3 - 2,
        P3 as u128,
    ));

    let half_p: BigInt = &big_p >> 1u32;
    let max_pos: BigInt = &half_p - BigInt::one();
    let samples: [BigInt; 9] = [
        BigInt::zero(),
        BigInt::one(),
        -BigInt::one(),
        (BigInt::from(1u8) << 180u32) + BigInt::from(42_949_672_961i64),
        -((BigInt::from(1u8) << 180u32) + BigInt::from(987_654_321i64)),
        max_pos.clone(),
        -max_pos,
        half_p.clone(),
        -half_p.clone(),
    ];
    for x in samples {
        let r1 = ((&x % &p1) + &p1) % &p1;
        let r2 = ((&x % &p2) + &p2) % &p2;
        let r3 = ((&x % &p3) + &p3) % &p3;
        let t1 = (((&r2 - &r1) * &inv_p1_mod_p2) % &p2 + &p2) % &p2;
        let x12 = &r1 + &p1 * &t1;
        let t2 = (((&r3 - &x12) * &inv_p1p2_mod_p3) % &p3 + &p3) % &p3;
        let mut rec = &x12 + &p1 * &p2 * &t2;
        if rec > half_p {
            rec -= &big_p;
        }
        assert_eq!(rec, x);
        // Fits cleanly inside live I256 storage: decode all four little-endian limbs and sign
        // independently and compare the full signed integer against the original CRT sample.
        let i256_val = i256_from_bigint(&rec);
        assert_eq!(i256_val.negative, x.is_negative());
        let mut decoded_mag = BigUint::zero();
        for (idx, &limb) in i256_val.limbs.iter().enumerate() {
            decoded_mag += BigUint::from(limb) << (64 * idx);
        }
        let decoded = if i256_val.negative {
            -BigInt::from(decoded_mag)
        } else {
            BigInt::from(decoded_mag)
        };
        assert_eq!(decoded, x);
    }
}

#[test]
fn h2_curl_leray_identity_zero_mode_pressure_cliff_and_reciprocals() {
    // 2a: Zero-mode curl blindness vs. complex Lagrange curl-projection identity.
    let a0 = [(3i64, -2i64), (5, 7), (-11, 13)];
    let norm_sq = |v: [(i64, i64); 3]| -> i128 {
        v.iter()
            .map(|&(re, im)| (re as i128) * (re as i128) + (im as i128) * (im as i128))
            .sum()
    };
    assert!(norm_sq(a0) > 0);
    // k = 0 => k x A_0 = 0 identically.
    let k0 = [0i64, 0, 0];
    let cross = |k: [i64; 3], a: [(i64, i64); 3]| -> [(i64, i64); 3] {
        [
            (k[1] * a[2].0 - k[2] * a[1].0, k[1] * a[2].1 - k[2] * a[1].1),
            (k[2] * a[0].0 - k[0] * a[2].0, k[2] * a[0].1 - k[0] * a[2].1),
            (k[0] * a[1].0 - k[1] * a[0].0, k[0] * a[1].1 - k[1] * a[0].1),
        ]
    };
    assert_eq!(norm_sq(cross(k0, a0)), 0);

    // Positive bridge 2a: Exact complex Lagrange & Leray projection identity
    // |k x A|^2 = |k|^2 |A|^2 - |k . A|^2 = |k|^2 |P_k A|^2 in exact rational arithmetic,
    // exercising complex vectors with nonzero longitudinal component k . A != 0.
    for k in [[1i64, -2, 3], [64, -64, 128], [0, 0, 5]] {
        let k_sq = (k[0] as i128).pow(2) + (k[1] as i128).pow(2) + (k[2] as i128).pow(2);
        let dot_re = (k[0] as i128) * (a0[0].0 as i128)
            + (k[1] as i128) * (a0[1].0 as i128)
            + (k[2] as i128) * (a0[2].0 as i128);
        let dot_im = (k[0] as i128) * (a0[0].1 as i128)
            + (k[1] as i128) * (a0[1].1 as i128)
            + (k[2] as i128) * (a0[2].1 as i128);
        assert!(
            dot_re != 0 || dot_im != 0,
            "witness must have nonzero k . A"
        );
        let lhs = norm_sq(cross(k, a0));
        let rhs = k_sq * norm_sq(a0) - (dot_re * dot_re + dot_im * dot_im);
        assert_eq!(lhs, rhs);

        // Explicitly form complex P_k(A) = A - ((k . A) / |k|^2) * k in exact BigRational,
        // verify solenoidality k . P_k(A) == 0, and verify |k|^2 * |P_k(A)|^2 == |k x A|^2.
        let k_sq_q = BigRational::from_integer(BigInt::from(k_sq));
        let dot_re_q = BigRational::from_integer(BigInt::from(dot_re));
        let dot_im_q = BigRational::from_integer(BigInt::from(dot_im));
        let mut proj_norm_sq = BigRational::zero();
        let mut proj_dot_re = BigRational::zero();
        let mut proj_dot_im = BigRational::zero();
        for i in 0..3 {
            let ki = BigRational::from_integer(BigInt::from(k[i]));
            let pre =
                BigRational::from_integer(BigInt::from(a0[i].0)) - (&dot_re_q / &k_sq_q) * &ki;
            let pim =
                BigRational::from_integer(BigInt::from(a0[i].1)) - (&dot_im_q / &k_sq_q) * &ki;
            proj_norm_sq += &pre * &pre + &pim * &pim;
            proj_dot_re += &ki * &pre;
            proj_dot_im += &ki * &pim;
        }
        assert_eq!(proj_dot_re, BigRational::zero());
        assert_eq!(proj_dot_im, BigRational::zero());
        assert_eq!(
            &k_sq_q * &proj_norm_sq,
            BigRational::from_integer(BigInt::from(lhs))
        );
    }

    // 2b: Exact sum S = sum_{0 < |k|_infty <= 128} |k|^6 = 141_431_007_745_472_420_736
    // via 1D power sums (S_0 = 257, S_2 = 1_414_528, S_4 = 14_013_728_896, S_6 = 165_275_249_385_088).
    let s0: u128 = 257;
    let mut s2: u128 = 0;
    let mut s4: u128 = 0;
    let mut s6: u128 = 0;
    for j in 1u128..=128 {
        let j2 = j * j;
        s2 += 2 * j2;
        s4 += 2 * j2 * j2;
        s6 += 2 * j2 * j2 * j2;
    }
    assert_eq!(s2, 1_414_528u128);
    assert_eq!(s4, 14_013_728_896u128);
    assert_eq!(s6, 165_275_249_385_088u128);
    let exact_sum_k6 = 3 * s6 * s0 * s0 + 18 * s4 * s2 * s0 + 6 * s2 * s2 * s2;
    assert_eq!(exact_sum_k6, 141_431_007_745_472_420_736u128);

    // Worst-case midpoint witness p_k = 1 / 2^53 for independently specified modal pressure
    // coefficients on the output cube [-128, 128]^3 (matching the Lean theorem): every integer
    // grid rounding n_k / 2^52 incurs |p_k - n_k / 2^52|^2 >= 1 / 2^106, so the weighted H^3
    // squared rounding error exceeds (2 pi)^6 * S / 2^106 > (3e-4)^2 >> (1e-10)^2.
    let two_pi_lb = BigRational::new(BigInt::from(62_831), BigInt::from(10_000));
    let lhs_num = two_pi_lb.pow(6) * BigRational::from_integer(BigInt::from(exact_sum_k6));
    let denom = BigRational::from_integer(BigInt::one() << 106);
    let threshold = BigRational::new(BigInt::from(3), BigInt::from(10_000)).pow(2);
    assert!(lhs_num / denom > threshold);

    // Positive bridge 2b: Upward dyadic reciprocal b_K = ceil(2^J / K) for J = 40 and all
    // 1 <= K <= 49152 (= 3 * 128^2).
    let j_bits = 40u32;
    let two_j = 1u128 << j_bits;
    for k in [1u128, 2, 3, 17, 1024, 3 * 64 * 64, 3 * 128 * 128] {
        let b_k = two_j.div_ceil(k);
        assert!(k * b_k >= two_j);
        assert!(k * b_k < two_j + k);
        // Relative inflation strictly below K / 2^J < 4.5e-8.
        let excess = k * b_k - two_j;
        assert!(excess < k);
        assert!((excess as f64) / (two_j as f64) < 5e-8);
    }
}

#[test]
fn h3_scalar_aggregation_u512_shift_order_and_live_hom_poly_ceiling() {
    // 3a: Modewise supremum loses a factor of 2 on r_1(z) = z, r_2(z) = 1 - z.
    let mut max_sum = 0.0f64;
    for i in 0..=1000 {
        let z = (i as f64) / 1000.0;
        let val = z * z + (1.0 - z) * (1.0 - z);
        assert!(val <= 1.0 + 1e-15);
        max_sum = max_sum.max(val);
    }
    assert!((max_sum - 1.0).abs() < 1e-12);
    let modewise_sum_of_sups = 1.0 + 1.0;
    assert_eq!(modewise_sum_of_sups, 2.0);

    // 3b: Conditional on any unweighted s = 0 numerator >= 2^460, multiplying by 2^40 (J = 40)
    // and c_0 = ceil((2 pi)^2 * 2^16) = 2_587_258 BEFORE shift compression exceeds 2^512.
    let c0 = 2_587_258u128;
    let pre_shift = (BigUint::one() << 460) * (BigUint::one() << 40) * BigUint::from(c0);
    assert!(pre_shift > (BigUint::one() << 512));

    // Confirm real navier-arith HomPoly degree cap is 4 * 8 = 32 and exercise live degree-32
    // squared-residual aggregation: square three degree-16 residuals via `hom_mul` and sum them
    // via `hom_add_aligned`, then verify exact rational evaluation against sum_i r_i(z)^2.
    assert_eq!(HOM_MAX_DEGREE, 32);
    let bigint_from_i256 = |x: &I256| -> BigInt {
        let mut mag = BigUint::zero();
        for &limb in x.limbs.iter().rev() {
            mag = (mag << 64u32) + BigUint::from(limb);
        }
        let val = BigInt::from(mag);
        if x.negative { -val } else { val }
    };
    let eval_hom_exact = |p: &HomPoly, z: &BigRational| -> BigRational {
        let one_minus_z = BigRational::one() - z;
        let mut acc = BigRational::zero();
        for j in 0..=p.degree {
            let coeff = BigRational::from_integer(bigint_from_i256(&p.coeffs[j]));
            let term = coeff * z.pow(j as i32) * one_minus_z.pow((p.degree - j) as i32);
            acc += term;
        }
        acc
    };
    let make_deg16 = |seed: i128| -> HomPoly {
        let mut p = HOM_POLY_ZERO;
        p.degree = 16;
        for (j, coeff) in p.coeffs.iter_mut().enumerate().take(17) {
            let sign = if (j as i128 + seed) % 2 == 0 { 1 } else { -1 };
            *coeff = i256_from_i128(sign * (seed * 3 + (j as i128) + 1));
        }
        p
    };
    let residuals = [make_deg16(1), make_deg16(2), make_deg16(3)];
    let sq0 = hom_mul(&residuals[0], &residuals[0]);
    let sq1 = hom_mul(&residuals[1], &residuals[1]);
    let sq2 = hom_mul(&residuals[2], &residuals[2]);
    assert_eq!(sq0.status, HomStatus::Ok);
    assert_eq!(sq1.status, HomStatus::Ok);
    assert_eq!(sq2.status, HomStatus::Ok);
    assert_eq!(sq0.poly.degree, HOM_MAX_DEGREE);
    let sum01 = hom_add_aligned(&sq0.poly, i256_from_i128(1), &sq1.poly, i256_from_i128(1));
    assert_eq!(sum01.status, HomStatus::Ok);
    let agg_deg32 = hom_add_aligned(&sum01.poly, i256_from_i128(1), &sq2.poly, i256_from_i128(1));
    assert_eq!(agg_deg32.status, HomStatus::Ok);
    assert_eq!(agg_deg32.poly.degree, HOM_MAX_DEGREE);
    // Independently verify all 33 homogeneous coefficients (k = 0..=32) against exact BigInt
    // convolution and summation, ruling out any degree-<=32 error polynomial vanishing on sample pts.
    let mut expected_coeffs = vec![BigInt::zero(); HOM_MAX_DEGREE + 1];
    for r in &residuals {
        let rc: Vec<BigInt> = (0..=r.degree)
            .map(|j| bigint_from_i256(&r.coeffs[j]))
            .collect();
        for i in 0..=r.degree {
            for j in 0..=r.degree {
                expected_coeffs[i + j] += &rc[i] * &rc[j];
            }
        }
    }
    for (k, expected) in expected_coeffs.iter().enumerate() {
        assert_eq!(bigint_from_i256(&agg_deg32.poly.coeffs[k]), *expected);
    }
    for &(num, den) in &[(0_i64, 1_i64), (1, 4), (1, 2), (3, 4), (1, 1)] {
        let z = BigRational::new(BigInt::from(num), BigInt::from(den));
        let direct_sum: BigRational = residuals
            .iter()
            .map(|r| {
                let v = eval_hom_exact(r, &z);
                &v * &v
            })
            .sum();
        assert_eq!(eval_hom_exact(&agg_deg32.poly, &z), direct_sum);
    }

    // Positive bridge 3: Ceiling right-shift in the unnormalized homogeneous basis
    // P(z) <= 2^q * P_tilde(z) <= P(z) + 2^q on [0, 1], exercised through live HomPoly!
    let degree = 8usize;
    let shift_q = 40u32;
    let two_q = BigInt::one() << shift_q;
    let raw_beta: Vec<BigInt> = (0..=degree)
        .map(|j| {
            // Mix large positive and negative coefficients to test signed ceiling rounding.
            let base = (BigInt::one() << 140) * BigInt::from((j as i64) * 7 - 20);
            base + BigInt::from(123_456_789i64 * (j as i64 + 1))
        })
        .collect();
    let tilde_beta: Vec<BigInt> = raw_beta
        .iter()
        .map(|b| {
            // Exact mathematical ceil(b / 2^q) for signed BigInt.
            let (q_div, r_rem) = (b / &two_q, b % &two_q);
            if r_rem > BigInt::zero() {
                q_div + BigInt::one()
            } else {
                q_div
            }
        })
        .collect();

    // Build difference polynomials D_lo = 2^q * P_tilde - P (>= 0) and
    // D_hi = P + 2^q * (z + (1-z))^d - 2^q * P_tilde (>= 0), verify via live hom_controls_nonneg!
    let mut d_lo = HOM_POLY_ZERO;
    let mut d_hi = HOM_POLY_ZERO;
    d_lo.degree = degree;
    d_hi.degree = degree;
    let binom = |d: usize, k: usize| -> i128 {
        let mut num = 1i128;
        for i in 1..=k {
            num = num * ((d + 1 - i) as i128) / (i as i128);
        }
        num
    };
    for j in 0..=degree {
        let gap = &two_q * &tilde_beta[j] - &raw_beta[j];
        assert!(gap >= BigInt::zero() && gap < two_q);
        d_lo.coeffs[j] = i256_from_bigint(&gap);
        // 2^q * C(d, j) - gap > 0 for every j.
        let hi_gap = &two_q * BigInt::from(binom(degree, j)) - &gap;
        assert!(hi_gap > BigInt::zero());
        d_hi.coeffs[j] = i256_from_bigint(&hi_gap);
    }
    assert_eq!(hom_controls_nonneg(&d_lo), HomStatus::Ok);
    assert_eq!(hom_controls_positive(&d_hi), HomStatus::Ok);

    // Destination-range boundary checks on U512 -> I256 ceiling shift (q = 40):
    // 1. A U512 coefficient strictly exceeding I256 (2^296 - 2^40) shifts by 2^40 to exact
    //    2^256 - 1, which fits in sign-magnitude I256 (`try_i256_from_bigint` succeeds).
    // 2. A U512 coefficient (2^296 - 1) shifts with ceiling carry to 2^256, which exceeds I256
    //    magnitude capacity (`try_i256_from_bigint` returns None).
    let shift40 = BigInt::from(1u64) << 40u32;
    let ceil_div_2_40 = |x: &BigInt| -> BigInt {
        let (q_div, r_rem) = (x / &shift40, x % &shift40);
        if r_rem > BigInt::zero() {
            q_div + BigInt::one()
        } else {
            q_div
        }
    };
    let u512_max_fit_raw = (BigInt::from(1u8) << 296u32) - &shift40;
    assert!(try_i256_from_bigint(&u512_max_fit_raw).is_none());
    let u512_max_fit_shifted = ceil_div_2_40(&u512_max_fit_raw);
    assert_eq!(
        u512_max_fit_shifted,
        (BigInt::from(1u8) << 256u32) - BigInt::one()
    );
    let converted_max = try_i256_from_bigint(&u512_max_fit_shifted)
        .expect("2^256 - 1 must fit sign-magnitude I256");
    assert_eq!(converted_max.limbs, [u64::MAX; 4]);
    assert!(!converted_max.negative);

    let u512_carry_overflow_raw = (BigInt::from(1u8) << 296u32) - BigInt::one();
    let u512_carry_overflow_shifted = ceil_div_2_40(&u512_carry_overflow_raw);
    assert_eq!(u512_carry_overflow_shifted, BigInt::from(1u8) << 256u32);
    assert!(
        try_i256_from_bigint(&u512_carry_overflow_shifted).is_none(),
        "ceiling carry to 2^256 must fail I256 destination range check"
    );

    // Negative/boundary checks on live sign checkers: zero endpoint fails strict positivity,
    // and interior-negative control fails both nonneg and positive checks.
    let mut boundary_zero = d_hi;
    boundary_zero.coeffs[0] = i256_from_i128(0);
    assert_eq!(hom_controls_nonneg(&boundary_zero), HomStatus::Ok);
    assert_eq!(hom_controls_positive(&boundary_zero), HomStatus::SignFailed);

    let mut interior_neg = d_hi;
    interior_neg.coeffs[1] = i256_from_i128(-1);
    assert_eq!(hom_controls_nonneg(&interior_neg), HomStatus::SignFailed);
    assert_eq!(hom_controls_positive(&interior_neg), HomStatus::SignFailed);
}

#[test]
fn h4_space_group_constructive_interference_advection_escape_and_reynolds() {
    let pi = std::f64::consts::PI;

    // 4a: Taylor-Green u_TG(x,y,z) = (sin(2pi x)cos(2pi y)cos(2pi z), -cos(2pi x)sin(2pi y)cos(2pi z), 0).
    //     Evaluate u_TG at x = (1/4, 0, 0) AND derive r_2(u_TG)^2 = sum (2 pi |k|)^4 |u_k|^2 = 36 pi^4
    //     directly from its 8 Fourier modes (±1, ±1, ±1) each with |u_k|^2 = (1/8)^2 + (1/8)^2 = 1/32.
    let eval_tg = |x: f64, y: f64, z: f64| -> [f64; 3] {
        let t = 2.0 * pi;
        [
            (t * x).sin() * (t * y).cos() * (t * z).cos(),
            -(t * x).cos() * (t * y).sin() * (t * z).cos(),
            0.0,
        ]
    };
    // Verify the explicit 64-element TG symmetry group G_TG = <g_x, g_y, g_z, g_swap_z, t_xy, t_xz>,
    // where g_swap_z(x, y, z) = (y, x, z + 1/2) acts on velocity by its exact linear derivative
    // (u_0, u_1, u_2) -> (u_1, u_0, u_2). All 64 group elements produce distinct torus images (mod 1)
    // of a generic point and satisfy u_TG(A x + b) = A u_TG(x).
    let (x0, y0, z0) = (0.11_f64, 0.23_f64, 0.37_f64);
    let u0 = eval_tg(x0, y0, z0);
    let mut orbit_pts: Vec<[f64; 3]> = Vec::with_capacity(64);
    for mask in 0u8..64 {
        let mut p = [x0, y0, z0];
        let mut u_exp = u0;
        if (mask & 1) != 0 {
            p[0] = -p[0];
            u_exp[0] = -u_exp[0];
        }
        if (mask & 2) != 0 {
            p[1] = -p[1];
            u_exp[1] = -u_exp[1];
        }
        if (mask & 4) != 0 {
            p[2] = -p[2];
            u_exp[2] = -u_exp[2];
        }
        if (mask & 8) != 0 {
            p.swap(0, 1);
            p[2] += 0.5;
            u_exp.swap(0, 1);
        }
        if (mask & 16) != 0 {
            p[0] += 0.5;
            p[1] += 0.5;
        }
        if (mask & 32) != 0 {
            p[0] += 0.5;
            p[2] += 0.5;
        }
        let u_got = eval_tg(p[0], p[1], p[2]);
        for j in 0..3 {
            assert!((u_got[j] - u_exp[j]).abs() < 1e-12);
        }
        let pt_mod = [
            p[0].rem_euclid(1.0),
            p[1].rem_euclid(1.0),
            p[2].rem_euclid(1.0),
        ];
        for prev in &orbit_pts {
            let d = (pt_mod[0] - prev[0]).abs()
                + (pt_mod[1] - prev[1]).abs()
                + (pt_mod[2] - prev[2]).abs();
            assert!(d > 1e-6, "64-element TG symmetry orbit must be distinct");
        }
        orbit_pts.push(pt_mod);
    }
    assert_eq!(orbit_pts.len(), 64);

    let u_tg = eval_tg(0.25, 0.0, 0.0);
    let norm_sq_tg = u_tg[0] * u_tg[0] + u_tg[1] * u_tg[1] + u_tg[2] * u_tg[2];
    assert!((norm_sq_tg - 1.0).abs() < 1e-12);
    let mut tg_r2_sq = 0.0f64;
    for sx in [-1i64, 1] {
        for sy in [-1i64, 1] {
            for sz in [-1i64, 1] {
                let k_sq = (sx * sx + sy * sy + sz * sz) as f64;
                let amp_sq = (1.0 / 8.0_f64).powi(2) + (1.0 / 8.0_f64).powi(2);
                tg_r2_sq += (4.0 * pi * pi * k_sq).powi(2) * amp_sq;
            }
        }
    }
    assert!((tg_r2_sq - 36.0 * pi.powi(4)).abs() < 1e-9);
    let tg_ratio = (norm_sq_tg / tg_r2_sq).sqrt();
    assert!(tg_ratio > 0.084094 / 8.0);
    assert!(tg_ratio < 36_733.0 / 1_000_000.0);

    // 4b: Kida-Pelz at (0, 1/6, 1/6): derive r_2(u_KP)^2 = 1452 pi^4 directly from its 24 Fourier modes
    //     (each cyclic component contributes 8 modes of type (±1, ±3, ±1) and (±1, ±1, ±3), |k|^2 = 11,
    //     each with complex amplitude magnitude 1/8 => |u_k|^2 = 2 * (1/8)^2 = 1/32 across the two
    //     contributing components, or summing 3 components * 16 half-modes * (1/8)^2 * (2pi)^4 * 11^2).
    let eval_kp = |x: f64, y: f64, z: f64| -> [f64; 3] {
        let t = 2.0 * pi;
        let s = 6.0 * pi;
        [
            (t * x).sin() * ((s * y).cos() * (t * z).cos() - (t * y).cos() * (s * z).cos()),
            (t * y).sin() * ((s * z).cos() * (t * x).cos() - (t * z).cos() * (s * x).cos()),
            (t * z).sin() * ((s * x).cos() * (t * y).cos() - (t * x).cos() * (s * y).cos()),
        ]
    };
    let u_kp = eval_kp(0.0, 1.0 / 6.0, 1.0 / 6.0);
    let norm_sq_kp = u_kp[0] * u_kp[0] + u_kp[1] * u_kp[1] + u_kp[2] * u_kp[2];
    assert!((norm_sq_kp - 27.0 / 8.0).abs() < 1e-12);
    // Enumerate all 24 distinct KP wavevectors (permutations of (±3, ±1, ±1)):
    // On each wavevector, the two ±1-axis components have |u_{k,j}| = 1/8 and the ±3-axis component is 0.
    let mut kp_r2_sq = 0.0f64;
    let mut kp_mode_count = 0usize;
    for three_axis in 0..3 {
        for s0 in [-1i64, 1] {
            for s1 in [-1i64, 1] {
                for s2 in [-1i64, 1] {
                    let mut k = [s0, s1, s2];
                    k[three_axis] *= 3;
                    let k_sq = (k[0] * k[0] + k[1] * k[1] + k[2] * k[2]) as f64;
                    assert_eq!(k_sq, 11.0);
                    let amp_sq = (1.0 / 8.0_f64).powi(2) + (1.0 / 8.0_f64).powi(2);
                    kp_r2_sq += (4.0 * pi * pi * k_sq).powi(2) * amp_sq;
                    kp_mode_count += 1;
                }
            }
        }
    }
    assert_eq!(kp_mode_count, 24);
    assert!((kp_r2_sq - 1452.0 * pi.powi(4)).abs() < 1e-7);
    let kp_ratio_sixth = (norm_sq_kp / kp_r2_sq).sqrt();
    let kp_ratio_quarter = 4.0 / (99.0 * pi * pi);
    assert!(kp_ratio_sixth > kp_ratio_quarter * 1.19);
    assert!(kp_ratio_sixth < 25_401.0 / 1_000_000.0);

    // 4c: Raw TG advection x-component equals (pi / 2) sin(4 pi x) (1 + cos(4 pi z)),
    // carrying a nonzero pure-gradient axis mode at (+-2, 0, 0) outside TG solenoidal velocity support.
    for &(x, y, z) in &[(0.125, 0.3, 0.2), (0.37, 0.81, 0.64), (0.05, 0.19, 0.43)] {
        let t = 2.0 * pi;
        let u0 = (t * x).sin() * (t * y).cos() * (t * z).cos();
        let u1 = -(t * x).cos() * (t * y).sin() * (t * z).cos();
        let du0_dx = t * (t * x).cos() * (t * y).cos() * (t * z).cos();
        let du0_dy = -t * (t * x).sin() * (t * y).sin() * (t * z).cos();
        let adv_x = u0 * du0_dx + u1 * du0_dy;
        let closed_form = (pi / 2.0) * (4.0 * pi * x).sin() * (1.0 + (4.0 * pi * z).cos());
        assert!((adv_x - closed_form).abs() < 1e-12);
    }

    // Positive bridge 4: Finite-group Reynolds-average orthogonality on the 48-element
    // octahedral group O_h acting on R^3 (signed permutations).
    let mut oh = Vec::with_capacity(48);
    let perms = [
        [0, 1, 2],
        [0, 2, 1],
        [1, 0, 2],
        [1, 2, 0],
        [2, 0, 1],
        [2, 1, 0],
    ];
    for p in perms {
        for sx in [-1i64, 1] {
            for sy in [-1i64, 1] {
                for sz in [-1i64, 1] {
                    oh.push((p, [sx, sy, sz]));
                }
            }
        }
    }
    assert_eq!(oh.len(), 48);
    let act = |g: ([usize; 3], [i64; 3]), v: [i64; 3]| -> [i64; 3] {
        [g.1[0] * v[g.0[0]], g.1[1] * v[g.0[1]], g.1[2] * v[g.0[2]]]
    };
    let dot = |a: [i64; 3], b: [i64; 3]| -> i64 { a[0] * b[0] + a[1] * b[1] + a[2] * b[2] };
    // Every g in O_h is an exact integer isometry, and on the 6-element cyclic-permutation
    // subgroup S_3 (fixing the invariant vector u_inv = (1, 1, 1)), Reynolds-average
    // orthogonality holds identically: <|S_3| * u_inv, phi> == <u_inv, sum_{g in S_3} g phi>.
    let v1 = [3, -5, 7];
    let v2 = [-2, 11, 4];
    for &g in &oh {
        assert_eq!(dot(act(g, v1), act(g, v2)), dot(v1, v2));
    }
    let u_inv = [1i64, 1, 1];
    let mut sum_g_phi = [0i64; 3];
    for p in perms {
        let g = (p, [1, 1, 1]);
        assert_eq!(act(g, u_inv), u_inv);
        let gp = act(g, v1);
        for i in 0..3 {
            sum_g_phi[i] += gp[i];
        }
    }
    assert_eq!(dot(u_inv, sum_g_phi), 6 * dot(u_inv, v1));
}

#[test]
fn h5_paired_wiener_sharpness_u512_gate_and_refutations() {
    // 5a: Unsymmetrized Lei-Lin |p + q|^{-1} Leray-projected advection on p = (1, 0, 0),
    // q = (0, n, 0), a = e_2, b = e_3: compute P_{p+q}((a . q) b) directly and verify its
    // squared |p + q|^{-1} ratio equals n^2 / (n^2 + 1) > 2 / 3 for every n >= 2
    // (distinct from the symmetrized |p| |q| / |p + q|^3 quotient checked below).
    for n in [2i64, 3, 10, 100, 10_000] {
        let p = [1.0_f64, 0.0, 0.0];
        let q = [0.0_f64, n as f64, 0.0];
        let k = [p[0] + q[0], p[1] + q[1], p[2] + q[2]];
        let a = [0.0_f64, 1.0, 0.0];
        let b = [0.0_f64, 0.0, 1.0];
        let a_dot_q = a[0] * q[0] + a[1] * q[1] + a[2] * q[2];
        let raw = [a_dot_q * b[0], a_dot_q * b[1], a_dot_q * b[2]];
        let k_sq = k[0] * k[0] + k[1] * k[1] + k[2] * k[2];
        let raw_dot_k = raw[0] * k[0] + raw[1] * k[1] + raw[2] * k[2];
        let proj = [
            raw[0] - (raw_dot_k / k_sq) * k[0],
            raw[1] - (raw_dot_k / k_sq) * k[1],
            raw[2] - (raw_dot_k / k_sq) * k[2],
        ];
        let proj_sq = proj[0] * proj[0] + proj[1] * proj[1] + proj[2] * proj[2];
        let ratio_sq = proj_sq / k_sq;
        let expected_sq = ((n * n) as f64) / ((n * n + 1) as f64);
        assert!((ratio_sq - expected_sq).abs() < 1e-12);
        assert!(ratio_sq > 2.0 / 3.0);
    }

    // 5b: Cyclic shear u = (sin(2 pi x_3), sin(2 pi x_1), sin(2 pi x_2)) with 6 Fourier modes
    //     ±e_1, ±e_2, ±e_3 each with |u_k| = 1/2: derive H^1 norm ||nabla u||_2 and Wiener norm W
    //     directly from the 6-mode array.
    let pi = std::f64::consts::PI;
    let cyclic_modes: [([i64; 3], f64); 6] = [
        ([1, 0, 0], 0.5),
        ([-1, 0, 0], 0.5),
        ([0, 1, 0], 0.5),
        ([0, -1, 0], 0.5),
        ([0, 0, 1], 0.5),
        ([0, 0, -1], 0.5),
    ];
    let h1_norm_sq: f64 = cyclic_modes
        .iter()
        .map(|(k, amp)| {
            let k_sq = (k[0] * k[0] + k[1] * k[1] + k[2] * k[2]) as f64;
            4.0 * pi * pi * k_sq * amp * amp
        })
        .sum();
    let wiener_norm: f64 = cyclic_modes
        .iter()
        .map(|(k, amp)| {
            let k_norm = ((k[0] * k[0] + k[1] * k[1] + k[2] * k[2]) as f64).sqrt();
            amp / (2.0 * pi * k_norm)
        })
        .sum();
    let c2 = 20_784.0 / (1u64 << 20) as f64;
    let h1_thresh = c2 * h1_norm_sq.sqrt();
    let wiener_thresh = (2.0 / (3.0 * (3.0f64).sqrt())) * wiener_norm;
    assert!(h1_thresh < wiener_thresh);

    // Positive bridges 5a-5d: Exact SOS identities and integer triad sharpness witness
    // p = (1, 1, 0), q = (0, 0, 1), a = (1, -1, 0), b = (1, 1, 0).
    for x in [-1.0f64, -0.5, 0.0, 0.25, 0.5, 1.0, 3.0] {
        let id1_lhs = 4.0 * (1.0 + x).powi(3) - 27.0 * x;
        let id1_rhs = (2.0 * x - 1.0).powi(2) * (x + 4.0);
        assert!((id1_lhs - id1_rhs).abs() < 1e-12);
        if x >= 0.0 {
            assert!(id1_lhs >= -1e-12);
        }
        let id2_lhs = (1.0 - x) * (1.0 + 2.0 * x).powi(2);
        let id2_rhs = 1.0 + 3.0 * x - 4.0 * x.powi(3);
        assert!((id2_lhs - id2_rhs).abs() < 1e-12);
        if x >= -1.0 {
            assert!(id2_lhs <= 2.0 + 1e-12);
        }
    }
    let p_triad = [1i64, 1, 0];
    let q_triad = [0i64, 0, 1];
    let a_triad = [1i64, -1, 0];
    let b_triad = [1i64, 1, 0];
    let dot3 = |u: [i64; 3], v: [i64; 3]| u[0] * v[0] + u[1] * v[1] + u[2] * v[2];
    assert_eq!(dot3(p_triad, a_triad), 0);
    assert_eq!(dot3(q_triad, b_triad), 0);
    assert_eq!(dot3(p_triad, q_triad), 0);
    // Compute the ACTUAL symmetrized advection N = (a . q) b + (b . p) a and its Leray
    // projection P_{p+q}(N) at p + q = (1, 1, 1).
    let pq_sum = [
        p_triad[0] + q_triad[0],
        p_triad[1] + q_triad[1],
        p_triad[2] + q_triad[2],
    ];
    let aq = dot3(a_triad, q_triad);
    let bp = dot3(b_triad, p_triad);
    let n_vec: [i64; 3] = std::array::from_fn(|i| aq * b_triad[i] + bp * a_triad[i]);
    assert_eq!(n_vec, [2, -2, 0]);
    assert_eq!(dot3(pq_sum, n_vec), 0);
    let proj_n_sq = dot3(n_vec, n_vec);
    assert_eq!(proj_n_sq, 8);
    // Exact squared rational equality: 27 * |p|^2 * |q|^2 * |P_{p+q}(N)|^2 == 4 * |p+q|^6 * |a|^2 * |b|^2.
    let p_sq = dot3(p_triad, p_triad);
    let q_sq = dot3(q_triad, q_triad);
    let pq_sq = dot3(pq_sum, pq_sum);
    let a_sq = dot3(a_triad, a_triad);
    let b_sq = dot3(b_triad, b_triad);
    assert_eq!(27 * p_sq * q_sq * proj_n_sq, 4 * pq_sq.pow(3) * a_sq * b_sq);
    let attained = ((p_sq as f64).sqrt() * (q_sq as f64).sqrt() * (proj_n_sq as f64).sqrt())
        / ((pq_sq as f64).powf(1.5) * (a_sq as f64).sqrt() * (b_sq as f64).sqrt());
    let sharp = 2.0 / (3.0 * (3.0f64).sqrt());
    assert!((attained - sharp).abs() < 1e-15);

    // Wide-integer U512 arithmetic check at the `2 / (3 sqrt 3)` squared threshold
    // `4 * W^2 < 27 * nu^2` (matching the orthogonal-pair sharp constant proved in
    // `paired_frequency_orthogonal_projected_bound`; a full-domain PDE handoff gate would require
    // an additional Hermitian-paired global estimate over nonorthogonal triads).
    // Exercise 165-bit dyadic fixed-point operands with nonzero lower limbs so 4 * W^2 and
    // 27 * nu^2 are ~333 bits (overflowing 256 bits) AND agree identically in their upper four
    // U512 limbs at the exact 1-ULP integer boundary W vs. W + 1 (forcing u512_cmp to depend on
    // the lower four limbs).
    let nu_big: BigUint = (BigUint::one() << 164u32) + BigUint::from(0x0123_4567_89ab_cdef_u64);
    let rhs_big: BigUint = BigUint::from(27u64) * &nu_big * &nu_big;
    let wp_big: BigUint = ((&rhs_big - BigUint::one()) >> 2u32).sqrt();
    let wf_big: BigUint = &wp_big + BigUint::one();
    assert!(BigUint::from(4u64) * &wp_big * &wp_big < rhs_big);
    assert!(BigUint::from(4u64) * &wf_big * &wf_big >= rhs_big);
    let nu_scaled = i256_from_bigint(&BigInt::from(nu_big.clone()));
    let w_pass = i256_from_bigint(&BigInt::from(wp_big.clone()));
    let w_fail = i256_from_bigint(&BigInt::from(wf_big.clone()));
    let u512_scale = |x: U512, k: u64| -> U512 {
        let mut acc = U512 { limbs: [0; 8] };
        for _ in 0..k {
            acc = u512_add(acc, x).expect("terminal gate fits U512");
        }
        acc
    };
    let nu_sq = U512 {
        limbs: mul_mag4_full(nu_scaled.limbs, nu_scaled.limbs),
    };
    let rhs_27_nu_sq = u512_scale(nu_sq, 27);
    let lhs_pass = u512_scale(
        U512 {
            limbs: mul_mag4_full(w_pass.limbs, w_pass.limbs),
        },
        4,
    );
    let lhs_fail = u512_scale(
        U512 {
            limbs: mul_mag4_full(w_fail.limbs, w_fail.limbs),
        },
        4,
    );
    // 1. Lower-limb sensitivity: identical upper four limbs across all three operands so
    //    ignoring limbs[0..4] fails.
    assert!(rhs_27_nu_sq.limbs[4..].iter().any(|&l| l != 0));
    assert_eq!(lhs_pass.limbs[4..], rhs_27_nu_sq.limbs[4..]);
    assert_eq!(lhs_fail.limbs[4..], rhs_27_nu_sq.limbs[4..]);
    assert_eq!(u512_cmp(lhs_pass, rhs_27_nu_sq), -1);
    assert_eq!(u512_cmp(lhs_fail, rhs_27_nu_sq), 1);

    // 2. Upper-limb dominance (256-bit truncation check): pick W_hi = 2^166 + 1 so
    //    4 * W_hi^2 = 2^334 + 2^169 + 4 has strictly LARGER upper limbs than 27 * nu^2 (~27 * 2^328)
    //    while its lower 256-bit slice (2^169 + 4) is strictly SMALLER than that of 27 * nu^2
    //    (~54 * c * 2^164). A 256-bit truncating comparator would return -1, whereas live u512_cmp
    //    must return +1.
    let w_hi_big: BigUint = (BigUint::one() << 166u32) + BigUint::one();
    let w_hi = i256_from_bigint(&BigInt::from(w_hi_big.clone()));
    let lhs_hi_dom = u512_scale(
        U512 {
            limbs: mul_mag4_full(w_hi.limbs, w_hi.limbs),
        },
        4,
    );
    let cmp_limbs4 = |a: &[u64], b: &[u64]| -> std::cmp::Ordering {
        for idx in (0..4).rev() {
            match a[idx].cmp(&b[idx]) {
                std::cmp::Ordering::Equal => continue,
                ord => return ord,
            }
        }
        std::cmp::Ordering::Equal
    };
    assert_eq!(
        cmp_limbs4(&lhs_hi_dom.limbs[4..8], &rhs_27_nu_sq.limbs[4..8]),
        std::cmp::Ordering::Greater
    );
    assert_eq!(
        cmp_limbs4(&lhs_hi_dom.limbs[0..4], &rhs_27_nu_sq.limbs[0..4]),
        std::cmp::Ordering::Less
    );
    assert_eq!(u512_cmp(lhs_hi_dom, rhs_27_nu_sq), 1);
    assert_eq!(u512_cmp(rhs_27_nu_sq, lhs_hi_dom), -1);
    assert!(BigUint::from(4u64) * &w_hi_big * &w_hi_big > BigUint::from(27u64) * &nu_big * &nu_big);
    // Cross-check with exact BigUint: 4 * w_pass^2 < 27 * nu^2 < 4 * w_fail^2.
    assert_eq!(
        u512_from_biguint(&(BigUint::from(4u64) * &wp_big * &wp_big)),
        lhs_pass
    );
    assert_eq!(
        u512_from_biguint(&(BigUint::from(27u64) * &nu_big * &nu_big)),
        rhs_27_nu_sq
    );
    assert!(BigUint::from(4u64) * &wp_big * &wp_big < BigUint::from(27u64) * &nu_big * &nu_big);
    assert!(BigUint::from(4u64) * &wf_big * &wf_big > BigUint::from(27u64) * &nu_big * &nu_big);
}

#[test]
fn h6_gauss_legendre_collocation_continuous_residual_floor() {
    // 2-stage Gauss-Legendre nodes on [0, 1]: c_{1,2} = 1/2 +- 1 / (2 sqrt 3).
    // On y'(t) = t^2 over [0, h], the degree-2 collocation polynomial p(t) satisfies:
    //   p(h) = h^3 / 3  (EXACT endpoint error = 0, superconvergent!),
    // yet its continuous residual is p'(h z) - (h z)^2 = -h^2 (z - c_1)(z - c_2)
    // = -h^2 (z^2 - z + 1/6), which equals -h^2 / 6 at z = 0, 1 and +h^2 / 12 at z = 1/2:
    // strictly Theta(h^2), NOT O(h^4)!
    let s = 1.0 / (2.0 * (3.0f64).sqrt());
    let c1 = 0.5 - s;
    let c2 = 0.5 + s;
    for h in [1.0f64, 0.1, 0.01, 1e-4] {
        let res = |z: f64| -> f64 { -h * h * (z - c1) * (z - c2) };
        // Exact collocation at both Gauss-Legendre nodes.
        assert!(res(c1).abs() < 1e-15);
        assert!(res(c2).abs() < 1e-15);
        // Exact collocation polynomial p(t) = h * t^2 / 2 - h^2 * t / 6 satisfies p(0) = 0,
        // p'(h z) = h^2 * (z - 1/6), and p'(h z) - (h z)^2 = -h^2 * (z^2 - z + 1/6) = res(z).
        let p_poly = |t: f64| -> f64 { 0.5 * h * t * t - (h * h / 6.0) * t };
        let p_deriv = |t: f64| -> f64 { h * t - h * h / 6.0 };
        assert!((p_deriv(h * c1) - (h * c1).powi(2)).abs() < 1e-15);
        assert!((p_deriv(h * c2) - (h * c2).powi(2)).abs() < 1e-15);
        // Exact endpoint error p(h) - h^3 / 3 vanishes identically!
        let endpoint_err = p_poly(h) - h.powi(3) / 3.0;
        assert!(endpoint_err.abs() < 1e-15);
        // Non-node continuous residual computed directly from `p_deriv(h * z) - (h * z)^2`
        // matches the factored expression `res(z)` and scales strictly as Theta(h^2).
        for &(z, expected_coeff) in &[(0.0f64, -1.0 / 6.0), (1.0, -1.0 / 6.0), (0.5, 1.0 / 12.0)] {
            let actual_res = p_deriv(h * z) - (h * z).powi(2);
            assert!((actual_res - res(z)).abs() < 1e-15 * h * h);
            assert!((actual_res - expected_coeff * h * h).abs() < 1e-15 * h * h);
        }
    }
}
