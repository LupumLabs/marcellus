use super::*;

#[test]
fn negative_full_width_mul_and_zero_sign_normalization() {
    let neg_one = i256_from_i64(-1);
    let max_i256 = I256 {
        negative: false,
        limbs: [u64::MAX, u64::MAX, u64::MAX, u64::MAX],
    };
    let neg_max = I256 {
        negative: true,
        limbs: [u64::MAX, u64::MAX, u64::MAX, u64::MAX],
    };
    assert_eq!(i256_mul(neg_max, I256_ZERO), Some(I256_ZERO));
    assert_eq!(i256_mul(I256_ZERO, neg_max), Some(I256_ZERO));
    assert_eq!(i256_mul(neg_max, neg_one), Some(max_i256));
    assert_eq!(i256_mul(max_i256, neg_one), Some(neg_max));
    assert_eq!(i256_mul(neg_max, i256_from_i64(2)), None);

    // Non-canonical negative zero is rejected everywhere.
    let neg_zero = I256 {
        negative: true,
        limbs: [0, 0, 0, 0],
    };
    assert!(!i256_is_canonical(neg_zero));
    assert_eq!(i256_add(neg_zero, I256_ZERO), None);
    assert_eq!(i256_mul(neg_zero, i256_from_i64(1)), None);
}

#[test]
fn convolution_uses_320bit_accumulator_so_cancelling_terms_do_not_false_overflow() {
    // Construct a = [2^128, 2^128], b = [2^128, -2^128].
    // At k = 1, a[0]*b[1] + a[1]*b[0] = -2^256 + 2^256 = 0, which overflows 256 bits
    // mid-sum if accumulated in 256 bits, but cancels cleanly in our 320-bit accumulator!
    let two_128 = I256 {
        negative: false,
        limbs: [0, 0, 1, 0],
    };
    let neg_two_128 = i256_neg(two_128);
    let two_127 = I256 {
        negative: false,
        limbs: [0, 1u64 << 63, 0, 0],
    };
    let mut a = HOM_POLY_ZERO;
    a.degree = 1;
    a.coeffs[0] = two_128;
    a.coeffs[1] = two_127;

    let mut b = HOM_POLY_ZERO;
    b.degree = 1;
    b.coeffs[0] = two_127;
    b.coeffs[1] = neg_two_128;

    // k=0: 2^255 (fits 256), k=1: -2^256 + 2^254 = -3*2^254 (fits 256), k=2: -2^255 (fits 256).
    let res = hom_mul(&a, &b);
    assert_eq!(res.status, HomStatus::Ok);
    assert_eq!(res.poly.degree, 2);
    // k = 0: 2^255 = limb[3] = 1<<63
    assert_eq!(
        res.poly.coeffs[0],
        I256 {
            negative: false,
            limbs: [0, 0, 0, 1u64 << 63]
        }
    );
    // k = 1: -3 * 2^254 = -(3 << 62) in limb[3]
    assert_eq!(
        res.poly.coeffs[1],
        I256 {
            negative: true,
            limbs: [0, 0, 0, 3u64 << 62]
        }
    );
    // k = 2: -2^255
    assert_eq!(
        res.poly.coeffs[2],
        I256 {
            negative: true,
            limbs: [0, 0, 0, 1u64 << 63]
        }
    );
}

#[test]
fn hom_equal_reports_width_limit_instead_of_equality_failed() {
    let mut big = HOM_POLY_ZERO;
    big.degree = 1;
    big.coeffs[0] = I256 {
        negative: false,
        limbs: [u64::MAX, u64::MAX, u64::MAX, u64::MAX],
    };
    big.coeffs[1] = big.coeffs[0];

    let mut deg2 = HOM_POLY_ZERO;
    deg2.degree = 2;
    deg2.coeffs[0] = i256_from_i64(1);

    // Elevating `big` from degree 1 to degree 2 overflows a[0] + a[1],
    // so `hom_equal` must report `WidthLimit`, never `EqualityFailed`.
    assert_eq!(hom_equal(&big, &deg2), HomStatus::WidthLimit);

    // Multi-degree elevation overshoot regression: T = floor((2^256 - 1) / 10).
    // Degree-5 controls T * [5, -10, 6, 6, -10, 5] produce a degree-6 control 12*T
    // exceeding I256, yet the exact degree-7 controls T * [5, 0, -9, 8, 8, -9, 0, 5]
    // all fit in I256. Both `hom_elevate(_, 7)` and `hom_equal` must succeed.
    let scale_t = |k: i64| -> I256 {
        let t_limbs = [
            0x9999_9999_9999_9999u64,
            0x9999_9999_9999_9999u64,
            0x9999_9999_9999_9999u64,
            0x1999_9999_9999_9999u64,
        ];
        let factor = k.unsigned_abs() as u128;
        let mut out = [0u64; 4];
        let mut carry = 0u128;
        for i in 0..4 {
            let prod = (t_limbs[i] as u128) * factor + carry;
            out[i] = prod as u64;
            carry = prod >> 64;
        }
        assert_eq!(carry, 0);
        I256 {
            negative: k < 0,
            limbs: out,
        }
    };
    let mut p5 = HOM_POLY_ZERO;
    p5.degree = 5;
    for (idx, k) in [5i64, -10, 6, 6, -10, 5].into_iter().enumerate() {
        p5.coeffs[idx] = scale_t(k);
    }
    let mut p7 = HOM_POLY_ZERO;
    p7.degree = 7;
    for (idx, k) in [5i64, 0, -9, 8, 8, -9, 0, 5].into_iter().enumerate() {
        p7.coeffs[idx] = scale_t(k);
    }
    // Degree-6 intermediate control 12*T still overflows I256 when degree 6 is requested.
    assert_eq!(hom_elevate(&p5, 6).status, HomStatus::WidthLimit);
    // Elevating directly to degree 7 stays in I320 across degree 6 and succeeds.
    let elev7 = hom_elevate(&p5, 7);
    assert_eq!(elev7.status, HomStatus::Ok);
    assert_eq!(elev7.poly, p7);
    assert_eq!(hom_equal(&p5, &p7), HomStatus::Ok);
}

#[test]
fn hom_deriv_and_product_obey_product_rule_and_elevation_invariance() {
    // f(u) = (1 - u) + 3 u = h_1([1, 3])
    // g(u) = 2(1 - u)^2 - 5 u(1 - u) + 4 u^2 = h_2([2, -5, 4])
    let f = poly_from_i64(&[1, 3]);
    let g = poly_from_i64(&[2, -5, 4]);

    let fg = hom_mul(&f, &g);
    assert_eq!(fg.status, HomStatus::Ok);
    let d_fg = hom_deriv(&fg.poly);
    assert_eq!(d_fg.status, HomStatus::Ok);

    // f' * g + f * g'
    let df = hom_deriv(&f);
    let dg = hom_deriv(&g);
    assert_eq!(df.status, HomStatus::Ok);
    assert_eq!(dg.status, HomStatus::Ok);
    let df_g = hom_mul(&df.poly, &g);
    let f_dg = hom_mul(&f, &dg.poly);
    assert_eq!(df_g.status, HomStatus::Ok);
    assert_eq!(f_dg.status, HomStatus::Ok);

    // Both have degree 2, sum them and compare via hom_equal.
    let mut rhs = HOM_POLY_ZERO;
    rhs.degree = 2;
    for k in 0..=2 {
        rhs.coeffs[k] = i256_add(df_g.poly.coeffs[k], f_dg.poly.coeffs[k]).unwrap();
    }
    assert_eq!(hom_equal(&d_fg.poly, &rhs), HomStatus::Ok);

    // Elevating f by 5 degrees leaves it algebraically equal to f.
    let f_elev = hom_elevate(&f, 6);
    assert_eq!(f_elev.status, HomStatus::Ok);
    assert_eq!(hom_equal(&f, &f_elev.poly), HomStatus::Ok);
}

#[test]
fn de_casteljau_deg12_slashes_chebyshev_t6_squared_control_inflation() {
    // Normalized degree-12 Bernstein controls of 33 * T_6(2u - 1)^2:
    // T_6(2u - 1)^2 = (1 + T_12(2u - 1)) / 2 has true supremum 1 on [0, 1],
    // while its raw degree-12 Bernstein control maximum is 48305 / 33 (> 1463).
    // Exact 33 * c_k for T_6(2u-1)^2 (symmetric around k = 6):
    // Let's construct 33 * T_6(2u-1)^2 via exact integer coefficients from T_6(2u-1)
    // in normalized degree-6 Bernstein basis: [1, -11, 25, -31, 25, -11, 1]? Wait:
    // Let's verify T_6(2u-1) = sum_{k=0}^6 (-1)^k * C(12, 2k) / C(6, k) * B_{k,6}(u)!
    // C(12,0)/C(6,0)=1, -C(12,2)/C(6,1)=-66/6=-11, C(12,4)/C(6,2)=495/15=33,
    // -C(12,6)/C(6,3)=-924/20=-231/5! So 5 * T_6(2u-1) has integer normalized controls:
    // [5, -55, 165, -231, 165, -55, 5], and homogeneous controls a_k = C(6,k) * (5 c_k):
    let c6 = [1i64, 6, 15, 20, 15, 6, 1];
    let norm5 = [5i64, -55, 165, -231, 165, -55, 5];
    let mut h6 = HOM_POLY_ZERO;
    h6.degree = 6;
    for k in 0..=6 {
        h6.coeffs[k] = i256_from_i64(c6[k] * norm5[k]);
    }
    let sq = hom_mul(&h6, &h6);
    assert_eq!(sq.status, HomStatus::Ok);
    assert_eq!(sq.poly.degree, 12);

    // Convert homogeneous sq (which represents 25 * T_6^2) to normalized controls scaled by 33 * 25 = 825:
    // c_k = sq.coeffs[k] / C(12, k), so 33 * 25 * c_k = (33 * sq.coeffs[k]) / C(12, k).
    let c12 = [1i128, 12, 66, 220, 495, 792, 924, 792, 495, 220, 66, 12, 1];
    let mut raw_controls = [I256_ZERO; DEG12_SLOTS];
    let mut max_raw: i128 = 0;
    for k in 0..=12 {
        let coeff = sq.poly.coeffs[k];
        let signed = if coeff.negative {
            -(coeff.limbs[0] as i128)
        } else {
            coeff.limbs[0] as i128
        };
        let scaled = (signed * 33) / c12[k];
        assert_eq!((signed * 33) % c12[k], 0);
        raw_controls[k] = i256_from_i128(scaled);
        let abs_v = if scaled < 0 { -scaled } else { scaled };
        if abs_v > max_raw {
            max_raw = abs_v;
        }
    }
    // Exact raw max is 25 * 48305 = 1_207_625, so max / (25 * 33) = 48305 / 33!
    assert_eq!(max_raw, 25 * 48305);

    // One de Casteljau bisection (dividing each control by 2^12 = 4096) already cuts inflation massively!
    let halves = de_casteljau_halves_deg12(raw_controls);
    assert_eq!(halves.status, HomStatus::Ok);
    let mut max_half: i128 = 0;
    for k in 0..=12 {
        for &c in &[halves.left[k], halves.right[k]] {
            let mag = c.limbs[0] as i128 + ((c.limbs[1] as i128) << 64);
            if mag > max_half {
                max_half = mag;
            }
        }
    }
    // Raw inflation was ~1463.8x; after just 1 bisection, max_half / (4096 * 825) < 40x!
    assert!(max_half < 40 * 4096 * 825);
    // Symmetry: left[12] == right[0] == 4096 * 825 * T_6(0)^2 = 4096 * 825 * 1.
    assert_eq!(halves.left[12], halves.right[0]);
    assert_eq!(halves.left[12], i256_from_i128(4096 * 825));

    // Asymmetric left/right order regression: normalized controls c[k] = k represent
    // p(u) = 12 u, whose exact scaled left/right halves on [0, 1/2] and [1/2, 1] are
    // left[k] = 2048 * k and right[k] = 24576 + 2048 * k (k = 0..=12).
    let mut linear_controls = [I256_ZERO; DEG12_SLOTS];
    for (k, slot) in linear_controls.iter_mut().enumerate() {
        *slot = i256_from_i64(k as i64);
    }
    let lin_halves = de_casteljau_halves_deg12(linear_controls);
    assert_eq!(lin_halves.status, HomStatus::Ok);
    for k in 0..DEG12_SLOTS {
        assert_eq!(lin_halves.left[k], i256_from_i64(2048 * (k as i64)));
        assert_eq!(
            lin_halves.right[k],
            i256_from_i64(24_576 + 2048 * (k as i64))
        );
    }
}
