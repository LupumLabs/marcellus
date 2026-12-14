//! Exact-kernel and numerical companion tests for symmetry-reduced Schur radii,
//! derivative-aware homological resolvents, mixed-frequency b2 factor-2 checks,
//! and outward right-shift U512 streaming Schur verification.

use navier_arith::hom_poly::{
    HomStatus, U512, check_radii_polynomial_contraction, mul_mag4_full, u512_cmp,
};

/// Shift a fixed-width 384-bit unsigned value (`limbs[0] + limbs[1] * 2^128 + limbs[2] * 2^256`)
/// right by `shift` bits outward, returning `None` if the rounded quotient exceeds `u128::MAX`.
fn rshift_ceil_u384_to_u128(limbs: [u128; 3], shift: u32) -> Option<u128> {
    if shift >= 384 {
        return Some(u128::from(limbs != [0, 0, 0]));
    }
    let word = (shift / 128) as usize;
    let bit = shift % 128;
    let mut rem = false;
    for &lo_limb in &limbs[..word] {
        if lo_limb != 0 {
            rem = true;
        }
    }
    let q_lo = if bit == 0 {
        limbs[word]
    } else {
        if limbs[word] & ((1u128 << bit) - 1) != 0 {
            rem = true;
        }
        let next = if word + 1 < 3 { limbs[word + 1] } else { 0 };
        (limbs[word] >> bit) | (next << (128 - bit))
    };
    let q_hi_1 = if word + 1 < 3 {
        if bit == 0 {
            limbs[word + 1]
        } else {
            let next2 = if word + 2 < 3 { limbs[word + 2] } else { 0 };
            (limbs[word + 1] >> bit) | (next2 << (128 - bit))
        }
    } else {
        0
    };
    let q_hi_2 = if word + 2 < 3 {
        limbs[word + 2] >> bit
    } else {
        0
    };
    if q_hi_1 != 0 || q_hi_2 != 0 {
        return None;
    }
    if rem { q_lo.checked_add(1) } else { Some(q_lo) }
}

/// Construct a [`U512`] from four little-endian `u128` words `[w0, w1, w2, w3]`.
fn u512_from_u128_words(w: [u128; 4]) -> U512 {
    U512 {
        limbs: [
            w[0] as u64,
            (w[0] >> 64) as u64,
            w[1] as u64,
            (w[1] >> 64) as u64,
            w[2] as u64,
            (w[2] >> 64) as u64,
            w[3] as u64,
            (w[3] >> 64) as u64,
        ],
    }
}

/// Exact 128x128 -> [`U512`] product via `navier_arith::hom_poly::mul_mag4_full`.
fn mul_u128_to_u512(a: u128, b: u128) -> U512 {
    U512 {
        limbs: mul_mag4_full(
            [a as u64, (a >> 64) as u64, 0, 0],
            [b as u64, (b >> 64) as u64, 0, 0],
        ),
    }
}

/// Shifted Schur check: accepts iff both fixed-width 384-bit sums shift outward into `u128`
/// and `alpha * beta <= z_sq` over the full 512-bit `U512` threshold range.
fn shifted_schur_u384_check(
    row_sum: [u128; 3],
    col_sum: [u128; 3],
    shift: u32,
    z_sq: U512,
) -> bool {
    let Some(alpha) = rshift_ceil_u384_to_u128(row_sum, shift) else {
        return false;
    };
    let Some(beta) = rshift_ceil_u384_to_u128(col_sum, shift) else {
        return false;
    };
    u512_cmp(mul_u128_to_u512(alpha, beta), z_sq) <= 0
}

#[test]
fn radii_contraction_grid_cap_and_outward_right_shift_schur_test() {
    // At G = 128, u128 inputs force Z_2 = z2 / 2^128 < 1, so b_2 = 2 cannot be represented
    // at G = 128; dropping to G = 64 represents b_2 = 2 exactly as z2 = 2 * 2^64.
    let g: u32 = 64;
    let unit: u128 = 1u128 << g;
    // Example: Y = 1/64, Z_1 = 1/4, Z_2 = 2, R = 1/16:
    // Y + Z_1*R + Z_2*R^2 = 1/64 + 1/64 + 2/256 = 5/128 <= 8/128 = 1/16;
    // Z_1 + 2*Z_2*R = 1/4 + 4/16 = 1/2 < 1.
    let y = unit >> 6;
    let z1 = unit >> 2;
    let z2 = 2 * unit;
    let r = unit >> 4;
    assert_eq!(
        check_radii_polynomial_contraction(y, z1, z2, r, g),
        HomStatus::Ok,
        "b_2 = 2 radii polynomial must pass at G = 64"
    );

    // Mixed-frequency b_2 factor-2 trap at C_t = 1, s = 1, R = 1/2, Z_1 = 5/8, Y = 0:
    // invalid b_2 = C_t/(4s) = 1/4 gives Z_1 + 2*b_2*R = 5/8 + 1/4 = 7/8 < 1 (false accept),
    // while true Frechet b_2 = C_t/(2s) = 1/2 gives 5/8 + 1/2 = 9/8 >= 1 (correctly rejected!).
    let z1_trap = (5 * unit) >> 3;
    let r_trap = unit >> 1;
    let b2_wrong = unit >> 2;
    let b2_sharp = unit >> 1;
    assert_eq!(
        check_radii_polynomial_contraction(0, z1_trap, b2_wrong, r_trap, g),
        HomStatus::Ok,
        "underestimated b_2 = C_t/(4s) falsely passes contraction"
    );
    assert_eq!(
        check_radii_polynomial_contraction(0, z1_trap, b2_sharp, r_trap, g),
        HomStatus::BracketFailed,
        "sharp b_2 = C_t/(2s) properly rejects non-contractive frequency step"
    );

    // Outward right-shift soundness and shifted Schur threshold check on fixed-width 384-bit inputs:
    // 1. Exact `u128::MAX` boundary vs discarded low bit rounding to `2^128` (must fail fit).
    assert_eq!(
        rshift_ceil_u384_to_u128([0, u128::MAX, 0], 128),
        Some(u128::MAX)
    );
    assert_eq!(rshift_ceil_u384_to_u128([1, u128::MAX, 0], 128), None);
    // 2. Exact 274-bit witnesses `2^273` (`[0, 0, 1 << 17]`) and `2^273 + 2^128` (`[0, 1, 1 << 17]`,
    //    which puts its discarded bit in the partial-limb mask `limbs[1] & ((1 << 22) - 1)` at `shift = 150`!).
    //    Analytically: `ceil(2^273 / 2^150) = 2^123` and `ceil((2^273 + 2^128) / 2^150) = 2^123 + 1`,
    //    so their exact 256-bit product is `2^123 * (2^123 + 1) = 2^246 + 2^123 = (2^118, 2^123)`!
    let two_273 = [0u128, 0u128, 1u128 << 17];
    let two_273_plus_2_128 = [0u128, 1u128, 1u128 << 17];
    let exact = rshift_ceil_u384_to_u128(two_273, 150).expect("2^273 >> 150 fits u128");
    let ceil = rshift_ceil_u384_to_u128(two_273_plus_2_128, 150)
        .expect("ceil((2^273 + 2^128) / 2^150) fits u128");
    assert_eq!(exact, 1u128 << 123);
    assert_eq!(ceil, (1u128 << 123) + 1);
    let expected_exact_prod = u512_from_u128_words([0u128, 1u128 << 118, 0, 0]);
    let expected_mixed_prod = u512_from_u128_words([1u128 << 123, 1u128 << 118, 0, 0]);
    assert_eq!(mul_u128_to_u512(exact, exact), expected_exact_prod);
    assert_eq!(mul_u128_to_u512(exact, ceil), expected_mixed_prod);
    // Verify exact acceptance at independently specified U512 limb boundaries and rejection one unit below.
    assert!(shifted_schur_u384_check(
        two_273,
        two_273,
        150,
        expected_exact_prod
    ));
    assert!(!shifted_schur_u384_check(
        two_273,
        two_273,
        150,
        u512_from_u128_words([u128::MAX, (1u128 << 118) - 1, 0, 0])
    ));
    assert!(shifted_schur_u384_check(
        two_273,
        two_273_plus_2_128,
        150,
        expected_mixed_prod
    ));
    assert!(!shifted_schur_u384_check(
        two_273,
        two_273_plus_2_128,
        150,
        u512_from_u128_words([(1u128 << 123) - 1, 1u128 << 118, 0, 0])
    ));
    // Verify full 512-bit threshold range: nonzero limb above bit 255 (`z_sq = 2^256`) accepts
    // unit sums and max-u128 sums at shift = 0, matching the Lean `zSq < 2^512` mirror.
    let z_sq_2_256 = u512_from_u128_words([0, 0, 1, 0]);
    assert!(shifted_schur_u384_check(
        [1, 0, 0],
        [1, 0, 0],
        0,
        z_sq_2_256
    ));
    assert!(shifted_schur_u384_check(
        [u128::MAX, 0, 0],
        [u128::MAX, 0, 0],
        0,
        z_sq_2_256
    ));
    // Verify `shift >= 384` returns `0` for zero input and `1` for nonzero input, matching the
    // Lean outward-shift mirror without panicking.
    assert_eq!(rshift_ceil_u384_to_u128([0, 0, 0], 384), Some(0));
    assert_eq!(rshift_ceil_u384_to_u128([1, 0, 0], 384), Some(1));
    assert_eq!(rshift_ceil_u384_to_u128([0, 0, 1], 512), Some(1));
    assert!(shifted_schur_u384_check(
        [1, 0, 0],
        [1, 0, 0],
        384,
        u512_from_u128_words([1, 0, 0, 0])
    ));
    // Verify `s = 145` fails the `u128` fit check for `2^273` (`2^273 >> 145 = 2^128`), even with
    // threshold `2^512 - 1`.
    let z_sq_max = u512_from_u128_words([u128::MAX, u128::MAX, u128::MAX, u128::MAX]);
    assert!(!shifted_schur_u384_check(two_273, two_273, 145, z_sq_max));
}

#[test]
fn block_ldu_schur_counterexample_and_half_abc_sharpened_threshold() {
    // 2x2 block-LDU counterexample: C_F = 1, J_FT = 2, J_TF = 2, D = 1 => A_Schur = [[1, -2], [-2, 5]].
    // Applied to residual (0, 1), A_Schur * r = (-2, 5), norm^2 = 29 vs naive block-diag norm^2 = 1.
    let a11 = 1.0_f64;
    let a12 = -2.0_f64;
    let a21 = -2.0_f64;
    let a22 = 5.0_f64;
    let y_f = a11 * 0.0 + a12 * 1.0;
    let y_t = a21 * 0.0 + a22 * 1.0;
    assert_eq!(y_f * y_f + y_t * y_t, 29.0);

    // Half-ABC (1, 1, 1/2) energetic threshold arithmetic: under the loose premise gamma <= 10*pi/3
    // positivity starts at n = 159, while under the sharper premise gamma <= (49/20)*pi it starts at n = 115.
    let d_over_pi =
        |n: u32, gamma_over_pi: f64| -> f64 { (n as f64) / 50.0 - gamma_over_pi + 1.0 / 6.0 };
    assert!(d_over_pi(158, 10.0 / 3.0) <= 0.0);
    assert!(d_over_pi(159, 10.0 / 3.0) > 0.0);
    assert!(d_over_pi(114, 49.0 / 20.0) <= 0.0);
    assert!(d_over_pi(115, 49.0 / 20.0) > 0.0);

    // Commutator-lift blowup at n = 159: c1 = 150, hz = 1 + 300 * 5/sqrt(2) => C_159 > 159_000.
    let c1 = 150.0_f64;
    let hz = 1.0 + 300.0 * (5.0 / std::f64::consts::SQRT_2);
    assert!(c1 * hz > 159_000.0);

    // D_4 axial omitted-shell parity: (0, 0, m) survives iff m is odd.
    let survives = |m: i32| (m + 1).rem_euclid(4) == 0 || (m - 1).rem_euclid(4) == 0;
    for m in -10..=10 {
        assert_eq!(survives(m), m.rem_euclid(2) == 1);
    }
}
