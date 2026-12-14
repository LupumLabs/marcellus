/// Multiplication-only verification of a producer-supplied polynomial content reduction:
/// verifies `factor_g > 0`, `red_scale > 0`, `raw_scale == red_scale * factor_g`, and
/// `raw.coeffs[k] == reduced.coeffs[k] * factor_g` for all `k <= degree` with zero GCD.
pub fn check_content_reduction(
    raw: &HomPoly,
    raw_scale: [u64; 4],
    reduced: &HomPoly,
    red_scale: [u64; 4],
    factor_g: [u64; 4],
) -> HomStatus {
    let s1 = validate_hom_poly(raw);
    if s1 != HomStatus::Ok {
        return s1;
    }
    let s2 = validate_hom_poly(reduced);
    if s2 != HomStatus::Ok {
        return s2;
    }
    if raw.degree != reduced.degree {
        return HomStatus::InvalidDegree;
    }
    let zero4 = [0u64; 4];
    if cmp_mag4(raw_scale, zero4) == 0
        || cmp_mag4(red_scale, zero4) == 0
        || cmp_mag4(factor_g, zero4) == 0
    {
        return HomStatus::InvalidScale;
    }
    let scale_prod = mul_mag4_full(red_scale, factor_g);
    if scale_prod[4] != 0
        || scale_prod[5] != 0
        || scale_prod[6] != 0
        || scale_prod[7] != 0
        || cmp_mag4(
            [scale_prod[0], scale_prod[1], scale_prod[2], scale_prod[3]],
            raw_scale,
        ) != 0
    {
        return HomStatus::EqualityFailed;
    }

    let mut status = HomStatus::Ok;
    let mut k = 0usize;
    while k <= raw.degree {
        if status == HomStatus::Ok {
            let r_c = raw.coeffs[k];
            let d_c = reduced.coeffs[k];
            let r_zero = i256_mag_is_zero(r_c);
            let d_zero = i256_mag_is_zero(d_c);
            if r_zero != d_zero || (!r_zero && r_c.negative != d_c.negative) {
                status = HomStatus::EqualityFailed;
            } else if !d_zero {
                let prod = mul_mag4_full(d_c.limbs, factor_g);
                if prod[4] != 0
                    || prod[5] != 0
                    || prod[6] != 0
                    || prod[7] != 0
                    || cmp_mag4([prod[0], prod[1], prod[2], prod[3]], r_c.limbs) != 0
                {
                    status = HomStatus::EqualityFailed;
                }
            }
        }
        k += 1;
    }
    status
}

/// Exact outward dyadic bracket verification for a signed rational `num / den` (`den > 0`).
///
/// Certifies `floor_a * den <= 2^shift_f * num <= ceil_b * den`, `floor_a <= ceil_b`, and
/// `ceil_b - floor_a <= 1` in exact signed 512-bit arithmetic with zero division.
pub fn check_signed_outward_dyadic_bracket(
    num: I256,
    den: [u64; 4],
    shift_f: u32,
    floor_a: I256,
    ceil_b: I256,
) -> HomStatus {
    if !i256_is_canonical(num) || !i256_is_canonical(floor_a) || !i256_is_canonical(ceil_b) {
        return HomStatus::InvalidWord;
    }
    if den[0] == 0 && den[1] == 0 && den[2] == 0 && den[3] == 0 {
        return HomStatus::InvalidScale;
    }
    let scaled_mag = match u256_shl_to_u512(num.limbs, shift_f) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    let lhs_mag = U512 {
        limbs: mul_mag4_full(floor_a.limbs, den),
    };
    let rhs_mag = U512 {
        limbs: mul_mag4_full(ceil_b.limbs, den),
    };
    if i512_cmp(floor_a.negative, lhs_mag, num.negative, scaled_mag) > 0
        || i512_cmp(num.negative, scaled_mag, ceil_b.negative, rhs_mag) > 0
    {
        return HomStatus::BracketFailed;
    }
    if i256_cmp(floor_a, ceil_b) > 0 {
        return HomStatus::BracketFailed;
    }
    let one = I256 {
        negative: false,
        limbs: [1, 0, 0, 0],
    };
    if let Some(diff) = i256_sub(ceil_b, floor_a) {
        if i256_cmp(diff, one) > 0 {
            return HomStatus::BracketFailed;
        }
    } else {
        // `ceil_b >= floor_a` and `ceil_b - floor_a` overflowed `I256`, so `ceil_b - floor_a > 1`.
        return HomStatus::BracketFailed;
    }
    HomStatus::Ok
}

/// Exact relative-to-lower acceptance condition `0 < l_lo <= u_hi` and
/// `(u_hi - l_lo) * eps_den <= eps_num * l_lo` (`eps_den > 0`).
pub fn check_relative_gap_le(
    l_lo: I256,
    u_hi: I256,
    eps_num: [u64; 4],
    eps_den: [u64; 4],
) -> HomStatus {
    if !i256_is_canonical(l_lo) || !i256_is_canonical(u_hi) {
        return HomStatus::InvalidWord;
    }
    if eps_den[0] == 0 && eps_den[1] == 0 && eps_den[2] == 0 && eps_den[3] == 0 {
        return HomStatus::InvalidScale;
    }
    if l_lo.negative || i256_mag_is_zero(l_lo) {
        return HomStatus::SignFailed;
    }
    if u_hi.negative || cmp_mag4(u_hi.limbs, l_lo.limbs) < 0 {
        return HomStatus::BracketFailed;
    }
    let gap = sub_mag4_ge(u_hi.limbs, l_lo.limbs);
    let lhs = U512 {
        limbs: mul_mag4_full(gap, eps_den),
    };
    let rhs = U512 {
        limbs: mul_mag4_full(eps_num, l_lo.limbs),
    };
    if u512_cmp(lhs, rhs) <= 0 {
        HomStatus::Ok
    } else {
        HomStatus::BracketFailed
    }
}

/// Exact dyadic Banach radii-polynomial contraction verifier on grid `2^-grid_shift`.
///
/// For non-negative scaled inputs representing `Y = y / 2^G`, `Z1 = z1 / 2^G`, `Z2 = z2 / 2^G`,
/// and `R = r / 2^G` (`r > 0`, `grid_shift <= 128`), certifies without division or square roots:
/// 1. Invariance: `Y + Z1 * R + Z2 * R^2 <= R`, i.e. `2^(2G) y + 2^G z1 r + z2 r^2 <= 2^(2G) r`.
/// 2. Strict contraction: `Z1 + 2 * Z2 * R < 1`, i.e. `2^G z1 + 2 z2 r < 2^(2G)`.
pub fn check_radii_polynomial_contraction(
    y: u128,
    z1: u128,
    z2: u128,
    r: u128,
    grid_shift: u32,
) -> HomStatus {
    if r == 0 || grid_shift > 128 {
        return HomStatus::InvalidScale;
    }
    let g2 = grid_shift * 2;
    let one_g2 = match u512_shl(u512_from_u128(1), g2) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    let y_term = match u512_shl(u512_from_u128(y), g2) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    let z1_r = match u512_mul_u128(u512_from_u128(z1), r) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    let z1_r_term = match u512_shl(z1_r, grid_shift) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    let r_sq = match u512_mul_u128(u512_from_u128(r), r) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    let z2_r2_term = match u512_mul_u128(r_sq, z2) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    let y_plus_z1 = match u512_add(y_term, z1_r_term) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    let lhs_inv = match u512_add(y_plus_z1, z2_r2_term) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    let rhs_inv = match u512_shl(u512_from_u128(r), g2) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    if u512_cmp(lhs_inv, rhs_inv) > 0 {
        return HomStatus::BracketFailed;
    }

    let z1_term = match u512_shl(u512_from_u128(z1), grid_shift) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    let z2_r = match u512_mul_u128(u512_from_u128(z2), r) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    let two_z2_r = match u512_shl(z2_r, 1) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    let deriv = match u512_add(z1_term, two_z2_r) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    if u512_cmp(deriv, one_g2) >= 0 {
        return HomStatus::BracketFailed;
    }
    HomStatus::Ok
}
