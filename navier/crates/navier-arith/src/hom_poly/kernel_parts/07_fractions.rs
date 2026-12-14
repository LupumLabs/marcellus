/// Multiplication-only verification of a producer-supplied scalar fraction reduction
/// `raw_num / raw_den == red_num / red_den` via a positive integer common factor `factor_g`.
///
/// Certifies `raw_den > 0`, `red_den > 0`, `factor_g > 0`, `raw_den == red_den * factor_g`,
/// and `raw_num == red_num * factor_g` with zero division and zero GCD, directly supporting
/// endpoint price atom compression before outward dyadic bracketing.
pub fn check_fraction_reduction(
    raw_num: I256,
    raw_den: [u64; 4],
    red_num: I256,
    red_den: [u64; 4],
    factor_g: [u64; 4],
) -> HomStatus {
    if !i256_is_canonical(raw_num) || !i256_is_canonical(red_num) {
        return HomStatus::InvalidWord;
    }
    let zero4 = [0u64; 4];
    if cmp_mag4(raw_den, zero4) == 0
        || cmp_mag4(red_den, zero4) == 0
        || cmp_mag4(factor_g, zero4) == 0
    {
        return HomStatus::InvalidScale;
    }
    let den_prod = mul_mag4_full(red_den, factor_g);
    if den_prod[4] != 0
        || den_prod[5] != 0
        || den_prod[6] != 0
        || den_prod[7] != 0
        || cmp_mag4(
            [den_prod[0], den_prod[1], den_prod[2], den_prod[3]],
            raw_den,
        ) != 0
    {
        return HomStatus::EqualityFailed;
    }
    let raw_zero = i256_mag_is_zero(raw_num);
    let red_zero = i256_mag_is_zero(red_num);
    if raw_zero != red_zero {
        return HomStatus::EqualityFailed;
    }
    if raw_zero {
        return HomStatus::Ok;
    }
    if raw_num.negative != red_num.negative {
        return HomStatus::EqualityFailed;
    }
    let num_prod = mul_mag4_full(red_num.limbs, factor_g);
    if num_prod[4] != 0
        || num_prod[5] != 0
        || num_prod[6] != 0
        || num_prod[7] != 0
        || cmp_mag4(
            [num_prod[0], num_prod[1], num_prod[2], num_prod[3]],
            raw_num.limbs,
        ) != 0
    {
        return HomStatus::EqualityFailed;
    }
    HomStatus::Ok
}

/// Exact cross-piece projective-gauge trace equality `left_num / left_den == right_num / right_den`
/// (`left_den > 0`, `right_den > 0`) checked in exact signed 512-bit arithmetic with zero division.
///
/// Directly verifies the inter-piece costate/potential matching identity
/// `D_{j+1}(0) * M_j(1) == D_j(1) * M_{j+1}(0)` without forcing a global cross-piece LCM.
pub fn check_hom_endpoint_match(
    left_num: I256,
    left_den: [u64; 4],
    right_num: I256,
    right_den: [u64; 4],
) -> HomStatus {
    if !i256_is_canonical(left_num) || !i256_is_canonical(right_num) {
        return HomStatus::InvalidWord;
    }
    let zero4 = [0u64; 4];
    if cmp_mag4(left_den, zero4) == 0 || cmp_mag4(right_den, zero4) == 0 {
        return HomStatus::InvalidScale;
    }
    let lhs_mag = U512 {
        limbs: mul_mag4_full(left_num.limbs, right_den),
    };
    let rhs_mag = U512 {
        limbs: mul_mag4_full(right_num.limbs, left_den),
    };
    if i512_cmp(left_num.negative, lhs_mag, right_num.negative, rhs_mag) == 0 {
        HomStatus::Ok
    } else {
        HomStatus::EqualityFailed
    }
}
