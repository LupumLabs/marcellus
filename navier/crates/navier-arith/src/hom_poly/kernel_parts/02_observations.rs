/// Exact outward dyadic bracket verification for a non-negative rational `num / den` (`den > 0`).
///
/// Certifies `floor_a * den <= 2^shift_f * num <= ceil_b * den` and `ceil_b <= floor_a + 1`
/// using exact 512-bit integer arithmetic with zero division.
pub fn check_outward_dyadic_bracket(
    num: [u64; 4],
    den: [u64; 4],
    shift_f: u32,
    floor_a: [u64; 4],
    ceil_b: [u64; 4],
) -> HomStatus {
    if den[0] == 0 && den[1] == 0 && den[2] == 0 && den[3] == 0 {
        return HomStatus::InvalidScale;
    }
    let scaled_num = match u256_shl_to_u512(num, shift_f) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    let lhs = U512 {
        limbs: mul_mag4_full(floor_a, den),
    };
    let rhs = U512 {
        limbs: mul_mag4_full(ceil_b, den),
    };
    if u512_cmp(lhs, scaled_num) > 0 || u512_cmp(scaled_num, rhs) > 0 {
        return HomStatus::BracketFailed;
    }
    if cmp_mag4(floor_a, ceil_b) > 0 {
        return HomStatus::BracketFailed;
    }
    // If `floor_a + 1` overflows `[u64; 4]`, then `floor_a == 2^256 - 1 >= ceil_b`,
    // so `ceil_b <= floor_a + 1` holds automatically.
    let one = [1u64, 0, 0, 0];
    if let Some(floor_plus_one) = add_mag4(floor_a, one)
        && cmp_mag4(ceil_b, floor_plus_one) > 0
    {
        return HomStatus::BracketFailed;
    }
    HomStatus::Ok
}

fn de_casteljau_reduce_row(tri: &mut [I256; DEG12_SLOTS], limit: usize) -> bool {
    let mut ok = true;
    let mut j = 0usize;
    while j < limit {
        if ok {
            match i256_add(tri[j], tri[j + 1]) {
                Some(v) => tri[j] = v,
                None => ok = false,
            }
        }
        j += 1;
    }
    ok
}

fn validate_deg12_controls(controls: &[I256; DEG12_SLOTS]) -> bool {
    let mut ok = true;
    let mut i = 0usize;
    while i < DEG12_SLOTS {
        if !i256_is_canonical(controls[i]) {
            ok = false;
        }
        i += 1;
    }
    ok
}

/// Exact degree-12 de Casteljau bisection for normalized Bernstein controls.
///
/// Given integer controls `c[0..=12]` representing `p(u) = sum C(12, k) c[k] u^k (1-u)^(12-k)`,
/// computes exact integer controls `left` and `right` representing `2^12 * p(u / 2)` and
/// `2^12 * p((1 + u) / 2)` without division (`78` exact integer additions + shifts).
pub fn de_casteljau_halves_deg12(controls: [I256; DEG12_SLOTS]) -> Deg12HalvesResult {
    if !validate_deg12_controls(&controls) {
        return Deg12HalvesResult {
            status: HomStatus::InvalidWord,
            left: [I256_ZERO; DEG12_SLOTS],
            right: [I256_ZERO; DEG12_SLOTS],
        };
    }
    let mut tri = controls;
    let mut left = [I256_ZERO; DEG12_SLOTS];
    let mut right = [I256_ZERO; DEG12_SLOTS];

    let mut status = HomStatus::Ok;
    let mut r = 0usize;
    while r <= DEG12 {
        if status == HomStatus::Ok {
            let scale = 1u64 << (DEG12 - r);
            match i256_mul_u64(tri[0], scale) {
                Some(v) => left[r] = v,
                None => status = HomStatus::WidthLimit,
            }
            if status == HomStatus::Ok {
                match i256_mul_u64(tri[DEG12 - r], scale) {
                    Some(v) => right[DEG12 - r] = v,
                    None => status = HomStatus::WidthLimit,
                }
            }
            if status == HomStatus::Ok && r < DEG12 && !de_casteljau_reduce_row(&mut tri, DEG12 - r)
            {
                status = HomStatus::WidthLimit;
            }
        }
        r += 1;
    }

    if status != HomStatus::Ok {
        Deg12HalvesResult {
            status,
            left: [I256_ZERO; DEG12_SLOTS],
            right: [I256_ZERO; DEG12_SLOTS],
        }
    } else {
        Deg12HalvesResult {
            status: HomStatus::Ok,
            left,
            right,
        }
    }
}

/// Exact integer dual-price LP observation verifier (product-denominator form).
///
/// Given non-negative scaled weights `f_k`, dual price `y >= tail_sup` (sharing denominator
/// `D_p`), per-mode caps `a_k` and global tube radius `r` (sharing denominator `D_r`), and
/// tolerance `tol_scaled` scaled to the product denominator `D_p * D_r` (which is `D^2`
/// when all inputs share a common denominator `D`), checks:
/// `y >= tail_sup` and `y * r + sum_k max(0, f_k - y) * a_k <= tol_scaled`.
///
/// Since every contribution is nonnegative, any partial sum (including the initial
/// `y * r` product) exceeding `tol_scaled` or overflowing `U512` (which exceeds every
/// representable `tol_scaled`) terminates immediately with [`HomStatus::BracketFailed`].
pub fn check_dual_price_bound(
    y: [u64; 4],
    tail_sup: [u64; 4],
    radius: [u64; 4],
    f_weights: &[[u64; 4]],
    caps: &[[u64; 4]],
    tol_scaled: U512,
) -> HomStatus {
    if f_weights.len() != caps.len() {
        return HomStatus::InvalidDegree;
    }
    if cmp_mag4(y, tail_sup) < 0 {
        return HomStatus::BracketFailed;
    }
    let mut total = U512 {
        limbs: mul_mag4_full(y, radius),
    };
    if u512_cmp(total, tol_scaled) > 0 {
        return HomStatus::BracketFailed;
    }
    let mut ok = true;
    let mut idx = 0usize;
    while idx < f_weights.len() && ok {
        let fk = f_weights[idx];
        if cmp_mag4(fk, y) > 0 {
            let excess = sub_mag4_ge(fk, y);
            let term = U512 {
                limbs: mul_mag4_full(excess, caps[idx]),
            };
            match u512_add(total, term) {
                Some(sum) => {
                    if u512_cmp(sum, tol_scaled) > 0 {
                        ok = false;
                    } else {
                        total = sum;
                    }
                }
                None => ok = false,
            }
        }
        idx += 1;
    }
    if ok {
        HomStatus::Ok
    } else {
        HomStatus::BracketFailed
    }
}
