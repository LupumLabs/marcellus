fn i320_shl(a: I320, shift: u32, negate: bool) -> Option<I320> {
    if a.limbs[0] == 0 && a.limbs[1] == 0 && a.limbs[2] == 0 && a.limbs[3] == 0 && a.limbs[4] == 0 {
        return Some(I320_ZERO);
    }
    if shift >= 320 {
        return None;
    }
    let word_shift = (shift / 64) as usize;
    let bit_shift = shift % 64;
    let mut out = [0u64; 5];
    let mut ok = true;
    let mut i = 0usize;
    while i < 5 && ok {
        let limb = a.limbs[i];
        if limb != 0 {
            let dst = i + word_shift;
            if dst >= 5 {
                ok = false;
            } else if bit_shift == 0 {
                out[dst] |= limb;
            } else {
                out[dst] |= limb << bit_shift;
                let hi = limb >> (64 - bit_shift);
                if hi != 0 {
                    if dst + 1 >= 5 {
                        ok = false;
                    } else {
                        out[dst + 1] |= hi;
                    }
                }
            }
        }
        i += 1;
    }
    if !ok {
        return None;
    }
    Some(I320 {
        negative: if negate { !a.negative } else { a.negative },
        limbs: out,
    })
}

/// Exact dyadic shift-aligned homogeneous linear combination
/// `2^shift_a * a + sgn * 2^shift_b * b` (`sgn = -1` if `subtract_b`, else `+1`).
///
/// Elevates the lower-degree polynomial to `max(a.degree, b.degree)` in `I320`, checks
/// BOTH the exact signed `I320` sum and its unsigned absolute-value majorant
/// `|2^shift_a * a_k| + |2^shift_b * b_k| < 2^320`, and narrows only the final coefficients
/// to [`I256`].
pub fn hom_add_dyadic_aligned(
    a: &HomPoly,
    shift_a: u32,
    b: &HomPoly,
    shift_b: u32,
    subtract_b: bool,
) -> HomPolyResult {
    let sa = validate_hom_poly(a);
    if sa != HomStatus::Ok {
        return HomPolyResult {
            status: sa,
            poly: HOM_POLY_ZERO,
        };
    }
    let sb = validate_hom_poly(b);
    if sb != HomStatus::Ok {
        return HomPolyResult {
            status: sb,
            poly: HOM_POLY_ZERO,
        };
    }
    let target_deg = if a.degree >= b.degree {
        a.degree
    } else {
        b.degree
    };
    let ea = match hom_elevate_wide(a, target_deg) {
        Some(v) => v,
        None => {
            return HomPolyResult {
                status: HomStatus::WidthLimit,
                poly: HOM_POLY_ZERO,
            };
        }
    };
    let eb = match hom_elevate_wide(b, target_deg) {
        Some(v) => v,
        None => {
            return HomPolyResult {
                status: HomStatus::WidthLimit,
                poly: HOM_POLY_ZERO,
            };
        }
    };

    let mut out = HOM_POLY_ZERO;
    out.degree = target_deg;
    let mut ok = true;
    let mut k = 0usize;
    while k <= target_deg && ok {
        match (
            i320_shl(ea[k], shift_a, false),
            i320_shl(eb[k], shift_b, subtract_b),
        ) {
            (Some(pa), Some(pb)) => match add_mag5(pa.limbs, pb.limbs) {
                None => ok = false,
                Some(_) => match i320_add(pa, pb) {
                    Some(sum) => match i320_to_i256(sum) {
                        Some(narrow) => out.coeffs[k] = narrow,
                        None => ok = false,
                    },
                    None => ok = false,
                },
            },
            _ => ok = false,
        }
        k += 1;
    }
    if !ok {
        HomPolyResult {
            status: HomStatus::WidthLimit,
            poly: HOM_POLY_ZERO,
        }
    } else {
        HomPolyResult {
            status: HomStatus::Ok,
            poly: out,
        }
    }
}
