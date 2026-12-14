/// Elevate `p` to `target_degree` directly in `I320` so intermediate Pascal additions
/// never prematurely fail at the `I256` boundary before cancellation in aligned sums.
fn hom_elevate_wide(p: &HomPoly, target_degree: usize) -> Option<[I320; HOM_COEFF_SLOTS]> {
    let mut cur = [I320_ZERO; HOM_COEFF_SLOTS];
    let mut i = 0usize;
    while i <= p.degree {
        cur[i] = i320_from_i256(p.coeffs[i]);
        i += 1;
    }
    let mut deg = p.degree;
    let mut ok = true;
    while deg < target_degree && ok {
        let mut next = [I320_ZERO; HOM_COEFF_SLOTS];
        next[0] = cur[0];
        let mut k = 1usize;
        while k <= deg && ok {
            match i320_add(cur[k], cur[k - 1]) {
                Some(sum) => next[k] = sum,
                None => ok = false,
            }
            k += 1;
        }
        next[deg + 1] = cur[deg];
        cur = next;
        deg += 1;
    }
    if ok { Some(cur) } else { None }
}

/// Exact scale-aligned homogeneous linear combination `scale_a * a + scale_b * b`.
///
/// Elevates the lower-degree polynomial to `max(a.degree, b.degree)` in `I320`, checks
/// BOTH the exact signed `I320` sum and its absolute-value majorant
/// `|scale_a * a_k| + |scale_b * b_k| < 2^320` (so cancellation cannot hide intermediate
/// overflow), and narrows only the final coefficients to [`I256`].
pub fn hom_add_aligned(a: &HomPoly, scale_a: I256, b: &HomPoly, scale_b: I256) -> HomPolyResult {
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
    if !i256_is_canonical(scale_a) || !i256_is_canonical(scale_b) {
        return HomPolyResult {
            status: HomStatus::InvalidWord,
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
        match (i320_mul_i256(ea[k], scale_a), i320_mul_i256(eb[k], scale_b)) {
            (Some(pa), Some(pb)) => {
                // Enforce the unsigned absolute-sum majorant < 2^320 before signed addition.
                match add_mag5(pa.limbs, pb.limbs) {
                    None => ok = false,
                    Some(_) => match i320_add(pa, pb) {
                        Some(sum) => match i320_to_i256(sum) {
                            Some(narrow) => out.coeffs[k] = narrow,
                            None => ok = false,
                        },
                        None => ok = false,
                    },
                }
            }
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

/// Exact homogeneous Wronskian `W(f, g) = f' * g - f * g'` for shared-denominator rational
/// local-potential certificates (`Contract B2*`).
///
/// Enforces the pre-cancellation degree bound `deg(f) + deg(g) - 1 <= HOM_MAX_DEGREE`
/// upfront so intermediate products `f' * g` and `f * g'` always fit inside the degree-32
/// homogeneous multiplier without relying on leading-term cancellation.
///
/// Intermediate derivative coefficients, products `f'_i * g_j` and `g'_q * f_p`, their
/// separate convolution sums, and the final difference `f' * g - f * g'` are all bounded
/// to signed 320-bit (`|val| < 2^320`) arithmetic before narrowing each output coefficient
/// to [`I256`]; any intermediate term or accumulation reaching `2^320` fails closed with
/// [`HomStatus::WidthLimit`] even when `f' * g` and `f * g'` would cancel.
pub fn hom_wronskian(f: &HomPoly, g: &HomPoly) -> HomPolyResult {
    let sf = validate_hom_poly(f);
    if sf != HomStatus::Ok {
        return HomPolyResult {
            status: sf,
            poly: HOM_POLY_ZERO,
        };
    }
    let sg = validate_hom_poly(g);
    if sg != HomStatus::Ok {
        return HomPolyResult {
            status: sg,
            poly: HOM_POLY_ZERO,
        };
    }
    if f.degree == 0 && g.degree == 0 {
        return HomPolyResult {
            status: HomStatus::Ok,
            poly: HOM_POLY_ZERO,
        };
    }
    if f.degree + g.degree > HOM_MAX_DEGREE + 1 {
        return HomPolyResult {
            status: HomStatus::InvalidDegree,
            poly: HOM_POLY_ZERO,
        };
    }
    let out_deg = f.degree + g.degree - 1;
    let mut out = HOM_POLY_ZERO;
    out.degree = out_deg;
    let mut status = HomStatus::Ok;
    let mut k = 0usize;
    let mut keep_going = true;
    while k <= out_deg && keep_going {
        match hom_wronskian_coeff(f, g, k) {
            Some(c) => {
                out.coeffs[k] = c;
                k += 1;
            }
            None => {
                status = HomStatus::WidthLimit;
                keep_going = false;
            }
        }
    }
    match status {
        HomStatus::Ok => HomPolyResult {
            status: HomStatus::Ok,
            poly: out,
        },
        _ => HomPolyResult {
            status,
            poly: HOM_POLY_ZERO,
        },
    }
}

fn hom_deriv_wide_coeff(p: &HomPoly, i: usize) -> Option<I320> {
    let m = p.degree;
    match i320_mul_u64(i256_to_i320(p.coeffs[i + 1]), (i + 1) as u64) {
        Some(t1) => match i320_mul_u64(i256_to_i320(p.coeffs[i]), (m - i) as u64) {
            Some(t2) => i320_sub(t1, t2),
            None => None,
        },
        None => None,
    }
}

fn hom_deriv_prod_coeff(deriv_poly: &HomPoly, other: &HomPoly, k: usize) -> Option<I320> {
    if deriv_poly.degree == 0 {
        return Some(I320_ZERO);
    }
    let d_deg = deriv_poly.degree - 1;
    #[allow(clippy::implicit_saturating_sub)]
    let i_start = if k > other.degree {
        k - other.degree
    } else {
        0
    };
    let i_end = if k < d_deg { k } else { d_deg };
    let mut acc = I320_ZERO;
    let mut ok = true;
    let mut i = i_start;
    while i <= i_end && ok {
        let j = k - i;
        match hom_deriv_wide_coeff(deriv_poly, i) {
            Some(df_i) => match i320_mul_i256(df_i, other.coeffs[j]) {
                Some(t) => match i320_add(acc, t) {
                    Some(sum) => acc = sum,
                    None => ok = false,
                },
                None => ok = false,
            },
            None => ok = false,
        }
        i += 1;
    }
    if ok { Some(acc) } else { None }
}

fn hom_wronskian_coeff(f: &HomPoly, g: &HomPoly, k: usize) -> Option<I256> {
    let pos = match hom_deriv_prod_coeff(f, g, k) {
        Some(v) => v,
        None => return None,
    };
    let neg = match hom_deriv_prod_coeff(g, f, k) {
        Some(v) => v,
        None => return None,
    };
    let diff = match i320_sub(pos, neg) {
        Some(v) => v,
        None => return None,
    };
    i320_to_i256(diff)
}
