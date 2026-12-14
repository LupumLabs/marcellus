/// Validate degree cap, canonical words, and zeroed trailing slots of a [`HomPoly`].
pub fn validate_hom_poly(p: &HomPoly) -> HomStatus {
    if p.degree > HOM_MAX_DEGREE {
        return HomStatus::InvalidDegree;
    }
    let mut status = HomStatus::Ok;
    let mut i = 0usize;
    while i < HOM_COEFF_SLOTS {
        if status == HomStatus::Ok {
            let c = p.coeffs[i];
            if !i256_is_canonical(c) {
                status = HomStatus::InvalidWord;
            } else if i > p.degree && !i256_mag_is_zero(c) {
                status = HomStatus::InvalidDegree;
            }
        }
        i += 1;
    }
    status
}

/// Verify that all homogeneous Bernstein controls are non-negative (`a_k >= 0`).
pub fn hom_controls_nonneg(p: &HomPoly) -> HomStatus {
    let valid = validate_hom_poly(p);
    if valid != HomStatus::Ok {
        return valid;
    }
    let mut status = HomStatus::Ok;
    let mut i = 0usize;
    while i <= p.degree {
        if p.coeffs[i].negative {
            status = HomStatus::SignFailed;
        }
        i += 1;
    }
    status
}

/// Verify strict positivity on `[0, 1]` via homogeneous controls:
/// all `a_k >= 0` and both endpoint controls `a_0 > 0` and `a_m > 0`.
pub fn hom_controls_positive(p: &HomPoly) -> HomStatus {
    let nonneg = hom_controls_nonneg(p);
    if nonneg != HomStatus::Ok {
        return nonneg;
    }
    if i256_mag_is_zero(p.coeffs[0]) || i256_mag_is_zero(p.coeffs[p.degree]) {
        return HomStatus::SignFailed;
    }
    HomStatus::Ok
}

/// Elevate `p` by one degree via `h_m(a) * (u + (1 - u)) = h_{m+1}(a')`:
/// `a'[0] = a[0]`, `a'[k] = a[k] + a[k - 1]`, `a'[m + 1] = a[m]`.
pub fn hom_elevate_one(p: &HomPoly) -> HomPolyResult {
    let valid = validate_hom_poly(p);
    if valid != HomStatus::Ok {
        return HomPolyResult {
            status: valid,
            poly: HOM_POLY_ZERO,
        };
    }
    if p.degree >= HOM_MAX_DEGREE {
        return HomPolyResult {
            status: HomStatus::InvalidDegree,
            poly: HOM_POLY_ZERO,
        };
    }
    let m = p.degree;
    let mut out = HOM_POLY_ZERO;
    out.degree = m + 1;
    out.coeffs[0] = p.coeffs[0];
    let mut status = HomStatus::Ok;
    let mut k = 1usize;
    while k <= m {
        if status == HomStatus::Ok {
            match i256_add(p.coeffs[k], p.coeffs[k - 1]) {
                Some(v) => out.coeffs[k] = v,
                None => status = HomStatus::WidthLimit,
            }
        }
        k += 1;
    }
    if status != HomStatus::Ok {
        return HomPolyResult {
            status,
            poly: HOM_POLY_ZERO,
        };
    }
    out.coeffs[m + 1] = p.coeffs[m];
    HomPolyResult {
        status: HomStatus::Ok,
        poly: out,
    }
}

/// Elevate `p` to `target_degree` (`p.degree <= target_degree <= HOM_MAX_DEGREE`).
///
/// Performs intermediate Pascal-triangle additions in signed 320-bit arithmetic and narrows
/// to [`I256`] only at `target_degree`, so intermediate-degree overshoot does not reject an
/// exactly representable target polynomial.
pub fn hom_elevate(p: &HomPoly, target_degree: usize) -> HomPolyResult {
    let valid = validate_hom_poly(p);
    if valid != HomStatus::Ok {
        return HomPolyResult {
            status: valid,
            poly: HOM_POLY_ZERO,
        };
    }
    if target_degree < p.degree || target_degree > HOM_MAX_DEGREE {
        return HomPolyResult {
            status: HomStatus::InvalidDegree,
            poly: HOM_POLY_ZERO,
        };
    }
    let wide = match hom_elevate_wide(p, target_degree) {
        Some(v) => v,
        None => {
            return HomPolyResult {
                status: HomStatus::WidthLimit,
                poly: HOM_POLY_ZERO,
            };
        }
    };
    let mut out = HOM_POLY_ZERO;
    out.degree = target_degree;
    let mut ok = true;
    let mut k = 0usize;
    while k <= target_degree && ok {
        match i320_to_i256(wide[k]) {
            Some(narrow) => out.coeffs[k] = narrow,
            None => ok = false,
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

/// Compare two homogeneous polynomials for algebraic equality on `[0, 1]`.
///
/// Elevates the lower-degree operand to the higher degree and returns
/// [`HomStatus::WidthLimit`] rather than [`HomStatus::EqualityFailed`] if
/// elevation overflows fixed width.
pub fn hom_equal(a: &HomPoly, b: &HomPoly) -> HomStatus {
    let va = validate_hom_poly(a);
    if va != HomStatus::Ok {
        return va;
    }
    let vb = validate_hom_poly(b);
    if vb != HomStatus::Ok {
        return vb;
    }
    let target = if a.degree >= b.degree {
        a.degree
    } else {
        b.degree
    };
    let ea = hom_elevate(a, target);
    if ea.status != HomStatus::Ok {
        return ea.status;
    }
    let eb = hom_elevate(b, target);
    match eb.status {
        HomStatus::Ok => {}
        _ => return eb.status,
    }
    let mut status = HomStatus::Ok;
    let mut k = 0usize;
    while k <= target {
        if ea.poly.coeffs[k] != eb.poly.coeffs[k] {
            status = HomStatus::EqualityFailed;
        }
        k += 1;
    }
    status
}

fn hom_mul_coeff(a: &HomPoly, b: &HomPoly, k: usize) -> Option<I256> {
    let mut acc = I320 {
        negative: false,
        limbs: [0, 0, 0, 0, 0],
    };
    #[allow(clippy::implicit_saturating_sub)]
    let i_start = if k > b.degree { k - b.degree } else { 0 };
    let i_end = if k < a.degree { k } else { a.degree };
    let mut ok = true;
    let mut i = i_start;
    while i <= i_end {
        if ok {
            let j = k - i;
            match i320_from_product(a.coeffs[i], b.coeffs[j]) {
                Some(t) => match i320_add(acc, t) {
                    Some(sum) => acc = sum,
                    None => ok = false,
                },
                None => ok = false,
            }
        }
        i += 1;
    }
    if !ok || acc.limbs[4] != 0 {
        return None;
    }
    let coeff = I256 {
        negative: acc.negative,
        limbs: [acc.limbs[0], acc.limbs[1], acc.limbs[2], acc.limbs[3]],
    };
    if i256_mag_is_zero(coeff) {
        Some(I256_ZERO)
    } else {
        Some(coeff)
    }
}

/// Exact division-free homogeneous product `h_m(a) * h_n(b) = h_{m+n}(a * b)`.
///
/// Uses a 320-bit (5-limb) signed accumulator inside each convolution sum so
/// cancelling partial sums never trigger order-dependent false width refusals.
pub fn hom_mul(a: &HomPoly, b: &HomPoly) -> HomPolyResult {
    let va = validate_hom_poly(a);
    if va != HomStatus::Ok {
        return HomPolyResult {
            status: va,
            poly: HOM_POLY_ZERO,
        };
    }
    let vb = validate_hom_poly(b);
    if vb != HomStatus::Ok {
        return HomPolyResult {
            status: vb,
            poly: HOM_POLY_ZERO,
        };
    }
    let out_deg = a.degree + b.degree;
    if out_deg > HOM_MAX_DEGREE {
        return HomPolyResult {
            status: HomStatus::InvalidDegree,
            poly: HOM_POLY_ZERO,
        };
    }
    let mut out = HOM_POLY_ZERO;
    out.degree = out_deg;

    let mut status = HomStatus::Ok;
    let mut k = 0usize;
    while k <= out_deg {
        if status == HomStatus::Ok {
            match hom_mul_coeff(a, b, k) {
                Some(c) => out.coeffs[k] = c,
                None => status = HomStatus::WidthLimit,
            }
        }
        k += 1;
    }
    if status != HomStatus::Ok {
        HomPolyResult {
            status,
            poly: HOM_POLY_ZERO,
        }
    } else {
        HomPolyResult {
            status: HomStatus::Ok,
            poly: out,
        }
    }
}

fn i256_to_i320(a: I256) -> I320 {
    I320 {
        negative: a.negative,
        limbs: [a.limbs[0], a.limbs[1], a.limbs[2], a.limbs[3], 0],
    }
}

fn i320_to_i256(a: I320) -> Option<I256> {
    if a.limbs[4] != 0 {
        return None;
    }
    let coeff = I256 {
        negative: a.negative,
        limbs: [a.limbs[0], a.limbs[1], a.limbs[2], a.limbs[3]],
    };
    if i256_mag_is_zero(coeff) {
        Some(I256_ZERO)
    } else {
        Some(coeff)
    }
}

/// Exact division-free homogeneous derivative `h_m(a)' = h_{m-1}(d)`,
/// where `d_k = (k + 1) * a_{k + 1} - (m - k) * a_k`.
///
/// Forms both scaled terms and subtracts them in `I320` before narrowing to `I256`,
/// so cancelling terms exceeding `2^256 - 1` never trigger premature `WidthLimit`.
pub fn hom_deriv(p: &HomPoly) -> HomPolyResult {
    let valid = validate_hom_poly(p);
    match valid {
        HomStatus::Ok => {}
        _ => {
            return HomPolyResult {
                status: valid,
                poly: HOM_POLY_ZERO,
            };
        }
    }
    if p.degree == 0 {
        return HomPolyResult {
            status: HomStatus::Ok,
            poly: HOM_POLY_ZERO,
        };
    }
    let m = p.degree;
    let mut out = HOM_POLY_ZERO;
    out.degree = m - 1;
    let mut status = HomStatus::Ok;
    let mut k = 0usize;
    while k < m {
        if let HomStatus::Ok = status {
            match i320_mul_u64(i256_to_i320(p.coeffs[k + 1]), (k + 1) as u64) {
                Some(t1) => match i320_mul_u64(i256_to_i320(p.coeffs[k]), (m - k) as u64) {
                    Some(t2) => match i320_sub(t1, t2) {
                        Some(diff) => match i320_to_i256(diff) {
                            Some(narrow) => out.coeffs[k] = narrow,
                            None => status = HomStatus::WidthLimit,
                        },
                        None => status = HomStatus::WidthLimit,
                    },
                    None => status = HomStatus::WidthLimit,
                },
                None => status = HomStatus::WidthLimit,
            }
        }
        k += 1;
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
