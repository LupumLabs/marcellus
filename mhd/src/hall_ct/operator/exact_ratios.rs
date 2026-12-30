//! Exact multi-band rational ratio rounding, tie-breaking, and Euclidean 3-norm utilities.

use super::super::{
    HallCtError, HallCtModel, HallCtStage,
    arith::{
        ScaledPairErr, ScaledVal, exact_mul_pair, exact_sum_pair, midpoint_exact, run_banded_sum,
    },
};

pub(super) fn resolve_div_den(
    den: ScaledPairErr,
    mut eval: impl FnMut(Option<(ScaledVal, ScaledVal)>) -> Result<ScaledPairErr, HallCtError>,
) -> Result<f64, HallCtError> {
    let num = eval(None)?;
    let stage = HallCtStage::Energy;
    let q = num.div_exact(den);
    if q.err.m == 0.0 {
        return q.to_f64_checked(stage);
    }
    let (r_lo, r_hi) = q.to_f64_ne_bounds(stage);
    let (lo, hi) = (r_lo.ok(), r_hi.ok());
    if lo == hi {
        return lo.ok_or(HallCtError::NonFinite(stage));
    }
    let mid = match (lo, hi) {
        (Some(a), Some(b)) if a.next_up() == b => {
            let m = midpoint_exact(a, b);
            (m.hi, m.lo)
        }
        (Some(f64::MAX), None) => (ScaledVal::new(1.0, 1024), ScaledVal::new(-1.0, 970)),
        (None, Some(f64::MIN)) => (ScaledVal::new(-1.0, 1024), ScaledVal::new(1.0, 970)),
        _ => return q.to_f64_checked(stage),
    };
    let rem = eval(Some((mid.0.neg(), mid.1.neg())))?;
    let chosen = match (rem.hi.m.partial_cmp(&0.0), lo, hi) {
        (Some(std::cmp::Ordering::Greater), _, _) => hi,
        (Some(std::cmp::Ordering::Less), _, _) => lo,
        (_, Some(a), Some(b)) => Some(if (a.to_bits() & 1) == 0 { a } else { b }),
        _ => None,
    };
    chosen.ok_or(HallCtError::NonFinite(stage))
}

/// Exact non-zero [`ScaledVal`] terms for `V` (`<= 4`), `2 * V` (`<= 4`), and `V^2` (`<= 20`).
pub(crate) fn exact_volume_den_terms(
    spacing: [f64; 3],
) -> (
    [ScaledVal; 4],
    [ScaledVal; 4],
    usize,
    [ScaledVal; 20],
    usize,
) {
    let h = spacing.map(ScaledVal::from_f64);
    let (p0, p1) = exact_mul_pair(h[0], h[1]);
    let (v0, v1) = exact_mul_pair(p0, h[2]);
    let (v2, v3) = exact_mul_pair(p1, h[2]);
    let mut v_terms = [ScaledVal::ZERO; 4];
    let mut two_v = [ScaledVal::ZERO; 4];
    let mut nv = 0usize;
    for t in [v0, v1, v2, v3] {
        if t.m != 0.0 {
            v_terms[nv] = t;
            two_v[nv] = t.scale_exp(1);
            nv += 1;
        }
    }
    let mut v2_terms = [ScaledVal::ZERO; 20];
    let mut nv2 = 0usize;
    for i in 0..nv {
        let (a, b) = exact_mul_pair(v_terms[i], v_terms[i]);
        for t in [a, b] {
            if t.m != 0.0 {
                v2_terms[nv2] = t;
                nv2 += 1;
            }
        }
        for j in (i + 1)..nv {
            let (a, b) = exact_mul_pair(v_terms[i].scale_exp(1), v_terms[j]);
            for t in [a, b] {
                if t.m != 0.0 {
                    v2_terms[nv2] = t;
                    nv2 += 1;
                }
            }
        }
    }
    (v_terms, two_v, nv, v2_terms, nv2)
}

/// Exact non-zero [`ScaledVal`] terms for `h_a * (flux_lo + flux_hi)` (`<= 4`, zero error).
pub(crate) fn exact_cell_b_num_terms(h_a: f64, f_lo: f64, f_hi: f64) -> ([ScaledVal; 32], usize) {
    let mut out = [ScaledVal::ZERO; 32];
    let mut n = 0usize;
    let hs = ScaledVal::from_f64(h_a);
    let (s0, s1) = exact_sum_pair(f_lo, f_hi);
    for s in [s0, s1] {
        if s.m != 0.0 {
            let (p0, p1) = exact_mul_pair(hs, s);
            for p in [p0, p1] {
                if p.m != 0.0 {
                    out[n] = p;
                    n += 1;
                }
            }
        }
    }
    (out, n)
}

/// Exact non-zero [`ScaledVal`] terms for `V^2 * J_a = h_a * j_raw[site][a]` (`<= 32`, zero error).
pub(crate) fn exact_edge_j_num_terms(
    model: &HallCtModel,
    flux: &[[f64; 3]],
    site: usize,
    a: usize,
) -> ([ScaledVal; 32], usize) {
    let mut out = [ScaledVal::ZERO; 32];
    let mut n = 0usize;
    let h = model.spacing().map(ScaledVal::from_f64);
    let m = model.minus(site);
    let (j, k) = ((a + 1) % 3, (a + 2) % 3);
    let h2k = exact_mul_pair(h[k], h[k]);
    let h2j = exact_mul_pair(h[j], h[j]);
    let dj = exact_sum_pair(flux[site][k], -flux[m[j]][k]);
    let dk = exact_sum_pair(flux[site][j], -flux[m[k]][j]);
    let mut push_prod = |w: (ScaledVal, ScaledVal), d: (ScaledVal, ScaledVal), negate: bool| {
        for wi in [w.0, w.1] {
            for di in [d.0, d.1] {
                if wi.m == 0.0 || di.m == 0.0 {
                    continue;
                }
                let (p0, p1) = exact_mul_pair(wi, di);
                for p in [p0, p1] {
                    if p.m == 0.0 {
                        continue;
                    }
                    let (q0, q1) = exact_mul_pair(h[a], if negate { p.neg() } else { p });
                    for q in [q0, q1] {
                        if q.m != 0.0 {
                            out[n] = q;
                            n += 1;
                        }
                    }
                }
            }
        }
    };
    push_prod(h2k, dj, false);
    push_prod(h2j, dk, true);
    (out, n)
}

fn cmp_linear_exact(
    num: &[ScaledVal],
    den: &[ScaledVal],
    mid: ScaledPairErr,
) -> std::cmp::Ordering {
    let (mut peak_e, mut has_any) = (i32::MIN, false);
    for &v in num {
        if v.m != 0.0 {
            let e = v.e + 6;
            peak_e = if has_any { peak_e.max(e) } else { e };
            has_any = true;
        }
    }
    let mid_m = mid.hi.max_abs(mid.lo);
    if mid_m.m != 0.0 {
        for &d in den {
            if d.m != 0.0 {
                let e = d.e + mid_m.e + 6;
                peak_e = if has_any { peak_e.max(e) } else { e };
                has_any = true;
            }
        }
    }
    if !has_any {
        return std::cmp::Ordering::Equal;
    }
    let diff = run_banded_sum(peak_e, ScaledVal::ZERO, &mut || Ok(()), |band| {
        let one = (ScaledVal::new(1.0, 0), ScaledVal::ZERO);
        for &v in num {
            if v.m != 0.0 {
                band.add_trilinear((v, ScaledVal::ZERO), one, one);
            }
        }
        let mp = (mid.hi.neg(), mid.lo.neg());
        for &d in den {
            if d.m != 0.0 {
                band.add_trilinear((d, ScaledVal::ZERO), mp, one);
            }
        }
    })
    .unwrap_or_else(|_| unreachable!("in-memory scan never fails"));
    if diff.hi.m > 0.0 || (diff.hi.m == 0.0 && diff.lo.m > 0.0) {
        std::cmp::Ordering::Greater
    } else if diff.hi.m < 0.0 || (diff.hi.m == 0.0 && diff.lo.m < 0.0) {
        std::cmp::Ordering::Less
    } else {
        std::cmp::Ordering::Equal
    }
}

/// Round exact ratio `num / den` (`den > 0`) to nearest-even `f64`, resolving any
/// boundary-straddling error interval via exact multi-band numerator comparison.
pub(crate) fn round_exact_ratio<const N: usize>(
    approx: ScaledPairErr,
    num_terms: impl FnOnce() -> ([ScaledVal; N], usize),
    den_terms: &[ScaledVal],
    stage: HallCtStage,
) -> Result<f64, HallCtError> {
    match approx.to_f64_ne_bounds(stage) {
        (Ok(a), Ok(b)) if a.to_bits() == b.to_bits() => return Ok(a),
        (Err(e), Err(_)) => return Err(e),
        _ => {}
    }
    let (num, n) = num_terms();
    let num_slice = &num[..n];
    let neg = match cmp_linear_exact(num_slice, den_terms, ScaledPairErr::ZERO) {
        std::cmp::Ordering::Equal => return Ok(0.0),
        std::cmp::Ordering::Less => true,
        std::cmp::Ordering::Greater => false,
    };
    let mut abs_num = [ScaledVal::ZERO; N];
    for i in 0..n {
        abs_num[i] = if neg { num[i].neg() } else { num[i] };
    }
    let abs_slice = &abs_num[..n];
    let ov_mid = ScaledPairErr::from_pair((ScaledVal::new(1.0, 1024), ScaledVal::new(-1.0, 970)));
    let mut est = match approx.to_f64_checked(stage) {
        Ok(v) => v.abs(),
        Err(_) => {
            if matches!(
                cmp_linear_exact(abs_slice, den_terms, ov_mid),
                std::cmp::Ordering::Less
            ) {
                f64::MAX
            } else {
                return Err(HallCtError::NonFinite(stage));
            }
        }
    };
    for _ in 0..2 {
        if est == f64::MAX {
            if !matches!(
                cmp_linear_exact(abs_slice, den_terms, ov_mid),
                std::cmp::Ordering::Less
            ) {
                return Err(HallCtError::NonFinite(stage));
            }
        } else {
            let next = est.next_up();
            let mid = midpoint_exact(est, next);
            match cmp_linear_exact(abs_slice, den_terms, mid) {
                std::cmp::Ordering::Greater => {
                    est = next;
                    continue;
                }
                std::cmp::Ordering::Equal if (est.to_bits() & 1) != 0 => {
                    est = next;
                    continue;
                }
                _ => {}
            }
        }
        if est > 0.0 {
            let prev = est.next_down();
            let mid = midpoint_exact(prev, est);
            match cmp_linear_exact(abs_slice, den_terms, mid) {
                std::cmp::Ordering::Less => {
                    est = prev;
                    continue;
                }
                std::cmp::Ordering::Equal if (est.to_bits() & 1) != 0 => {
                    est = prev;
                    continue;
                }
                _ => {}
            }
        }
        break;
    }
    Ok(if neg && est != 0.0 { -est } else { est })
}

/// Exact sign of `sum_a (sum_i x[a][i])^2 - (den * mid)^2` in multi-band arithmetic without division.
pub(crate) fn cmp_terms_sq_exact(
    x: [&[ScaledVal]; 3],
    den_terms: &[ScaledVal],
    mid: ScaledPairErr,
) -> std::cmp::Ordering {
    let (mut peak_e, mut has_any) = (i32::MIN, false);
    for xi in x {
        for &v in xi {
            if v.m != 0.0 {
                let e = 2 * v.e + 10;
                peak_e = if has_any { peak_e.max(e) } else { e };
                has_any = true;
            }
        }
    }
    let mid_m = mid.hi.max_abs(mid.lo);
    if mid_m.m != 0.0 {
        for &d in den_terms {
            if d.m != 0.0 {
                let e = 2 * (d.e + mid_m.e) + 10;
                peak_e = if has_any { peak_e.max(e) } else { e };
                has_any = true;
            }
        }
    }
    if !has_any {
        return std::cmp::Ordering::Equal;
    }
    let diff = run_banded_sum(peak_e, ScaledVal::ZERO, &mut || Ok(()), |band| {
        let one = (ScaledVal::new(1.0, 0), ScaledVal::ZERO);
        for xi in x {
            for (i, &vi) in xi.iter().enumerate() {
                if vi.m == 0.0 {
                    continue;
                }
                band.add_trilinear(exact_mul_pair(vi, vi), one, one);
                let two_vi = vi.scale_exp(1);
                for &vj in &xi[(i + 1)..] {
                    if vj.m != 0.0 {
                        band.add_trilinear(exact_mul_pair(two_vi, vj), one, one);
                    }
                }
            }
        }
        let mp = (mid.hi, mid.lo);
        for (i, &di) in den_terms.iter().enumerate() {
            if di.m == 0.0 {
                continue;
            }
            band.add_trilinear(exact_mul_pair(di.neg(), di), mp, mp);
            let two_neg_di = di.neg().scale_exp(1);
            for &dj in &den_terms[(i + 1)..] {
                if dj.m != 0.0 {
                    band.add_trilinear(exact_mul_pair(two_neg_di, dj), mp, mp);
                }
            }
        }
    })
    .unwrap_or_else(|_| unreachable!("in-memory scan never fails"));
    if diff.hi.m > 0.0 || (diff.hi.m == 0.0 && diff.lo.m > 0.0) {
        std::cmp::Ordering::Greater
    } else if diff.hi.m < 0.0 || (diff.hi.m == 0.0 && diff.lo.m < 0.0) {
        std::cmp::Ordering::Less
    } else {
        std::cmp::Ordering::Equal
    }
}

/// Overflow- and underflow-safe Euclidean norm `sqrt(v[0]^2 + v[1]^2 + v[2]^2)`
/// rounded to nearest-even `f64` by refining the initial square-root estimate against
/// squared rounding boundaries, invoking `exact_cmp_sq` whenever error bounds overlap
/// a rounding boundary.
pub(crate) fn scaled_norm3(
    v: [ScaledPairErr; 3],
    exact_cmp_sq: impl Fn(ScaledPairErr) -> std::cmp::Ordering,
    stage: HallCtStage,
) -> Result<f64, HallCtError> {
    let sq = ScaledPairErr::dot_exact(&[(v[0], v[0]), (v[1], v[1]), (v[2], v[2])]);
    if sq.hi.m == 0.0 {
        return Ok(0.0);
    }
    let cmp_sq = |mid: ScaledPairErr| -> std::cmp::Ordering {
        let mid_sq = mid.mul_exact(mid);
        let fast = ScaledPairErr::sum_slice(&[sq, mid_sq.neg()]);
        if fast.hi.m != 0.0 && (fast.err.m == 0.0 || fast.hi.e > fast.err.e + 2) {
            if fast.hi.m > 0.0 {
                std::cmp::Ordering::Greater
            } else {
                std::cmp::Ordering::Less
            }
        } else {
            exact_cmp_sq(mid)
        }
    };
    let e2 = sq.hi.e & !1;
    let half_e = e2 / 2;
    let hi_shift = sq.hi.e - e2;
    let mut norm_sq = sq.hi.m * 2.0_f64.powi(hi_shift);
    if sq.lo.m != 0.0 {
        let lo_shift = sq.lo.e - e2;
        if lo_shift >= -540 {
            norm_sq += sq.lo.m * 2.0_f64.powi(lo_shift);
        }
    }
    let ov_mid = ScaledPairErr::from_pair((ScaledVal::new(1.0, 1024), ScaledVal::new(-1.0, 970)));
    let mut est = match ScaledVal::normalize(norm_sq.max(0.0).sqrt(), half_e).to_f64_checked(stage)
    {
        Ok(val) => val,
        Err(_) => {
            if matches!(cmp_sq(ov_mid), std::cmp::Ordering::Less) {
                f64::MAX
            } else {
                return Err(HallCtError::NonFinite(stage));
            }
        }
    };
    for _ in 0..2 {
        if est == f64::MAX {
            if !matches!(cmp_sq(ov_mid), std::cmp::Ordering::Less) {
                return Err(HallCtError::NonFinite(stage));
            }
        } else {
            let next = est.next_up();
            let mid = midpoint_exact(est, next);
            match cmp_sq(mid) {
                std::cmp::Ordering::Greater => {
                    est = next;
                    continue;
                }
                std::cmp::Ordering::Equal if (est.to_bits() & 1) != 0 => {
                    est = next;
                    continue;
                }
                _ => {}
            }
        }
        if est > 0.0 {
            let prev = est.next_down();
            let mid = midpoint_exact(prev, est);
            match cmp_sq(mid) {
                std::cmp::Ordering::Less => {
                    est = prev;
                    continue;
                }
                std::cmp::Ordering::Equal if (est.to_bits() & 1) != 0 => {
                    est = prev;
                    continue;
                }
                _ => {}
            }
        }
        break;
    }
    Ok(est)
}
