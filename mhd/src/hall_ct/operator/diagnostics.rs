//! Exact Hodge magnetic energy, fluctuation variance, Ohmic power/dissipation,
//! external work, and field-norm diagnostics for periodic Hall-CT.

use std::array;

use super::super::{
    HallCtError, HallCtModel, HallCtStage,
    arith::{
        ScaledPairErr, ScaledVal, StackExactSum, exact_mul_pair, exact_sum_pair, midpoint_exact,
        run_banded_sum,
    },
};
use super::exact_ratios::{exact_edge_j_num_terms, exact_volume_den_terms, resolve_div_den};
use super::{
    ResistiveScale, backward_curl_weighted_at, hodge_exact, hodge_exact_scaled, scale_pair_pow2,
    scaled_diff,
};

/// Exact 106-bit cell volume `hx * hy * hz` with outward rounding error.
pub(crate) fn model_volume_exact(model: &HallCtModel) -> ScaledPairErr {
    let [hx, hy, hz] = model.spacing().map(ScaledPairErr::from_f64);
    hx.mul_exact(hy).mul_exact(hz)
}

/// Discrete Hodge magnetic energy `1 / (2 V) * sum_{q,a} h_a^2 b_{q,a}^2` rounded once
/// to nearest-even `f64`, resolving rounding-boundary ties with the exact signed remainder.
pub(crate) fn magnetic_energy(
    model: &HallCtModel,
    flux: &[[f64; 3]],
    on_scan: &mut impl FnMut() -> Result<(), HallCtError>,
) -> Result<f64, HallCtError> {
    hodge_bilinear_div_vol(model, flux, flux, false, on_scan, |_, _, _, b, push| {
        push((ScaledVal::from_f64(b).scale_exp(-1), ScaledVal::ZERO));
    })
}

/// Exact discrete Hodge magnetic energy of the true zero-mean fluctuation `b - mean(b)`:
/// `1 / (2 V) * sum_{q,a} h_a^2 (b_{q,a} - mean_a)^2`.
pub(crate) fn magnetic_energy_fluctuation(
    model: &HallCtModel,
    flux: &[[f64; 3]],
    guide_hint: [f64; 3],
    on_scan: &mut impl FnMut() -> Result<(), HallCtError>,
) -> Result<f64, HallCtError> {
    let val = resolve_div_den(fluctuation_denominator(model, flux)?, |offset| {
        fluctuation_numerator(model, flux, guide_hint, offset, on_scan)
    })?;
    Ok(val.max(0.0))
}

#[cfg(any(test, feature = "rlvr"))]
/// Exact order of the same energy relative to `bound` in J, and their distance in J.
pub(crate) fn magnetic_energy_fluctuation_gap(
    model: &HallCtModel,
    flux: &[[f64; 3]],
    guide_hint: [f64; 3],
    bound: f64,
) -> Result<(std::cmp::Ordering, f64), HallCtError> {
    let stage = HallCtStage::Energy;
    let offset = (bound != 0.0).then(|| (ScaledVal::from_f64(-bound), ScaledVal::ZERO));
    let gap = fluctuation_numerator(model, flux, guide_hint, offset, &mut || Ok(()))?;
    let order = gap.hi.m.partial_cmp(&0.0);
    let order = order.ok_or(HallCtError::NonFinite(stage))?;
    let distance = gap.div_exact(fluctuation_denominator(model, flux)?);
    Ok((order, distance.to_f64_checked(stage)?.abs()))
}

/// `N V` for `N` sites and the cell volume `V`.
fn fluctuation_denominator(
    model: &HallCtModel,
    flux: &[[f64; 3]],
) -> Result<ScaledPairErr, HallCtError> {
    let sites = ScaledPairErr::from_f64(site_count(flux)?);
    Ok(model_volume_exact(model).mul_exact(sites))
}

fn site_count(flux: &[[f64; 3]]) -> Result<f64, HallCtError> {
    let sites = u64::try_from(flux.len()).map_err(|_| HallCtError::SiteCountOverflow)?;
    debug_assert!(sites < (1u64 << 53));
    Ok(sites as f64)
}

/// `N V (E + offset)` for `N` sites, the cell volume `V` and the fluctuation energy `E`, rounded
/// once. The leading word has the sign of the exact value.
///
/// Uses the exact variance identity `N * sum (b - mean)^2 = N * sum (b - g)^2 - (sum (b - g))^2`
/// around the rounded guide flux `g` so neither huge guide offsets nor unrepresentable
/// fractional means bias the result.
fn fluctuation_numerator(
    model: &HallCtModel,
    flux: &[[f64; 3]],
    guide_hint: [f64; 3],
    offset: Option<(ScaledVal, ScaledVal)>,
    on_scan: &mut impl FnMut() -> Result<(), HallCtError>,
) -> Result<ScaledPairErr, HallCtError> {
    let n_sv = ScaledVal::from_f64(site_count(flux)?);
    let w = hodge_exact(model).map(|p| scale_pair_pow2(p, -1, false));
    let w_neg = hodge_exact(model).map(|p| scale_pair_pow2(p, -1, true));
    let w_neg2 = hodge_exact(model).map(|p| scale_pair_pow2(p, 0, true));
    let [hx, hy, hz] = model.spacing().map(ScaledVal::from_f64);
    let hxy = exact_mul_pair(hx, hy);
    let n_hz = exact_mul_pair(n_sv, hz);

    on_scan()?;
    let mut res_sums: [_; 3] = array::from_fn(|_| StackExactSum::new());
    for row in flux {
        for a in 0..3 {
            res_sums[a].add(row[a]);
            res_sums[a].add(-guide_hint[a]);
        }
    }
    let res_terms: [([ScaledVal; 68], usize); 3] = array::from_fn(|a| res_sums[a].exact_terms());

    on_scan()?;
    let (mut has_any, mut peak_e) = (false, i32::MIN);
    if let Some((m0, _)) = offset {
        (has_any, peak_e) = (true, m0.e + hxy.0.e + n_hz.0.e + 3);
    }
    for row in flux {
        for a in 0..3 {
            let d = exact_sum_pair(row[a], -guide_hint[a]);
            if d.0.m != 0.0 {
                (has_any, peak_e) = (true, peak_e.max(w[a].0.e + n_sv.e + 2 * d.0.e + 3));
            }
        }
    }
    for a in 0..3 {
        let (terms, len) = &res_terms[a];
        if let Some(top) = terms[..*len].last() {
            (has_any, peak_e) = (true, peak_e.max(w[a].0.e + 2 * top.e + 3));
        }
    }
    if !has_any {
        return Ok(ScaledPairErr::ZERO);
    }
    run_banded_sum(peak_e, ScaledVal::ZERO, on_scan, |band| {
        if let Some(m_neg) = offset {
            band.add_trilinear(m_neg, hxy, n_hz);
        }
        for row in flux {
            for a in 0..3 {
                let d = exact_sum_pair(row[a], -guide_hint[a]);
                if d.0.m != 0.0 {
                    let nd0 = exact_mul_pair(n_sv, d.0);
                    band.add_trilinear(w[a], nd0, d);
                }
                if d.1.m != 0.0 {
                    let nd1 = exact_mul_pair(n_sv, d.1);
                    band.add_trilinear(w[a], nd1, d);
                }
            }
        }
        for a in 0..3 {
            let (terms, len) = &res_terms[a];
            for (i, &ti) in terms[..*len].iter().enumerate() {
                let vi = (ti, ScaledVal::ZERO);
                band.add_trilinear(w_neg[a], vi, vi);
                for &tj in &terms[(i + 1)..*len] {
                    let vj = (tj, ScaledVal::ZERO);
                    band.add_trilinear(w_neg2[a], vi, vj);
                }
            }
        }
    })
}

/// Exact instantaneous Ohmic power `eta / V^3 * sum_{q,a} (h_a * j_raw[q,a])^2` rounded once
/// to nearest-even `f64`, reusing `current_raw` when supplied (or streaming edge-by-edge with
/// zero grid-sized scratch allocation) and resolving any straddled rounding or overflow
/// boundary via an exact multi-band signed remainder.
pub(crate) fn ohmic_power_exact(
    model: &HallCtModel,
    flux: &[[f64; 3]],
    current_raw: Option<&[[ScaledPairErr; 3]]>,
    on_scan: &mut impl FnMut() -> Result<(), HallCtError>,
) -> Result<f64, HallCtError> {
    let eta = model.resistivity();
    if eta == 0.0 {
        return Ok(0.0);
    }
    let stage = HallCtStage::Energy;
    let sites = model.site_count();
    let h2 = hodge_exact_scaled(model);
    let v_ex = model_volume_exact(model);
    let v3_ex = v_ex.mul_exact(v_ex).mul_exact(v_ex);
    let mut axis_terms = [ScaledPairErr::ZERO; 3];
    for a in 0..3 {
        let sum_a = sum_edge_sq(sites, on_scan, |site| match current_raw {
            Some(cur) => cur[site][a],
            None => backward_curl_weighted_at(model, flux, h2, site, a),
        })?;
        axis_terms[a] = sum_a.mul_exact(h2[a]);
    }
    let q = ScaledPairErr::sum_slice(&axis_terms)
        .mul_exact(ScaledPairErr::from_f64(eta))
        .div_exact(v3_ex);
    match q.to_f64_ne_bounds(stage) {
        (Ok(a), Ok(b)) if a.to_bits() == b.to_bits() => return Ok(a),
        (Err(e), Err(_)) => return Err(e),
        _ => {}
    }
    let (v_terms, _, v_len, v2_terms, v2_len) = exact_volume_den_terms(model.spacing());
    let eta_s = ScaledVal::from_f64(eta);
    let cmp_ohmic = |mid: ScaledPairErr| -> std::cmp::Ordering {
        let (mut peak_e, mut has_any) = (i32::MIN, false);
        for site in 0..sites {
            for a in 0..3 {
                let (terms, n) = exact_edge_j_num_terms(model, flux, site, a);
                for &v in &terms[..n] {
                    if v.m != 0.0 {
                        let e = eta_s.e + 2 * v.e + 16;
                        peak_e = if has_any { peak_e.max(e) } else { e };
                        has_any = true;
                    }
                }
            }
        }
        let mid_m = mid.hi.max_abs(mid.lo);
        if mid_m.m != 0.0 {
            for &vi in &v_terms[..v_len] {
                for &v2j in &v2_terms[..v2_len] {
                    if vi.m != 0.0 && v2j.m != 0.0 {
                        let e = vi.e + v2j.e + mid_m.e + 10;
                        peak_e = if has_any { peak_e.max(e) } else { e };
                        has_any = true;
                    }
                }
            }
        }
        if !has_any {
            return std::cmp::Ordering::Equal;
        }
        let diff = run_banded_sum(peak_e, ScaledVal::ZERO, &mut || Ok(()), |band| {
            let eta_p = (eta_s, ScaledVal::ZERO);
            let one = (ScaledVal::new(1.0, 0), ScaledVal::ZERO);
            for site in 0..sites {
                for a in 0..3 {
                    let (terms, n) = exact_edge_j_num_terms(model, flux, site, a);
                    for i in 0..n {
                        let vi = terms[i];
                        if vi.m == 0.0 {
                            continue;
                        }
                        band.add_trilinear(eta_p, exact_mul_pair(vi, vi), one);
                        let two_vi = vi.scale_exp(1);
                        for &vj in &terms[(i + 1)..n] {
                            if vj.m != 0.0 {
                                band.add_trilinear(eta_p, exact_mul_pair(two_vi, vj), one);
                            }
                        }
                    }
                }
            }
            let mp = (mid.hi, mid.lo);
            for &vi in &v_terms[..v_len] {
                for &v2j in &v2_terms[..v2_len] {
                    if vi.m != 0.0 && v2j.m != 0.0 {
                        band.add_trilinear(exact_mul_pair(vi.neg(), v2j), mp, one);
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
    };
    let ov_mid = ScaledPairErr::from_pair((ScaledVal::new(1.0, 1024), ScaledVal::new(-1.0, 970)));
    let mut est = match q.to_f64_checked(stage) {
        Ok(v) => v.max(0.0),
        Err(_) => {
            if matches!(cmp_ohmic(ov_mid), std::cmp::Ordering::Less) {
                f64::MAX
            } else {
                return Err(HallCtError::NonFinite(stage));
            }
        }
    };
    for _ in 0..2 {
        if est == f64::MAX {
            if !matches!(cmp_ohmic(ov_mid), std::cmp::Ordering::Less) {
                return Err(HallCtError::NonFinite(stage));
            }
        } else {
            let next = est.next_up();
            let mid = midpoint_exact(est, next);
            match cmp_ohmic(mid) {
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
            match cmp_ohmic(mid) {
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

fn hodge_bilinear_eval(
    model: &HallCtModel,
    before: &[[f64; 3]],
    after: &[[f64; 3]],
    negate: bool,
    offset: Option<(ScaledVal, ScaledVal)>,
    on_scan: &mut impl FnMut() -> Result<(), HallCtError>,
    for_each_rhs: &impl Fn(usize, usize, f64, f64, &mut dyn FnMut((ScaledVal, ScaledVal))),
) -> Result<ScaledPairErr, HallCtError> {
    let w = hodge_exact(model).map(|p| scale_pair_pow2(p, -1, negate));
    let [hx, hy, hz] = model.spacing().map(ScaledVal::from_f64);
    let hxy = exact_mul_pair(hx, hy);
    on_scan()?;
    let (mut has_any, mut peak_e) = (false, i32::MIN);
    if let Some((m0, _)) = offset {
        (has_any, peak_e) = (true, m0.e + hxy.0.e + hz.e + 3);
    }
    let visit = |f: &mut dyn FnMut(usize, (ScaledVal, ScaledVal), (ScaledVal, ScaledVal))| {
        for (site, (&b0, &b1)) in before.iter().zip(after.iter()).enumerate() {
            for a in 0..3 {
                let sp = exact_sum_pair(b1[a], b0[a]);
                if sp.0.m != 0.0 {
                    for_each_rhs(site, a, b0[a], b1[a], &mut |rhs| f(a, sp, rhs));
                }
            }
        }
    };
    visit(&mut |a, sp, rhs| {
        if rhs.0.m != 0.0 {
            (has_any, peak_e) = (true, peak_e.max(w[a].0.e + sp.0.e + rhs.0.e + 2));
        }
    });
    if !has_any {
        return Ok(ScaledPairErr::ZERO);
    }
    run_banded_sum(peak_e, ScaledVal::ZERO, on_scan, |band| {
        if let Some(m_neg) = offset {
            band.add_trilinear(m_neg, hxy, (hz, ScaledVal::ZERO));
        }
        visit(&mut |a, sp, rhs| {
            if rhs.0.m != 0.0 || rhs.1.m != 0.0 {
                band.add_trilinear(w[a], sp, rhs);
            }
        });
    })
}

fn hodge_bilinear_div_vol(
    model: &HallCtModel,
    before: &[[f64; 3]],
    after: &[[f64; 3]],
    negate: bool,
    on_scan: &mut impl FnMut() -> Result<(), HallCtError>,
    for_each_rhs: impl Fn(usize, usize, f64, f64, &mut dyn FnMut((ScaledVal, ScaledVal))),
) -> Result<f64, HallCtError> {
    resolve_div_den(model_volume_exact(model), |offset| {
        hodge_bilinear_eval(model, before, after, negate, offset, on_scan, &for_each_rhs)
    })
}

/// Exact combined numerator `V * ((E_1 - E_0) - W_ext) = 1/2 * sum h_a^2 (b1+b0) ((b1-b0) + dt*curl_ext)`,
/// feeding all signed external curl terms uncompressed into the exact banded sum.
pub(crate) fn energy_minus_external_num(
    model: &HallCtModel,
    before: &[[f64; 3]],
    after: &[[f64; 3]],
    external_curl: Option<&[[[f64; 4]; 3]]>,
    timestep: f64,
    on_scan: &mut impl FnMut() -> Result<(), HallCtError>,
) -> Result<ScaledPairErr, HallCtError> {
    let dt_s = ScaledVal::from_f64(timestep);
    let rhs =
        |site: usize, a: usize, b0: f64, b1: f64, push: &mut dyn FnMut((ScaledVal, ScaledVal))| {
            push(exact_sum_pair(b1, -b0));
            if let Some(ext) = external_curl {
                for term in ext[site][a] {
                    if term != 0.0 {
                        push(exact_mul_pair(ScaledVal::from_f64(term), dt_s));
                    }
                }
            }
        };
    hodge_bilinear_eval(model, before, after, false, None, on_scan, &rhs)
}

fn sum_edge_sq(
    sites: usize,
    on_scan: &mut impl FnMut() -> Result<(), HallCtError>,
    val_at: impl Fn(usize) -> ScaledPairErr,
) -> Result<ScaledPairErr, HallCtError> {
    on_scan()?;
    let (mut has_any, mut peak_e, mut err_num) = (false, i32::MIN, ScaledVal::ZERO);
    for site in 0..sites {
        let u = val_at(site);
        if u.hi.m != 0.0 {
            (has_any, peak_e) = (true, peak_e.max(2 * u.hi.e));
        }
        if u.err.m != 0.0 {
            let te = u.abs_val_up().mul_abs_up(u.err).scale_exp(1);
            err_num = err_num.add_abs_up(te.add_abs_up(u.err.mul_abs_up(u.err)));
        }
    }
    if !has_any {
        return Ok(ScaledPairErr::new(
            ScaledVal::ZERO,
            ScaledVal::ZERO,
            err_num,
        ));
    }
    let one = (ScaledVal::new(1.0, 0), ScaledVal::ZERO);
    run_banded_sum(peak_e + 2, err_num, on_scan, |band| {
        for site in 0..sites {
            let u = val_at(site);
            if u.hi.m != 0.0 {
                band.add_trilinear(one, (u.hi, u.lo), (u.hi, u.lo));
            }
        }
    })
}

/// Exact Ohmic dissipation numerator `V * dt * P_ohmic` grouped by spacing denominator
/// before dividing so per-edge quotient errors never accumulate.
pub(crate) fn ohmic_dissipation_v(
    model: &HallCtModel,
    midpoint: &[[ScaledPairErr; 3]],
    timestep: f64,
    on_scan: &mut impl FnMut() -> Result<(), HallCtError>,
) -> Result<ScaledPairErr, HallCtError> {
    let (mut rs, sites) = (ResistiveScale::new(model, timestep), model.site_count());
    let ss = ScaledPairErr::sum_slice;
    let mut terms = [(ScaledPairErr::ZERO, 1_u128, 0, 0, None); 3];
    let (mut len, mut free) = (0usize, ScaledPairErr::ZERO);
    let mut push_term = |v: ScaledPairErr, d: u128, sh: i32, j: usize, k: Option<usize>| {
        if v == ScaledPairErr::ZERO {
            return;
        }
        if let Some(p) = (0..len).find(|&i| terms[i].1 == d && terms[i].2 == sh) {
            terms[p].0 = ss(&[terms[p].0, v]);
        } else {
            (terms[len], len) = ((v, d, sh, j, k), len + 1);
        }
    };
    for a in 0..3 {
        let (j, k) = ((a + 1) % 3, (a + 2) % 3);
        let dj = |q: usize| scaled_diff(midpoint, q, model.minus(q)[j], k);
        let dk = |q: usize| scaled_diff(midpoint, q, model.minus(q)[k], j);
        if rs.h[j] == rs.h[k] {
            let s = sum_edge_sq(sites, on_scan, |q| ss(&[dj(q), dk(q).neg()]))?;
            free = ss(&[free, s.mul_exact(rs.dt_eta)]);
        } else {
            on_scan()?;
            let (mut has_j, mut has_k) = (false, false);
            for q in 0..sites {
                has_j |= dj(q) != ScaledPairErr::ZERO;
                has_k |= dk(q) != ScaledPairErr::ZERO;
            }
            if has_j && has_k {
                let s = sum_edge_sq(sites, on_scan, |q| {
                    ScaledPairErr::bilinear_diff(rs.h2[k], dj(q), rs.h2[j], dk(q))
                })?;
                let ((oj, sj), (ok, sk)) = (rs.odd[j], rs.odd[k]);
                push_term(s, u128::from(oj) * u128::from(ok), sj + sk, j, Some(k));
            } else if has_j {
                let sj = sum_edge_sq(sites, on_scan, dj)?;
                let (o, s) = rs.odd[j];
                push_term(sj.mul_exact(rs.h2[k]), u128::from(o), s, j, None);
            } else if has_k {
                let sk = sum_edge_sq(sites, on_scan, dk)?;
                let (o, s) = rs.odd[k];
                push_term(sk.mul_exact(rs.h2[j]), u128::from(o), s, k, None);
            }
        }
    }
    Ok(ss(&[free, rs.combine_terms(&terms[..len])]))
}

/// Exact external work `dt * P_ext = -dt / (2 V) * sum h_a^2 (b0+b1) curl(E_ext)` rounded once.
pub(crate) fn external_work(
    model: &HallCtModel,
    before: &[[f64; 3]],
    after: &[[f64; 3]],
    external_curl: &[[[f64; 4]; 3]],
    timestep: f64,
    on_scan: &mut impl FnMut() -> Result<(), HallCtError>,
) -> Result<f64, HallCtError> {
    let dt_s = ScaledVal::from_f64(timestep);
    let rhs =
        |site: usize, a: usize, _: f64, _: f64, push: &mut dyn FnMut((ScaledVal, ScaledVal))| {
            for term in external_curl[site][a] {
                if term != 0.0 {
                    push(exact_mul_pair(ScaledVal::from_f64(term), dt_s));
                }
            }
        };
    hodge_bilinear_div_vol(model, before, after, true, on_scan, rhs)
}

/// Bilinear infinity-norm constant `C_E = 4 ||k||_inf max_i(h_j^2 + h_k^2) / V^2`.
#[cfg(test)]
pub(crate) fn hall_emf_bilinear_bound(model: &HallCtModel) -> f64 {
    let ([hx2, hy2, hz2], v) = (model.hodge(), model.cell_volume());
    4.0 * model.hall_coeff_sup() * (hy2 + hz2).max(hz2 + hx2).max(hx2 + hy2) / (v * v)
}

/// Infinity norm `max_{site, axis} |field[site][axis]|` for scaled fields.
pub(crate) fn max_abs_scaled(
    field: &[[ScaledPairErr; 3]],
    stage: HallCtStage,
) -> Result<f64, HallCtError> {
    let mut best = 0.0_f64;
    for v in field.iter().flatten() {
        best = best.max(v.to_f64_checked(stage)?.abs());
    }
    Ok(best)
}

/// Infinity norm `max_{site, axis} |field[site][axis]|`.
#[cfg(test)]
pub(crate) fn max_abs(field: &[[f64; 3]]) -> f64 {
    field
        .iter()
        .flatten()
        .fold(0.0_f64, |acc, &v| acc.max(v.abs()))
}
