//! Portable Fourier-space Leray projection and exact 4x4 fixed-guide Hall-Alfven
//! midpoint preconditioner on `hall_ct`'s periodic staggered grid.

use std::array;

use num_complex::Complex64;

use super::{
    CoupledHallModel,
    operators::{checked_enclosure_f64, lorentz_div_site_uncompressed, visit_lorentz_div_words},
};
use crate::{
    hall_ct::{
        HallCtBudget, HallCtError, HallCtStage,
        arith::{ScaledPairErr, ScaledVal, StackExactSum, exact_mul_pair, run_banded_sum},
        check_finite,
        fourier::{Direction, Fourier3},
        try_vec_filled,
    },
    portable::{norm, sin_cos_turns},
};

/// True when `v.err` is nonzero and at least as large as `|v.hi + v.lo|`, indicating that
/// intermediate compression lost the sign or leading bits of the true value.
fn is_inconclusive(v: ScaledPairErr) -> bool {
    if v.err.m == 0.0 {
        return false;
    }
    let mag = v.abs_val_up();
    mag.m == 0.0 || v.err.e > mag.e || (v.err.e == mag.e && v.err.m.abs() >= mag.m)
}

/// True when `v.err` can affect the rounded binary64 value (`|err| >= 2^-56 * |v|`, or zero
/// center with nonzero `err`), triggering uncompressed Lorentz divergence refinement.
fn needs_err_refinement(v: ScaledPairErr) -> bool {
    if v.err.m == 0.0 {
        return false;
    }
    let mag = v.abs_val_up();
    if mag.m == 0.0 {
        return true;
    }
    let tol = mag.scale_exp(-56);
    v.err.e > tol.e || (v.err.e == tol.e && v.err.m.abs() >= tol.m)
}

/// Update `max_err` with the magnitude of `err` if `err` is larger.
fn update_max_err(max_err: &mut ScaledVal, err: ScaledVal) {
    let mag = err.m.abs();
    if mag != 0.0
        && (max_err.m == 0.0 || err.e > max_err.e || (err.e == max_err.e && mag > max_err.m))
    {
        *max_err = ScaledVal::new(mag, err.e);
    }
}

/// Strict magnitude comparison `|a| < |b|` for nonnegative [`ScaledVal`] bounds.
fn scaled_lt(a: ScaledVal, b: ScaledVal) -> bool {
    let (am, bm) = (a.m.abs(), b.m.abs());
    bm != 0.0 && (am == 0.0 || a.e < b.e || (a.e == b.e && am < bm))
}

/// Non-strict magnitude comparison `|a| <= |b|` for nonnegative [`ScaledVal`] bounds.
fn scaled_le(a: ScaledVal, b: ScaledVal) -> bool {
    !scaled_lt(b, a)
}

/// Update `peak` and `err_acc` for an uncompressed product `a * b`.
fn scan_exact_product(
    a: ScaledPairErr,
    b: ScaledPairErr,
    peak: &mut Option<i32>,
    err_acc: &mut ScaledVal,
) {
    if b.err.m != 0.0 || a.err.m != 0.0 {
        let pe = a
            .abs_val_up()
            .mul_abs_up(b.err)
            .add_abs_up(a.err.mul_abs_up(b.abs_val_up()))
            .add_abs_up(a.err.mul_abs_up(b.err));
        *err_acc = err_acc.add_abs_up(pe);
    }
    for av in [a.hi, a.lo] {
        if av.m == 0.0 {
            continue;
        }
        for bv in [b.hi, b.lo] {
            if bv.m == 0.0 {
                continue;
            }
            let (p, q) = exact_mul_pair(av, bv);
            if p.m != 0.0 {
                *peak = Some(peak.map_or(p.e, |cur| cur.max(p.e)));
            }
            if q.m != 0.0 {
                *peak = Some(peak.map_or(q.e, |cur| cur.max(q.e)));
            }
        }
    }
}

/// Feed all exact product words of `a * b` into a banded accumulator callback.
fn feed_exact_product(a: ScaledPairErr, b: ScaledPairErr, mut emit: impl FnMut(ScaledVal)) {
    for av in [a.hi, a.lo] {
        if av.m == 0.0 {
            continue;
        }
        for bv in [b.hi, b.lo] {
            if bv.m == 0.0 {
                continue;
            }
            let (p, q) = exact_mul_pair(av, bv);
            emit(p);
            emit(q);
        }
    }
}

/// Exact sum of up to 12 `(u, v)` products without intermediate compression.
fn dot_exact_12(pairs: &[(ScaledPairErr, ScaledPairErr); 12]) -> ScaledPairErr {
    let mut vals = [ScaledVal::ZERO; 96];
    let mut n = 0usize;
    let mut err = ScaledVal::ZERO;
    for &(u, v) in pairs {
        if u.err.m != 0.0 || v.err.m != 0.0 {
            let pe = u
                .abs_val_up()
                .mul_abs_up(v.err)
                .add_abs_up(u.err.mul_abs_up(v.abs_val_up()))
                .add_abs_up(u.err.mul_abs_up(v.err));
            err = err.add_abs_up(pe);
        }
        for ui in [u.hi, u.lo] {
            for vj in [v.hi, v.lo] {
                if ui.m != 0.0 && vj.m != 0.0 {
                    (vals[n], vals[n + 1]) = exact_mul_pair(ui, vj);
                    n += 2;
                }
            }
        }
    }
    ScaledPairErr::sum_exact_vals(&vals[..n], err)
}

/// Cached neighboring line-sum difference along one transverse direction.
#[derive(Clone, Copy, Debug, Default)]
struct LineDiffCache {
    summary: Option<ScaledPairErr>,
    terms_start: usize,
    terms_len: usize,
}

/// Recompute `sum(line_pos) - sum(line_neg)` directly from exact face sums via `StackExactSum`
/// whenever either compressed line sum carries nonzero compression error; caches the exact
/// non-overlapping expansion into `diff_terms` whenever the two-word summary still drops low
/// scales, keeping per-site curl evaluation `O(1)`.
#[allow(clippy::too_many_arguments)]
fn line_sum_diff_refined(
    velocity: &[[f64; 3]],
    extents: [usize; 3],
    strides: [usize; 3],
    axis: usize,
    line_pos: usize,
    line_neg: usize,
    sum_pos: ScaledPairErr,
    sum_neg: ScaledPairErr,
    diff_terms: &mut Vec<ScaledVal>,
    budget: &mut HallCtBudget,
) -> Result<LineDiffCache, HallCtError> {
    if sum_pos.err.m == 0.0 && sum_neg.err.m == 0.0 {
        return Ok(LineDiffCache::default());
    }
    let [nx, ny, _] = extents;
    let len = extents[axis];
    let stride = strides[axis];
    let (outer_a, stride_a, stride_b) = match axis {
        0 => (ny, nx, nx * ny),
        1 => (nx, 1, nx * ny),
        _ => (nx, 1, nx),
    };
    let base_of =
        |line_idx: usize| (line_idx % outer_a) * stride_a + (line_idx / outer_a) * stride_b;
    let base_pos = base_of(line_pos);
    let base_neg = base_of(line_neg);
    budget.charge(len as u64)?;
    let mut sum = StackExactSum::new();
    for k in 0..len {
        sum.add(velocity[base_pos + k * stride][axis]);
        sum.add(-velocity[base_neg + k * stride][axis]);
    }
    let (terms, n) = sum.exact_terms();
    let summary = ScaledPairErr::sum_exact_vals(&terms[..n], ScaledVal::ZERO);
    let (terms_start, terms_len) = if summary.err.m != 0.0 && n > 0 {
        let start = diff_terms.len();
        diff_terms
            .try_reserve(n)
            .map_err(|_| HallCtError::Allocation)?;
        diff_terms.extend_from_slice(&terms[..n]);
        (start, n)
    } else {
        (0, 0)
    };
    Ok(LineDiffCache {
        summary: Some(summary),
        terms_start,
        terms_len,
    })
}

/// Borrowed view of multi-layer `u_perp` storage for exact curl residual evaluation.
#[derive(Clone, Copy)]
struct PerpLayers<'a> {
    base: &'a [[ScaledPairErr; 3]],
    heads: &'a [[u32; 3]],
    nodes: &'a [(ScaledPairErr, u32)],
}

/// Evaluate cleared-denominator curl numerator `len_m * len_j * (Omega(u - mean) - Omega(u_perp))`
/// from cached exact line-sum-difference expansions and multi-layer `u_perp` entries without
/// rescanning directional lines.
#[allow(clippy::too_many_arguments)]
fn curl_num_from_cached(
    velocity: &[[f64; 3]],
    u_perp: Option<PerpLayers<'_>>,
    extents: [usize; 3],
    h_ex: [ScaledPairErr; 3],
    has_tilde: [bool; 3],
    site: usize,
    minus: [usize; 3],
    a: usize,
    sm_terms: &[ScaledVal],
    sm_fallback: (ScaledPairErr, ScaledPairErr),
    sj_terms: &[ScaledVal],
    sj_fallback: (ScaledPairErr, ScaledPairErr),
    budget: &mut HallCtBudget,
) -> Result<ScaledPairErr, HallCtError> {
    let (j, m) = ((a + 1) % 3, (a + 2) % 3);
    let len_m_ex = ScaledPairErr::from_f64(extents[m] as f64);
    let len_j_ex = ScaledPairErr::from_f64(extents[j] as f64);
    let hm_lj = h_ex[m].mul_exact(len_j_ex);
    let hj_lm = h_ex[j].mul_exact(len_m_ex);
    let hm_lm_lj = hm_lj.mul_exact(len_m_ex);
    let hj_lm_lj = hj_lm.mul_exact(len_j_ex);
    let neg_hm_lj = hm_lj.neg();
    let use_m = has_tilde[m] && minus[j] != site;
    let use_j = has_tilde[j] && minus[m] != site;

    let mut local_pairs = [(ScaledPairErr::ZERO, ScaledPairErr::ZERO); 8];
    let mut n_local = 0usize;
    if use_m {
        local_pairs[n_local] = (hm_lm_lj, ScaledPairErr::from_f64(velocity[site][m]));
        local_pairs[n_local + 1] = (
            hm_lm_lj.neg(),
            ScaledPairErr::from_f64(velocity[minus[j]][m]),
        );
        n_local += 2;
        if sm_terms.is_empty() {
            local_pairs[n_local] = (neg_hm_lj, sm_fallback.0);
            local_pairs[n_local + 1] = (hm_lj, sm_fallback.1);
            n_local += 2;
        }
    }
    if use_j {
        local_pairs[n_local] = (hj_lm_lj.neg(), ScaledPairErr::from_f64(velocity[site][j]));
        local_pairs[n_local + 1] = (hj_lm_lj, ScaledPairErr::from_f64(velocity[minus[m]][j]));
        n_local += 2;
        if sj_terms.is_empty() {
            local_pairs[n_local] = (hj_lm, sj_fallback.0);
            local_pairs[n_local + 1] = (hj_lm.neg(), sj_fallback.1);
            n_local += 2;
        }
    }
    let mut peak: Option<i32> = None;
    let mut err_acc = ScaledVal::ZERO;
    for &(u, v) in &local_pairs[..n_local] {
        scan_exact_product(u, v, &mut peak, &mut err_acc);
    }
    if use_m {
        for &t in sm_terms {
            scan_exact_product(
                neg_hm_lj,
                ScaledPairErr::from_scaled(t),
                &mut peak,
                &mut err_acc,
            );
        }
    }
    if use_j {
        for &t in sj_terms {
            scan_exact_product(
                hj_lm,
                ScaledPairErr::from_scaled(t),
                &mut peak,
                &mut err_acc,
            );
        }
    }
    let scan_perp = |weight: ScaledPairErr,
                     base: ScaledPairErr,
                     mut head: u32,
                     nodes: &[(ScaledPairErr, u32)],
                     peak: &mut Option<i32>,
                     err_acc: &mut ScaledVal| {
        scan_exact_product(weight, base, peak, err_acc);
        while head != u32::MAX {
            let (val, next) = nodes[head as usize];
            scan_exact_product(weight, val, peak, err_acc);
            head = next;
        }
    };
    if let Some(PerpLayers {
        base: perp,
        heads,
        nodes,
    }) = u_perp
    {
        if extents[m] > 1 && minus[j] != site {
            scan_perp(
                hm_lm_lj.neg(),
                perp[site][m],
                heads[site][m],
                nodes,
                &mut peak,
                &mut err_acc,
            );
            scan_perp(
                hm_lm_lj,
                perp[minus[j]][m],
                heads[minus[j]][m],
                nodes,
                &mut peak,
                &mut err_acc,
            );
        }
        if extents[j] > 1 && minus[m] != site {
            scan_perp(
                hj_lm_lj,
                perp[site][j],
                heads[site][j],
                nodes,
                &mut peak,
                &mut err_acc,
            );
            scan_perp(
                hj_lm_lj.neg(),
                perp[minus[m]][j],
                heads[minus[m]][j],
                nodes,
                &mut peak,
                &mut err_acc,
            );
        }
    }
    let Some(band_top) = peak else {
        return Ok(ScaledPairErr {
            hi: ScaledVal::ZERO,
            lo: ScaledVal::ZERO,
            err: err_acc,
        });
    };
    run_banded_sum(band_top, err_acc, &mut || budget.charge(1), |band| {
        for &(u, v) in &local_pairs[..n_local] {
            feed_exact_product(u, v, |w| band.add_scaled(w));
        }
        if use_m {
            for &t in sm_terms {
                feed_exact_product(neg_hm_lj, ScaledPairErr::from_scaled(t), |w| {
                    band.add_scaled(w)
                });
            }
        }
        if use_j {
            for &t in sj_terms {
                feed_exact_product(hj_lm, ScaledPairErr::from_scaled(t), |w| band.add_scaled(w));
            }
        }
        if let Some(PerpLayers {
            base: perp,
            heads,
            nodes,
        }) = u_perp
        {
            let mut feed_perp = |weight: ScaledPairErr, base: ScaledPairErr, mut head: u32| {
                feed_exact_product(weight, base, |w| band.add_scaled(w));
                while head != u32::MAX {
                    let (val, next) = nodes[head as usize];
                    feed_exact_product(weight, val, |w| band.add_scaled(w));
                    head = next;
                }
            };
            if extents[m] > 1 && minus[j] != site {
                feed_perp(hm_lm_lj.neg(), perp[site][m], heads[site][m]);
                feed_perp(hm_lm_lj, perp[minus[j]][m], heads[minus[j]][m]);
            }
            if extents[j] > 1 && minus[m] != site {
                feed_perp(hj_lm_lj, perp[site][j], heads[site][j]);
                feed_perp(hj_lm_lj.neg(), perp[minus[m]][j], heads[minus[m]][j]);
            }
        }
    })
}

/// Combine all exact `u_perp` refinement layers (plus optional `new_du`) with the exact line sum
/// using cleared denominator `(len * (u_perp + new_du) + line_sum) / len` without losing low-scale
/// components to intermediate two-word compression.
#[allow(clippy::too_many_arguments)]
fn eval_site_velocity(
    perp_base: ScaledPairErr,
    mut extra_head: u32,
    extra_nodes: &[(ScaledPairErr, u32)],
    new_du: Option<ScaledPairErr>,
    line_sum: ScaledPairErr,
    line_sum_terms: &[ScaledVal],
    len_ex: ScaledPairErr,
) -> ScaledPairErr {
    let mut vals = [ScaledVal::ZERO; 256];
    let mut n = 0usize;
    let mut err_acc = ScaledVal::ZERO;
    let mut push_scaled_prod = |term: ScaledPairErr| {
        if term.err.m != 0.0 {
            err_acc = err_acc.add_abs_up(len_ex.abs_val_up().mul_abs_up(term.err));
        }
        for tv in [term.hi, term.lo] {
            if tv.m != 0.0 {
                let (p, q) = exact_mul_pair(len_ex.hi, tv);
                vals[n] = p;
                vals[n + 1] = q;
                n += 2;
            }
        }
    };
    push_scaled_prod(perp_base);
    while extra_head != u32::MAX {
        let (val, next) = extra_nodes[extra_head as usize];
        push_scaled_prod(val);
        extra_head = next;
    }
    if let Some(du) = new_du {
        push_scaled_prod(du);
    }
    if !line_sum_terms.is_empty() {
        for &t in line_sum_terms {
            if t.m != 0.0 {
                vals[n] = t;
                n += 1;
            }
        }
    } else {
        err_acc = err_acc.add_abs_up(line_sum.err);
        if line_sum.hi.m != 0.0 {
            vals[n] = line_sum.hi;
            n += 1;
        }
        if line_sum.lo.m != 0.0 {
            vals[n] = line_sum.lo;
            n += 1;
        }
    }
    let num = ScaledPairErr::sum_exact_vals(&vals[..n], err_acc);
    if num.hi.m == 0.0 && num.err.m == 0.0 {
        ScaledPairErr::ZERO
    } else {
        num.div_exact(len_ex)
    }
}

/// Exponent-scaled complex pair for overflow/underflow-safe modal inversion.
#[derive(Clone, Copy, Debug)]
struct ScaledC64 {
    re: ScaledPairErr,
    im: ScaledPairErr,
}

impl ScaledC64 {
    const ZERO: Self = Self {
        re: ScaledPairErr::ZERO,
        im: ScaledPairErr::ZERO,
    };

    fn from_c64(z: Complex64) -> Result<Self, HallCtError> {
        let re = check_finite(z.re, HallCtStage::Solver)?;
        let im = check_finite(z.im, HallCtStage::Solver)?;
        Ok(Self {
            re: ScaledPairErr::from_f64(re),
            im: ScaledPairErr::from_f64(im),
        })
    }

    fn peak_exp(self) -> Option<i32> {
        match (self.re.hi.m != 0.0, self.im.hi.m != 0.0) {
            (false, false) => None,
            (true, false) => Some(self.re.hi.e),
            (false, true) => Some(self.im.hi.e),
            (true, true) => Some(self.re.hi.e.max(self.im.hi.e)),
        }
    }

    fn add(self, rhs: Self) -> Self {
        Self {
            re: ScaledPairErr::sum_slice(&[self.re, rhs.re]),
            im: ScaledPairErr::sum_slice(&[self.im, rhs.im]),
        }
    }

    fn sub(self, rhs: Self) -> Self {
        Self {
            re: ScaledPairErr::sum_slice(&[self.re, rhs.re.neg()]),
            im: ScaledPairErr::sum_slice(&[self.im, rhs.im.neg()]),
        }
    }

    fn mul_real(self, s: ScaledPairErr) -> Self {
        Self {
            re: self.re.mul_exact(s),
            im: self.im.mul_exact(s),
        }
    }

    fn mul_imag(self, s: ScaledPairErr) -> Self {
        Self {
            re: self.im.mul_exact(s).neg(),
            im: self.re.mul_exact(s),
        }
    }

    fn div_real(self, den: ScaledPairErr) -> Self {
        Self {
            re: self.re.div_exact(den),
            im: self.im.div_exact(den),
        }
    }

    fn mul_c64(self, z: Complex64) -> Self {
        let zr = ScaledPairErr::from_f64(z.re);
        let zi = ScaledPairErr::from_f64(z.im);
        Self {
            re: ScaledPairErr::sum_slice(&[self.re.mul_exact(zr), self.im.mul_exact(zi).neg()]),
            im: ScaledPairErr::sum_slice(&[self.re.mul_exact(zi), self.im.mul_exact(zr)]),
        }
    }

    fn to_shifted_c64(self, shift: ScaledVal) -> Result<Complex64, HallCtError> {
        let re = if self.re.hi.m == 0.0 {
            0.0
        } else {
            self.re
                .mul_scaled(shift)
                .to_f64_checked(HallCtStage::Solver)?
        };
        let im = if self.im.hi.m == 0.0 {
            0.0
        } else {
            self.im
                .mul_scaled(shift)
                .to_f64_checked(HallCtStage::Solver)?
        };
        Ok(Complex64::new(re, im))
    }

    /// Exact cancellation-free transverse projection `u_perp = (k x (u x k)) / |k|^2`:
    /// `(u_perp)_a = ((k_j^2 + k_m^2) * u_a - k_a * (k_j * u_j + k_m * u_m)) / |k|^2`.
    fn transverse_project(
        u: [Self; 3],
        k_ex: [ScaledPairErr; 3],
        k_sq_ex: ScaledPairErr,
    ) -> [Self; 3] {
        let inv_k_sq = ScaledPairErr::from_f64(1.0).div_exact(k_sq_ex);
        let k2: [ScaledPairErr; 3] = array::from_fn(|a| k_ex[a].mul_exact(k_ex[a]));
        array::from_fn(|a| {
            let (j, m) = ((a + 1) % 3, (a + 2) % 3);
            let diag = ScaledPairErr::sum_slice(&[k2[j], k2[m]]);
            let off = u[j].mul_real(k_ex[j]).add(u[m].mul_real(k_ex[m]));
            u[a].mul_real(diag)
                .sub(off.mul_real(k_ex[a]))
                .mul_real(inv_k_sq)
        })
    }
}

/// Summary returned by [`CoupledSpectral::solve_div_poisson_modes`].
struct PoissonModesSummary {
    peak_p: Option<i32>,
    max_total_err: ScaledVal,
    max_rhs_e: Option<i32>,
    any_inconclusive: bool,
    active_axes: [bool; 3],
    any_total_refined: bool,
}

/// Reusable spectral workspace for Leray projection and coupled midpoint solves.
#[derive(Clone, Debug)]
pub(super) struct CoupledSpectral {
    extents: [usize; 3],
    phases: [Vec<Complex64>; 3],
    fourier: Fourier3,
    vel_spec: Vec<[Complex64; 3]>,
    mag_spec: Vec<[Complex64; 3]>,
    press_spec: Vec<[Complex64; 3]>,
    div_raw_scaled: Vec<[ScaledPairErr; 3]>,
    line_sum_ranges: Vec<[(usize, usize); 3]>,
    line_sum_terms: Vec<ScaledVal>,
    u_perp_scaled: Vec<[ScaledPairErr; 3]>,
    u_perp_extra_head: Vec<[u32; 3]>,
    u_perp_extra_nodes: Vec<(ScaledPairErr, u32)>,
    u_perp_has_extra: bool,
    line_diff_refined: Vec<[[LineDiffCache; 2]; 3]>,
    line_diff_terms: Vec<ScaledVal>,
    press_accum_scaled: Vec<ScaledPairErr>,
    press_mode_scaled: Vec<ScaledC64>,
    du_mode_scaled: Vec<[ScaledC64; 3]>,
    db_mode_scaled: Vec<[ScaledC64; 3]>,
    slab_long: [Vec<ScaledPairErr>; 3],
}

fn center_phases(n: usize) -> Result<Vec<Complex64>, HallCtError> {
    let mut phases = try_vec_filled(n, Complex64::ZERO)?;
    for (j, p) in phases.iter_mut().enumerate() {
        *p = if j == n - j {
            Complex64::I
        } else {
            let mode = if j <= n / 2 {
                j as f64
            } else {
                -((n - j) as f64)
            };
            let (sin, cos) = sin_cos_turns(mode / (2 * n) as f64);
            Complex64::new(cos, sin)
        };
    }
    Ok(phases)
}

/// Forward finite-difference Fourier symbol `exp(2 pi i j / n) - 1`.
///
/// Exact Gaussian integers for `j / n in {0, 1/4, 1/2, 3/4}` and exact real parts for
/// `j / n in {1/6, 1/3, 2/3, 5/6}`, avoiding half-angle `sin`/`cos` mismatch on quarter-waves.
fn forward_diff_symbol(j: usize, n: usize) -> Complex64 {
    if j == 0 {
        Complex64::ZERO
    } else if 2 * j == n {
        Complex64::new(-2.0, 0.0)
    } else if 4 * j == n {
        Complex64::new(-1.0, 1.0)
    } else if 4 * (n - j) == n {
        Complex64::new(-1.0, -1.0)
    } else {
        let mode = if j <= n / 2 {
            j as f64
        } else {
            -((n - j) as f64)
        };
        let (sh, ch) = sin_cos_turns(mode / (2 * n) as f64);
        let re = if 6 * j == n || 6 * (n - j) == n {
            -0.5
        } else if 3 * j == n || 3 * (n - j) == n {
            -1.5
        } else {
            -2.0 * sh * sh
        };
        let im = 2.0 * sh * ch;
        Complex64::new(re, im)
    }
}

/// Discrete 1D Laplacian eigenvalue `|exp(2 pi i j / n) - 1|^2 = 2 (1 - cos(2 pi j / n))`.
///
/// Exact integer values `{0, 1, 2, 3, 4}` for radices `{1, 2, 3, 4, 6}` eliminate quarter-wave
/// eigenvalue leakage in Poisson solves and curl reconstruction.
fn laplacian_s2(j: usize, n: usize) -> ScaledPairErr {
    if j == 0 {
        ScaledPairErr::ZERO
    } else if 2 * j == n {
        ScaledPairErr::from_f64(4.0)
    } else if 4 * j == n || 4 * (n - j) == n {
        ScaledPairErr::from_f64(2.0)
    } else if 6 * j == n || 6 * (n - j) == n {
        ScaledPairErr::from_f64(1.0)
    } else if 3 * j == n || 3 * (n - j) == n {
        ScaledPairErr::from_f64(3.0)
    } else {
        let mode = if j <= n / 2 {
            j as f64
        } else {
            -((n - j) as f64)
        };
        let (sh, _) = sin_cos_turns(mode / (2 * n) as f64);
        let s = ScaledPairErr::from_f64(2.0 * sh);
        s.mul_exact(s)
    }
}

impl CoupledSpectral {
    pub(super) fn new(extents: [usize; 3], sites: usize) -> Result<Self, HallCtError> {
        let [nx, ny, nz] = extents;
        Ok(Self {
            extents,
            phases: [center_phases(nx)?, center_phases(ny)?, center_phases(nz)?],
            fourier: Fourier3::new(extents)?,
            vel_spec: try_vec_filled(sites, [Complex64::ZERO; 3])?,
            mag_spec: try_vec_filled(sites, [Complex64::ZERO; 3])?,
            press_spec: try_vec_filled(sites, [Complex64::ZERO; 3])?,
            div_raw_scaled: try_vec_filled(sites, [ScaledPairErr::ZERO; 3])?,
            line_sum_ranges: try_vec_filled(sites, [(0, 0); 3])?,
            line_sum_terms: Vec::new(),
            u_perp_scaled: try_vec_filled(sites, [ScaledPairErr::ZERO; 3])?,
            u_perp_extra_head: try_vec_filled(sites, [u32::MAX; 3])?,
            u_perp_extra_nodes: Vec::new(),
            u_perp_has_extra: false,
            line_diff_refined: try_vec_filled(sites, [[LineDiffCache::default(); 2]; 3])?,
            line_diff_terms: Vec::new(),
            press_accum_scaled: try_vec_filled(sites, ScaledPairErr::ZERO)?,
            press_mode_scaled: try_vec_filled(sites, ScaledC64::ZERO)?,
            du_mode_scaled: try_vec_filled(sites, [ScaledC64::ZERO; 3])?,
            db_mode_scaled: try_vec_filled(sites, [ScaledC64::ZERO; 3])?,
            slab_long: [
                try_vec_filled(nx, ScaledPairErr::ZERO)?,
                try_vec_filled(ny, ScaledPairErr::ZERO)?,
                try_vec_filled(nz, ScaledPairErr::ZERO)?,
            ],
        })
    }

    #[inline]
    fn coordinates(&self, site: usize) -> [usize; 3] {
        let [nx, ny, _] = self.extents;
        let x = site % nx;
        let rem = site / nx;
        let y = rem % ny;
        let z = rem / ny;
        [x, y, z]
    }

    /// Project face velocity `velocity` onto the discrete `div(A u) = 0` subspace in place.
    ///
    /// Separates each component's exact 1D line mean along its own axis (invariant in `q[a] == 0`),
    /// computes `curl(tilde_u) = curl(u) - curl(line_mean)` from exact raw face values and line
    /// means via joint 4-pair `ScaledPairErr::dot_exact` (avoiding pre-compression loss),
    /// reconstructs `u_perp = (i k x omega_c) / |k|^2` in `ScaledC64`, and recombines with the
    /// directional line means in `ScaledPairErr`.
    pub(super) fn project_velocity_in_place(
        &mut self,
        model: &CoupledHallModel,
        velocity: &mut [[f64; 3]],
        budget: &mut HallCtBudget,
    ) -> Result<(), HallCtError> {
        let [nx, ny, nz] = self.extents;
        let spacing = model.spacing();
        let induction = model.induction();
        let area_ex = model.area_ex();
        let h_ex = spacing.map(ScaledPairErr::from_f64);
        let sites = velocity.len();
        let sites_u64 = sites as u64;

        // Pass 1: exact single-pass 1D directional line sums along each axis (stored undivided in
        // `div_raw_scaled` so cleared-denominator curl avoids pre-cancellation division error),
        // caching exact multi-scale expansions whenever a line sum overflows two words.
        let strides = [1, nx, nx * ny];
        let len_ex: [ScaledPairErr; 3] = self.extents.map(|n| ScaledPairErr::from_f64(n as f64));
        let mut has_tilde = [false; 3];
        self.line_sum_terms.clear();
        for axis in 0..3 {
            let len = self.extents[axis];
            if len <= 1 {
                continue;
            }
            budget.charge(sites_u64)?;
            let stride = strides[axis];
            let (outer_a, outer_b, stride_a, stride_b) = match axis {
                0 => (ny, nz, nx, nx * ny),
                1 => (nx, nz, 1, nx * ny),
                _ => (nx, ny, 1, nx),
            };
            for b in 0..outer_b {
                for a in 0..outer_a {
                    let line_idx = a + outer_a * b;
                    let base = a * stride_a + b * stride_b;
                    let first = velocity[base][axis];
                    let mut all_equal = true;
                    let mut sum = StackExactSum::new();
                    sum.add(first);
                    for k in 1..len {
                        let v = velocity[base + k * stride][axis];
                        if v != first {
                            all_equal = false;
                        }
                        sum.add(v);
                    }
                    if all_equal {
                        self.div_raw_scaled[line_idx][axis] =
                            ScaledPairErr::from_f64(if first == 0.0 { 0.0 } else { first })
                                .mul_exact(len_ex[axis]);
                        self.line_sum_ranges[line_idx][axis] = (0, 0);
                    } else {
                        has_tilde[axis] = true;
                        let (terms, n) = sum.exact_terms();
                        let summary = ScaledPairErr::sum_exact_vals(&terms[..n], ScaledVal::ZERO);
                        self.div_raw_scaled[line_idx][axis] = summary;
                        self.line_sum_ranges[line_idx][axis] = if summary.err.m != 0.0 && n > 0 {
                            let start = self.line_sum_terms.len();
                            self.line_sum_terms
                                .try_reserve(n)
                                .map_err(|_| HallCtError::Allocation)?;
                            self.line_sum_terms.extend_from_slice(&terms[..n]);
                            (start, n)
                        } else {
                            (0, 0)
                        };
                    }
                }
            }
        }
        if !has_tilde.into_iter().any(|x| x) {
            return Ok(());
        }

        // Pass 1b: detect any component that is constant across every transverse slab (a pure 1D
        // longitudinal mode `f(x_a)`). Keep its exact undivided line sum and multi-scale expansion
        // in `div_raw_scaled`/`line_sum_ranges` (without pre-rounding `velocity` to `f64`) so
        // potential projection and curl fallback combine the exact mean with transverse updates
        // before the final `binary64` conversion.
        let mut stripped_long = [false; 3];
        let mut stripped_sum = [ScaledPairErr::ZERO; 3];
        let mut stripped_sum_range = [(0usize, 0usize); 3];
        for axis in 0..3 {
            let len = self.extents[axis];
            if len <= 1 || len == sites || !has_tilde[axis] {
                continue;
            }
            budget.charge(sites_u64)?;
            let stride = strides[axis];
            let (outer_a, outer_b, stride_a, stride_b) = match axis {
                0 => (ny, nz, nx, nx * ny),
                1 => (nx, nz, 1, nx * ny),
                _ => (nx, ny, 1, nx),
            };
            let mut all_slabs_const = true;
            'check_slabs: for k in 0..len {
                let k_off = k * stride;
                let first = velocity[k_off][axis];
                for b in 0..outer_b {
                    let b_off = k_off + b * stride_b;
                    for a_i in 0..outer_a {
                        if velocity[b_off + a_i * stride_a][axis] != first {
                            all_slabs_const = false;
                            break 'check_slabs;
                        }
                    }
                }
            }
            if !all_slabs_const {
                continue;
            }
            // Every `axis`-line is identical, so line 0 already holds the exact line sum and range.
            stripped_long[axis] = true;
            stripped_sum[axis] = self.div_raw_scaled[0][axis];
            stripped_sum_range[axis] = self.line_sum_ranges[0][axis];
            has_tilde[axis] = false;
        }
        if !has_tilde.into_iter().any(|x| x) {
            for axis in 0..3 {
                if !stripped_long[axis] {
                    continue;
                }
                let (s_start, s_len) = stripped_sum_range[axis];
                let sum_terms = &self.line_sum_terms[s_start..s_start + s_len];
                let mean = eval_site_velocity(
                    ScaledPairErr::ZERO,
                    u32::MAX,
                    &[],
                    None,
                    stripped_sum[axis],
                    sum_terms,
                    len_ex[axis],
                )
                .to_f64_checked(HallCtStage::Solver)?;
                budget.charge(sites_u64)?;
                for row in velocity.iter_mut() {
                    row[axis] = mean;
                }
            }
            return Ok(());
        }

        // Pass 2: precompute exact neighboring line-mean differences once per line pair into
        // `du_mode_scaled` (`re` along `(axis+1)%3`, `im` along `(axis+2)%3`) so repeated sites
        // along a line never trigger quadratic rescans, then compute exact physical-space curl
        // `Omega(tilde_u)` and divergence `div(A u)` to select potential subtraction vs curl
        // reconstruction.
        let line_of = |site: usize, axis: usize| -> usize {
            let x = site % nx;
            let rem = site / nx;
            let y = rem % ny;
            let z = rem / ny;
            match axis {
                0 => y + ny * z,
                1 => x + nx * z,
                _ => x + nx * y,
            }
        };
        let extents = self.extents;
        let precompute_line_diffs = |velocity: &[[f64; 3]],
                                     div_raw_scaled: &[[ScaledPairErr; 3]],
                                     line_diff_refined: &mut [[[LineDiffCache; 2]; 3]],
                                     line_diff_terms: &mut Vec<ScaledVal>,
                                     budget: &mut HallCtBudget|
         -> Result<(), HallCtError> {
            line_diff_terms.clear();
            for axis in 0..3 {
                let len = extents[axis];
                if !has_tilde[axis] || len <= 1 {
                    continue;
                }
                let (j, m) = ((axis + 1) % 3, (axis + 2) % 3);
                if extents[j] <= 1 && extents[m] <= 1 {
                    continue;
                }
                let (outer_a, outer_b, stride_a, stride_b) = match axis {
                    0 => (ny, nz, nx, nx * ny),
                    1 => (nx, nz, 1, nx * ny),
                    _ => (nx, ny, 1, nx),
                };
                budget.charge((outer_a * outer_b) as u64)?;
                for b in 0..outer_b {
                    for a_i in 0..outer_a {
                        let lp = a_i + outer_a * b;
                        let base = a_i * stride_a + b * stride_b;
                        let minus = induction.minus(base);
                        let diff_j = if extents[j] > 1 {
                            let ln = line_of(minus[j], axis);
                            line_sum_diff_refined(
                                velocity,
                                extents,
                                strides,
                                axis,
                                lp,
                                ln,
                                div_raw_scaled[lp][axis],
                                div_raw_scaled[ln][axis],
                                line_diff_terms,
                                budget,
                            )?
                        } else {
                            LineDiffCache::default()
                        };
                        let diff_m = if extents[m] > 1 {
                            let ln = line_of(minus[m], axis);
                            line_sum_diff_refined(
                                velocity,
                                extents,
                                strides,
                                axis,
                                lp,
                                ln,
                                div_raw_scaled[lp][axis],
                                div_raw_scaled[ln][axis],
                                line_diff_terms,
                                budget,
                            )?
                        } else {
                            LineDiffCache::default()
                        };
                        line_diff_refined[lp][axis] = [diff_j, diff_m];
                    }
                }
            }
            Ok(())
        };
        precompute_line_diffs(
            velocity,
            &self.div_raw_scaled,
            &mut self.line_diff_refined,
            &mut self.line_diff_terms,
            budget,
        )?;
        budget.charge(sites_u64)?;
        let curl_len_ex: [ScaledPairErr; 3] = array::from_fn(|a| {
            let (j, m) = ((a + 1) % 3, (a + 2) % 3);
            ScaledPairErr::from_f64(spacing[j].max(spacing[m]))
        });
        let mut peak_w: [Option<i32>; 3] = [None; 3];
        let mut peak_curl_vel: Option<i32> = None;
        let mut div_axis_active = [false; 3];
        let mut orig_div_max = ScaledVal::ZERO;
        let v_ex = model.v_ex();
        for (site, slot) in self.db_mode_scaled.iter_mut().enumerate() {
            let minus = induction.minus(site);
            let plus = induction.plus(site);
            let mut div_pairs = [(ScaledPairErr::ZERO, ScaledPairErr::ZERO); 3];
            for a in 0..3 {
                let p = plus[a];
                if p != site && !stripped_long[a] {
                    let diff = ScaledPairErr::sum_slice(&[
                        ScaledPairErr::from_f64(velocity[p][a]),
                        ScaledPairErr::from_f64(velocity[site][a]).neg(),
                    ]);
                    if diff.hi.m != 0.0 {
                        div_axis_active[a] = true;
                    }
                    div_pairs[a] = (area_ex[a], diff);
                }
            }
            let div_s = ScaledPairErr::dot_exact(&div_pairs);
            if div_s.hi.m != 0.0 {
                update_max_err(&mut orig_div_max, div_s.abs_up());
            }
            for a in 0..3 {
                let (j, m) = ((a + 1) % 3, (a + 2) % 3);
                let hm_lj = h_ex[m].mul_exact(len_ex[j]);
                let hj_lm = h_ex[j].mul_exact(len_ex[m]);
                let hm_lm_lj = hm_lj.mul_exact(len_ex[m]);
                let hj_lm_lj = hj_lm.mul_exact(len_ex[j]);
                let den_mj = len_ex[m].mul_exact(len_ex[j]);
                let (um_pos, um_neg, sm_pos, sm_neg, cache_m) = if !has_tilde[m] || minus[j] == site
                {
                    (
                        ScaledPairErr::ZERO,
                        ScaledPairErr::ZERO,
                        ScaledPairErr::ZERO,
                        ScaledPairErr::ZERO,
                        LineDiffCache::default(),
                    )
                } else {
                    let lp = line_of(site, m);
                    let cm = self.line_diff_refined[lp][m][1];
                    let (sm_p, sm_n) = match cm.summary {
                        Some(dm) => (dm, ScaledPairErr::ZERO),
                        None => (
                            self.div_raw_scaled[lp][m],
                            self.div_raw_scaled[line_of(minus[j], m)][m],
                        ),
                    };
                    (
                        ScaledPairErr::from_f64(velocity[site][m]),
                        ScaledPairErr::from_f64(velocity[minus[j]][m]),
                        sm_p,
                        sm_n,
                        cm,
                    )
                };
                let (uj_pos, uj_neg, sj_pos, sj_neg, cache_j) = if !has_tilde[j] || minus[m] == site
                {
                    (
                        ScaledPairErr::ZERO,
                        ScaledPairErr::ZERO,
                        ScaledPairErr::ZERO,
                        ScaledPairErr::ZERO,
                        LineDiffCache::default(),
                    )
                } else {
                    let lp = line_of(site, j);
                    let cj = self.line_diff_refined[lp][j][0];
                    let (sj_p, sj_n) = match cj.summary {
                        Some(dj) => (dj, ScaledPairErr::ZERO),
                        None => (
                            self.div_raw_scaled[lp][j],
                            self.div_raw_scaled[line_of(minus[m], j)][j],
                        ),
                    };
                    (
                        ScaledPairErr::from_f64(velocity[site][j]),
                        ScaledPairErr::from_f64(velocity[minus[m]][j]),
                        sj_p,
                        sj_n,
                        cj,
                    )
                };
                let mut omega_num = dot_exact_12(&[
                    (hm_lm_lj, um_pos),
                    (hm_lm_lj.neg(), um_neg),
                    (hj_lm_lj.neg(), uj_pos),
                    (hj_lm_lj, uj_neg),
                    (hm_lj.neg(), sm_pos),
                    (hm_lj, sm_neg),
                    (hj_lm, sj_pos),
                    (hj_lm.neg(), sj_neg),
                    (ScaledPairErr::ZERO, ScaledPairErr::ZERO),
                    (ScaledPairErr::ZERO, ScaledPairErr::ZERO),
                    (ScaledPairErr::ZERO, ScaledPairErr::ZERO),
                    (ScaledPairErr::ZERO, ScaledPairErr::ZERO),
                ]);
                if (cache_m.terms_len > 0 || cache_j.terms_len > 0)
                    && needs_err_refinement(omega_num)
                {
                    let sm_terms = &self.line_diff_terms
                        [cache_m.terms_start..cache_m.terms_start + cache_m.terms_len];
                    let sj_terms = &self.line_diff_terms
                        [cache_j.terms_start..cache_j.terms_start + cache_j.terms_len];
                    omega_num = curl_num_from_cached(
                        velocity,
                        None,
                        extents,
                        h_ex,
                        has_tilde,
                        site,
                        minus,
                        a,
                        sm_terms,
                        (sm_pos, sm_neg),
                        sj_terms,
                        (sj_pos, sj_neg),
                        budget,
                    )?;
                }
                let omega = if omega_num.hi.m == 0.0 && omega_num.err.m == 0.0 {
                    ScaledPairErr::ZERO
                } else {
                    omega_num.div_exact(den_mj)
                };
                if omega.hi.m != 0.0 {
                    peak_w[a] = Some(peak_w[a].map_or(omega.hi.e, |p| p.max(omega.hi.e)));
                    let vel_e = omega.div_exact(curl_len_ex[a]).hi.e;
                    peak_curl_vel = Some(peak_curl_vel.map_or(vel_e, |p| p.max(vel_e)));
                }
                slot[a].re = omega;
            }
        }
        let mut h_max_div = 0.0_f64;
        for (a, &ha) in spacing.iter().enumerate() {
            if div_axis_active[a] {
                h_max_div = h_max_div.max(ha);
            }
        }
        let peak_div_vel = if orig_div_max.m == 0.0 || h_max_div == 0.0 {
            None
        } else {
            Some(
                ScaledPairErr::from_scaled(orig_div_max)
                    .mul_exact(ScaledPairErr::from_f64(h_max_div).div_exact(v_ex))
                    .hi
                    .e,
            )
        };
        let Some(div_e) = peak_div_vel else {
            for axis in 0..3 {
                if !stripped_long[axis] {
                    continue;
                }
                let (s_start, s_len) = stripped_sum_range[axis];
                let sum_terms = &self.line_sum_terms[s_start..s_start + s_len];
                let mean = eval_site_velocity(
                    ScaledPairErr::ZERO,
                    u32::MAX,
                    &[],
                    None,
                    stripped_sum[axis],
                    sum_terms,
                    len_ex[axis],
                )
                .to_f64_checked(HallCtStage::Solver)?;
                budget.charge(sites_u64)?;
                for row in velocity.iter_mut() {
                    row[axis] = mean;
                }
            }
            return Ok(());
        };
        let w_active = peak_w.map(|p| p.is_some());
        if !w_active.into_iter().any(|x| x) {
            // Fluctuating part is purely curl-free: restore exact directional line means directly.
            budget.charge(sites_u64)?;
            for (site, row) in velocity.iter_mut().enumerate() {
                let x = site % nx;
                let rem = site / nx;
                let y = rem % ny;
                let z = rem / ny;
                let lines = [y + ny * z, x + nx * z, x + nx * y];
                for a in 0..3 {
                    if has_tilde[a] || stripped_long[a] {
                        let line_idx = lines[a];
                        let (sum_start, sum_len) = self.line_sum_ranges[line_idx][a];
                        let sum_terms = &self.line_sum_terms[sum_start..sum_start + sum_len];
                        row[a] = eval_site_velocity(
                            ScaledPairErr::ZERO,
                            u32::MAX,
                            &[],
                            None,
                            self.div_raw_scaled[line_idx][a],
                            sum_terms,
                            len_ex[a],
                        )
                        .to_f64_checked(HallCtStage::Solver)?;
                    }
                }
            }
            return Ok(());
        }

        // When longitudinal velocity scale < solenoidal curl velocity scale, try potential
        // subtraction first (staging the candidate in `press_spec`), falling back to curl
        // reconstruction if divergence reduction falls short or an anisotropic mode drops.
        let mut pot_candidate: Option<ScaledVal> = None;
        if let Some(curl_e) = peak_curl_vel
            && div_e < curl_e
        {
            if let Some((pot_div, accepted)) = self.try_potential_projection(
                model,
                velocity,
                has_tilde,
                stripped_long,
                stripped_sum,
                stripped_sum_range,
                orig_div_max,
                budget,
            )? {
                if accepted {
                    budget.charge(sites_u64)?;
                    for (row, spec) in velocity.iter_mut().zip(self.press_spec.iter()) {
                        for a in 0..3 {
                            row[a] = spec[a].re;
                        }
                    }
                    return Ok(());
                }
                pot_candidate = Some(pot_div);
            }

            // Potential subtraction left significant divergence: recompute exact directional line
            // sums (`div_raw_scaled`) and cleared-denominator physical-space curl (`db_mode_scaled`)
            // from the untouched `velocity` before falling through to exact curl reconstruction.
            self.line_sum_terms.clear();
            for axis in 0..3 {
                let len = self.extents[axis];
                if len <= 1 {
                    continue;
                }
                budget.charge(sites_u64)?;
                let stride = strides[axis];
                let (outer_a, outer_b, stride_a, stride_b) = match axis {
                    0 => (ny, nz, nx, nx * ny),
                    1 => (nx, nz, 1, nx * ny),
                    _ => (nx, ny, 1, nx),
                };
                for b in 0..outer_b {
                    for a_i in 0..outer_a {
                        let line_idx = a_i + outer_a * b;
                        let base = a_i * stride_a + b * stride_b;
                        let first = velocity[base][axis];
                        let mut all_equal = true;
                        let mut sum = StackExactSum::new();
                        sum.add(first);
                        for k in 1..len {
                            let v = velocity[base + k * stride][axis];
                            if v != first {
                                all_equal = false;
                            }
                            sum.add(v);
                        }
                        if all_equal {
                            self.div_raw_scaled[line_idx][axis] =
                                ScaledPairErr::from_f64(if first == 0.0 { 0.0 } else { first })
                                    .mul_exact(len_ex[axis]);
                            self.line_sum_ranges[line_idx][axis] = (0, 0);
                        } else {
                            let (terms, n) = sum.exact_terms();
                            let summary =
                                ScaledPairErr::sum_exact_vals(&terms[..n], ScaledVal::ZERO);
                            self.div_raw_scaled[line_idx][axis] = summary;
                            self.line_sum_ranges[line_idx][axis] = if summary.err.m != 0.0 && n > 0
                            {
                                let start = self.line_sum_terms.len();
                                self.line_sum_terms
                                    .try_reserve(n)
                                    .map_err(|_| HallCtError::Allocation)?;
                                self.line_sum_terms.extend_from_slice(&terms[..n]);
                                (start, n)
                            } else {
                                (0, 0)
                            };
                        }
                    }
                }
            }
            for axis in 0..3 {
                if stripped_long[axis] {
                    stripped_sum[axis] = self.div_raw_scaled[0][axis];
                    stripped_sum_range[axis] = self.line_sum_ranges[0][axis];
                }
            }
            precompute_line_diffs(
                velocity,
                &self.div_raw_scaled,
                &mut self.line_diff_refined,
                &mut self.line_diff_terms,
                budget,
            )?;
            budget.charge(sites_u64)?;
            peak_w = [None; 3];
            for (site, slot) in self.db_mode_scaled.iter_mut().enumerate() {
                let minus = induction.minus(site);
                for a in 0..3 {
                    let (j, m) = ((a + 1) % 3, (a + 2) % 3);
                    let hm_lj = h_ex[m].mul_exact(len_ex[j]);
                    let hj_lm = h_ex[j].mul_exact(len_ex[m]);
                    let hm_lm_lj = hm_lj.mul_exact(len_ex[m]);
                    let hj_lm_lj = hj_lm.mul_exact(len_ex[j]);
                    let den_mj = len_ex[m].mul_exact(len_ex[j]);
                    let (um_pos, um_neg, sm_pos, sm_neg, cache_m) =
                        if !has_tilde[m] || minus[j] == site {
                            (
                                ScaledPairErr::ZERO,
                                ScaledPairErr::ZERO,
                                ScaledPairErr::ZERO,
                                ScaledPairErr::ZERO,
                                LineDiffCache::default(),
                            )
                        } else {
                            let lp = line_of(site, m);
                            let cm = self.line_diff_refined[lp][m][1];
                            let (sm_p, sm_n) = match cm.summary {
                                Some(dm) => (dm, ScaledPairErr::ZERO),
                                None => (
                                    self.div_raw_scaled[lp][m],
                                    self.div_raw_scaled[line_of(minus[j], m)][m],
                                ),
                            };
                            (
                                ScaledPairErr::from_f64(velocity[site][m]),
                                ScaledPairErr::from_f64(velocity[minus[j]][m]),
                                sm_p,
                                sm_n,
                                cm,
                            )
                        };
                    let (uj_pos, uj_neg, sj_pos, sj_neg, cache_j) =
                        if !has_tilde[j] || minus[m] == site {
                            (
                                ScaledPairErr::ZERO,
                                ScaledPairErr::ZERO,
                                ScaledPairErr::ZERO,
                                ScaledPairErr::ZERO,
                                LineDiffCache::default(),
                            )
                        } else {
                            let lp = line_of(site, j);
                            let cj = self.line_diff_refined[lp][j][0];
                            let (sj_p, sj_n) = match cj.summary {
                                Some(dj) => (dj, ScaledPairErr::ZERO),
                                None => (
                                    self.div_raw_scaled[lp][j],
                                    self.div_raw_scaled[line_of(minus[m], j)][j],
                                ),
                            };
                            (
                                ScaledPairErr::from_f64(velocity[site][j]),
                                ScaledPairErr::from_f64(velocity[minus[m]][j]),
                                sj_p,
                                sj_n,
                                cj,
                            )
                        };
                    let mut omega_num = dot_exact_12(&[
                        (hm_lm_lj, um_pos),
                        (hm_lm_lj.neg(), um_neg),
                        (hj_lm_lj.neg(), uj_pos),
                        (hj_lm_lj, uj_neg),
                        (hm_lj.neg(), sm_pos),
                        (hm_lj, sm_neg),
                        (hj_lm, sj_pos),
                        (hj_lm.neg(), sj_neg),
                        (ScaledPairErr::ZERO, ScaledPairErr::ZERO),
                        (ScaledPairErr::ZERO, ScaledPairErr::ZERO),
                        (ScaledPairErr::ZERO, ScaledPairErr::ZERO),
                        (ScaledPairErr::ZERO, ScaledPairErr::ZERO),
                    ]);
                    if (cache_m.terms_len > 0 || cache_j.terms_len > 0)
                        && needs_err_refinement(omega_num)
                    {
                        let sm_terms = &self.line_diff_terms
                            [cache_m.terms_start..cache_m.terms_start + cache_m.terms_len];
                        let sj_terms = &self.line_diff_terms
                            [cache_j.terms_start..cache_j.terms_start + cache_j.terms_len];
                        omega_num = curl_num_from_cached(
                            velocity,
                            None,
                            extents,
                            h_ex,
                            has_tilde,
                            site,
                            minus,
                            a,
                            sm_terms,
                            (sm_pos, sm_neg),
                            sj_terms,
                            (sj_pos, sj_neg),
                            budget,
                        )?;
                    }
                    let omega = if omega_num.hi.m == 0.0 && omega_num.err.m == 0.0 {
                        ScaledPairErr::ZERO
                    } else {
                        omega_num.div_exact(den_mj)
                    };
                    if omega.hi.m != 0.0 {
                        peak_w[a] = Some(peak_w[a].map_or(omega.hi.e, |p| p.max(omega.hi.e)));
                    }
                    slot[a].re = omega;
                }
            }
        }

        // Passes 4-6 with bounded physical-space curl residual refinement: keep the fluctuating
        // solenoidal field `u_perp` in `u_perp_scaled` (plus exact overflow layers when needed)
        // separate from directional line sums so multi-scale `line_mean + u_perp` sums never drop
        // low-scale terms into spurious curl residuals or lost components before final combination.
        let sites_ex = ScaledPairErr::from_f64(sites as f64);
        let h2_ex: [ScaledPairErr; 3] = array::from_fn(|a| h_ex[a].mul_exact(h_ex[a]));
        let area2_ex: [ScaledPairErr; 3] = array::from_fn(|a| area_ex[a].mul_exact(area_ex[a]));
        self.u_perp_extra_nodes.clear();
        self.u_perp_has_extra = false;
        let mut cur_peak_w = peak_w;
        let mut prev_peak_w: [Option<i32>; 3] = [None; 3];
        for refine in 0..24 {
            if refine > 0 {
                budget.charge(sites_u64)?;
                cur_peak_w = [None; 3];
                for (site, slot) in self.db_mode_scaled.iter_mut().enumerate() {
                    let minus = induction.minus(site);
                    for a in 0..3 {
                        let (j, m) = ((a + 1) % 3, (a + 2) % 3);
                        let hm_lj = h_ex[m].mul_exact(len_ex[j]);
                        let hj_lm = h_ex[j].mul_exact(len_ex[m]);
                        let hm_lm_lj = hm_lj.mul_exact(len_ex[m]);
                        let hj_lm_lj = hj_lm.mul_exact(len_ex[j]);
                        let den_mj = len_ex[m].mul_exact(len_ex[j]);
                        let (um_pos, um_neg, sm_pos, sm_neg, cache_m) =
                            if !has_tilde[m] || minus[j] == site {
                                (
                                    ScaledPairErr::ZERO,
                                    ScaledPairErr::ZERO,
                                    ScaledPairErr::ZERO,
                                    ScaledPairErr::ZERO,
                                    LineDiffCache::default(),
                                )
                            } else {
                                let lp = line_of(site, m);
                                let cm = self.line_diff_refined[lp][m][1];
                                let (sm_p, sm_n) = match cm.summary {
                                    Some(dm) => (dm, ScaledPairErr::ZERO),
                                    None => (
                                        self.div_raw_scaled[lp][m],
                                        self.div_raw_scaled[line_of(minus[j], m)][m],
                                    ),
                                };
                                (
                                    ScaledPairErr::from_f64(velocity[site][m]),
                                    ScaledPairErr::from_f64(velocity[minus[j]][m]),
                                    sm_p,
                                    sm_n,
                                    cm,
                                )
                            };
                        let (pm_pos, pm_neg) = if self.extents[m] <= 1 || minus[j] == site {
                            (ScaledPairErr::ZERO, ScaledPairErr::ZERO)
                        } else {
                            (self.u_perp_scaled[site][m], self.u_perp_scaled[minus[j]][m])
                        };
                        let (uj_pos, uj_neg, sj_pos, sj_neg, cache_j) =
                            if !has_tilde[j] || minus[m] == site {
                                (
                                    ScaledPairErr::ZERO,
                                    ScaledPairErr::ZERO,
                                    ScaledPairErr::ZERO,
                                    ScaledPairErr::ZERO,
                                    LineDiffCache::default(),
                                )
                            } else {
                                let lp = line_of(site, j);
                                let cj = self.line_diff_refined[lp][j][0];
                                let (sj_p, sj_n) = match cj.summary {
                                    Some(dj) => (dj, ScaledPairErr::ZERO),
                                    None => (
                                        self.div_raw_scaled[lp][j],
                                        self.div_raw_scaled[line_of(minus[m], j)][j],
                                    ),
                                };
                                (
                                    ScaledPairErr::from_f64(velocity[site][j]),
                                    ScaledPairErr::from_f64(velocity[minus[m]][j]),
                                    sj_p,
                                    sj_n,
                                    cj,
                                )
                            };
                        let (pj_pos, pj_neg) = if self.extents[j] <= 1 || minus[m] == site {
                            (ScaledPairErr::ZERO, ScaledPairErr::ZERO)
                        } else {
                            (self.u_perp_scaled[site][j], self.u_perp_scaled[minus[m]][j])
                        };
                        let any_perp_extra = self.u_perp_has_extra
                            && ((self.extents[m] > 1
                                && minus[j] != site
                                && (self.u_perp_extra_head[site][m] != u32::MAX
                                    || self.u_perp_extra_head[minus[j]][m] != u32::MAX))
                                || (self.extents[j] > 1
                                    && minus[m] != site
                                    && (self.u_perp_extra_head[site][j] != u32::MAX
                                        || self.u_perp_extra_head[minus[m]][j] != u32::MAX)));
                        let dw_num = if any_perp_extra {
                            let sm_terms = &self.line_diff_terms
                                [cache_m.terms_start..cache_m.terms_start + cache_m.terms_len];
                            let sj_terms = &self.line_diff_terms
                                [cache_j.terms_start..cache_j.terms_start + cache_j.terms_len];
                            curl_num_from_cached(
                                velocity,
                                Some(PerpLayers {
                                    base: &self.u_perp_scaled,
                                    heads: &self.u_perp_extra_head,
                                    nodes: &self.u_perp_extra_nodes,
                                }),
                                extents,
                                h_ex,
                                has_tilde,
                                site,
                                minus,
                                a,
                                sm_terms,
                                (sm_pos, sm_neg),
                                sj_terms,
                                (sj_pos, sj_neg),
                                budget,
                            )?
                        } else {
                            let fast = dot_exact_12(&[
                                (hm_lm_lj, um_pos),
                                (hm_lm_lj.neg(), um_neg),
                                (hj_lm_lj.neg(), uj_pos),
                                (hj_lm_lj, uj_neg),
                                (hm_lj.neg(), sm_pos),
                                (hm_lj, sm_neg),
                                (hj_lm, sj_pos),
                                (hj_lm.neg(), sj_neg),
                                (hm_lm_lj.neg(), pm_pos),
                                (hm_lm_lj, pm_neg),
                                (hj_lm_lj, pj_pos),
                                (hj_lm_lj.neg(), pj_neg),
                            ]);
                            if (cache_m.terms_len > 0 || cache_j.terms_len > 0)
                                && needs_err_refinement(fast)
                            {
                                let sm_terms = &self.line_diff_terms
                                    [cache_m.terms_start..cache_m.terms_start + cache_m.terms_len];
                                let sj_terms = &self.line_diff_terms
                                    [cache_j.terms_start..cache_j.terms_start + cache_j.terms_len];
                                curl_num_from_cached(
                                    velocity,
                                    Some(PerpLayers {
                                        base: &self.u_perp_scaled,
                                        heads: &self.u_perp_extra_head,
                                        nodes: &self.u_perp_extra_nodes,
                                    }),
                                    extents,
                                    h_ex,
                                    has_tilde,
                                    site,
                                    minus,
                                    a,
                                    sm_terms,
                                    (sm_pos, sm_neg),
                                    sj_terms,
                                    (sj_pos, sj_neg),
                                    budget,
                                )?
                            } else {
                                fast
                            }
                        };
                        let dw = if dw_num.hi.m == 0.0 && dw_num.err.m == 0.0 {
                            ScaledPairErr::ZERO
                        } else {
                            dw_num.div_exact(den_mj)
                        };
                        if dw.hi.m != 0.0 {
                            cur_peak_w[a] = Some(cur_peak_w[a].map_or(dw.hi.e, |p| p.max(dw.hi.e)));
                        }
                        slot[a].re = dw;
                    }
                }
                for a in 0..3 {
                    if let (Some(cur), Some(prev)) = (cur_peak_w[a], prev_peak_w[a])
                        && cur >= prev - 16
                    {
                        cur_peak_w[a] = None;
                    }
                }
                if !cur_peak_w.into_iter().any(|p| p.is_some()) {
                    break;
                }
            }
            prev_peak_w = cur_peak_w;

            let cur_w_active = cur_peak_w.map(|p| p.is_some());
            let shifts_in = cur_peak_w.map(|p| ScaledVal::new(1.0, -p.unwrap_or(0)));
            let restore_w_shift =
                cur_peak_w.map(|p| ScaledPairErr::from_scaled(ScaledVal::new(1.0, p.unwrap_or(0))));
            budget.charge(sites_u64)?;
            let mut peak_w_rem: [Option<i32>; 3] = [None; 3];
            for (spec, omega) in self.vel_spec.iter_mut().zip(self.db_mode_scaled.iter_mut()) {
                for a in 0..3 {
                    let w_ex = omega[a].re;
                    let (val, w_rem) = if !cur_w_active[a] || w_ex.hi.m == 0.0 {
                        (0.0, ScaledPairErr::ZERO)
                    } else {
                        let v = w_ex
                            .mul_scaled(shifts_in[a])
                            .to_f64_checked(HallCtStage::Solver)?;
                        let v_restored = ScaledPairErr::from_f64(v).mul_exact(restore_w_shift[a]);
                        let rem = ScaledPairErr::sum_slice(&[w_ex, v_restored.neg()]);
                        (v, rem)
                    };
                    spec[a] = Complex64::from(val);
                    if w_rem.hi.m != 0.0 {
                        peak_w_rem[a] =
                            Some(peak_w_rem[a].map_or(w_rem.hi.e, |p| p.max(w_rem.hi.e)));
                    }
                    omega[a].im = w_rem;
                }
            }
            self.fourier.transform(
                Direction::Forward,
                &mut self.vel_spec,
                cur_w_active,
                Some(&mut *budget),
            )?;

            let w_rem_active = peak_w_rem.map(|p| p.is_some());
            if w_rem_active.into_iter().any(|x| x) {
                let rem_shifts_in = peak_w_rem.map(|p| ScaledVal::new(1.0, -p.unwrap_or(0)));
                budget.charge(sites_u64)?;
                for (spec, omega) in self.mag_spec.iter_mut().zip(self.db_mode_scaled.iter()) {
                    for a in 0..3 {
                        let val = if !w_rem_active[a] || omega[a].im.hi.m == 0.0 {
                            0.0
                        } else {
                            omega[a]
                                .im
                                .mul_scaled(rem_shifts_in[a])
                                .to_f64_checked(HallCtStage::Solver)?
                        };
                        spec[a] = Complex64::from(val);
                    }
                }
                self.fourier.transform(
                    Direction::Forward,
                    &mut self.mag_spec,
                    w_rem_active,
                    Some(&mut *budget),
                )?;
            }

            budget.charge(sites_u64)?;
            let restore_w_ex: [ScaledPairErr; 3] = array::from_fn(|a| {
                ScaledPairErr::from_scaled(ScaledVal::new(1.0, cur_peak_w[a].unwrap_or(0)))
            });
            let restore_w_rem_ex: [ScaledPairErr; 3] = array::from_fn(|a| {
                ScaledPairErr::from_scaled(ScaledVal::new(1.0, peak_w_rem[a].unwrap_or(0)))
            });
            let has_w_rem = w_rem_active.into_iter().any(|x| x);
            let mut out_peak: [Option<i32>; 3] = [None; 3];
            self.du_mode_scaled[0] = [ScaledC64::ZERO; 3];
            self.db_mode_scaled[0] = [ScaledC64::ZERO; 3];
            for i in 1..sites {
                let q = self.coordinates(i);
                // Reconstruct `u_perp` directly from the full-step forward difference symbol
                // `d_p[a] = exp(2 pi i q_a / n_a) - 1` and exact `V^2 |k|^2 = sum_a A_a^2 s_a^2`:
                // `u_perp_a = h_a (h_m^2 d_p[j] omega_m - h_j^2 d_p[m] omega_j) / (V^2 |k|^2)`.
                // This avoids half-angle `sin`/`cos` mismatch on quarter-wave modes and satisfies
                // `div(A u_perp) = 0` algebraically for any complex `d_p`.
                let dp: [Complex64; 3] =
                    array::from_fn(|a| forward_diff_symbol(q[a], self.extents[a]));
                let k_sq_v2 = ScaledPairErr::sum_slice(&array::from_fn::<_, 3, _>(|a| {
                    area2_ex[a].mul_exact(laplacian_s2(q[a], self.extents[a]))
                }));
                let mut omega_raw = [ScaledC64::ZERO; 3];
                let mut omega_rem_raw = [ScaledC64::ZERO; 3];
                for a in 0..3 {
                    let (j, m) = ((a + 1) % 3, (a + 2) % 3);
                    if q[j] == 0 && q[m] == 0 {
                        continue;
                    }
                    if cur_w_active[a] {
                        omega_raw[a] =
                            ScaledC64::from_c64(self.vel_spec[i][a])?.mul_real(restore_w_ex[a]);
                    }
                    if w_rem_active[a] {
                        omega_rem_raw[a] =
                            ScaledC64::from_c64(self.mag_spec[i][a])?.mul_real(restore_w_rem_ex[a]);
                    }
                }
                for a in 0..3 {
                    if q[a] == 0 {
                        self.du_mode_scaled[i][a] = ScaledC64::ZERO;
                        self.db_mode_scaled[i][a] = ScaledC64::ZERO;
                        continue;
                    }
                    let (j, m) = ((a + 1) % 3, (a + 2) % 3);
                    let w_m = h_ex[a].mul_exact(h2_ex[m]);
                    let w_j = h_ex[a].mul_exact(h2_ex[j]);
                    let cross_a = omega_raw[m]
                        .mul_c64(dp[j])
                        .mul_real(w_m)
                        .sub(omega_raw[j].mul_c64(dp[m]).mul_real(w_j));
                    let mode = cross_a.div_real(k_sq_v2);
                    if let Some(e) = mode.peak_exp() {
                        out_peak[a] = Some(out_peak[a].map_or(e, |p| p.max(e)));
                    }
                    self.du_mode_scaled[i][a] = mode;

                    self.db_mode_scaled[i][a] = if has_w_rem {
                        let cross_rem = omega_rem_raw[m]
                            .mul_c64(dp[j])
                            .mul_real(w_m)
                            .sub(omega_rem_raw[j].mul_c64(dp[m]).mul_real(w_j));
                        cross_rem.div_real(k_sq_v2)
                    } else {
                        ScaledC64::ZERO
                    };
                }
            }

            budget.charge(sites_u64)?;
            let out_active = out_peak.map(|p| p.is_some());
            let out_in = out_peak.map(|p| ScaledVal::new(1.0, -p.unwrap_or(0)));
            let restore_out =
                out_peak.map(|p| ScaledPairErr::from_scaled(ScaledVal::new(1.0, p.unwrap_or(0))));
            let mut out_rem_peak: [Option<i32>; 3] = [None; 3];
            for ((spec, mode), rem_slot) in self
                .vel_spec
                .iter_mut()
                .zip(self.du_mode_scaled.iter())
                .zip(self.db_mode_scaled.iter_mut())
            {
                for a in 0..3 {
                    let c_hi = mode[a].to_shifted_c64(out_in[a])?;
                    spec[a] = c_hi;
                    let hi_restored = ScaledC64::from_c64(c_hi)?.mul_real(restore_out[a]);
                    let tail = mode[a].sub(hi_restored);
                    let combined_rem = rem_slot[a].add(tail);
                    if let Some(e) = combined_rem.peak_exp() {
                        out_rem_peak[a] = Some(out_rem_peak[a].map_or(e, |p| p.max(e)));
                    }
                    rem_slot[a] = combined_rem;
                }
            }
            self.fourier.transform(
                Direction::Inverse,
                &mut self.vel_spec,
                out_active,
                Some(&mut *budget),
            )?;

            let out_rem_active = out_rem_peak.map(|p| p.is_some());
            if out_rem_active.into_iter().any(|x| x) {
                let out_rem_in = out_rem_peak.map(|p| ScaledVal::new(1.0, -p.unwrap_or(0)));
                budget.charge(sites_u64)?;
                for (spec, mode) in self.mag_spec.iter_mut().zip(self.db_mode_scaled.iter()) {
                    for a in 0..3 {
                        spec[a] = if out_rem_active[a] {
                            mode[a].to_shifted_c64(out_rem_in[a])?
                        } else {
                            Complex64::ZERO
                        };
                    }
                }
                self.fourier.transform(
                    Direction::Inverse,
                    &mut self.mag_spec,
                    out_rem_active,
                    Some(&mut *budget),
                )?;
            }

            budget.charge(sites_u64)?;
            let post_shift = out_peak.map(|p| ScaledVal::new(1.0, p.unwrap_or(0)));
            let post_rem_shift = out_rem_peak.map(|p| ScaledVal::new(1.0, p.unwrap_or(0)));
            if refine == 0 {
                for (((spec, rem_spec), perp_slot), head_slot) in self
                    .vel_spec
                    .iter()
                    .zip(self.mag_spec.iter())
                    .zip(self.u_perp_scaled.iter_mut())
                    .zip(self.u_perp_extra_head.iter_mut())
                {
                    *head_slot = [u32::MAX; 3];
                    for a in 0..3 {
                        perp_slot[a] = if !out_active[a] && !out_rem_active[a] {
                            ScaledPairErr::ZERO
                        } else {
                            let re = check_finite(spec[a].re, HallCtStage::Solver)?;
                            let ac = if re == 0.0 || out_peak[a].is_none() {
                                ScaledPairErr::ZERO
                            } else {
                                ScaledPairErr::from_f64(re)
                                    .mul_scaled(post_shift[a])
                                    .div_exact(sites_ex)
                            };
                            let ac_rem = if !out_rem_active[a] {
                                ScaledPairErr::ZERO
                            } else {
                                let re_rem = check_finite(rem_spec[a].re, HallCtStage::Solver)?;
                                if re_rem == 0.0 {
                                    ScaledPairErr::ZERO
                                } else {
                                    ScaledPairErr::from_f64(re_rem)
                                        .mul_scaled(post_rem_shift[a])
                                        .div_exact(sites_ex)
                                }
                            };
                            ScaledPairErr::sum_slice(&[ac, ac_rem])
                        };
                    }
                }
            } else {
                let mut changed = false;
                for (site, ((spec, rem_spec), perp_slot)) in self
                    .vel_spec
                    .iter()
                    .zip(self.mag_spec.iter())
                    .zip(self.u_perp_scaled.iter_mut())
                    .enumerate()
                {
                    let x = site % nx;
                    let rem = site / nx;
                    let y = rem % ny;
                    let z = rem / ny;
                    let lines = [y + ny * z, x + nx * z, x + nx * y];
                    for a in 0..3 {
                        let re = check_finite(spec[a].re, HallCtStage::Solver)?;
                        let ac = if re == 0.0 || out_peak[a].is_none() {
                            ScaledPairErr::ZERO
                        } else {
                            ScaledPairErr::from_f64(re)
                                .mul_scaled(post_shift[a])
                                .div_exact(sites_ex)
                        };
                        let ac_rem = if !out_rem_active[a] {
                            ScaledPairErr::ZERO
                        } else {
                            let re_rem = check_finite(rem_spec[a].re, HallCtStage::Solver)?;
                            if re_rem == 0.0 {
                                ScaledPairErr::ZERO
                            } else {
                                ScaledPairErr::from_f64(re_rem)
                                    .mul_scaled(post_rem_shift[a])
                                    .div_exact(sites_ex)
                            }
                        };
                        let du = ScaledPairErr::sum_slice(&[ac, ac_rem]);
                        if self.extents[a] <= 1 || (du.hi.m == 0.0 && du.lo.m == 0.0) {
                            continue;
                        }
                        let line_idx = lines[a];
                        let (sum_start, sum_len) = self.line_sum_ranges[line_idx][a];
                        let sum_terms = &self.line_sum_terms[sum_start..sum_start + sum_len];
                        let line_sum = self.div_raw_scaled[line_idx][a];
                        let head = self.u_perp_extra_head[site][a];
                        let prev_f64 = eval_site_velocity(
                            perp_slot[a],
                            head,
                            &self.u_perp_extra_nodes,
                            None,
                            line_sum,
                            sum_terms,
                            len_ex[a],
                        )
                        .to_f64_checked(HallCtStage::Solver)?;
                        let next_f64 = eval_site_velocity(
                            perp_slot[a],
                            head,
                            &self.u_perp_extra_nodes,
                            Some(du),
                            line_sum,
                            sum_terms,
                            len_ex[a],
                        )
                        .to_f64_checked(HallCtStage::Solver)?;
                        if next_f64 != prev_f64 {
                            changed = true;
                        }
                        if head == u32::MAX {
                            let merged = ScaledPairErr::sum_slice(&[perp_slot[a], du]);
                            let expected_err = perp_slot[a].err.add_abs_up(du.err);
                            if merged.err == expected_err {
                                perp_slot[a] = merged;
                            } else {
                                let node_idx = u32::try_from(self.u_perp_extra_nodes.len())
                                    .map_err(|_| HallCtError::Allocation)?;
                                if node_idx == u32::MAX {
                                    return Err(HallCtError::Allocation);
                                }
                                self.u_perp_extra_nodes
                                    .try_reserve(1)
                                    .map_err(|_| HallCtError::Allocation)?;
                                self.u_perp_extra_nodes.push((du, u32::MAX));
                                self.u_perp_extra_head[site][a] = node_idx;
                                self.u_perp_has_extra = true;
                            }
                        } else {
                            let node_idx = u32::try_from(self.u_perp_extra_nodes.len())
                                .map_err(|_| HallCtError::Allocation)?;
                            if node_idx == u32::MAX {
                                return Err(HallCtError::Allocation);
                            }
                            self.u_perp_extra_nodes
                                .try_reserve(1)
                                .map_err(|_| HallCtError::Allocation)?;
                            self.u_perp_extra_nodes.push((du, head));
                            self.u_perp_extra_head[site][a] = node_idx;
                        }
                    }
                }
                if !changed {
                    break;
                }
            }
        }
        // Always verify physical-space divergence of the curl-reconstructed candidate before
        // installation: combine `u_perp` with exact directional line means once, compare against
        // any retained potential candidate, retry potential subtraction if curl-only
        // reconstruction worsened divergence, and fail closed if neither stays within `orig_div_max`.
        budget.charge(sites_u64)?;
        for (site, (spec, perp)) in self
            .vel_spec
            .iter_mut()
            .zip(self.u_perp_scaled.iter())
            .enumerate()
        {
            let x = site % nx;
            let rem = site / nx;
            let y = rem % ny;
            let z = rem / ny;
            let lines = [y + ny * z, x + nx * z, x + nx * y];
            for a in 0..3 {
                let val = if self.extents[a] <= 1 {
                    velocity[site][a]
                } else {
                    let line_idx = lines[a];
                    let (sum_start, sum_len) = self.line_sum_ranges[line_idx][a];
                    let sum_terms = &self.line_sum_terms[sum_start..sum_start + sum_len];
                    eval_site_velocity(
                        perp[a],
                        self.u_perp_extra_head[site][a],
                        &self.u_perp_extra_nodes,
                        None,
                        self.div_raw_scaled[line_idx][a],
                        sum_terms,
                        len_ex[a],
                    )
                    .to_f64_checked(HallCtStage::Solver)?
                };
                spec[a] = Complex64::from(val);
            }
        }
        budget.charge(sites_u64)?;
        let mut curl_div_max = ScaledVal::ZERO;
        for site in 0..sites {
            let plus = induction.plus(site);
            let mut pairs = [(ScaledPairErr::ZERO, ScaledPairErr::ZERO); 3];
            for a in 0..3 {
                let p = plus[a];
                if p != site {
                    let diff = ScaledPairErr::sum_slice(&[
                        ScaledPairErr::from_f64(self.vel_spec[p][a].re),
                        ScaledPairErr::from_f64(self.vel_spec[site][a].re).neg(),
                    ]);
                    pairs[a] = (area_ex[a], diff);
                }
            }
            update_max_err(&mut curl_div_max, ScaledPairErr::dot_exact(&pairs).abs_up());
        }
        let mut use_pot = false;
        let mut best_div = curl_div_max;
        if let Some(pot_div) = pot_candidate {
            if scaled_lt(pot_div, curl_div_max) {
                use_pot = true;
                best_div = pot_div;
            }
        } else if scaled_lt(orig_div_max, curl_div_max)
            && let Some((pot_div, _)) = self.try_potential_projection(
                model,
                velocity,
                has_tilde,
                stripped_long,
                stripped_sum,
                stripped_sum_range,
                orig_div_max,
                budget,
            )?
            && scaled_le(pot_div, orig_div_max)
        {
            use_pot = true;
            best_div = pot_div;
        }
        if scaled_lt(orig_div_max, best_div) {
            return Err(HallCtError::NonFinite(HallCtStage::Solver));
        }
        let chosen = if use_pot {
            &self.press_spec
        } else {
            &self.vel_spec
        };
        budget.charge(sites_u64)?;
        for (row, spec) in velocity.iter_mut().zip(chosen.iter()) {
            for a in 0..3 {
                row[a] = spec[a].re;
            }
        }
        Ok(())
    }

    /// Stage a potential-subtracted velocity candidate into `self.press_spec` without mutating
    /// `velocity`, returning `Some((pot_div_max, accepted_40bit))` when no wide-separation
    /// anisotropic mode was dropped.
    #[allow(clippy::too_many_arguments)]
    fn try_potential_projection(
        &mut self,
        model: &CoupledHallModel,
        velocity: &[[f64; 3]],
        has_tilde: [bool; 3],
        stripped_long: [bool; 3],
        stripped_sum: [ScaledPairErr; 3],
        stripped_sum_range: [(usize, usize); 3],
        orig_div_max: ScaledVal,
        budget: &mut HallCtBudget,
    ) -> Result<Option<(ScaledVal, bool)>, HallCtError> {
        let [nx, ny, nz] = self.extents;
        let len_ex: [ScaledPairErr; 3] = self.extents.map(|n| ScaledPairErr::from_f64(n as f64));
        let sites = model.site_count();
        let sites_u64 = sites as u64;
        let strides = [1, nx, nx * ny];
        let induction = model.induction();
        let h_ex = model.spacing().map(ScaledPairErr::from_f64);
        let area_ex = model.area_ex();
        let v_ex = model.v_ex();

        let mut has_l = [false; 3];
        let mut global_sum_terms = [[ScaledVal::ZERO; 68]; 3];
        let mut global_sum_lens = [0usize; 3];
        let mut slab_compressed = [false; 3];
        for axis in 0..3 {
            let len = self.extents[axis];
            if len <= 1 || len == sites || !has_tilde[axis] {
                continue;
            }
            budget.charge(sites_u64)?;
            let stride = strides[axis];
            let (outer_a, outer_b, stride_a, stride_b) = match axis {
                0 => (ny, nz, nx, nx * ny),
                1 => (nx, nz, 1, nx * ny),
                _ => (nx, ny, 1, nx),
            };
            let slab_n_ex = ScaledPairErr::from_f64((outer_a * outer_b) as f64);
            let mut total_sum = StackExactSum::new();
            let mut all_slabs_equal = true;
            let mut first_slab = ScaledPairErr::ZERO;
            for (k, slot) in self.slab_long[axis].iter_mut().enumerate().take(len) {
                let k_off = k * stride;
                let first = velocity[k_off][axis];
                let mut all_eq = true;
                let mut slab_sum = StackExactSum::new();
                for b in 0..outer_b {
                    let b_off = k_off + b * stride_b;
                    for a_i in 0..outer_a {
                        let v = velocity[b_off + a_i * stride_a][axis];
                        if v != first {
                            all_eq = false;
                        }
                        slab_sum.add(v);
                        total_sum.add(v);
                    }
                }
                let mean = if all_eq {
                    ScaledPairErr::from_f64(if first == 0.0 { 0.0 } else { first })
                } else {
                    let (terms, n) = slab_sum.exact_terms();
                    let slab_sum_ex = ScaledPairErr::sum_exact_vals(&terms[..n], ScaledVal::ZERO);
                    if slab_sum_ex.err.m != 0.0 {
                        slab_compressed[axis] = true;
                    }
                    slab_sum_ex.div_exact(slab_n_ex)
                };
                if k == 0 {
                    first_slab = mean;
                } else if mean.hi != first_slab.hi || mean.lo != first_slab.lo {
                    all_slabs_equal = false;
                }
                *slot = mean;
            }
            if all_slabs_equal {
                continue;
            }
            let (t_terms, t_n) = total_sum.exact_terms();
            global_sum_terms[axis] = t_terms;
            global_sum_lens[axis] = t_n;
            has_l[axis] = true;
        }

        let base_ex = ScaledPairErr::from_f64(1.0).div_exact(v_ex);
        let one = ScaledPairErr::from_f64(1.0);
        let unit_scales = [one, one, ScaledPairErr::ZERO, ScaledPairErr::ZERO];
        let sites_ex = ScaledPairErr::from_f64(sites as f64);
        let use_l = has_l.into_iter().any(|x| x);
        let coord_of = |site: usize, axis: usize| -> usize {
            match axis {
                0 => site % nx,
                1 => (site / nx) % ny,
                _ => site / (nx * ny),
            }
        };
        let mut has_psi = false;
        let mut dropped_mode = false;
        let mut prev_p_shift: Option<i32> = None;
        for refine in 0..3 {
            let local_l = std::mem::take(&mut self.slab_long);
            let local_p = if refine > 0 {
                std::mem::take(&mut self.press_accum_scaled)
            } else {
                Vec::new()
            };
            let term_count = if refine == 0 { 1 } else { 2 };
            let res = self.solve_div_poisson_modes(
                model,
                term_count,
                &unit_scales,
                |k, s, a| {
                    if k == 0 {
                        if stripped_long[a] {
                            ScaledPairErr::ZERO
                        } else {
                            let u_ex = ScaledPairErr::from_f64(velocity[s][a]);
                            if has_l[a] {
                                ScaledPairErr::sum_slice(&[
                                    u_ex,
                                    ScaledPairErr::from_scaled(local_l[a][coord_of(s, a)].hi.neg()),
                                ])
                            } else {
                                u_ex
                            }
                        }
                    } else {
                        let m = induction.minus(s)[a];
                        if m == s {
                            ScaledPairErr::ZERO
                        } else {
                            ScaledPairErr::sum_slice(&[local_p[s], local_p[m].neg()])
                                .div_exact(h_ex[a])
                        }
                    }
                },
                base_ex,
                has_l,
                None,
                None,
                budget,
            );
            self.slab_long = local_l;
            if refine > 0 {
                self.press_accum_scaled = local_p;
            }
            let summary = res?;
            if refine == 0 && summary.any_inconclusive {
                return Ok(None);
            }
            let Some(p_shift) = summary.peak_p else {
                if summary.max_total_err.m != 0.0 {
                    return Ok(None);
                }
                dropped_mode = false;
                break;
            };
            budget.charge(sites_u64)?;
            dropped_mode = false;
            let shift_p_in = ScaledVal::new(1.0, -p_shift);
            self.press_spec[0] = [Complex64::ZERO; 3];
            for i in 1..sites {
                let mode_ex = self.press_mode_scaled[i];
                if let Some(e_i) = mode_ex.peak_exp()
                    && p_shift.saturating_sub(e_i) > 40
                {
                    dropped_mode = true;
                }
                let mode = mode_ex.to_shifted_c64(shift_p_in)?;
                self.press_spec[i] = [mode, Complex64::ZERO, Complex64::ZERO];
            }
            self.fourier.transform(
                Direction::Inverse,
                &mut self.press_spec,
                [true, false, false],
                Some(&mut *budget),
            )?;
            budget.charge(sites_u64)?;
            let post_shift = ScaledVal::new(1.0, p_shift);
            let mut changed = false;
            for (spec, slot) in self
                .press_spec
                .iter()
                .zip(self.press_accum_scaled.iter_mut())
            {
                let re = check_finite(spec[0].re, HallCtStage::Solver)?;
                let dpsi = if re == 0.0 {
                    ScaledPairErr::ZERO
                } else {
                    ScaledPairErr::from_f64(re)
                        .mul_scaled(post_shift)
                        .div_exact(sites_ex)
                };
                let next_ex = if refine == 0 {
                    dpsi
                } else {
                    ScaledPairErr::sum_slice(&[*slot, dpsi])
                };
                if refine > 0 && (next_ex.hi != slot.hi || next_ex.lo != slot.lo) {
                    changed = true;
                }
                *slot = next_ex;
            }
            has_psi = true;
            if refine > 0 && (!changed || prev_p_shift.is_some_and(|prev| p_shift >= prev - 16)) {
                break;
            }
            prev_p_shift = Some(p_shift);
        }

        if dropped_mode || (!has_psi && !use_l && !stripped_long.into_iter().any(|x| x)) {
            return Ok(None);
        }
        budget.charge(sites_u64)?;
        for (site, (row, spec)) in velocity.iter().zip(self.press_spec.iter_mut()).enumerate() {
            let minus = induction.minus(site);
            for a in 0..3 {
                let apply_l = has_l[a];
                let apply_psi = has_psi && minus[a] != site;
                let val = if stripped_long[a] {
                    let grad_a = if apply_psi {
                        ScaledPairErr::sum_slice(&[
                            self.press_accum_scaled[site],
                            self.press_accum_scaled[minus[a]].neg(),
                        ])
                        .div_exact(h_ex[a])
                    } else {
                        ScaledPairErr::ZERO
                    };
                    let (s_start, s_len) = stripped_sum_range[a];
                    let sum_terms = &self.line_sum_terms[s_start..s_start + s_len];
                    eval_site_velocity(
                        grad_a,
                        u32::MAX,
                        &[],
                        None,
                        stripped_sum[a],
                        sum_terms,
                        len_ex[a],
                    )
                    .to_f64_checked(HallCtStage::Solver)?
                } else if !apply_l && !apply_psi {
                    row[a]
                } else {
                    let grad_a = if apply_psi {
                        ScaledPairErr::sum_slice(&[
                            self.press_accum_scaled[site],
                            self.press_accum_scaled[minus[a]].neg(),
                        ])
                        .div_exact(h_ex[a])
                    } else {
                        ScaledPairErr::ZERO
                    };
                    if apply_l {
                        let mut vals = [ScaledVal::ZERO; 96];
                        let mut n = 0usize;
                        let mut err_acc = ScaledVal::ZERO;
                        let mut push_scaled_sites = |term: ScaledPairErr| {
                            if term.err.m != 0.0 {
                                err_acc =
                                    err_acc.add_abs_up(sites_ex.abs_val_up().mul_abs_up(term.err));
                            }
                            for tv in [term.hi, term.lo] {
                                if tv.m != 0.0 {
                                    let (p, q) = exact_mul_pair(sites_ex.hi, tv);
                                    vals[n] = p;
                                    vals[n + 1] = q;
                                    n += 2;
                                }
                            }
                        };
                        push_scaled_sites(ScaledPairErr::from_f64(row[a]));
                        push_scaled_sites(self.slab_long[a][coord_of(site, a)].neg());
                        if apply_psi {
                            push_scaled_sites(grad_a);
                        }
                        for &t in &global_sum_terms[a][..global_sum_lens[a]] {
                            if t.m != 0.0 {
                                vals[n] = t;
                                n += 1;
                            }
                        }
                        let num = ScaledPairErr::sum_exact_vals(&vals[..n], err_acc);
                        let val_ex = if num.hi.m == 0.0 && num.err.m == 0.0 {
                            ScaledPairErr::ZERO
                        } else {
                            num.div_exact(sites_ex)
                        };
                        if slab_compressed[a] && needs_err_refinement(val_ex) {
                            return Ok(None);
                        }
                        val_ex.to_f64_checked(HallCtStage::Solver)?
                    } else {
                        ScaledPairErr::sum_slice(&[ScaledPairErr::from_f64(row[a]), grad_a])
                            .to_f64_checked(HallCtStage::Solver)?
                    }
                };
                spec[a] = Complex64::from(val);
            }
        }
        budget.charge(sites_u64)?;
        let mut pot_div_max = ScaledVal::ZERO;
        for site in 0..sites {
            let plus = induction.plus(site);
            let mut pairs = [(ScaledPairErr::ZERO, ScaledPairErr::ZERO); 3];
            for a in 0..3 {
                let p = plus[a];
                if p != site {
                    let diff = ScaledPairErr::sum_slice(&[
                        ScaledPairErr::from_f64(self.press_spec[p][a].re),
                        ScaledPairErr::from_f64(self.press_spec[site][a].re).neg(),
                    ]);
                    pairs[a] = (area_ex[a], diff);
                }
            }
            update_max_err(&mut pot_div_max, ScaledPairErr::dot_exact(&pairs).abs_up());
        }
        let accepted = scaled_le(pot_div_max, orig_div_max.scale_exp(-40));
        Ok(Some((pot_div_max, accepted)))
    }

    /// Solve for zero-mean cell pressure `p` (in Pa) from `term_count` unscaled momentum force
    /// terms multiplied by their cleared-denominator physical coefficients `term_scales[k]`
    /// (with common factor `1 / base_ex` cleared before combining terms so non-power-of-two
    /// `mu`, `rho`, `V`, or `dt` cannot inject division error before multi-scale cancellation).
    #[allow(clippy::too_many_arguments)]
    pub(super) fn solve_pressure(
        &mut self,
        model: &CoupledHallModel,
        term_count: usize,
        term_scales: &[ScaledPairErr; 4],
        press_term_scale: ScaledPairErr,
        base_ex: ScaledPairErr,
        term_face_at: impl Fn(usize, usize, usize) -> ScaledPairErr,
        mid_b_scaled: &[[ScaledPairErr; 3]],
        confirm_exact_zero: impl FnOnce(&mut HallCtBudget) -> Result<bool, HallCtError>,
        pressure_out: &mut [f64],
        budget: &mut HallCtBudget,
    ) -> Result<(), HallCtError> {
        let sites = model.site_count();
        let sites_u64 = sites as u64;
        let induction = model.induction();
        let area_ex = model.area_ex();
        let base_ex_up = base_ex.abs_up();
        // Smallest nonzero discrete Laplacian eigenvalue per axis (`axis_k2_lo`) and radix-2
        // transform depth, used to bound propagated RHS error (across all active-grid axes) and
        // forward/inverse FFT rounding error (across axes that actually have nonzero divergence).
        let h2_ex = model.h2_ex();
        let axis_k2: [Option<ScaledPairErr>; 3] = array::from_fn(|a| {
            if self.extents[a] > 1 {
                Some(laplacian_s2(1, self.extents[a]).div_exact(h2_ex[a]))
            } else {
                None
            }
        });
        let min_k2_lo = |mask: [bool; 3]| -> Option<ScaledVal> {
            let mut best: Option<ScaledPairErr> = None;
            for a in 0..3 {
                if let Some(k2) = axis_k2[a]
                    && mask[a]
                {
                    best = Some(match best {
                        None => k2,
                        Some(cur)
                            if k2.hi.e < cur.hi.e
                                || (k2.hi.e == cur.hi.e && k2.hi.m < cur.hi.m) =>
                        {
                            k2
                        }
                        Some(cur) => cur,
                    });
                }
            }
            best.map(|lmin| {
                ScaledVal::normalize(lmin.hi.m.abs() * (1.0 - 2.0_f64.powi(-48)), lmin.hi.e)
            })
        };
        let lambda_min_all = min_k2_lo([true; 3]);
        let fft_levels: u32 = self
            .extents
            .iter()
            .filter(|&&n| n > 1)
            .map(|&n| (n - 1).ilog2() + 1)
            .sum::<u32>()
            .max(1);

        let sites_ex = ScaledPairErr::from_f64(sites as f64);
        let mut confirm_zero = Some(confirm_exact_zero);
        let mut prev_p_shift: Option<i32> = None;
        let mut target_p_exp: i32 = -64;
        for refine in 0..24 {
            let PoissonModesSummary {
                peak_p,
                max_total_err,
                max_rhs_e,
                active_axes,
                any_total_refined,
                ..
            } = if refine == 0 {
                self.solve_div_poisson_modes(
                    model,
                    term_count,
                    term_scales,
                    &term_face_at,
                    base_ex,
                    [false; 3],
                    Some(mid_b_scaled),
                    None,
                    budget,
                )?
            } else {
                let mut ref_scales = *term_scales;
                ref_scales[3] = press_term_scale;
                let local_p = std::mem::take(&mut self.press_accum_scaled);
                let res = self.solve_div_poisson_modes(
                    model,
                    4,
                    &ref_scales,
                    |k, site, a| {
                        if k < 3 {
                            term_face_at(k, site, a)
                        } else {
                            let m = induction.minus(site)[a];
                            if m == site {
                                ScaledPairErr::ZERO
                            } else {
                                let diff =
                                    ScaledPairErr::sum_slice(&[local_p[m], local_p[site].neg()]);
                                area_ex[a].mul_exact(diff)
                            }
                        }
                    },
                    base_ex,
                    [false; 3],
                    Some(mid_b_scaled),
                    Some(&local_p),
                    budget,
                );
                self.press_accum_scaled = local_p;
                res?
            };

            let lambda_min_active = min_k2_lo(active_axes).or(lambda_min_all);
            let rhs_press_err = match (max_total_err.m != 0.0, lambda_min_all) {
                (true, Some(lmin_lo)) => max_total_err
                    .mul_abs_up(base_ex_up)
                    .mul_abs_up(ScaledVal::from_f64(sites as f64))
                    .div_abs_up(lmin_lo),
                _ => ScaledVal::ZERO,
            };
            let fwd_fft_err = match (max_rhs_e, lambda_min_active) {
                (Some(rhs_e), Some(lmin_lo)) => ScaledVal::normalize(
                    16.0 * (sites as f64) * (fft_levels as f64),
                    rhs_e.saturating_sub(51),
                )
                .mul_abs_up(base_ex_up)
                .div_abs_up(lmin_lo),
                _ => ScaledVal::ZERO,
            };
            let base_press_err = rhs_press_err.add_abs_up(fwd_fft_err);

            let Some(p_shift) = peak_p else {
                checked_enclosure_f64(
                    ScaledPairErr::new(ScaledVal::ZERO, ScaledVal::ZERO, base_press_err),
                    HallCtStage::Solver,
                )?;
                if refine == 0 {
                    // If divergence centers vanished everywhere while `max_total_err > 0`, verify
                    // from uncompressed stencil products that pressure is genuinely zero.
                    if max_total_err.m != 0.0 && !confirm_zero.take().expect("called once")(budget)?
                    {
                        return Err(HallCtError::NonFinite(HallCtStage::Solver));
                    }
                    pressure_out.fill(0.0);
                    return Ok(());
                }
                break;
            };

            // Pass 4: shift pressure modes by actual peak exponent and inverse transform.
            budget.charge(sites_u64)?;
            let shift_p_in = ScaledVal::new(1.0, -p_shift);
            self.press_spec[0] = [Complex64::ZERO; 3];
            for i in 1..sites {
                let mode = self.press_mode_scaled[i].to_shifted_c64(shift_p_in)?;
                self.press_spec[i] = [mode, Complex64::ZERO, Complex64::ZERO];
            }
            self.fourier.transform(
                Direction::Inverse,
                &mut self.press_spec,
                [true, false, false],
                Some(&mut *budget),
            )?;

            // Pass 5: undo shared pressure exponent and inverse FFT normalization, accumulating
            // in unrounded 106-bit `ScaledPairErr` while checking forward/inverse FFT and RHS
            // error enclosures against overflow, then recenter `press_accum_scaled` in place so
            // non-power-of-two inverse-FFT DC drift cannot saturate low-order precision across
            // refinement passes.
            budget.charge(sites_u64)?;
            let post_shift = ScaledVal::new(1.0, p_shift);
            let inv_fft_err =
                ScaledVal::normalize(16.0 * (fft_levels as f64), p_shift.saturating_sub(51));
            let total_press_err = base_press_err.add_abs_up(inv_fft_err);
            if refine == 0 {
                target_p_exp = p_shift.saturating_sub(106).min(-64);
            }
            let mut changed = false;
            let mut p_peak: Option<i32> = None;
            let mut p_err_acc = ScaledVal::ZERO;
            for (spec, slot) in self
                .press_spec
                .iter()
                .zip(self.press_accum_scaled.iter_mut())
            {
                let re = check_finite(spec[0].re, HallCtStage::Solver)?;
                let dp = if re == 0.0 {
                    ScaledPairErr::ZERO
                } else {
                    ScaledPairErr::from_f64(re)
                        .mul_scaled(post_shift)
                        .div_exact(sites_ex)
                };
                let val = if refine == 0 {
                    dp
                } else {
                    ScaledPairErr::sum_slice(&[*slot, dp])
                };
                let enc = ScaledPairErr::new(val.hi, val.lo, val.err.add_abs_up(total_press_err));
                let _ = checked_enclosure_f64(enc, HallCtStage::Solver)?;
                if refine > 0 && (val.hi != slot.hi || val.lo != slot.lo) {
                    changed = true;
                }
                p_err_acc = p_err_acc.add_abs_up(val.err);
                if val.hi.m != 0.0 {
                    p_peak = Some(p_peak.map_or(val.hi.e, |cur| cur.max(val.hi.e)));
                }
                if val.lo.m != 0.0 {
                    p_peak = Some(p_peak.map_or(val.lo.e, |cur| cur.max(val.lo.e)));
                }
                *slot = val;
            }
            let p_sum = if let Some(init_peak) = p_peak {
                run_banded_sum(
                    init_peak,
                    p_err_acc,
                    &mut || budget.charge(sites_u64),
                    |band| {
                        for &p in &self.press_accum_scaled {
                            band.add_scaled(p.hi);
                            band.add_scaled(p.lo);
                        }
                    },
                )?
            } else {
                ScaledPairErr::new(ScaledVal::ZERO, ScaledVal::ZERO, p_err_acc)
            };
            let p_mean = p_sum.div_exact(sites_ex);
            if p_mean.hi.m != 0.0 {
                budget.charge(sites_u64)?;
                for slot in &mut self.press_accum_scaled {
                    *slot = ScaledPairErr::sum_slice(&[*slot, p_mean.neg()]);
                }
            }
            if refine > 0
                && (!changed
                    || prev_p_shift.is_some_and(|prev| {
                        if any_total_refined {
                            p_shift >= prev
                        } else {
                            p_shift >= prev - 16
                        }
                    })
                    || (refine >= 2 && p_shift <= target_p_exp.saturating_add(48)))
            {
                break;
            }
            prev_p_shift = Some(p_shift);
        }
        budget.charge(sites_u64)?;
        for (&p_ex, slot) in self.press_accum_scaled.iter().zip(pressure_out.iter_mut()) {
            *slot = checked_enclosure_f64(p_ex, HallCtStage::Solver)?;
        }
        Ok(())
    }

    /// Compute scaled Fourier modes `Phi_hat = (base_ex / |k|^2) * sum_{a: q[a] != 0} D_{a,hat}`
    /// into `self.press_mode_scaled` with zero-mode-filtered 1-, 2-, and 3-axis cancellation
    /// paths across `term_count` (`1..=4`) unscaled face-field terms scaled by `term_scales[k]`
    /// after divergence and reduction cancellations.
    #[allow(clippy::too_many_arguments, clippy::type_complexity)]
    fn solve_div_poisson_modes(
        &mut self,
        model: &CoupledHallModel,
        term_count: usize,
        term_scales: &[ScaledPairErr; 4],
        term_face_at: impl Fn(usize, usize, usize) -> ScaledPairErr,
        base_ex: ScaledPairErr,
        skip_slab: [bool; 3],
        lorentz_mid_b: Option<&[[ScaledPairErr; 3]]>,
        local_p: Option<&[ScaledPairErr]>,
        budget: &mut HallCtBudget,
    ) -> Result<PoissonModesSummary, HallCtError> {
        debug_assert!((1..=4).contains(&term_count));
        let sites = model.site_count();
        let sites_u64 = sites as u64;
        let induction = model.induction();
        let area = model.area_ex();
        let area2 = model.area2_ex();

        // Pass 1: take exact area-weighted divergences of each unscaled term before multiplying
        // by its common physical coefficient `term_scales[k]`, preserving exact solenoidal
        // cancellation even when cell volume `V` is not a power of two.
        budget.charge(sites_u64)?;
        let mut peak_d: [Option<i32>; 3] = [None; 3];
        let mut peak_pair: [Option<i32>; 3] = [None; 3];
        let mut pair_inconclusive = [false; 3];
        let mut pair_max_err = [ScaledVal::ZERO; 3];
        let mut peak_total: Option<i32> = None;
        let mut max_total_err = ScaledVal::ZERO;
        let mut any_lorentz_refined = false;
        for (site, ((slot, pair_slot), total_slot)) in self
            .div_raw_scaled
            .iter_mut()
            .zip(self.du_mode_scaled.iter_mut())
            .zip(self.press_mode_scaled.iter_mut())
            .enumerate()
        {
            let plus = induction.plus(site);
            let mut d_terms = [[ScaledPairErr::ZERO; 4]; 3];
            let mut pair_terms = [[ScaledPairErr::ZERO; 4]; 3];
            let mut total_terms = [ScaledPairErr::ZERO; 4];
            let mut irreducible_err = ScaledVal::ZERO;
            for k in 0..term_count {
                let scale = term_scales[k];
                if scale.hi.m == 0.0 {
                    continue;
                }
                let mut pairs = [(ScaledPairErr::ZERO, ScaledPairErr::ZERO); 3];
                for a in 0..3 {
                    let p = plus[a];
                    if p != site {
                        let diff = ScaledPairErr::sum_slice(&[
                            term_face_at(k, p, a),
                            term_face_at(k, site, a).neg(),
                        ]);
                        d_terms[a][k] = scale.mul_exact(area[a].mul_exact(diff));
                        pairs[a] = (area[a], diff);
                    }
                }
                let mut raw_total = ScaledPairErr::dot_exact(&pairs);
                if k == 1
                    && needs_err_refinement(raw_total)
                    && let Some(mid_b) = lorentz_mid_b
                {
                    any_lorentz_refined = true;
                    budget.charge(1)?;
                    raw_total = lorentz_div_site_uncompressed(model, mid_b, site, budget)?;
                }
                for (a, pair_axis) in pair_terms.iter_mut().enumerate() {
                    let raw_pair = if self.extents[a] == 1 {
                        raw_total
                    } else {
                        let (j, m) = ((a + 1) % 3, (a + 2) % 3);
                        ScaledPairErr::dot_exact(&[pairs[j], pairs[m]])
                    };
                    pair_axis[k] = scale.mul_exact(raw_pair);
                }
                irreducible_err =
                    irreducible_err.add_abs_up(scale.err.mul_abs_up(raw_total.abs_val_up()));
                if k == 3
                    && let Some(p_arr) = local_p
                {
                    let minus = induction.minus(site);
                    for a in 0..3 {
                        let p = plus[a];
                        if p != site {
                            let w_abs = scale.abs_val_up().mul_abs_up(area2[a].abs_val_up());
                            let p_err = p_arr[site]
                                .err
                                .scale_exp(1)
                                .add_abs_up(p_arr[p].err)
                                .add_abs_up(p_arr[minus[a]].err);
                            irreducible_err = irreducible_err.add_abs_up(w_abs.mul_abs_up(p_err));
                        }
                    }
                } else if k != 1 {
                    for a in 0..3 {
                        let p = plus[a];
                        if p != site {
                            let w_abs = scale.abs_val_up().mul_abs_up(area[a].abs_val_up());
                            let f_err = term_face_at(k, p, a)
                                .err
                                .add_abs_up(term_face_at(k, site, a).err);
                            irreducible_err = irreducible_err.add_abs_up(w_abs.mul_abs_up(f_err));
                        }
                    }
                }
                total_terms[k] = scale.mul_exact(raw_total);
            }
            let mut total = ScaledPairErr::sum_slice(&total_terms[..term_count]);
            let irr_floor = irreducible_err.scale_exp(2);
            let has_reducible_err = total.err.m != 0.0
                && (irr_floor.m == 0.0
                    || total.err.e > irr_floor.e
                    || (total.err.e == irr_floor.e && total.err.m.abs() > irr_floor.m.abs()));
            if has_reducible_err && needs_err_refinement(total) && lorentz_mid_b.is_some() {
                // Recompute the combined divergence across all active terms (including uncompressed
                // Lorentz quadruple products and unrounded `local_p` stencil values) inside one
                // joint banded sum so multi-scale cancellations never hide lower-scale residuals.
                let minus = induction.minus(site);
                budget.charge(1)?;
                let mut joint_peak: Option<i32> = None;
                let mut joint_err = ScaledVal::ZERO;
                for (k, &scale) in term_scales.iter().enumerate().take(term_count) {
                    if scale.hi.m == 0.0 {
                        continue;
                    }
                    if k == 1
                        && let Some(mid_b) = lorentz_mid_b
                    {
                        visit_lorentz_div_words(model, mid_b, site, &mut |lw| {
                            scan_exact_product(
                                scale,
                                ScaledPairErr::from_scaled(lw),
                                &mut joint_peak,
                                &mut joint_err,
                            );
                        });
                    } else if k == 3
                        && let Some(p_arr) = local_p
                    {
                        for a in 0..3 {
                            let p = plus[a];
                            if p != site {
                                let w = scale.mul_exact(area2[a]);
                                scan_exact_product(
                                    w.mul_scaled(ScaledVal::new(2.0, 0)),
                                    p_arr[site],
                                    &mut joint_peak,
                                    &mut joint_err,
                                );
                                scan_exact_product(
                                    w.neg(),
                                    p_arr[p],
                                    &mut joint_peak,
                                    &mut joint_err,
                                );
                                scan_exact_product(
                                    w.neg(),
                                    p_arr[minus[a]],
                                    &mut joint_peak,
                                    &mut joint_err,
                                );
                            }
                        }
                    } else {
                        for a in 0..3 {
                            let p = plus[a];
                            if p != site {
                                let w = scale.mul_exact(area[a]);
                                scan_exact_product(
                                    w,
                                    term_face_at(k, p, a),
                                    &mut joint_peak,
                                    &mut joint_err,
                                );
                                scan_exact_product(
                                    w.neg(),
                                    term_face_at(k, site, a),
                                    &mut joint_peak,
                                    &mut joint_err,
                                );
                            }
                        }
                    }
                }
                total = if let Some(init_peak) = joint_peak {
                    run_banded_sum(init_peak, joint_err, &mut || budget.charge(1), |band| {
                        for (k, &scale) in term_scales.iter().enumerate().take(term_count) {
                            if scale.hi.m == 0.0 {
                                continue;
                            }
                            if k == 1
                                && let Some(mid_b) = lorentz_mid_b
                            {
                                visit_lorentz_div_words(model, mid_b, site, &mut |lw| {
                                    feed_exact_product(
                                        scale,
                                        ScaledPairErr::from_scaled(lw),
                                        |v| band.add_scaled(v),
                                    );
                                });
                            } else if k == 3
                                && let Some(p_arr) = local_p
                            {
                                for a in 0..3 {
                                    let p = plus[a];
                                    if p != site {
                                        let w = scale.mul_exact(area2[a]);
                                        feed_exact_product(
                                            w.mul_scaled(ScaledVal::new(2.0, 0)),
                                            p_arr[site],
                                            |v| band.add_scaled(v),
                                        );
                                        feed_exact_product(w.neg(), p_arr[p], |v| {
                                            band.add_scaled(v)
                                        });
                                        feed_exact_product(w.neg(), p_arr[minus[a]], |v| {
                                            band.add_scaled(v)
                                        });
                                    }
                                }
                            } else {
                                for a in 0..3 {
                                    let p = plus[a];
                                    if p != site {
                                        let w = scale.mul_exact(area[a]);
                                        feed_exact_product(w, term_face_at(k, p, a), |v| {
                                            band.add_scaled(v)
                                        });
                                        feed_exact_product(
                                            w.neg(),
                                            term_face_at(k, site, a),
                                            |v| band.add_scaled(v),
                                        );
                                    }
                                }
                            }
                        }
                    })?
                } else {
                    ScaledPairErr::new(ScaledVal::ZERO, ScaledVal::ZERO, joint_err)
                };
                any_lorentz_refined = true;
            }
            for a in 0..3 {
                let d_a = ScaledPairErr::sum_slice(&d_terms[a][..term_count]);
                if d_a.hi.m != 0.0 {
                    peak_d[a] = Some(peak_d[a].map_or(d_a.hi.e, |prev| prev.max(d_a.hi.e)));
                }
                slot[a] = d_a;
                let pair_div = if self.extents[a] == 1 {
                    total
                } else {
                    ScaledPairErr::sum_slice(&pair_terms[a][..term_count])
                };
                if is_inconclusive(pair_div) {
                    pair_inconclusive[a] = true;
                }
                update_max_err(&mut pair_max_err[a], pair_div.err);
                if pair_div.hi.m != 0.0 {
                    peak_pair[a] =
                        Some(peak_pair[a].map_or(pair_div.hi.e, |prev| prev.max(pair_div.hi.e)));
                }
                pair_slot[a].re = pair_div;
            }
            if total.hi.m != 0.0 {
                peak_total = Some(peak_total.map_or(total.hi.e, |prev| prev.max(total.hi.e)));
            }
            update_max_err(&mut max_total_err, total.err);
            total_slot.re = total;
        }

        // Pass 2: return None if the exact combined divergence center vanishes everywhere
        // (preserving `max_total_err` so the caller can still refuse overflowing uncertainty).
        budget.charge(sites_u64)?;
        let Some(total_peak_e) = peak_total else {
            return Ok(PoissonModesSummary {
                peak_p: None,
                max_total_err,
                max_rhs_e: None,
                any_inconclusive: false,
                active_axes: [false; 3],
                any_total_refined: any_lorentz_refined,
            });
        };
        let active = peak_d.map(|p| p.is_some());
        let shifts_in = peak_d.map(|p| ScaledVal::new(1.0, -p.unwrap_or(0)));
        for (slot, row) in self.press_spec.iter_mut().zip(self.div_raw_scaled.iter()) {
            for a in 0..3 {
                let val = if row[a].hi.m == 0.0 {
                    0.0
                } else {
                    row[a]
                        .mul_scaled(shifts_in[a])
                        .to_f64_checked(HallCtStage::Solver)?
                };
                slot[a] = Complex64::from(val);
            }
        }
        self.fourier.transform(
            Direction::Forward,
            &mut self.press_spec,
            active,
            Some(&mut *budget),
        )?;

        // Pass 2a: for each zero-wavenumber axis `a` with either `(j, m)` active, reduce raw
        // area-weighted face differences along axis `a` via `run_banded_sum` without per-site
        // compression, then scale by `term_scales[k]` and combine across terms (stored in
        // `du_mode_scaled[base][a].re`). Singleton axes reuse Pass 1 statistics in O(1).
        let [nx, ny, nz] = self.extents;
        let strides = [1, nx, nx * ny];
        let mut peak_plane: [Option<i32>; 3] = [None; 3];
        let mut use_plane = [false; 3];
        let mut plane_inconclusive = [false; 3];
        let mut plane_max_err = [ScaledVal::ZERO; 3];
        let mut any_inconclusive = false;
        for axis in 0..3 {
            let (j, m) = ((axis + 1) % 3, (axis + 2) % 3);
            if self.extents[j] <= 1
                || self.extents[m] <= 1
                || !(any_lorentz_refined || active[j] || active[m])
            {
                continue;
            }
            let len = self.extents[axis];
            if len == 1 {
                peak_plane[axis] = peak_pair[axis];
                plane_inconclusive[axis] = pair_inconclusive[axis];
                plane_max_err[axis] = pair_max_err[axis];
            } else {
                let stride = strides[axis];
                let (outer_a, outer_b, stride_a, stride_b) = match axis {
                    0 => (ny, nz, nx, nx * ny),
                    1 => (nx, nz, 1, nx * ny),
                    _ => (nx, ny, 1, nx),
                };
                let line_len = len as u64;
                for b in 0..outer_b {
                    for a_i in 0..outer_a {
                        let base = a_i * stride_a + b * stride_b;
                        let mut term_sums = [ScaledPairErr::ZERO; 4];
                        for (k, t_slot) in term_sums.iter_mut().enumerate().take(term_count) {
                            let scale = term_scales[k];
                            if scale.hi.m == 0.0 {
                                continue;
                            }
                            budget.charge(line_len)?;
                            let mut line_peak: Option<i32> = None;
                            let mut err_acc = ScaledVal::ZERO;
                            for step in 0..len {
                                let site = base + step * stride;
                                let plus = induction.plus(site);
                                for dir in [j, m] {
                                    let p = plus[dir];
                                    if p != site {
                                        scan_exact_product(
                                            area[dir],
                                            term_face_at(k, p, dir),
                                            &mut line_peak,
                                            &mut err_acc,
                                        );
                                        scan_exact_product(
                                            area[dir],
                                            term_face_at(k, site, dir).neg(),
                                            &mut line_peak,
                                            &mut err_acc,
                                        );
                                    }
                                }
                            }
                            let raw_sum = if let Some(init_peak) = line_peak {
                                run_banded_sum(
                                    init_peak,
                                    err_acc,
                                    &mut || budget.charge(line_len),
                                    |band| {
                                        for step in 0..len {
                                            let site = base + step * stride;
                                            let plus = induction.plus(site);
                                            for dir in [j, m] {
                                                let p = plus[dir];
                                                if p != site {
                                                    feed_exact_product(
                                                        area[dir],
                                                        term_face_at(k, p, dir),
                                                        |v| band.add_scaled(v),
                                                    );
                                                    feed_exact_product(
                                                        area[dir],
                                                        term_face_at(k, site, dir).neg(),
                                                        |v| band.add_scaled(v),
                                                    );
                                                }
                                            }
                                        }
                                    },
                                )?
                            } else {
                                ScaledPairErr::new(ScaledVal::ZERO, ScaledVal::ZERO, err_acc)
                            };
                            *t_slot = scale.mul_exact(raw_sum);
                        }
                        let mut plane_sum = ScaledPairErr::sum_slice(&term_sums[..term_count]);
                        if any_lorentz_refined
                            || (lorentz_mid_b.is_some() && needs_err_refinement(plane_sum))
                        {
                            // On a periodic grid `sum_{x_a} d_a == 0`, so `sum_{x_a} total` equals
                            // `sum_{x_a} (d_j + d_m)` while inheriting exact uncompressed Lorentz
                            // divergences computed in Pass 1.
                            budget.charge(line_len)?;
                            let mut t_peak: Option<i32> = None;
                            let mut t_err = ScaledVal::ZERO;
                            for step in 0..len {
                                let t = self.press_mode_scaled[base + step * stride].re;
                                t_err = t_err.add_abs_up(t.err);
                                if t.hi.m != 0.0 {
                                    t_peak = Some(t_peak.map_or(t.hi.e, |p| p.max(t.hi.e)));
                                }
                                if t.lo.m != 0.0 {
                                    t_peak = Some(t_peak.map_or(t.lo.e, |p| p.max(t.lo.e)));
                                }
                            }
                            plane_sum = if let Some(init_peak) = t_peak {
                                run_banded_sum(
                                    init_peak,
                                    t_err,
                                    &mut || budget.charge(line_len),
                                    |band| {
                                        for step in 0..len {
                                            let t = self.press_mode_scaled[base + step * stride].re;
                                            band.add_scaled(t.hi);
                                            band.add_scaled(t.lo);
                                        }
                                    },
                                )?
                            } else {
                                ScaledPairErr::new(ScaledVal::ZERO, ScaledVal::ZERO, t_err)
                            };
                        }
                        if is_inconclusive(plane_sum) {
                            plane_inconclusive[axis] = true;
                        }
                        update_max_err(&mut plane_max_err[axis], plane_sum.err);
                        if plane_sum.hi.m != 0.0 {
                            peak_plane[axis] = Some(
                                peak_plane[axis]
                                    .map_or(plane_sum.hi.e, |prev| prev.max(plane_sum.hi.e)),
                            );
                        }
                        self.du_mode_scaled[base][axis].re = plane_sum;
                    }
                }
            }
            if any_lorentz_refined {
                use_plane[axis] = true;
            } else if let Some(max_jm) = [peak_d[j], peak_d[m]].into_iter().flatten().max() {
                use_plane[axis] = peak_plane[axis].is_none_or(|ep| ep < max_jm);
            }
            if use_plane[axis] {
                if plane_inconclusive[axis] {
                    any_inconclusive = true;
                }
                update_max_err(&mut max_total_err, plane_max_err[axis]);
            }
        }
        let max_d_e = peak_d.into_iter().flatten().max().unwrap_or(total_peak_e);
        let use_total = any_lorentz_refined || total_peak_e < max_d_e;
        let plane_fft_active: [bool; 3] =
            array::from_fn(|a| use_plane[a] && peak_plane[a].is_some());
        if plane_fft_active.into_iter().any(|x| x) {
            budget.charge(sites_u64)?;
            self.vel_spec.fill([Complex64::ZERO; 3]);
            let plane_shifts = peak_plane.map(|p| ScaledVal::new(1.0, -p.unwrap_or(0)));
            for axis in 0..3 {
                if !plane_fft_active[axis] {
                    continue;
                }
                let (outer_a, outer_b, stride_a, stride_b) = match axis {
                    0 => (ny, nz, nx, nx * ny),
                    1 => (nx, nz, 1, nx * ny),
                    _ => (nx, ny, 1, nx),
                };
                budget.charge((outer_a * outer_b) as u64)?;
                for b in 0..outer_b {
                    for a_i in 0..outer_a {
                        let base = a_i * stride_a + b * stride_b;
                        let s = self.du_mode_scaled[base][axis].re;
                        if s.hi.m != 0.0 {
                            let val = s
                                .mul_scaled(plane_shifts[axis])
                                .to_f64_checked(HallCtStage::Solver)?;
                            self.vel_spec[base][axis] = Complex64::from(val);
                        }
                    }
                }
            }
            self.fourier.transform(
                Direction::Forward,
                &mut self.vel_spec,
                plane_fft_active,
                Some(&mut *budget),
            )?;
        }

        // Allow the pre-cancelled total transform whenever its peak is reduced, even if only
        // two directional divergences are active on a 3-axis nonzero wavenumber mode.
        if use_total {
            budget.charge(sites_u64)?;
            let shift = ScaledVal::new(1.0, -total_peak_e);
            for (slot, total_slot) in self.mag_spec.iter_mut().zip(self.press_mode_scaled.iter()) {
                let val = if total_slot.re.hi.m == 0.0 {
                    0.0
                } else {
                    total_slot
                        .re
                        .mul_scaled(shift)
                        .to_f64_checked(HallCtStage::Solver)?
                };
                *slot = [Complex64::from(val), Complex64::ZERO, Complex64::ZERO];
            }
            self.fourier.transform(
                Direction::Forward,
                &mut self.mag_spec,
                [true, false, false],
                Some(&mut *budget),
            )?;
        }

        // Pass 2b: exact transverse slab sums S_a(x_a) = sum_k scale_k * A_a * sum_{x_j, x_m}
        // (f_{a,k}(x + e_a) - f_{a,k}(x)) via raw-face `run_banded_sum` (stored in
        // `db_mode_scaled[k][a].re`), preserving exact transverse cancellation before multiplying
        // by the common face area `A_a` and physical scale `scale_k`.
        let mut peak_slab: [Option<i32>; 3] = [None; 3];
        let mut use_slab = [false; 3];
        let mut slab_inconclusive = [false; 3];
        let mut slab_max_err = [ScaledVal::ZERO; 3];
        for axis in 0..3 {
            if skip_slab[axis] {
                use_slab[axis] = true;
                continue;
            }
            let len = self.extents[axis];
            if !(any_lorentz_refined || active[axis]) || len <= 1 || len == sites {
                continue;
            }
            let stride = strides[axis];
            let (outer_a, outer_b, stride_a, stride_b) = match axis {
                0 => (ny, nz, nx, nx * ny),
                1 => (nx, nz, 1, nx * ny),
                _ => (nx, ny, 1, nx),
            };
            let slab_sites = (outer_a * outer_b) as u64;
            for k_slab in 0..len {
                let k_off = k_slab * stride;
                let mut term_sums = [ScaledPairErr::ZERO; 4];
                for (k, t_slot) in term_sums.iter_mut().enumerate().take(term_count) {
                    let scale = term_scales[k];
                    if scale.hi.m == 0.0 {
                        continue;
                    }
                    budget.charge(slab_sites)?;
                    let mut slab_peak: Option<i32> = None;
                    let mut err_acc = ScaledVal::ZERO;
                    for b in 0..outer_b {
                        let b_off = k_off + b * stride_b;
                        for a_i in 0..outer_a {
                            let site = b_off + a_i * stride_a;
                            let p = induction.plus(site)[axis];
                            let fp = term_face_at(k, p, axis);
                            let fc = term_face_at(k, site, axis);
                            err_acc = err_acc.add_abs_up(fp.err).add_abs_up(fc.err);
                            for v in [fp.hi, fp.lo, fc.hi, fc.lo] {
                                if v.m != 0.0 {
                                    slab_peak = Some(slab_peak.map_or(v.e, |prev| prev.max(v.e)));
                                }
                            }
                        }
                    }
                    let raw_diff_sum = if let Some(init_peak) = slab_peak {
                        run_banded_sum(
                            init_peak,
                            err_acc,
                            &mut || budget.charge(slab_sites),
                            |band| {
                                for b in 0..outer_b {
                                    let b_off = k_off + b * stride_b;
                                    for a_i in 0..outer_a {
                                        let site = b_off + a_i * stride_a;
                                        let p = induction.plus(site)[axis];
                                        let fp = term_face_at(k, p, axis);
                                        let fc = term_face_at(k, site, axis);
                                        band.add_scaled(fp.hi);
                                        band.add_scaled(fp.lo);
                                        band.add_scaled(fc.hi.neg());
                                        band.add_scaled(fc.lo.neg());
                                    }
                                }
                            },
                        )?
                    } else {
                        ScaledPairErr::new(ScaledVal::ZERO, ScaledVal::ZERO, err_acc)
                    };
                    *t_slot = scale.mul_exact(area[axis].mul_exact(raw_diff_sum));
                }
                let mut slab_sum = ScaledPairErr::sum_slice(&term_sums[..term_count]);
                if any_lorentz_refined
                    || (lorentz_mid_b.is_some() && needs_err_refinement(slab_sum))
                {
                    // On a periodic grid `sum_{x_j, x_m} (d_j + d_m) == 0`, so summing Pass 1's
                    // uncompressed-Lorentz `total` across the transverse slab preserves exact
                    // single-axis divergence even when compressed Lorentz loads drop lower scales.
                    budget.charge(slab_sites)?;
                    let mut t_peak: Option<i32> = None;
                    let mut t_err = ScaledVal::ZERO;
                    for b in 0..outer_b {
                        let b_off = k_off + b * stride_b;
                        for a_i in 0..outer_a {
                            let t = self.press_mode_scaled[b_off + a_i * stride_a].re;
                            t_err = t_err.add_abs_up(t.err);
                            if t.hi.m != 0.0 {
                                t_peak = Some(t_peak.map_or(t.hi.e, |p| p.max(t.hi.e)));
                            }
                            if t.lo.m != 0.0 {
                                t_peak = Some(t_peak.map_or(t.lo.e, |p| p.max(t.lo.e)));
                            }
                        }
                    }
                    slab_sum = if let Some(init_peak) = t_peak {
                        run_banded_sum(
                            init_peak,
                            t_err,
                            &mut || budget.charge(slab_sites),
                            |band| {
                                for b in 0..outer_b {
                                    let b_off = k_off + b * stride_b;
                                    for a_i in 0..outer_a {
                                        let t = self.press_mode_scaled[b_off + a_i * stride_a].re;
                                        band.add_scaled(t.hi);
                                        band.add_scaled(t.lo);
                                    }
                                }
                            },
                        )?
                    } else {
                        ScaledPairErr::new(ScaledVal::ZERO, ScaledVal::ZERO, t_err)
                    };
                }
                if is_inconclusive(slab_sum) {
                    slab_inconclusive[axis] = true;
                }
                update_max_err(&mut slab_max_err[axis], slab_sum.err);
                if slab_sum.hi.m != 0.0 {
                    peak_slab[axis] =
                        Some(peak_slab[axis].map_or(slab_sum.hi.e, |prev| prev.max(slab_sum.hi.e)));
                }
                self.db_mode_scaled[k_slab][axis].re = slab_sum;
            }
            use_slab[axis] = any_lorentz_refined
                || peak_slab[axis].is_none_or(|es| peak_d[axis].is_some_and(|ed| es < ed));
            if use_slab[axis] {
                if slab_inconclusive[axis] {
                    any_inconclusive = true;
                }
                update_max_err(&mut max_total_err, slab_max_err[axis]);
            }
        }

        // Pass 3: restore exponents, select exact zero-wavenumber-filtered divergence mode for
        // each (q_0 != 0, q_1 != 0, q_2 != 0) mask, apply `base_ex / |k|^2`, and track peak.
        budget.charge(sites_u64)?;
        let restore_total = ScaledPairErr::from_scaled(ScaledVal::new(1.0, total_peak_e));
        let restore_plane =
            peak_plane.map(|p| ScaledPairErr::from_scaled(ScaledVal::new(1.0, p.unwrap_or(0))));
        let restore_d =
            peak_d.map(|p| ScaledPairErr::from_scaled(ScaledVal::new(1.0, p.unwrap_or(0))));
        self.press_mode_scaled[0] = ScaledC64::ZERO;
        let mut peak_p: Option<i32> = None;
        for i in 1..sites {
            let q = self.coordinates(i);
            let nz_count = usize::from(q[0] != 0) + usize::from(q[1] != 0) + usize::from(q[2] != 0);
            let d_hat = match nz_count {
                3 if use_total => ScaledC64::from_c64(self.mag_spec[i][0])?.mul_real(restore_total),
                3 => {
                    let mut sum = ScaledC64::ZERO;
                    for a in 0..3 {
                        if active[a] {
                            sum = sum.add(
                                ScaledC64::from_c64(self.press_spec[i][a])?.mul_real(restore_d[a]),
                            );
                        }
                    }
                    sum
                }
                2 => {
                    let zero_axis = if q[0] == 0 {
                        0
                    } else if q[1] == 0 {
                        1
                    } else {
                        2
                    };
                    if use_plane[zero_axis] {
                        if plane_fft_active[zero_axis] {
                            ScaledC64::from_c64(self.vel_spec[i][zero_axis])?
                                .mul_real(restore_plane[zero_axis])
                        } else {
                            ScaledC64::ZERO
                        }
                    } else {
                        let (j, m) = ((zero_axis + 1) % 3, (zero_axis + 2) % 3);
                        let mut sum = ScaledC64::ZERO;
                        for a in [j, m] {
                            if active[a] {
                                sum = sum.add(
                                    ScaledC64::from_c64(self.press_spec[i][a])?
                                        .mul_real(restore_d[a]),
                                );
                            }
                        }
                        sum
                    }
                }
                _ => {
                    let mut sum = ScaledC64::ZERO;
                    for a in 0..3 {
                        // Single-axis mode (q[a] != 0, other two 0): handled by Pass 3b if
                        // use_slab[a] (exact zero if peak_slab[a] is None). On 1D grids
                        // (`extents[a] == sites`) where Lorentz divergence was refined, read the
                        // authoritative total transform directly.
                        if q[a] != 0 && !use_slab[a] {
                            if any_lorentz_refined && self.extents[a] == sites {
                                sum = sum.add(
                                    ScaledC64::from_c64(self.mag_spec[i][0])?
                                        .mul_real(restore_total),
                                );
                            } else if active[a] {
                                sum = sum.add(
                                    ScaledC64::from_c64(self.press_spec[i][a])?
                                        .mul_real(restore_d[a]),
                                );
                            }
                        }
                    }
                    sum
                }
            };
            if d_hat.peak_exp().is_none() {
                self.press_mode_scaled[i] = ScaledC64::ZERO;
                continue;
            }
            let area2_ex = model.area2_ex();
            let base_v2 = base_ex.mul_exact(model.v2_ex());
            let k_sq_v2 = ScaledPairErr::sum_slice(&array::from_fn::<_, 3, _>(|a| {
                area2_ex[a].mul_exact(laplacian_s2(q[a], self.extents[a]))
            }));
            let p_mode = d_hat.mul_real(base_v2).div_real(k_sq_v2);
            if let Some(e) = p_mode.peak_exp() {
                peak_p = Some(peak_p.map_or(e, |p| p.max(e)));
            }
            self.press_mode_scaled[i] = p_mode;
        }

        // Pass 3b: transform pre-cancelled transverse slab sums for single-axis modes (reusing
        // `vel_spec`, which is no longer needed after Pass 3).
        let slab_fft_active: [bool; 3] = array::from_fn(|a| use_slab[a] && peak_slab[a].is_some());
        if slab_fft_active.into_iter().any(|x| x) {
            budget.charge(sites_u64)?;
            self.vel_spec.fill([Complex64::ZERO; 3]);
            let slab_shifts = peak_slab.map(|p| ScaledVal::new(1.0, -p.unwrap_or(0)));
            for axis in 0..3 {
                if !slab_fft_active[axis] {
                    continue;
                }
                let stride = strides[axis];
                budget.charge(self.extents[axis] as u64)?;
                for k in 0..self.extents[axis] {
                    let s = self.db_mode_scaled[k][axis].re;
                    if s.hi.m != 0.0 {
                        let val = s
                            .mul_scaled(slab_shifts[axis])
                            .to_f64_checked(HallCtStage::Solver)?;
                        self.vel_spec[k * stride][axis] = Complex64::from(val);
                    }
                }
            }
            self.fourier.transform(
                Direction::Forward,
                &mut self.vel_spec,
                slab_fft_active,
                Some(&mut *budget),
            )?;
            let restore_slab =
                peak_slab.map(|p| ScaledPairErr::from_scaled(ScaledVal::new(1.0, p.unwrap_or(0))));
            for axis in 0..3 {
                if !slab_fft_active[axis] {
                    continue;
                }
                let stride = strides[axis];
                let base_h2 = base_ex.mul_exact(model.h2_ex()[axis]);
                budget.charge((self.extents[axis] - 1) as u64)?;
                for q_a in 1..self.extents[axis] {
                    let idx = q_a * stride;
                    let d_hat =
                        ScaledC64::from_c64(self.vel_spec[idx][axis])?.mul_real(restore_slab[axis]);
                    if d_hat.peak_exp().is_none() {
                        continue;
                    }
                    let s2 = laplacian_s2(q_a, self.extents[axis]);
                    let p_mode = d_hat.mul_real(base_h2).div_real(s2);
                    if let Some(e) = p_mode.peak_exp() {
                        peak_p = Some(peak_p.map_or(e, |p| p.max(e)));
                    }
                    self.press_mode_scaled[idx] = p_mode;
                }
            }
        }
        if peak_p.is_none() && !skip_slab.into_iter().any(|x| x) {
            // `peak_total` was nonzero on a periodic divergence without skipped slab modes, so a
            // missing spectral peak means the selected transforms failed to represent the source.
            return Err(HallCtError::NonFinite(HallCtStage::Solver));
        }
        let active_axes =
            array::from_fn(|a| active[a] || (any_lorentz_refined && self.extents[a] > 1));
        Ok(PoissonModesSummary {
            peak_p,
            max_total_err,
            max_rhs_e: Some(max_d_e.max(total_peak_e)),
            any_inconclusive,
            active_axes,
            any_total_refined: any_lorentz_refined,
        })
    }

    /// Invert the exact linearized constant-guide Hall-Alfven midpoint operator on `(res_u, res_b)`,
    /// writing strictly transverse divergence-preserving corrections `(du_out, db_out)`.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn apply_preconditioner(
        &mut self,
        model: &CoupledHallModel,
        dt: f64,
        hall_guide_ex: [ScaledPairErr; 3],
        res_u: &[[f64; 3]],
        res_b: &[[f64; 3]],
        mean_du: [ScaledPairErr; 3],
        mean_db: [ScaledPairErr; 3],
        du_out: &mut [[f64; 3]],
        db_out: &mut [[f64; 3]],
        budget: &mut HallCtBudget,
    ) -> Result<(), HallCtError> {
        let sites = model.site_count();
        let sites_u64 = sites as u64;
        let h = model.spacing();
        let half_dt_ex = ScaledPairErr::from_f64(dt).mul_scaled(ScaledVal::new(1.0, -1));
        let a_u_ex = model.velocity_energy_scale_ex();
        let a_b_ex = model.flux_energy_scale_ex();
        let b_scale_ex: [ScaledPairErr; 3] =
            array::from_fn(|a| a_b_ex.mul_exact(ScaledPairErr::from_f64(h[a])));
        let inv_sqrt_mu_rho_ex = model.inv_sqrt_mu_rho_ex();
        let guide = model.guide();
        let nu = model.kinematic_viscosity();
        let eta = model.resistivity();

        // Pass 1: find independent per-component peak exponents for res_u and res_b.
        budget.charge(2 * sites_u64)?;
        let mut u_rhs_peak: [Option<i32>; 3] = [None; 3];
        let mut b_rhs_peak: [Option<i32>; 3] = [None; 3];
        for (ru, rb) in res_u.iter().zip(res_b.iter()) {
            for a in 0..3 {
                if ru[a] != 0.0 {
                    let e = a_u_ex.mul_exact(ScaledPairErr::from_f64(ru[a])).hi.e;
                    u_rhs_peak[a] = Some(u_rhs_peak[a].map_or(e, |p| p.max(e)));
                }
                if rb[a] != 0.0 {
                    let e = b_scale_ex[a].mul_exact(ScaledPairErr::from_f64(rb[a])).hi.e;
                    b_rhs_peak[a] = Some(b_rhs_peak[a].map_or(e, |p| p.max(e)));
                }
            }
        }

        // Pass 2: zero-fill outputs or populate independently per-axis rescaled FFT inputs.
        budget.charge(2 * sites_u64)?;
        if u_rhs_peak.iter().all(Option::is_none) && b_rhs_peak.iter().all(Option::is_none) {
            du_out.fill([0.0; 3]);
            db_out.fill([0.0; 3]);
            return Ok(());
        }
        let u_shift_in = u_rhs_peak.map(|p| ScaledVal::new(1.0, -p.unwrap_or(0)));
        let b_shift_in = b_rhs_peak.map(|p| ScaledVal::new(1.0, -p.unwrap_or(0)));
        for ((u_slot, b_slot), (ru, rb)) in self
            .vel_spec
            .iter_mut()
            .zip(self.mag_spec.iter_mut())
            .zip(res_u.iter().zip(res_b.iter()))
        {
            for a in 0..3 {
                let u_val = if ru[a] == 0.0 {
                    0.0
                } else {
                    a_u_ex
                        .mul_exact(ScaledPairErr::from_f64(ru[a]))
                        .mul_scaled(u_shift_in[a])
                        .to_f64_checked(HallCtStage::Solver)?
                };
                let b_val = if rb[a] == 0.0 {
                    0.0
                } else {
                    b_scale_ex[a]
                        .mul_exact(ScaledPairErr::from_f64(rb[a]))
                        .mul_scaled(b_shift_in[a])
                        .to_f64_checked(HallCtStage::Solver)?
                };
                u_slot[a] = Complex64::from(u_val);
                b_slot[a] = Complex64::from(b_val);
            }
        }
        self.fourier.transform(
            Direction::Forward,
            &mut self.vel_spec,
            [true; 3],
            Some(&mut *budget),
        )?;
        self.fourier.transform(
            Direction::Forward,
            &mut self.mag_spec,
            [true; 3],
            Some(&mut *budget),
        )?;

        // Pass 3: restore per-component exponents in ScaledC64, invert modes, and find output peaks.
        budget.charge(sites_u64)?;
        let u_restore =
            u_rhs_peak.map(|p| ScaledPairErr::from_scaled(ScaledVal::new(1.0, p.unwrap_or(0))));
        let b_restore =
            b_rhs_peak.map(|p| ScaledPairErr::from_scaled(ScaledVal::new(1.0, p.unwrap_or(0))));
        let mut u_out_peak: [Option<i32>; 3] = [None; 3];
        let mut b_out_peak: [Option<i32>; 3] = [None; 3];
        // Periodic internal forces and curls sum identically to zero, so the exact q = 0
        // preconditioner correction is the exact spatial mean `(mean_du, mean_db)` of
        // `(next - prev)`, kept separate from the rounded FFT DC mode to prevent stiff
        // butterfly cancellation from injecting spurious uniform flow or flux.
        self.du_mode_scaled[0] = [ScaledC64::ZERO; 3];
        self.db_mode_scaled[0] = [ScaledC64::ZERO; 3];
        for i in 1..sites {
            let q = self.coordinates(i);
            let phase: [Complex64; 3] = array::from_fn(|a| self.phases[a][q[a]]);
            let (du_mode, db_mode) = invert_coupled_mode(
                self.vel_spec[i],
                self.mag_spec[i],
                u_restore,
                b_restore,
                phase,
                h,
                guide,
                hall_guide_ex,
                inv_sqrt_mu_rho_ex,
                half_dt_ex,
                nu,
                eta,
            )?;
            for a in 0..3 {
                if let Some(e) = du_mode[a].peak_exp() {
                    u_out_peak[a] = Some(u_out_peak[a].map_or(e, |p| p.max(e)));
                }
                if let Some(e) = db_mode[a].peak_exp() {
                    b_out_peak[a] = Some(b_out_peak[a].map_or(e, |p| p.max(e)));
                }
            }
            self.du_mode_scaled[i] = du_mode;
            self.db_mode_scaled[i] = db_mode;
        }

        // Pass 4: shift per-component modal outputs to O(1) for inverse FFTs.
        budget.charge(2 * sites_u64)?;
        let u_in = u_out_peak.map(|p| ScaledVal::new(1.0, -p.unwrap_or(0)));
        let b_in = b_out_peak.map(|p| ScaledVal::new(1.0, -p.unwrap_or(0)));
        for i in 0..sites {
            for a in 0..3 {
                self.vel_spec[i][a] = self.du_mode_scaled[i][a].to_shifted_c64(u_in[a])?;
                self.mag_spec[i][a] = self.db_mode_scaled[i][a].to_shifted_c64(b_in[a])?;
            }
        }

        self.fourier.transform(
            Direction::Inverse,
            &mut self.vel_spec,
            [true; 3],
            Some(&mut *budget),
        )?;
        self.fourier.transform(
            Direction::Inverse,
            &mut self.mag_spec,
            [true; 3],
            Some(&mut *budget),
        )?;

        // Pass 5: undo per-component output exponent shifts, 1/sites, and physical normalization.
        budget.charge(2 * sites_u64)?;
        let sites_ex = ScaledPairErr::from_f64(sites as f64);
        let u_post: [ScaledPairErr; 3] = array::from_fn(|a| {
            ScaledPairErr::from_scaled(ScaledVal::new(1.0, u_out_peak[a].unwrap_or(0)))
                .div_exact(sites_ex.mul_exact(a_u_ex))
        });
        let b_post: [ScaledPairErr; 3] = array::from_fn(|a| {
            ScaledPairErr::from_scaled(ScaledVal::new(1.0, b_out_peak[a].unwrap_or(0)))
                .div_exact(sites_ex.mul_exact(b_scale_ex[a]))
        });
        for ((us, bs), (du, db)) in self
            .vel_spec
            .iter()
            .zip(self.mag_spec.iter())
            .zip(du_out.iter_mut().zip(db_out.iter_mut()))
        {
            for a in 0..3 {
                let u_re = check_finite(us[a].re, HallCtStage::Solver)?;
                let b_re = check_finite(bs[a].re, HallCtStage::Solver)?;
                let ac_u = if u_re == 0.0 || u_out_peak[a].is_none() {
                    ScaledPairErr::ZERO
                } else {
                    ScaledPairErr::from_f64(u_re).mul_exact(u_post[a])
                };
                let ac_b = if b_re == 0.0 || b_out_peak[a].is_none() {
                    ScaledPairErr::ZERO
                } else {
                    ScaledPairErr::from_f64(b_re).mul_exact(b_post[a])
                };
                du[a] = ScaledPairErr::sum_slice(&[ac_u, mean_du[a]])
                    .to_f64_checked(HallCtStage::Solver)?;
                db[a] = ScaledPairErr::sum_slice(&[ac_b, mean_db[a]])
                    .to_f64_checked(HallCtStage::Solver)?;
            }
        }
        Ok(())
    }
}

/// Exact inverse of the 4x4 transverse coupled Hall-Alfven midpoint block on a single Fourier mode.
#[allow(clippy::too_many_arguments)]
fn invert_coupled_mode(
    ru_raw: [Complex64; 3],
    rb_raw: [Complex64; 3],
    u_restore: [ScaledPairErr; 3],
    b_restore: [ScaledPairErr; 3],
    phase: [Complex64; 3],
    h: [f64; 3],
    guide: [f64; 3],
    hall_guide_ex: [ScaledPairErr; 3],
    inv_sqrt_mu_rho_ex: ScaledPairErr,
    half_dt_ex: ScaledPairErr,
    nu: f64,
    eta: f64,
) -> Result<([ScaledC64; 3], [ScaledC64; 3]), HallCtError> {
    if ru_raw == [Complex64::ZERO; 3] && rb_raw == [Complex64::ZERO; 3] {
        return Ok(([ScaledC64::ZERO; 3], [ScaledC64::ZERO; 3]));
    }
    let k: [f64; 3] = array::from_fn(|a| 2.0 * phase[a].im / h[a]);
    let length = norm(&k);
    let n_ex = k.map(|v| ScaledPairErr::from_f64(v / length));
    let k_ex: [ScaledPairErr; 3] = array::from_fn(|a| {
        ScaledPairErr::from_f64(2.0 * phase[a].im).div_exact(ScaledPairErr::from_f64(h[a]))
    });
    let k_sq_ex =
        ScaledPairErr::sum_slice(&array::from_fn::<_, 3, _>(|a| k_ex[a].mul_exact(k_ex[a])));
    let one = ScaledPairErr::from_f64(1.0);
    let alpha_u_ex = if nu == 0.0 {
        one
    } else {
        ScaledPairErr::sum_slice(&[
            one,
            half_dt_ex
                .mul_exact(ScaledPairErr::from_f64(nu))
                .mul_exact(k_sq_ex),
        ])
    };
    let alpha_b_ex = if eta == 0.0 {
        one
    } else {
        ScaledPairErr::sum_slice(&[
            one,
            half_dt_ex
                .mul_exact(ScaledPairErr::from_f64(eta))
                .mul_exact(k_sq_ex),
        ])
    };

    let alfven_proj_ex = ScaledPairErr::sum_slice(&array::from_fn::<_, 3, _>(|a| {
        ScaledPairErr::from_f64(guide[a])
            .mul_exact(ScaledPairErr::from_f64(phase[a].re))
            .mul_exact(k_ex[a])
    }));
    let gamma_ex = half_dt_ex
        .mul_exact(alfven_proj_ex)
        .mul_exact(inv_sqrt_mu_rho_ex);

    let hall_proj_ex = ScaledPairErr::sum_slice(&array::from_fn::<_, 3, _>(|a| {
        hall_guide_ex[a]
            .mul_exact(ScaledPairErr::from_f64(phase[a].re))
            .mul_exact(k_ex[a])
    }));
    let cos_prod_ex = ScaledPairErr::from_f64(phase[0].re)
        .mul_exact(ScaledPairErr::from_f64(phase[1].re))
        .mul_exact(ScaledPairErr::from_f64(phase[2].re));
    let beta_ex = half_dt_ex
        .mul_exact(ScaledPairErr::from_f64(length))
        .mul_exact(hall_proj_ex)
        .mul_exact(cos_prod_ex);

    // Direct cancellation-free 4x4 transverse inverse:
    //   delta = alpha_u * alpha_b + gamma^2, c = alpha_u * beta, r2 = delta^2 + c^2
    //   w_u = ((delta*alpha_b + c*beta)*r_u - gamma^2*beta*(n x r_u)
    //          + i*gamma*(delta*r_b + c*(n x r_b))) / r2
    //   w_b = (alpha_u*(delta*r_b + c*(n x r_b)) + i*gamma*(delta*r_u + c*(n x r_u))) / r2
    let inv = super::arithmetic::inverse(alpha_u_ex, alpha_b_ex, gamma_ex, beta_ex);
    let inv_r2_ex = one.div_exact(inv.denominator);
    let u_diag_ex = inv.u_diag.mul_exact(inv_r2_ex);
    let u_spin_ex = inv.u_spin.mul_exact(inv_r2_ex);
    let ub_diag_ex = inv.ub_diag.mul_exact(inv_r2_ex);
    let ub_spin_ex = inv.ub_spin.mul_exact(inv_r2_ex);
    let b_diag_ex = inv.b_diag.mul_exact(inv_r2_ex);
    let b_spin_ex = inv.b_spin.mul_exact(inv_r2_ex);

    let mut ru = [ScaledC64::ZERO; 3];
    let mut rb = [ScaledC64::ZERO; 3];
    for a in 0..3 {
        ru[a] = ScaledC64::from_c64(ru_raw[a])?
            .mul_real(u_restore[a])
            .mul_c64(phase[a]);
        rb[a] = ScaledC64::from_c64(rb_raw[a])?
            .mul_real(b_restore[a])
            .mul_c64(phase[a]);
    }
    let ru_perp = ScaledC64::transverse_project(ru, k_ex, k_sq_ex);
    let rb_perp = ScaledC64::transverse_project(rb, k_ex, k_sq_ex);
    let n_cross_ru: [ScaledC64; 3] = array::from_fn(|a| {
        let (j, m) = ((a + 1) % 3, (a + 2) % 3);
        ru_perp[m]
            .mul_real(n_ex[j])
            .sub(ru_perp[j].mul_real(n_ex[m]))
    });
    let n_cross_rb: [ScaledC64; 3] = array::from_fn(|a| {
        let (j, m) = ((a + 1) % 3, (a + 2) % 3);
        rb_perp[m]
            .mul_real(n_ex[j])
            .sub(rb_perp[j].mul_real(n_ex[m]))
    });
    let wu_perp: [ScaledC64; 3] = array::from_fn(|a| {
        ru_perp[a]
            .mul_real(u_diag_ex)
            .sub(n_cross_ru[a].mul_real(u_spin_ex))
            .add(rb_perp[a].mul_imag(ub_diag_ex))
            .add(n_cross_rb[a].mul_imag(ub_spin_ex))
    });
    let wb_perp: [ScaledC64; 3] = array::from_fn(|a| {
        rb_perp[a]
            .mul_real(b_diag_ex)
            .add(n_cross_rb[a].mul_real(b_spin_ex))
            .add(ru_perp[a].mul_imag(ub_diag_ex))
            .add(n_cross_ru[a].mul_imag(ub_spin_ex))
    });

    // Keep longitudinal pressure errors out of velocity updates; preserve transverse solenoidality.
    let du = array::from_fn(|a| wu_perp[a].mul_c64(phase[a].conj()));
    let db = array::from_fn(|a| wb_perp[a].mul_c64(phase[a].conj()));
    Ok((du, db))
}
