//! Scale-invariant reorthogonalized MGS2 Anderson(m) acceleration scratch and proposal engine.

use super::super::{
    HallCtBudget, HallCtError, HallCtStage,
    arith::{ScaledPairErr, ScaledVal, exact_mul_pair, exact_sum_pair, scale_pow2},
    try_vec_filled,
};
use super::MAX_ANDERSON_DEPTH;

#[derive(Clone, Debug)]
struct AndersonColumn {
    scale_exp: i32,
    vals: Vec<[f64; 3]>,
}

#[derive(Clone, Debug)]
pub(super) struct AndersonScratch {
    pub(super) capacity: usize,
    pub(super) active_depth: usize,
    has_prev: bool,
    pub(super) has_prev_iter: bool,
    total_diffs: usize,
    pub(super) prev_x: Vec<[f64; 3]>,
    prev_f: Vec<[ScaledPairErr; 3]>,
    cur_f: Vec<[f64; 3]>,
    dx: Vec<AndersonColumn>,
    df: Vec<AndersonColumn>,
    q: Vec<Vec<[f64; 3]>>,
}

impl AndersonScratch {
    pub(super) fn new(sites: usize, capacity: usize) -> Result<Self, HallCtError> {
        if capacity == 0 {
            return Ok(Self {
                capacity: 0,
                active_depth: 0,
                has_prev: false,
                has_prev_iter: false,
                total_diffs: 0,
                prev_x: Vec::new(),
                prev_f: Vec::new(),
                cur_f: Vec::new(),
                dx: Vec::new(),
                df: Vec::new(),
                q: Vec::new(),
            });
        }
        let mut dx = Vec::new();
        let mut df = Vec::new();
        let mut q = Vec::new();
        dx.try_reserve_exact(capacity)
            .map_err(|_| HallCtError::Allocation)?;
        df.try_reserve_exact(capacity)
            .map_err(|_| HallCtError::Allocation)?;
        q.try_reserve_exact(capacity)
            .map_err(|_| HallCtError::Allocation)?;
        for _ in 0..capacity {
            dx.push(AndersonColumn {
                scale_exp: i32::MIN,
                vals: try_vec_filled(sites, [0.0; 3])?,
            });
            df.push(AndersonColumn {
                scale_exp: i32::MIN,
                vals: try_vec_filled(sites, [0.0; 3])?,
            });
            q.push(try_vec_filled(sites, [0.0; 3])?);
        }
        Ok(Self {
            capacity,
            active_depth: capacity,
            has_prev: false,
            has_prev_iter: false,
            total_diffs: 0,
            prev_x: try_vec_filled(sites, [0.0; 3])?,
            prev_f: try_vec_filled(sites, [ScaledPairErr::ZERO; 3])?,
            cur_f: try_vec_filled(sites, [0.0; 3])?,
            dx,
            df,
            q,
        })
    }

    pub(super) fn reset_step(&mut self) {
        self.has_prev = false;
        self.has_prev_iter = false;
        self.total_diffs = 0;
    }

    pub(super) fn reset_history(&mut self) {
        self.has_prev = false;
        self.total_diffs = 0;
    }

    /// Update ring history and attempt a scale-invariant MGS2 Anderson(m) trial proposal.
    ///
    /// Bills one credit per site before each full-grid scan (polling cancellation each
    /// time). Returns `Ok(true)` if a finite, bounded Anderson trial differing from
    /// `trial_flux` was written into `next_trial`; returns `Ok(false)` to signal clean
    /// fallback to exact relaxed Picard.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn propose(
        &mut self,
        omega: f64,
        omega_s: ScaledVal,
        trial_flux: &[[f64; 3]],
        g_flux: &[[ScaledPairErr; 3]],
        next_trial: &mut [[f64; 3]],
        budget: &mut HallCtBudget,
        charge_passes: &impl Fn(&mut HallCtBudget, u64) -> Result<(), HallCtError>,
    ) -> Result<bool, HallCtError> {
        let depth = self.active_depth;
        if depth == 0 {
            return Ok(false);
        }
        let f_at = |site: usize, a: usize| -> ScaledPairErr {
            let x_ex = ScaledPairErr::from_f64(trial_flux[site][a]);
            ScaledPairErr::sum_slice(&[g_flux[site][a], x_ex.neg()])
        };

        if !self.has_prev {
            charge_passes(budget, 1)?;
            for (site, pf) in self.prev_f.iter_mut().enumerate() {
                for (a, slot) in pf.iter_mut().enumerate() {
                    *slot = f_at(site, a);
                }
            }
            self.has_prev = true;
            return Ok(false);
        }

        // Pass 1: determine block exponents for f_k, dx = x_k - x_{k-1}, df = f_k - f_{k-1}.
        charge_passes(budget, 1)?;
        let (mut f_peak, mut dx_peak, mut df_peak) = (i32::MIN, i32::MIN, i32::MIN);
        for (site, x) in trial_flux.iter().enumerate() {
            for (a, &xa) in x.iter().enumerate() {
                let fk = f_at(site, a);
                if fk.hi.m != 0.0 {
                    f_peak = f_peak.max(fk.hi.e);
                }
                let dx_hi = exact_sum_pair(xa, -self.prev_x[site][a]).0;
                if dx_hi.m != 0.0 {
                    dx_peak = dx_peak.max(dx_hi.e);
                }
                let df_hi = ScaledPairErr::sum_slice(&[fk, self.prev_f[site][a].neg()]).hi;
                if df_hi.m != 0.0 {
                    df_peak = df_peak.max(df_hi.e);
                }
            }
        }

        // Pass 2: store normalized (dx, df) into ring slot, normalize cur_f, and update prev.
        charge_passes(budget, 1)?;
        let slot = self.total_diffs % depth;
        self.total_diffs += 1;
        let active = self.total_diffs.min(depth);
        self.dx[slot].scale_exp = dx_peak;
        self.df[slot].scale_exp = df_peak;
        let norm_sv = |sv: ScaledVal, peak: i32| -> f64 {
            if sv.m == 0.0 || peak == i32::MIN {
                return 0.0;
            }
            let diff = sv.e.saturating_sub(peak);
            if diff < -1075 {
                0.0
            } else {
                scale_pow2(sv.m, diff)
            }
        };
        for (site, x) in trial_flux.iter().enumerate() {
            for (a, &xa) in x.iter().enumerate() {
                let fk = f_at(site, a);
                let dx_hi = exact_sum_pair(xa, -self.prev_x[site][a]).0;
                let df_hi = ScaledPairErr::sum_slice(&[fk, self.prev_f[site][a].neg()]).hi;
                self.cur_f[site][a] = norm_sv(fk.hi, f_peak);
                self.dx[slot].vals[site][a] = norm_sv(dx_hi, dx_peak);
                self.df[slot].vals[site][a] = norm_sv(df_hi, df_peak);
                self.prev_f[site][a] = fk;
            }
        }
        if f_peak == i32::MIN {
            self.reset_history();
            return Ok(false);
        }

        let dot_buf = |u: &[[f64; 3]], v: &[[f64; 3]]| -> f64 {
            let mut sum = 0.0_f64;
            for (ur, vr) in u.iter().zip(v.iter()) {
                sum += ur[0] * vr[0] + ur[1] * vr[1] + ur[2] * vr[2];
            }
            sum
        };

        let mut kept = 0usize;
        let mut kept_slot = [0usize; MAX_ANDERSON_DEPTH];
        let mut r_mat = [[0.0_f64; MAX_ANDERSON_DEPTH]; MAX_ANDERSON_DEPTH];
        for c in 0..active {
            let s = (self.total_diffs - 1 - c) % depth;
            if self.df[s].scale_exp == i32::MIN {
                continue;
            }
            charge_passes(budget, 1)?;
            let mut orig_sq = 0.0_f64;
            for (dst, &src) in self.q[kept].iter_mut().zip(self.df[s].vals.iter()) {
                *dst = src;
                orig_sq += src[0] * src[0] + src[1] * src[1] + src[2] * src[2];
            }
            let orig_norm = orig_sq.sqrt();
            if !(orig_norm > 0.0 && orig_norm.is_finite()) {
                continue;
            }
            for row_r in r_mat.iter_mut().take(kept) {
                row_r[kept] = 0.0;
            }
            for _pass in 0..2 {
                for p in 0..kept {
                    charge_passes(budget, 1)?;
                    let (q_prev, q_cur) = self.q.split_at_mut(kept);
                    let h = dot_buf(&q_prev[p], &q_cur[0]);
                    r_mat[p][kept] += h;
                    charge_passes(budget, 1)?;
                    for (cur, prev) in q_cur[0].iter_mut().zip(q_prev[p].iter()) {
                        cur[0] -= h * prev[0];
                        cur[1] -= h * prev[1];
                        cur[2] -= h * prev[2];
                    }
                }
            }
            charge_passes(budget, 1)?;
            let norm = dot_buf(&self.q[kept], &self.q[kept]).sqrt();
            if norm.is_finite() && norm > 1e-12 * orig_norm {
                charge_passes(budget, 1)?;
                r_mat[kept][kept] = norm;
                let inv = 1.0 / norm;
                for row in &mut self.q[kept] {
                    row[0] *= inv;
                    row[1] *= inv;
                    row[2] *= inv;
                }
                kept_slot[kept] = s;
                kept += 1;
            }
        }
        if kept == 0 {
            self.reset_history();
            return Ok(false);
        }

        let mut rhs = [0.0_f64; MAX_ANDERSON_DEPTH];
        for (p, slot_rhs) in rhs.iter_mut().take(kept).enumerate() {
            charge_passes(budget, 1)?;
            *slot_rhs = dot_buf(&self.q[p], &self.cur_f);
            if !slot_rhs.is_finite() {
                self.reset_history();
                return Ok(false);
            }
        }
        let mut u_vec = [0.0_f64; MAX_ANDERSON_DEPTH];
        for i in (0..kept).rev() {
            let mut acc = rhs[i];
            for j in (i + 1)..kept {
                acc -= r_mat[i][j] * u_vec[j];
            }
            let val = acc / r_mat[i][i];
            if !val.is_finite() || val.abs() > 1e6 {
                self.reset_history();
                return Ok(false);
            }
            u_vec[i] = val;
        }

        const MAX_SHIFT: i32 = 1_000_000;
        let mut w_x = [ScaledVal::ZERO; MAX_ANDERSON_DEPTH];
        let mut w_f = [ScaledVal::ZERO; MAX_ANDERSON_DEPTH];
        for p in 0..kept {
            let s = kept_slot[p];
            if f_peak.abs() > MAX_SHIFT {
                self.reset_history();
                return Ok(false);
            }
            let (wf0, _) = exact_mul_pair(omega_s, ScaledVal::from_f64(-u_vec[p]));
            w_f[p] = wf0.scale_exp(f_peak);
            if self.dx[s].scale_exp != i32::MIN {
                let Some(shift) = f_peak
                    .checked_sub(self.df[s].scale_exp)
                    .and_then(|d| d.checked_add(self.dx[s].scale_exp))
                else {
                    self.reset_history();
                    return Ok(false);
                };
                if shift.abs() > MAX_SHIFT {
                    self.reset_history();
                    return Ok(false);
                }
                w_x[p] = ScaledVal::from_f64(-u_vec[p]).scale_exp(shift);
            }
        }

        charge_passes(budget, 1)?;
        let mut changed = false;
        let mut differs_prev = false;
        let mut vals = [ScaledVal::ZERO; 2 * (1 + 2 * MAX_ANDERSON_DEPTH)];
        for (site, out_row) in next_trial.iter_mut().enumerate() {
            for (a, dst) in out_row.iter_mut().enumerate() {
                let (g, prev, prev_iter) =
                    (g_flux[site][a], trial_flux[site][a], self.prev_x[site][a]);
                let base = if omega == 1.0 {
                    g
                } else {
                    let b1_ex = ScaledPairErr::from_f64(prev);
                    let step = ScaledPairErr::sum_slice(&[g, b1_ex.neg()]).mul_scaled(omega_s);
                    ScaledPairErr::sum_slice(&[b1_ex, step])
                };
                vals[0] = base.hi;
                vals[1] = base.lo;
                let mut n = 2usize;
                for p in 0..kept {
                    let s = kept_slot[p];
                    let dx_v = self.dx[s].vals[site][a];
                    if w_x[p].m != 0.0 && dx_v != 0.0 {
                        let (p0, p1) = exact_mul_pair(w_x[p], ScaledVal::from_f64(dx_v));
                        vals[n] = p0;
                        vals[n + 1] = p1;
                        n += 2;
                    }
                    let df_v = self.df[s].vals[site][a];
                    if w_f[p].m != 0.0 && df_v != 0.0 {
                        let (p0, p1) = exact_mul_pair(w_f[p], ScaledVal::from_f64(df_v));
                        vals[n] = p0;
                        vals[n + 1] = p1;
                        n += 2;
                    }
                }
                let Ok(val) = ScaledPairErr::sum_exact_vals(&vals[..n], base.err)
                    .to_f64_checked(HallCtStage::Solver)
                else {
                    self.reset_history();
                    return Ok(false);
                };
                *dst = val;
                changed |= val != prev;
                differs_prev |= val != prev_iter;
            }
        }
        if !changed || !differs_prev {
            self.reset_history();
            return Ok(false);
        }
        Ok(true)
    }
}
