//! Exponent-scaled (`ScaledPairErr`) fixed-guide tangent, divergence, and energy operators
//! for coupled Hall-Alfven residual acceptance and energy accounting.

use std::array;

use super::{CoupledHallModel, arithmetic::motion};
use crate::hall_ct::{
    HallCtBudget, HallCtError, HallCtStage,
    arith::{ScaledPairErr, ScaledVal, exact_mul_pair, exact_sum_pair, run_banded_sum},
};

/// Compute unrounded doubled motional edge voltage `m = 2 M u` in `ScaledPairErr`.
pub(super) fn motional_voltage_doubled_scaled(
    model: &CoupledHallModel,
    velocity: &[[ScaledPairErr; 3]],
    out: &mut [[ScaledPairErr; 3]],
) {
    let induction = model.induction();
    let [lx, ly, lz] = model.motion_left_ex();
    let [rx, ry, rz] = model.motion_right_ex();
    for (site, out_row) in out.iter_mut().enumerate() {
        let [xm, ym, zm] = induction.minus(site);
        let [cx, cy, cz] = velocity[site];
        let [_, xy, xz] = velocity[xm];
        let [yx, _, yz] = velocity[ym];
        let [zx, zy, _] = velocity[zm];
        *out_row = [
            motion(lx, cy, zy, rx, cz, yz),
            motion(ly, cz, xz, ry, cx, zx),
            motion(lz, cx, yx, rz, cy, xy),
        ];
    }
}

/// True when `v.err` can affect the rounded binary64 value of `v` (`|err| >= 2^-56 * |v|`, or
/// `v.hi == 0` with nonzero `err`), indicating intermediate `current_scaled` compression loss.
#[inline]
fn needs_lorentz_refinement(v: ScaledPairErr) -> bool {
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

/// Emit every exact `ScaledVal` term of the triple product `a * b * c` (for zero-error 2-word
/// factors `a`, `b`, `c`).
fn for_each_triple_word(
    a: ScaledPairErr,
    b: ScaledPairErr,
    c: ScaledPairErr,
    mut emit: impl FnMut(ScaledVal),
) {
    for av in [a.hi, a.lo] {
        if av.m == 0.0 {
            continue;
        }
        for bv in [b.hi, b.lo] {
            if bv.m == 0.0 {
                continue;
            }
            let (p, q) = exact_mul_pair(av, bv);
            for pv in [p, q] {
                if pv.m == 0.0 {
                    continue;
                }
                for cv in [c.hi, c.lo] {
                    if cv.m == 0.0 {
                        continue;
                    }
                    let (r, s) = exact_mul_pair(pv, cv);
                    if r.m != 0.0 {
                        emit(r);
                    }
                    if s.m != 0.0 {
                        emit(s);
                    }
                }
            }
        }
    }
}

/// Emit all 16 exact `(guide_fac, h2_fac, mid_b_val)` terms of `L_a(site)` directly from
/// uncompressed `mid_b`, bypassing intermediate 106-bit compression of `current`.
fn for_each_lorentz_term(
    model: &CoupledHallModel,
    mid_b: &[[ScaledPairErr; 3]],
    site: usize,
    a: usize,
    mut visit: impl FnMut(ScaledPairErr, ScaledPairErr, ScaledPairErr),
) {
    let induction = model.induction();
    let plus = induction.plus(site);
    let h2 = model.h2_ex();
    let m_left = model.motion_left_ex();
    let m_right = model.motion_right_ex();
    let (j, k) = ((a + 1) % 3, (a + 2) % 3);

    // Term 1: +motion_right[j] * (J_j(site) + J_j(site + e_k))
    let coeff_r = m_right[j];
    if coeff_r.hi.m != 0.0 {
        let (j1, j2) = ((j + 1) % 3, (j + 2) % 3);
        for q in [site, plus[k]] {
            let mq = induction.minus(q);
            visit(coeff_r, h2[j2], mid_b[q][j2]);
            visit(coeff_r, h2[j2], mid_b[mq[j1]][j2].neg());
            visit(coeff_r, h2[j1], mid_b[q][j1].neg());
            visit(coeff_r, h2[j1], mid_b[mq[j2]][j1]);
        }
    }

    // Term 2: -motion_left[k] * (J_k(site) + J_k(site + e_j))
    let coeff_l = m_left[k].neg();
    if coeff_l.hi.m != 0.0 {
        let (k1, k2) = ((k + 1) % 3, (k + 2) % 3);
        for q in [site, plus[j]] {
            let mq = induction.minus(q);
            visit(coeff_l, h2[k2], mid_b[q][k2]);
            visit(coeff_l, h2[k2], mid_b[mq[k1]][k2].neg());
            visit(coeff_l, h2[k1], mid_b[q][k1].neg());
            visit(coeff_l, h2[k1], mid_b[mq[k2]][k1]);
        }
    }
}

/// Recompute `L_a(site)` directly from uncompressed `mid_b` via exact triple-product banded sum.
fn lorentz_site_uncompressed(
    model: &CoupledHallModel,
    mid_b: &[[ScaledPairErr; 3]],
    site: usize,
    a: usize,
    budget: &mut HallCtBudget,
) -> Result<ScaledPairErr, HallCtError> {
    budget.charge(1)?;
    let mut peak: Option<i32> = None;
    for_each_lorentz_term(model, mid_b, site, a, |g, h2, b| {
        for_each_triple_word(g, h2, b, |w| {
            peak = Some(peak.map_or(w.e, |p| p.max(w.e)));
        });
    });
    let Some(init_peak) = peak else {
        return Ok(ScaledPairErr::ZERO);
    };
    run_banded_sum(
        init_peak,
        ScaledVal::ZERO,
        &mut || budget.charge(1),
        |band| {
            for_each_lorentz_term(model, mid_b, site, a, |g, h2, b| {
                for_each_triple_word(g, h2, b, |w| band.add_scaled(w));
            });
        },
    )
}

/// Verify via exact uncompressed banded sums whether `div(A (u1 - u0)) == 0` everywhere.
/// Only invoked on the rare path where `solve_pressure` observes zero center with nonzero `.err`.
pub(super) fn du_divergence_is_exact_zero(
    model: &CoupledHallModel,
    u0: &[[f64; 3]],
    u1: &[[f64; 3]],
    budget: &mut HallCtBudget,
) -> Result<bool, HallCtError> {
    let sites = model.site_count();
    let induction = model.induction();
    let area = model.area_ex();
    budget.charge(sites as u64)?;
    for site in 0..sites {
        let plus = induction.plus(site);
        let mut peak: Option<i32> = None;
        let visit_du = |emit: &mut dyn FnMut(ScaledVal)| {
            for a in 0..3 {
                let p = plus[a];
                if p == site {
                    continue;
                }
                let aa = area[a];
                let terms = [
                    ScaledVal::from_f64(u1[p][a]),
                    ScaledVal::from_f64(-u0[p][a]),
                    ScaledVal::from_f64(-u1[site][a]),
                    ScaledVal::from_f64(u0[site][a]),
                ];
                for av in [aa.hi, aa.lo] {
                    if av.m == 0.0 {
                        continue;
                    }
                    for tv in terms {
                        if tv.m == 0.0 {
                            continue;
                        }
                        let (r, s) = exact_mul_pair(av, tv);
                        if r.m != 0.0 {
                            emit(r);
                        }
                        if s.m != 0.0 {
                            emit(s);
                        }
                    }
                }
            }
        };
        visit_du(&mut |w| {
            peak = Some(peak.map_or(w.e, |p| p.max(w.e)));
        });
        let Some(init_peak) = peak else {
            continue;
        };
        let exact = run_banded_sum(
            init_peak,
            ScaledVal::ZERO,
            &mut || budget.charge(1),
            |band| {
                visit_du(&mut |w| band.add_scaled(w));
            },
        )?;
        if exact.hi.m != 0.0 || exact.lo.m != 0.0 || exact.err.m != 0.0 {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Visit every exact quadruple-product word of `div(A L)[site]` directly from uncompressed `mid_b`.
pub(super) fn visit_lorentz_div_words(
    model: &CoupledHallModel,
    mid_b: &[[ScaledPairErr; 3]],
    site: usize,
    emit: &mut dyn FnMut(ScaledVal),
) {
    let induction = model.induction();
    let area = model.area_ex();
    let plus = induction.plus(site);
    for a in 0..3 {
        let p = plus[a];
        if p == site {
            continue;
        }
        let aa = area[a];
        for av in [aa.hi, aa.lo] {
            if av.m == 0.0 {
                continue;
            }
            for (q, sign) in [(p, 1.0), (site, -1.0)] {
                let a_signed = ScaledVal::new(av.m * sign, av.e);
                for_each_lorentz_term(model, mid_b, q, a, |g, h2, b| {
                    for_each_triple_word(g, h2, b, |w| {
                        let (r, s) = exact_mul_pair(a_signed, w);
                        if r.m != 0.0 {
                            emit(r);
                        }
                        if s.m != 0.0 {
                            emit(s);
                        }
                    });
                });
            }
        }
    }
}

/// Compute exact uncompressed `div(A L)[site]` directly from `mid_b` via quadruple-product
/// banded sum, bypassing intermediate 106-bit compression of `current` and `lorentz_2l`.
pub(super) fn lorentz_div_site_uncompressed(
    model: &CoupledHallModel,
    mid_b: &[[ScaledPairErr; 3]],
    site: usize,
    budget: &mut HallCtBudget,
) -> Result<ScaledPairErr, HallCtError> {
    let mut peak: Option<i32> = None;
    visit_lorentz_div_words(model, mid_b, site, &mut |w| {
        peak = Some(peak.map_or(w.e, |p| p.max(w.e)));
    });
    let Some(init_peak) = peak else {
        return Ok(ScaledPairErr::ZERO);
    };
    run_banded_sum(
        init_peak,
        ScaledVal::ZERO,
        &mut || budget.charge(1),
        |band| {
            visit_lorentz_div_words(model, mid_b, site, &mut |w| band.add_scaled(w));
        },
    )
}

/// Verify via exact uncompressed quadruple-product banded sums whether `div(A L) == 0` everywhere.
/// Only invoked on the rare path where `solve_pressure` observes zero center with nonzero `.err`.
pub(super) fn lorentz_divergence_is_exact_zero(
    model: &CoupledHallModel,
    mid_b: &[[ScaledPairErr; 3]],
    budget: &mut HallCtBudget,
) -> Result<bool, HallCtError> {
    let sites = model.site_count();
    budget.charge(sites as u64)?;
    for site in 0..sites {
        let exact = lorentz_div_site_uncompressed(model, mid_b, site, budget)?;
        if exact.hi.m != 0.0 || exact.lo.m != 0.0 || exact.err.m != 0.0 {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Compute unrounded doubled Lorentz face load `L = -2 M^T q` from `current_scaled`, falling back
/// per-component to exact uncompressed triple products from `mid_b` whenever intermediate
/// `current_scaled` compression makes `L` inconclusive.
pub(super) fn lorentz_load_doubled_scaled(
    model: &CoupledHallModel,
    current: &[[ScaledPairErr; 3]],
    mid_b: &[[ScaledPairErr; 3]],
    out: &mut [[ScaledPairErr; 3]],
    budget: &mut HallCtBudget,
) -> Result<(), HallCtError> {
    let induction = model.induction();
    let [lx, ly, lz] = model.motion_left_ex();
    let [rx, ry, rz] = model.motion_right_ex();
    for (site, out_row) in out.iter_mut().enumerate() {
        let [xp, yp, zp] = induction.plus(site);
        let [cx, cy, cz] = current[site];
        let [_, xy, xz] = current[xp];
        let [yx, _, yz] = current[yp];
        let [zx, zy, _] = current[zp];
        let s = |a: ScaledPairErr, b: ScaledPairErr| ScaledPairErr::sum_slice(&[a, b]);
        let mut row = [
            ScaledPairErr::bilinear_diff(ry, s(cy, zy), lz, s(cz, yz)),
            ScaledPairErr::bilinear_diff(rz, s(cz, xz), lx, s(cx, zx)),
            ScaledPairErr::bilinear_diff(rx, s(cx, yx), ly, s(cy, xy)),
        ];
        for (a, val) in row.iter_mut().enumerate() {
            if needs_lorentz_refinement(*val) {
                *val = lorentz_site_uncompressed(model, mid_b, site, a, budget)?;
            }
        }
        *out_row = row;
    }
    Ok(())
}

/// Compute unrounded viscous face force `-sum_b A_b^2 d_b^T d_b u` in `ScaledPairErr`.
pub(super) fn viscous_force_scaled(
    model: &CoupledHallModel,
    velocity: &[[ScaledPairErr; 3]],
    out: &mut [[ScaledPairErr; 3]],
) {
    if model.kinematic_viscosity() == 0.0 {
        out.fill([ScaledPairErr::ZERO; 3]);
        return;
    }
    let induction = model.induction();
    let area2 = model.area2_ex();
    for (site, out_row) in out.iter_mut().enumerate() {
        let plus = induction.plus(site);
        let minus = induction.minus(site);
        let c = velocity[site];
        *out_row = array::from_fn(|a| {
            let mut terms = [ScaledPairErr::ZERO; 3];
            for b in 0..3 {
                let (p, m) = (plus[b], minus[b]);
                if p == site {
                    continue;
                }
                let two_c_neg = c[a].mul_scaled(ScaledVal::new(-1.0, 1));
                let lap = ScaledPairErr::sum_slice(&[velocity[p][a], velocity[m][a], two_c_neg]);
                terms[b] = area2[b].mul_exact(lap);
            }
            ScaledPairErr::sum_slice(&terms)
        });
    }
}

/// Compute unrounded pressure face force `A_a * (p[q - e_a] - p[q])` in `ScaledPairErr`.
pub(super) fn pressure_force_scaled(
    model: &CoupledHallModel,
    pressure: &[f64],
    out: &mut [[ScaledPairErr; 3]],
) {
    let induction = model.induction();
    let area = model.area_ex();
    for (site, out_row) in out.iter_mut().enumerate() {
        let minus = induction.minus(site);
        let pc = pressure[site];
        *out_row = array::from_fn(|a| {
            let m = minus[a];
            if m == site {
                ScaledPairErr::ZERO
            } else {
                let diff = ScaledPairErr::from_pair(exact_sum_pair(pressure[m], -pc));
                area[a].mul_exact(diff)
            }
        });
    }
}

/// Compute exact scaled velocity divergence `div(A u)[site]` via joint `dot_exact`
/// so cross-axis cancellations survive before any rounding.
#[inline]
fn site_velocity_divergence_ex(
    model: &CoupledHallModel,
    velocity: &[[f64; 3]],
    site: usize,
) -> ScaledPairErr {
    let plus = model.induction().plus(site);
    let area = model.area_ex();
    let c = velocity[site];
    let pairs: [(ScaledPairErr, ScaledPairErr); 3] = array::from_fn(|a| {
        let p = plus[a];
        if p == site {
            (ScaledPairErr::ZERO, ScaledPairErr::ZERO)
        } else {
            let diff = ScaledPairErr::from_pair(exact_sum_pair(velocity[p][a], -c[a]));
            (area[a], diff)
        }
    });
    ScaledPairErr::dot_exact(&pairs)
}

/// Exact scaled zero test for `div(A u) == 0` everywhere, avoiding `f64` overflow on huge
/// alternating velocities before projection.
pub(super) fn velocity_divergence_is_zero(model: &CoupledHallModel, velocity: &[[f64; 3]]) -> bool {
    (0..model.site_count()).all(|site| {
        site_velocity_divergence_ex(model, velocity, site)
            .abs_up()
            .m
            == 0.0
    })
}

/// Outward upper bound on `max_q |div(A u)[q]|` in m^3/s.
pub(super) fn max_velocity_divergence_up(
    model: &CoupledHallModel,
    velocity: &[[f64; 3]],
) -> Result<f64, HallCtError> {
    let mut max_div = 0.0_f64;
    for site in 0..model.site_count() {
        let div = site_velocity_divergence_ex(model, velocity, site);
        max_div = max_div.max(div.abs_up().to_abs_f64_up(HallCtStage::Operator)?);
    }
    Ok(max_div)
}

/// Convert a `ScaledPairErr` enclosure to finite `f64`, refusing if either nearest-even endpoint
/// of `hi + lo +- err` crosses the binary64 overflow boundary.
pub(super) fn checked_enclosure_f64(
    val: ScaledPairErr,
    stage: HallCtStage,
) -> Result<f64, HallCtError> {
    let (lo, hi) = val.to_f64_ne_bounds(stage);
    lo?;
    hi?;
    val.to_f64_checked(stage)
}

/// Physical kinetic energy `(rho V / 2) ||u||^2` in J, scaled in `ScaledPairErr` before `f64`.
pub(super) fn kinetic_energy_scaled(
    model: &CoupledHallModel,
    velocity: &[[f64; 3]],
) -> Result<f64, HallCtError> {
    let mut sum = ScaledPairErr::ZERO;
    for row in velocity {
        for &v in row {
            let s = ScaledPairErr::from_f64(v);
            sum = ScaledPairErr::sum_slice(&[sum, s.mul_exact(s)]);
        }
    }
    checked_enclosure_f64(
        sum.mul_exact(model.rho_v_ex().mul_scaled(ScaledVal::new(1.0, -1))),
        HallCtStage::Energy,
    )
}

/// Physical magnetic energy `(1 / (2 mu V)) sum_a h_a^2 b_a^2` in J, scaled before `f64`.
pub(super) fn magnetic_energy_scaled(
    model: &CoupledHallModel,
    flux: &[[f64; 3]],
) -> Result<f64, HallCtError> {
    let h2 = model.h2_ex();
    let mut axis_sum = [ScaledPairErr::ZERO; 3];
    for row in flux {
        for (slot, &v) in axis_sum.iter_mut().zip(row.iter()) {
            let s = ScaledPairErr::from_f64(v);
            *slot = ScaledPairErr::sum_slice(&[*slot, s.mul_exact(s)]);
        }
    }
    let num =
        ScaledPairErr::sum_slice(&array::from_fn::<_, 3, _>(|a| axis_sum[a].mul_exact(h2[a])));
    checked_enclosure_f64(
        num.div_exact(model.mu_v_ex().mul_scaled(ScaledVal::new(1.0, 1))),
        HallCtStage::Energy,
    )
}

/// Exact `ScaledPairErr` inner product `<lhs, rhs>`.
pub(super) fn scaled_vector_dot(
    lhs: &[[ScaledPairErr; 3]],
    rhs: &[[ScaledPairErr; 3]],
) -> ScaledPairErr {
    let mut sum = ScaledPairErr::ZERO;
    for (l_row, r_row) in lhs.iter().zip(rhs.iter()) {
        for (&l, &r) in l_row.iter().zip(r_row.iter()) {
            sum = ScaledPairErr::sum_slice(&[sum, l.mul_exact(r)]);
        }
    }
    sum
}

/// Exact `ScaledPairErr` Hodge inner product `<diag(h^2) lhs, rhs>`.
pub(super) fn scaled_hodge_dot(
    h2_ex: &[ScaledPairErr; 3],
    lhs: &[[ScaledPairErr; 3]],
    rhs: &[[ScaledPairErr; 3]],
) -> ScaledPairErr {
    let mut axis_sum = [ScaledPairErr::ZERO; 3];
    for (l_row, r_row) in lhs.iter().zip(rhs.iter()) {
        for (slot, (&l, &r)) in axis_sum.iter_mut().zip(l_row.iter().zip(r_row.iter())) {
            *slot = ScaledPairErr::sum_slice(&[*slot, l.mul_exact(r)]);
        }
    }
    ScaledPairErr::sum_slice(&array::from_fn::<_, 3, _>(|a| {
        axis_sum[a].mul_exact(h2_ex[a])
    }))
}
