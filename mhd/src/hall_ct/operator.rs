mod diagnostics;
mod exact_ratios;

use std::array;

use super::{
    HallCtError, HallCtModel, HallCtStage,
    arith::{ScaledPairErr, ScaledVal, StackExactSum, exact_mul_pair, exact_sum_pair, split_pow2},
};

#[cfg(any(test, feature = "rlvr"))]
pub(crate) use diagnostics::magnetic_energy_fluctuation_gap;
pub(crate) use diagnostics::{
    energy_minus_external_num, external_work, magnetic_energy, magnetic_energy_fluctuation,
    max_abs_scaled, model_volume_exact, ohmic_dissipation_v, ohmic_power_exact,
};
#[cfg(test)]
pub(crate) use diagnostics::{hall_emf_bilinear_bound, max_abs};
pub(crate) use exact_ratios::{
    cmp_terms_sq_exact, exact_cell_b_num_terms, exact_edge_j_num_terms, exact_volume_den_terms,
    round_exact_ratio, scaled_norm3,
};

pub(crate) fn exact_guide_flux(flux: &[[f64; 3]]) -> Result<[f64; 3], HallCtError> {
    let mut sums: [_; 3] = array::from_fn(|_| StackExactSum::new());
    for row in flux {
        for (s, &v) in sums.iter_mut().zip(row) {
            s.add(v);
        }
    }
    let count = u64::try_from(flux.len()).map_err(|_| HallCtError::SiteCountOverflow)?;
    let div = |s: &StackExactSum| s.div_u64_to_f64(count, HallCtStage::Operator);
    Ok([div(&sums[0])?, div(&sums[1])?, div(&sums[2])?])
}

/// Exact discrete divergence `max_q |sum_a (b[q + e_a, a] - b[q, a])|` in Wb.
pub(crate) fn max_divergence(model: &HallCtModel, flux: &[[f64; 3]]) -> Result<f64, HallCtError> {
    let mut max_div = 0.0_f64;
    for site in 0..model.site_count() {
        let (plus, c, mut sum) = (model.plus(site), flux[site], StackExactSum::new());
        for a in 0..3 {
            sum.add(flux[plus[a]][a]);
            sum.add(-c[a]);
        }
        let d = sum.to_abs_scaled_up(0);
        max_div = max_div.max(d.to_abs_f64_up(HallCtStage::Operator)?);
    }
    Ok(max_div)
}

/// Exact discrete divergence directly from validated x-fastest `extents` and `flux`
/// without allocating periodic neighbor tables.
pub(crate) fn max_divergence_for_extents(
    extents: [usize; 3],
    flux: &[[f64; 3]],
) -> Result<f64, HallCtError> {
    let [nx, ny, nz] = extents;
    let xy = nx * ny;
    let mut max_div = 0.0_f64;
    for z in 0..nz {
        let pz = if z + 1 == nz { 0 } else { z + 1 };
        let z_off = z * xy;
        let pz_off = pz * xy;
        for y in 0..ny {
            let py = if y + 1 == ny { 0 } else { y + 1 };
            let y_off = y * nx;
            let py_off = py * nx;
            for x in 0..nx {
                let px = if x + 1 == nx { 0 } else { x + 1 };
                let site = x + y_off + z_off;
                let c = flux[site];
                let mut sum = StackExactSum::new();
                sum.add(flux[px + y_off + z_off][0]);
                sum.add(-c[0]);
                sum.add(flux[x + py_off + z_off][1]);
                sum.add(-c[1]);
                sum.add(flux[x + y_off + pz_off][2]);
                sum.add(-c[2]);
                let d = sum.to_abs_scaled_up(0);
                max_div = max_div.max(d.to_abs_f64_up(HallCtStage::Operator)?);
            }
        }
    }
    Ok(max_div)
}

pub(super) fn scaled_diff(f: &[[ScaledPairErr; 3]], s: usize, q: usize, a: usize) -> ScaledPairErr {
    if q == s {
        ScaledPairErr::ZERO
    } else {
        ScaledPairErr::sum_slice(&[f[s][a], f[q][a].neg()])
    }
}

/// Forward face curl on [`ScaledPairErr`] edge EMFs, zeroing identical singleton-axis differences.
pub(crate) fn forward_curl_exact(
    model: &HallCtModel,
    edge: &[[ScaledPairErr; 3]],
    out: &mut [[ScaledPairErr; 3]],
) {
    for (site, out_row) in out.iter_mut().enumerate() {
        let p = model.plus(site);
        *out_row = array::from_fn(|a| {
            let (j, k) = ((a + 1) % 3, (a + 2) % 3);
            let (dj, dk) = (
                scaled_diff(edge, p[j], site, k),
                scaled_diff(edge, p[k], site, j),
            );
            ScaledPairErr::sum_slice(&[dj, dk.neg()])
        });
    }
}

/// Forward face curl on `f64` edge EMFs retained as four exact signed terms `[a, -b, -c, d]`
/// so timestep scaling and flux-change cancellation never compress separated external terms.
pub(crate) fn forward_curl_f64_terms(
    model: &HallCtModel,
    edge: &[[f64; 3]],
    out: &mut [[[f64; 4]; 3]],
) {
    let pair = |q: usize, s: usize, a: usize| {
        if q == s {
            [0.0; 2]
        } else {
            [edge[q][a], -edge[s][a]]
        }
    };
    for (site, out_row) in out.iter_mut().enumerate() {
        let p = model.plus(site);
        *out_row = array::from_fn(|a| {
            let (j, k) = ((a + 1) % 3, (a + 2) % 3);
            let (u, v) = (pair(p[j], site, k), pair(p[k], site, j));
            [u[0], u[1], -v[0], -v[1]]
        });
    }
}

pub(super) fn hodge_exact(model: &HallCtModel) -> [(ScaledVal, ScaledVal); 3] {
    model.spacing().map(|h| {
        let s = ScaledVal::from_f64(h);
        exact_mul_pair(s, s)
    })
}

pub(super) fn scale_pair_pow2(
    p: (ScaledVal, ScaledVal),
    shift: i32,
    negate: bool,
) -> (ScaledVal, ScaledVal) {
    let adj = |v: ScaledVal| {
        let s = v.scale_exp(shift);
        if negate { s.neg() } else { s }
    };
    (adj(p.0), adj(p.1))
}

/// Exact squared grid spacings `[hx^2, hy^2, hz^2]` as [`ScaledPairErr`].
pub(crate) fn hodge_exact_scaled(model: &HallCtModel) -> [ScaledPairErr; 3] {
    hodge_exact(model).map(ScaledPairErr::from_pair)
}

/// Single-edge adjoint curl `j_raw[site][a] = C^*(h^2 * flux)` from raw `f64` fluxes.
pub(crate) fn backward_curl_weighted_at(
    model: &HallCtModel,
    flux: &[[f64; 3]],
    h2: [ScaledPairErr; 3],
    site: usize,
    a: usize,
) -> ScaledPairErr {
    let m = model.minus(site);
    let (j, k) = ((a + 1) % 3, (a + 2) % 3);
    let dj = ScaledPairErr::from_pair(exact_sum_pair(flux[site][k], -flux[m[j]][k]));
    let dk = ScaledPairErr::from_pair(exact_sum_pair(flux[site][j], -flux[m[k]][j]));
    ScaledPairErr::bilinear_diff(h2[k], dj, h2[j], dk)
}

/// Adjoint edge curl `j_raw = C^*(h^2 * flux)` preserving 106-bit differences and outward error.
pub(crate) fn backward_curl_weighted_scaled(
    model: &HallCtModel,
    flux: &[[ScaledPairErr; 3]],
    out: &mut [[ScaledPairErr; 3]],
) {
    let h2 = hodge_exact(model).map(ScaledPairErr::from_pair);
    for (site, out_row) in out.iter_mut().enumerate() {
        let m = model.minus(site);
        *out_row = array::from_fn(|a| {
            let (j, k) = ((a + 1) % 3, (a + 2) % 3);
            let (dj, dk) = (
                scaled_diff(flux, site, m[j], k),
                scaled_diff(flux, site, m[k], j),
            );
            ScaledPairErr::bilinear_diff(h2[k], dj, h2[j], dk)
        });
    }
}

pub(crate) fn transverse_sum_exact(
    model: &HallCtModel,
    field: &[[ScaledPairErr; 3]],
    site: usize,
    forward: bool,
) -> [ScaledPairErr; 3] {
    let step = |q| {
        if forward {
            model.plus(q)
        } else {
            model.minus(q)
        }
    };
    let adj = step(site);
    array::from_fn(|a| {
        let (j, k) = ((a + 1) % 3, (a + 2) % 3);
        let f = [
            field[site][a],
            field[adj[j]][a],
            field[adj[k]][a],
            field[step(adj[j])[k]][a],
        ];
        ScaledPairErr::sum_slice(&f)
    })
}

/// Scratch buffers required to evaluate internal EMF without allocations.
pub(crate) struct EmfScratch<'a> {
    pub(crate) current: &'a mut [[ScaledPairErr; 3]],
    pub(crate) face_gather: &'a mut [[ScaledPairErr; 3]],
    pub(crate) pairing: &'a mut [[ScaledPairErr; 3]],
    pub(crate) cell_emf: &'a mut [[ScaledPairErr; 3]],
    pub(crate) edge_emf: &'a mut [[ScaledPairErr; 3]],
}

/// Evaluate Hall edge-integrated EMF numerator `V^2 * E_Hall(m)` in place (alongside
/// `j_raw = C^*(h^2 * m)` in `scratch.current`) without dividing by `V^2`.
pub(crate) fn evaluate_hall_emf_num(
    model: &HallCtModel,
    midpoint: &[[ScaledPairErr; 3]],
    scratch: &mut EmfScratch<'_>,
) {
    backward_curl_weighted_scaled(model, midpoint, scratch.current);
    if model.hall_coeff_sup() == 0.0 {
        scratch.edge_emf.fill([ScaledPairErr::ZERO; 3]);
        return;
    }
    gather_hall_faces(model, midpoint, scratch.face_gather, scratch.pairing);
    hall_cell_emf_num(model, scratch.current, scratch.pairing, scratch.cell_emf);
    scatter_hall_emf(model, scratch.cell_emf, scratch.edge_emf);
}

// These phases also allow the temporal check to recycle the input field
// after its final gather without copying or allocating another grid.
pub(super) fn gather_hall_faces(
    model: &HallCtModel,
    midpoint: &[[ScaledPairErr; 3]],
    face_gather: &mut [[ScaledPairErr; 3]],
    pairing: &mut [[ScaledPairErr; 3]],
) {
    let sites = model.site_count();
    for site in 0..sites {
        let (plus, c) = (model.plus(site), midpoint[site]);
        face_gather[site] =
            array::from_fn(|a| ScaledPairErr::sum_slice(&[c[a], midpoint[plus[a]][a]]));
    }
    for (site, row) in pairing.iter_mut().enumerate() {
        *row = transverse_sum_exact(model, face_gather, site, false);
    }
}

pub(super) fn hall_cell_emf_num(
    model: &HallCtModel,
    current: &[[ScaledPairErr; 3]],
    pairing: &[[ScaledPairErr; 3]],
    cell_emf: &mut [[ScaledPairErr; 3]],
) {
    let sites = model.site_count();
    let coeff = model.hall_coefficient();
    for site in 0..sites {
        if coeff[site] == 0.0 {
            cell_emf[site] = [ScaledPairErr::ZERO; 3];
            continue;
        }
        let (j, b) = (
            transverse_sum_exact(model, current, site, true),
            transverse_sum_exact(model, pairing, site, true),
        );
        let f = ScaledVal::from_f64(coeff[site]).scale_exp(-9);
        cell_emf[site] = array::from_fn(|a| {
            let (p, q) = ((a + 1) % 3, (a + 2) % 3);
            ScaledPairErr::bilinear_diff(j[p], b[q], j[q], b[p]).mul_scaled(f)
        });
    }
}

pub(super) fn scatter_hall_emf(
    model: &HallCtModel,
    cell_emf: &[[ScaledPairErr; 3]],
    edge_emf: &mut [[ScaledPairErr; 3]],
) {
    for (site, row) in edge_emf.iter_mut().enumerate() {
        *row = transverse_sum_exact(model, cell_emf, site, false);
    }
}

fn odd_parts(x: f64) -> (u64, i32) {
    let (m, e) = split_pow2(x.abs());
    let sig = (m.to_bits() & ((1_u64 << 52) - 1)) | (1_u64 << 52);
    let tz = sig.trailing_zeros();
    (sig >> tz, e - 52 + tz as i32)
}

fn gcd_u128(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a
}

type ResTerm = (ScaledPairErr, u128, i32, usize, Option<usize>);

/// Quotients by one length `l` that every scaled term reuses.
#[derive(Clone, Copy)]
struct Divisor {
    l: ScaledPairErr,
    l2: ScaledPairErr,
    dt_eta_l2: ScaledPairErr,
    dt_l: ScaledPairErr,
    eta_l: ScaledPairErr,
}

/// One entry for every nonempty set of axes.
const DIVISORS: usize = 7;

pub(super) struct ResistiveScale {
    pub(super) h: [f64; 3],
    pub(super) h2: [ScaledPairErr; 3],
    pub(super) odd: [(u64, i32); 3],
    dt_s: ScaledPairErr,
    eta_s: ScaledPairErr,
    pub(super) dt_eta: ScaledPairErr,
    divisors: [Option<(ScaledVal, Divisor)>; DIVISORS],
    /// Entry to replace next.
    oldest: usize,
}

impl ResistiveScale {
    pub(super) fn new(model: &HallCtModel, timestep: f64) -> Self {
        let h = model.spacing();
        let h2 = hodge_exact(model).map(ScaledPairErr::from_pair);
        let dt_s = ScaledPairErr::from_f64(timestep);
        let eta_s = ScaledPairErr::from_f64(model.resistivity());
        let dt_eta = ScaledPairErr::from_pair(exact_mul_pair(dt_s.hi, eta_s.hi));
        Self {
            h,
            h2,
            odd: h.map(odd_parts),
            dt_s,
            eta_s,
            dt_eta,
            divisors: [None; DIVISORS],
            oldest: 0,
        }
    }

    fn divisor(&mut self, l: ScaledVal) -> Divisor {
        if let Some((_, d)) = self.divisors.iter().flatten().find(|(key, _)| *key == l) {
            return *d;
        }
        let ls = ScaledPairErr::from_scaled(l);
        let l2 = ls.mul_exact(ls);
        let d = Divisor {
            l: ls,
            l2,
            dt_eta_l2: self.dt_eta.div_exact(l2),
            dt_l: self.dt_s.div_exact(ls),
            eta_l: self.eta_s.div_exact(ls),
        };
        self.divisors[self.oldest] = Some((l, d));
        self.oldest = (self.oldest + 1) % DIVISORS;
        d
    }

    fn scale_sq(&mut self, v: ScaledPairErr, l: ScaledVal) -> ScaledPairErr {
        if v == ScaledPairErr::ZERO {
            return ScaledPairErr::ZERO;
        }
        let d = self.divisor(l);
        if d.dt_eta_l2.err.m == 0.0 {
            return v.mul_exact(d.dt_eta_l2);
        }
        for (q, b) in [(d.dt_l, self.eta_s), (d.eta_l, self.dt_s)] {
            if q.err.m == 0.0 {
                let vl = v.div_exact(d.l);
                return if vl.err.m == 0.0 {
                    vl.mul_exact(q).mul_exact(b)
                } else {
                    v.mul_exact(b).div_exact(d.l).mul_exact(q)
                };
            }
        }
        let vl2 = v.div_exact(d.l2);
        if vl2.err.m == 0.0 {
            vl2.mul_exact(self.dt_eta)
        } else {
            v.mul_exact(self.dt_eta).div_exact(d.l2)
        }
    }

    fn scale_item(&mut self, (v, d, sh, j, k): ResTerm) -> ScaledPairErr {
        if d < (1_u128 << 53) {
            self.scale_sq(v, ScaledVal::normalize(d as f64, sh))
        } else {
            self.scale_sq(v, ScaledVal::from_f64(self.h[j]))
                .div_exact(self.h2[k.unwrap()])
        }
    }

    fn lcm_lt_53(a: u128, b: u128) -> Option<u128> {
        (a / gcd_u128(a, b))
            .checked_mul(b)
            .filter(|&v| v < (1 << 53))
    }

    pub(super) fn combine_terms(&mut self, terms: &[ResTerm]) -> ScaledPairErr {
        if terms.is_empty() {
            return ScaledPairErr::ZERO;
        }
        let (mut l_odd, mut l_sh) = (Some(1_u128), i32::MIN);
        for &(_, d, sh, _, _) in terms {
            l_sh = l_sh.max(sh);
            l_odd = l_odd.and_then(|l| Self::lcm_lt_53(l, d));
        }
        if let Some(l_odd) = l_odd {
            let mut pairs = [(ScaledPairErr::ZERO, ScaledPairErr::ZERO); 3];
            for (i, &(v, d, sh, _, _)) in terms.iter().enumerate() {
                let sv = ScaledVal::normalize((l_odd / d) as f64, l_sh - sh);
                let r = ScaledPairErr::from_scaled(sv);
                pairs[i] = (v, r.mul_exact(r));
            }
            let num = ScaledPairErr::dot_exact(&pairs[..terms.len()]);
            return self.scale_sq(num, ScaledVal::normalize(l_odd as f64, l_sh));
        }
        if terms.len() == 3 {
            for (i, j, k) in [(0, 1, 2), (0, 2, 1), (1, 2, 0)] {
                if Self::lcm_lt_53(terms[i].1, terms[j].1).is_some() {
                    let ab = self.combine_terms(&[terms[i], terms[j]]);
                    return ScaledPairErr::sum_slice(&[ab, self.scale_item(terms[k])]);
                }
            }
        }
        let mut out = [ScaledPairErr::ZERO; 3];
        for (slot, &t) in out.iter_mut().zip(terms) {
            *slot = self.scale_item(t);
        }
        ScaledPairErr::sum_slice(&out[..terms.len()])
    }
}

/// Evaluate `dt * curl(E_res(m))` directly from grouped second differences so per-edge
/// spacing quotients cancel before division.
pub(crate) fn evaluate_resistive_curl_dt(
    model: &HallCtModel,
    midpoint: &[[ScaledPairErr; 3]],
    timestep: f64,
    out: &mut [[ScaledPairErr; 3]],
) {
    let mut rs = ResistiveScale::new(model, timestep);
    let ss = ScaledPairErr::sum_slice;
    for (site, out_row) in out.iter_mut().enumerate() {
        let (plus, minus, c) = (model.plus(site), model.minus(site), midpoint[site]);
        for (a, slot) in out_row.iter_mut().enumerate() {
            let (b, cc) = ((a + 1) % 3, (a + 2) % 3);
            let (qb, qc, qbm, qcm, qam) = (plus[b], plus[cc], minus[b], minus[cc], minus[a]);
            let d2 = |qp: usize, qm: usize| {
                if qp == site {
                    ScaledPairErr::ZERO
                } else {
                    ss(&[c[a], midpoint[qp][a].neg(), c[a], midpoint[qm][a].neg()])
                }
            };
            let mix = |qp: usize, ax: usize| {
                if qam == site || qp == site {
                    ScaledPairErr::ZERO
                } else {
                    let qpm = model.minus(qp)[a];
                    ss(&[
                        midpoint[qp][ax],
                        midpoint[qpm][ax].neg(),
                        c[ax].neg(),
                        midpoint[qam][ax],
                    ])
                }
            };
            let (nb, nc, na) = (d2(qb, qbm), d2(qc, qcm), ss(&[mix(qb, b), mix(qc, cc)]));
            let (mut terms, mut len) = ([(ScaledPairErr::ZERO, 1_u128, 0, 0, None); 3], 0usize);
            for (v, ax) in [(na, a), (nb, b), (nc, cc)] {
                if v == ScaledPairErr::ZERO {
                    continue;
                }
                let (d, sh) = (u128::from(rs.odd[ax].0), rs.odd[ax].1);
                if let Some(p) = (0..len).find(|&i| terms[i].1 == d && terms[i].2 == sh) {
                    terms[p].0 = ss(&[terms[p].0, v]);
                } else {
                    (terms[len], len) = ((v, d, sh, ax, None), len + 1);
                }
            }
            *slot = rs.combine_terms(&terms[..len]);
        }
    }
}
