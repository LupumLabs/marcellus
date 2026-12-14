//! Analytic endpoint Jacobian for Newton proposals. The scaled residual remains
//! authoritative for accepting a trial.

use std::array;

use super::super::{
    HallCtBudget, HallCtError, HallCtModel, HallCtStage,
    arith::{ScaledPairErr, ScaledVal, exact_mul_pair},
    check_finite, try_vec_filled,
};

type Row = [f64; 3];

#[derive(Clone, Debug)]
pub(super) struct Jacobian {
    mid_j: Vec<Row>,
    mid_b: Vec<Row>,
    current: Vec<Row>,
    pairing: Vec<Row>,
    hall_scale: Row,
    resistive_scale: Row,
    site_cost: u64,
}

impl Jacobian {
    pub(super) fn new(sites: usize) -> Result<Self, HallCtError> {
        let field = || try_vec_filled(sites, [0.0; 3]);
        Ok(Self {
            mid_j: field()?,
            mid_b: field()?,
            current: field()?,
            pairing: field()?,
            hall_scale: [0.0; 3],
            resistive_scale: [0.0; 3],
            site_cost: u64::try_from(sites).map_err(|_| HallCtError::SiteCountOverflow)?,
        })
    }

    /// Cache the two cell fields that are constant during a Krylov solve.
    pub(super) fn linearize(
        &mut self,
        model: &HallCtModel,
        midpoint: &[[ScaledPairErr; 3]],
        timestep: f64,
        budget: &mut HallCtBudget,
    ) -> Result<(), HallCtError> {
        let half_dt = ScaledVal::from_f64(timestep).scale_exp(-1);
        let h2 = model.hodge().map(ScaledVal::from_f64);
        let dt_eta = exact_mul_pair(half_dt, ScaledVal::from_f64(model.resistivity())).0;
        self.resistive_scale = h2.map(|h| dt_eta.div(h).to_f64());
        if model.hall_coeff_sup() == 0.0 {
            return budget.check_cancellation();
        }
        // Fold dt h_a^2/(2 V^2) into each face component of the adjoint curl.
        // The unnormalized face and transverse sums contribute 2 * 4^4 = 512.
        self.hall_scale = array::from_fn(|a| {
            half_dt
                .scale_exp(-9)
                .div(h2[(a + 1) % 3])
                .div(h2[(a + 2) % 3])
                .to_f64()
        });
        budget.charge(self.site_cost)?;
        for (dst, src) in self.mid_b.iter_mut().zip(midpoint) {
            for a in 0..3 {
                dst[a] = src[a].to_f64_checked(HallCtStage::Solver)?;
            }
        }
        gather(
            model,
            &self.mid_b,
            &mut self.current,
            &mut self.mid_j,
            &mut self.pairing,
            self.hall_scale,
            || budget.charge(self.site_cost),
        )?;
        budget.charge(self.site_cost)?;
        for s in 0..model.site_count() {
            self.mid_j[s] = transverse(model, &self.current, s, true);
            self.mid_b[s] = transverse(model, &self.pairing, s, true);
        }
        Ok(())
    }

    /// Apply dR/db1 in face flux units. The prescribed external EMF is constant.
    pub(super) fn apply(
        &mut self,
        model: &HallCtModel,
        direction: &[Row],
        out: &mut [Row],
        budget: &mut HallCtBudget,
    ) -> Result<(), HallCtError> {
        let hall = model.hall_coeff_sup() != 0.0;
        let resistive = model.resistivity() != 0.0;
        if hall {
            gather(
                model,
                direction,
                &mut self.current,
                out,
                &mut self.pairing,
                self.hall_scale,
                || budget.charge(self.site_cost),
            )?;
            // Store the differentiated cell EMF in out until the edge scatter.
            budget.charge(self.site_cost)?;
            for (s, dst) in out.iter_mut().enumerate() {
                let coeff = model.hall_coefficient()[s];
                if coeff == 0.0 {
                    *dst = [0.0; 3];
                    continue;
                }
                let dj = transverse(model, &self.current, s, true);
                let db = transverse(model, &self.pairing, s, true);
                *dst = array::from_fn(|a| {
                    let (p, q) = ((a + 1) % 3, (a + 2) % 3);
                    let cross = |j: Row, b: Row| j[p] * b[q] - j[q] * b[p];
                    coeff * (cross(dj, self.mid_b[s]) + cross(self.mid_j[s], db))
                });
            }
        }

        if hall || resistive {
            budget.charge(self.site_cost)?;
            // The cell EMF has consumed the pairing, freeing it for edge EMFs.
            for (s, edge) in self.pairing.iter_mut().enumerate() {
                *edge = if hall {
                    transverse(model, out, s, false)
                } else {
                    [0.0; 3]
                };
                if resistive {
                    // In eta h_a^2 C*(h^2 v)[a]/V^2 each difference
                    // is weighted by the inverse square of its own spacing.
                    let res = backward_curl(model, direction, s, |p, _| self.resistive_scale[p]);
                    for a in 0..3 {
                        edge[a] += res[a];
                    }
                }
            }
        }
        budget.charge(self.site_cost)?;
        for (s, dst) in out.iter_mut().enumerate() {
            let plus = model.plus(s);
            let diff = |p: usize, q: usize| {
                if plus[p] == s || !(hall || resistive) {
                    0.0
                } else {
                    self.pairing[plus[p]][q] - self.pairing[s][q]
                }
            };
            for (a, value) in dst.iter_mut().enumerate() {
                let (p, q) = ((a + 1) % 3, (a + 2) % 3);
                *value = check_finite(
                    direction[s][a] + (diff(p, q) - diff(q, p)),
                    HallCtStage::Solver,
                )?;
            }
        }
        Ok(())
    }
}

fn backward_curl(
    model: &HallCtModel,
    flux: &[Row],
    s: usize,
    weight: impl Fn(usize, usize) -> f64,
) -> Row {
    let minus = model.minus(s);
    let diff = |p: usize, q: usize| {
        if minus[p] == s {
            0.0
        } else {
            weight(p, q) * (flux[s][q] - flux[minus[p]][q])
        }
    };
    array::from_fn(|a| {
        let (p, q) = ((a + 1) % 3, (a + 2) % 3);
        diff(p, q) - diff(q, p)
    })
}

fn transverse(model: &HallCtModel, field: &[Row], s: usize, forward: bool) -> Row {
    let step = |i| {
        if forward {
            model.plus(i)
        } else {
            model.minus(i)
        }
    };
    let adj = step(s);
    array::from_fn(|a| {
        let (p, q) = ((a + 1) % 3, (a + 2) % 3);
        (field[s][a] + field[adj[p]][a]) + (field[adj[q]][a] + field[step(adj[p])[q]][a])
    })
}

fn gather(
    model: &HallCtModel,
    flux: &[Row],
    j: &mut [Row],
    faces: &mut [Row],
    pairing: &mut [Row],
    hall_scale: Row,
    mut charge: impl FnMut() -> Result<(), HallCtError>,
) -> Result<(), HallCtError> {
    charge()?;
    for s in 0..model.site_count() {
        j[s] = backward_curl(model, flux, s, |_, q| hall_scale[q]);
        let plus = model.plus(s);
        faces[s] = array::from_fn(|a| flux[s][a] + flux[plus[a]][a]);
    }
    charge()?;
    for (s, dst) in pairing.iter_mut().enumerate() {
        *dst = transverse(model, faces, s, false);
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::hall_ct::{
        CancelToken, HallCtGridLimits, HallCtSpec,
        operator::{
            EmfScratch, evaluate_hall_emf_num, evaluate_resistive_curl_dt, forward_curl_exact,
            model_volume_exact,
        },
    };

    #[test]
    fn folded_slab_contains_every_guide_column() {
        use crate::certs::hall::slab::{HALF_BANDWIDTH, folded_slot};

        let mut widest = 0;
        for n in [1, 2, 3, 8, 9, 16] {
            let sites = n * 3 * 4;
            let model = HallCtModel::new(
                HallCtSpec {
                    extents: [n, 3, 4],
                    spacing: [0.5, 1.0, 2.0],
                    hall_coefficient: (0..sites)
                        .map(|s| match s % n {
                            0 => 0.0,
                            i if i < n / 2 => -64.0,
                            _ => 1.0,
                        })
                        .collect(),
                    resistivity: 0.0,
                },
                HallCtGridLimits { max_sites: sites },
            )
            .unwrap();
            let mid = vec![[2.0, 2.0, 1.5].map(ScaledPairErr::from_f64); sites];
            let mut budget = HallCtBudget::new(u64::MAX);
            let mut jac = Jacobian::new(sites).unwrap();
            jac.linearize(&model, &mid, 1.0, &mut budget).unwrap();
            let mut impulse = vec![[0.0; 3]; sites];
            let mut out = vec![[0.0; 3]; sites];
            // Tangential translations generate the other columns.
            for i in 0..n {
                for a in 0..3 {
                    let col = folded_slot(n, i, a).unwrap();
                    impulse[i][a] = 1.0;
                    jac.apply(&model, &impulse, &mut out, &mut budget).unwrap();
                    impulse[i][a] = 0.0;
                    for (s, values) in out.iter().enumerate() {
                        for (b, &value) in values.iter().enumerate() {
                            if value != 0.0 {
                                let row = folded_slot(n, s % n, b).unwrap();
                                widest = widest.max(row.abs_diff(col));
                            }
                        }
                    }
                }
            }
        }
        assert_eq!(widest, HALF_BANDWIDTH);
    }

    /// Evaluate dt curl(E) with the native scaled operators, including their
    /// independent grouped second-difference form of resistivity.
    fn native(model: &HallCtModel, field: &[Row], dt: f64) -> Vec<Row> {
        let flux: Vec<_> = field
            .iter()
            .map(|b| b.map(ScaledPairErr::from_f64))
            .collect();
        let zeros = || vec![[ScaledPairErr::ZERO; 3]; field.len()];
        let mut scratch = EmfScratch {
            current: &mut zeros(),
            face_gather: &mut zeros(),
            pairing: &mut zeros(),
            cell_emf: &mut zeros(),
            edge_emf: &mut zeros(),
        };
        evaluate_hall_emf_num(model, &flux, &mut scratch);
        let mut hall = zeros();
        forward_curl_exact(model, scratch.edge_emf, &mut hall);
        let mut res = zeros();
        evaluate_resistive_curl_dt(model, &flux, dt, &mut res);
        let vol = model_volume_exact(model);
        let v2 = vol.mul_exact(vol);
        hall.iter()
            .zip(res)
            .map(|(h, r)| {
                array::from_fn(|a| {
                    let hdt = h[a].mul_scaled(ScaledVal::from_f64(dt)).div_exact(v2);
                    ScaledPairErr::sum_slice(&[hdt, r[a]])
                        .to_f64_checked(HallCtStage::Solver)
                        .unwrap()
                })
            })
            .collect()
    }

    #[test]
    fn action_refuses_cancelled_unfunded_and_nonfinite_work() {
        let limits = HallCtGridLimits { max_sites: 3 };
        let model = HallCtSpec::uniform([3, 1, 1], [1.0; 3], -1.0, 1.0, limits)
            .unwrap()
            .build(limits)
            .unwrap();
        let mut jac = Jacobian::new(3).unwrap();
        let m = [[ScaledPairErr::ZERO; 3]; 3];
        let mut v = [[0.0; 3]; 3];
        let mut out = [[0.0; 3]; 3];
        let token = CancelToken::new();
        let mut budget = HallCtBudget::with_cancellation(30, token.clone());
        jac.linearize(&model, &m, 1.0, &mut budget).unwrap();
        token.cancel();
        assert!(matches!(
            jac.apply(&model, &v, &mut out, &mut budget),
            Err(HallCtError::Cancelled)
        ));
        assert_eq!(budget.spent(), 12);
        let mut short = HallCtBudget::new(14);
        assert!(matches!(
            jac.apply(&model, &v, &mut out, &mut short),
            Err(HallCtError::BudgetExhausted {
                requested: 3,
                remaining: 2
            })
        ));
        assert_eq!(short.spent(), 12);
        v[0][1] = f64::MAX;
        v[1][1] = -f64::MAX;
        assert!(matches!(
            jac.apply(&model, &v, &mut out, &mut HallCtBudget::new(15)),
            Err(HallCtError::NonFinite(HallCtStage::Solver))
        ));
    }

    #[test]
    fn action_matches_native_endpoint_polarization() {
        let dt = 0.375;
        for (extents, hall, eta) in [
            ([3, 4, 5], true, 0.17),
            ([3, 1, 4], true, 0.0),
            ([1, 5, 1], true, 0.125),
            ([3, 4, 2], false, 0.375),
            ([1, 1, 1], true, 0.7),
            ([2, 1, 3], false, 0.0),
        ] {
            let sites = extents.iter().product();
            let model = HallCtModel::new(
                HallCtSpec {
                    extents,
                    spacing: [0.35, 1.25, 2.7],
                    hall_coefficient: (0..sites)
                        .map(|s| if hall { (s * 5 % 7) as f64 - 3.0 } else { 0.0 })
                        .collect(),
                    resistivity: eta,
                },
                HallCtGridLimits { max_sites: sites },
            )
            .unwrap();
            let field = |n| {
                (0..sites)
                    .map(|s| {
                        array::from_fn(|a| {
                            let i = 3 * s + a;
                            ((i * i + n * i + n) % 41) as f64 / 16.0 - 1.25
                        })
                    })
                    .collect::<Vec<Row>>()
            };
            let m = field(17);
            let scaled = m
                .iter()
                .map(|b| b.map(ScaledPairErr::from_f64))
                .collect::<Vec<_>>();
            let mut jac = Jacobian::new(sites).unwrap();
            let mut budget = HallCtBudget::new(u64::MAX);
            jac.linearize(&model, &scaled, dt, &mut budget).unwrap();
            let mut out = vec![[f64::NAN; 3]; sites];
            for v in [field(13), field(31)] {
                jac.apply(&model, &v, &mut out, &mut budget).unwrap();
                // A quadratic has an exact centered difference at unit step.
                // Perturbing the endpoint by ±v shifts its midpoint by ±v/2.
                let shift = |t: f64| {
                    let values: Vec<Row> = (0..sites)
                        .map(|s| array::from_fn(|a| m[s][a] + t * v[s][a]))
                        .collect();
                    native(&model, &values, dt)
                };
                let (plus, minus) = (shift(0.5), shift(-0.5));
                for s in 0..sites {
                    for a in 0..3 {
                        let expected = v[s][a] + 0.5 * (plus[s][a] - minus[s][a]);
                        let tol = 5e-14 * (1.0 + plus[s][a].abs() + minus[s][a].abs());
                        assert!(
                            (out[s][a] - expected).abs() <= tol,
                            "{extents:?} site {s} axis {a}: {} vs {expected}",
                            out[s][a]
                        );
                    }
                }
            }
            let passes = if hall {
                4 + 2 * 5
            } else if eta > 0.0 {
                2 * 2
            } else {
                2
            };
            assert_eq!(budget.spent(), sites as u64 * passes);
        }
    }
}
