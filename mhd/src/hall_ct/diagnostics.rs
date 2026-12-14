use super::{
    HallCtError, HallCtGridLimits, HallCtModel, HallCtSpec, HallCtStage, HallCtState,
    arith::{ScaledPairErr, ScaledVal, exact_mul_pair, exact_sum_pair},
    operator::{
        backward_curl_weighted_at, cmp_terms_sq_exact, exact_cell_b_num_terms,
        exact_edge_j_num_terms, exact_guide_flux, exact_volume_den_terms, hodge_exact_scaled,
        magnetic_energy, magnetic_energy_fluctuation, max_divergence_for_extents,
        model_volume_exact, ohmic_power_exact, round_exact_ratio, scaled_norm3,
    },
    spec::checked_site_count,
    try_vec_filled,
};

/// Instantaneous physical diagnostics extracted from a [`HallCtState`].
///
/// Designed for direct consumption by telemetry logs, RL observation vectors,
/// and agentic experiment controllers.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct HallCtDiagnostics {
    /// Simulation time in seconds.
    pub time: f64,
    /// Installed step count.
    pub step: u64,
    /// Total discrete Hodge magnetic energy `1 / (2 V) * sum h_a^2 b_a^2`.
    pub magnetic_energy: f64,
    /// Magnetic energy of the zero-mean fluctuation `b - exact_mean(b)`.
    ///
    /// Computed against the exact rational mean flux rather than the rounded
    /// [`Self::guide_flux`] value.
    pub fluctuation_energy: f64,
    /// Mean face-integrated guide flux `[gx, gy, gz]`.
    pub guide_flux: [f64; 3],
    /// Instantaneous discrete Ohmic dissipation rate `P_ohmic(b) >= 0`.
    pub ohmic_power: f64,
    /// Maximum absolute cell flux divergence in Wb.
    pub max_divergence: f64,
    /// Maximum physical magnetic field component `|b_{q,a} / A_a|` in T.
    pub max_magnetic_field: f64,
    /// Maximum physical edge current density component `|J_{q,i}|` in A/m^2 (normalized `mu = 1`).
    pub max_current_density: f64,
    /// Dimensionless local Hall-to-resistive ratio `||k||_inf * max_B / eta` when `eta > 0`.
    ///
    /// Returns `None` in the ideal collisionless Hall limit (`resistivity == 0`).
    pub hall_parameter: Option<f64>,
}

/// Contiguous cell-centered and edge-centered field buffers for visualization and RL observations.
///
/// Decoupled from solver internals so render pipelines or external analysis
/// tools can inspect fields directly without borrowing solver scratch state.
#[derive(Clone, Debug, PartialEq)]
pub struct HallCtFieldView {
    /// Grid extents `[nx, ny, nz]`.
    pub extents: [usize; 3],
    /// Cell lengths `[hx, hy, hz]`.
    pub spacing: [f64; 3],
    /// Cell-centered magnetic field `B` in T, x-fastest order.
    pub cell_magnetic_field: Vec<[f64; 3]>,
    /// Cell-centered magnetic field magnitude `|B|` in T, x-fastest order.
    pub cell_magnetic_magnitude: Vec<f64>,
    /// Primal-edge current density `J = curl(B)` in x-fastest order; each triplet
    /// packs the three lower primal edges `[x, y, z]` incident to that cell.
    pub edge_current_density: Vec<[f64; 3]>,
    /// Euclidean norm of each packed primal-edge current density triplet in x-fastest order.
    pub edge_current_magnitude: Vec<f64>,
}

/// Combined instantaneous diagnostics and field buffers sharing the edge-current curl buffer.
#[derive(Clone, Debug, PartialEq)]
pub struct HallCtEvaluation {
    /// Scalar physical telemetry and conservation summaries.
    pub diagnostics: HallCtDiagnostics,
    /// Dense cell-centered `B` and edge-centered `J` buffers.
    pub fields: HallCtFieldView,
}

/// Self-contained checkpoint of a [`HallCtState`] for rollback, replay, or serialization.
#[derive(Clone, Debug, PartialEq)]
pub struct HallCtSnapshot {
    /// Declarative model specification.
    pub spec: HallCtSpec,
    /// Lower-face magnetic flux in x-fastest order.
    pub flux: Vec<[f64; 3]>,
    /// Simulation time in seconds.
    pub time: f64,
    /// Installed step count.
    pub step: u64,
}

fn compute_current_raw_f64(
    model: &HallCtModel,
    flux: &[[f64; 3]],
) -> Result<Vec<[ScaledPairErr; 3]>, HallCtError> {
    let h2 = hodge_exact_scaled(model);
    let mut current_raw = try_vec_filled(model.site_count(), [ScaledPairErr::ZERO; 3])?;
    for (site, out_row) in current_raw.iter_mut().enumerate() {
        *out_row = std::array::from_fn(|a| backward_curl_weighted_at(model, flux, h2, site, a));
    }
    Ok(current_raw)
}

fn compute_diagnostics(
    state: &HallCtState,
    current_raw: Option<&[[ScaledPairErr; 3]]>,
    precomputed_max_j: Option<f64>,
) -> Result<HallCtDiagnostics, HallCtError> {
    let model = state.model();
    let flux = state.flux();
    let mut no_bill = || Ok(());
    let total_energy = magnetic_energy(model, flux, &mut no_bill)?;
    let div = state.divergence();
    let guide_flux = exact_guide_flux(flux)?;
    let fluctuation_energy = magnetic_energy_fluctuation(model, flux, guide_flux, &mut no_bill)?;

    let spacing = model.spacing();
    let h_s = spacing.map(ScaledPairErr::from_f64);
    let v_ex = model_volume_exact(model);
    let v2_ex = v_ex.mul_exact(v_ex);
    let (v_terms, _, v_len, v2_terms, v2_len) = exact_volume_den_terms(spacing);

    let mut max_flux = [0.0_f64; 3];
    for row in flux {
        for a in 0..3 {
            max_flux[a] = max_flux[a].max(row[a].abs());
        }
    }
    let mut max_b = 0.0_f64;
    let mut b_axis_scaled = [ScaledPairErr::ZERO; 3];
    for a in 0..3 {
        let b_scaled = ScaledPairErr::from_f64(max_flux[a])
            .mul_exact(h_s[a])
            .div_exact(v_ex);
        b_axis_scaled[a] = b_scaled;
        let b_val = round_exact_ratio(
            b_scaled,
            || {
                let mut out = [ScaledVal::ZERO; 32];
                let (p0, p1) = exact_mul_pair(
                    ScaledVal::from_f64(max_flux[a]),
                    ScaledVal::from_f64(spacing[a]),
                );
                let mut n = 0usize;
                for p in [p0, p1] {
                    if p.m != 0.0 {
                        out[n] = p;
                        n += 1;
                    }
                }
                (out, n)
            },
            &v_terms[..v_len],
            HallCtStage::Operator,
        )?
        .abs();
        max_b = max_b.max(b_val);
    }

    let ohmic = ohmic_power_exact(model, flux, current_raw, &mut no_bill)?;

    let max_j = if let Some(mj) = precomputed_max_j {
        mj
    } else {
        let h2 = hodge_exact_scaled(model);
        let mut mj = 0.0_f64;
        for site in 0..model.site_count() {
            for a in 0..3 {
                let raw = match current_raw {
                    Some(cur) => cur[site][a],
                    None => backward_curl_weighted_at(model, flux, h2, site, a),
                };
                let j_scaled = raw.mul_exact(h_s[a]).div_exact(v2_ex);
                let j_val = round_exact_ratio(
                    j_scaled,
                    || exact_edge_j_num_terms(model, flux, site, a),
                    &v2_terms[..v2_len],
                    HallCtStage::Operator,
                )?
                .abs();
                mj = mj.max(j_val);
            }
        }
        mj
    };

    let hall_parameter = if model.resistivity() > 0.0 {
        let eta_s = ScaledVal::from_f64(model.resistivity());
        let k_sup = model.hall_coeff_sup();
        let k_s = ScaledPairErr::from_f64(k_sup);
        let k_sv = ScaledVal::from_f64(k_sup);
        let eta_p = ScaledPairErr::from_f64(model.resistivity());
        let mut v_eta = [ScaledVal::ZERO; 8];
        let mut n_ve = 0usize;
        for &vt in &v_terms[..v_len] {
            let (p0, p1) = exact_mul_pair(vt, eta_s);
            for p in [p0, p1] {
                if p.m != 0.0 {
                    v_eta[n_ve] = p;
                    n_ve += 1;
                }
            }
        }
        let mut max_hp = 0.0_f64;
        for a in 0..3 {
            let hp_scaled = k_s.mul_exact(b_axis_scaled[a]).div_exact(eta_p);
            let hp_val = round_exact_ratio(
                hp_scaled,
                || {
                    let mut out = [ScaledVal::ZERO; 32];
                    let mut n = 0usize;
                    let (p0, p1) = exact_mul_pair(
                        ScaledVal::from_f64(max_flux[a]),
                        ScaledVal::from_f64(spacing[a]),
                    );
                    for p in [p0, p1] {
                        if p.m != 0.0 {
                            let (q0, q1) = exact_mul_pair(p, k_sv);
                            for q in [q0, q1] {
                                if q.m != 0.0 {
                                    out[n] = q;
                                    n += 1;
                                }
                            }
                        }
                    }
                    (out, n)
                },
                &v_eta[..n_ve],
                HallCtStage::Operator,
            )?
            .abs();
            max_hp = max_hp.max(hp_val);
        }
        Some(max_hp)
    } else {
        None
    };

    Ok(HallCtDiagnostics {
        time: state.time(),
        step: state.step(),
        magnetic_energy: total_energy,
        fluctuation_energy,
        guide_flux,
        ohmic_power: ohmic,
        max_divergence: div,
        max_magnetic_field: max_b,
        max_current_density: max_j,
        hall_parameter,
    })
}

fn compute_field_view(
    model: &HallCtModel,
    flux: &[[f64; 3]],
    current_raw: Option<&[[ScaledPairErr; 3]]>,
) -> Result<HallCtFieldView, HallCtError> {
    let sites = model.site_count();
    let spacing = model.spacing();
    let h_s = spacing.map(ScaledPairErr::from_f64);
    let h2 = hodge_exact_scaled(model);
    let v_ex = model_volume_exact(model);
    let two_v = v_ex.mul_exact(ScaledPairErr::from_f64(2.0));
    let v2_ex = v_ex.mul_exact(v_ex);
    let (_, two_v_terms, two_v_len, v2_terms, v2_len) = exact_volume_den_terms(spacing);

    let mut cell_b = try_vec_filled(sites, [0.0; 3])?;
    let mut cell_b_mag = try_vec_filled(sites, 0.0)?;
    for site in 0..sites {
        let plus = model.plus(site);
        let c = flux[site];
        let mut b_scaled = [ScaledPairErr::ZERO; 3];
        let mut b_vec = [0.0; 3];
        for a in 0..3 {
            b_scaled[a] = ScaledPairErr::from_pair(exact_sum_pair(c[a], flux[plus[a]][a]))
                .mul_exact(h_s[a])
                .div_exact(two_v);
            b_vec[a] = round_exact_ratio(
                b_scaled[a],
                || exact_cell_b_num_terms(spacing[a], c[a], flux[plus[a]][a]),
                &two_v_terms[..two_v_len],
                HallCtStage::Operator,
            )?;
        }
        cell_b[site] = b_vec;
        cell_b_mag[site] = scaled_norm3(
            b_scaled,
            |mid| {
                let (n0, l0) = exact_cell_b_num_terms(spacing[0], c[0], flux[plus[0]][0]);
                let (n1, l1) = exact_cell_b_num_terms(spacing[1], c[1], flux[plus[1]][1]);
                let (n2, l2) = exact_cell_b_num_terms(spacing[2], c[2], flux[plus[2]][2]);
                cmp_terms_sq_exact(
                    [&n0[..l0], &n1[..l1], &n2[..l2]],
                    &two_v_terms[..two_v_len],
                    mid,
                )
            },
            HallCtStage::Operator,
        )?;
    }

    let mut edge_j = try_vec_filled(sites, [0.0; 3])?;
    let mut edge_j_mag = try_vec_filled(sites, 0.0)?;
    for site in 0..sites {
        let mut j_scaled = [ScaledPairErr::ZERO; 3];
        let mut j_vec = [0.0; 3];
        for a in 0..3 {
            let raw = match current_raw {
                Some(cur) => cur[site][a],
                None => backward_curl_weighted_at(model, flux, h2, site, a),
            };
            j_scaled[a] = raw.mul_exact(h_s[a]).div_exact(v2_ex);
            j_vec[a] = round_exact_ratio(
                j_scaled[a],
                || exact_edge_j_num_terms(model, flux, site, a),
                &v2_terms[..v2_len],
                HallCtStage::Operator,
            )?;
        }
        edge_j[site] = j_vec;
        edge_j_mag[site] = scaled_norm3(
            j_scaled,
            |mid| {
                let (n0, l0) = exact_edge_j_num_terms(model, flux, site, 0);
                let (n1, l1) = exact_edge_j_num_terms(model, flux, site, 1);
                let (n2, l2) = exact_edge_j_num_terms(model, flux, site, 2);
                cmp_terms_sq_exact([&n0[..l0], &n1[..l1], &n2[..l2]], &v2_terms[..v2_len], mid)
            },
            HallCtStage::Operator,
        )?;
    }

    Ok(HallCtFieldView {
        extents: model.extents(),
        spacing: model.spacing(),
        cell_magnetic_field: cell_b,
        cell_magnetic_magnitude: cell_b_mag,
        edge_current_density: edge_j,
        edge_current_magnitude: edge_j_mag,
    })
}

impl HallCtState {
    /// Compute instantaneous physical diagnostics for the currently installed state
    /// without allocating full-grid compensated scratch buffers.
    pub fn diagnostics(&self) -> Result<HallCtDiagnostics, HallCtError> {
        compute_diagnostics(self, None, None)
    }

    /// Extract contiguous cell-centered `B` and edge-centered `J` buffers for rendering or RL.
    pub fn field_view(&self) -> Result<HallCtFieldView, HallCtError> {
        compute_field_view(self.model(), self.flux(), None)
    }

    /// Extract both scalar diagnostics and dense field buffers without redundant curl or
    /// current-rounding passes.
    ///
    /// For resistive models (`resistivity > 0`), retains one temporary compensated edge-current
    /// buffer (`3 * size_of::<ScaledPairErr>()` per site, ~144 bytes/site on 64-bit targets)
    /// alongside the returned field buffers so Ohmic power reuses the weighted curl.
    pub fn evaluate(&self) -> Result<HallCtEvaluation, HallCtError> {
        let current_raw = if self.model().resistivity() > 0.0 {
            Some(compute_current_raw_f64(self.model(), self.flux())?)
        } else {
            None
        };
        let fields = compute_field_view(self.model(), self.flux(), current_raw.as_deref())?;
        let max_j = fields
            .edge_current_density
            .iter()
            .flatten()
            .fold(0.0_f64, |acc, &v| acc.max(v.abs()));
        let diagnostics = compute_diagnostics(self, current_raw.as_deref(), Some(max_j))?;
        Ok(HallCtEvaluation {
            diagnostics,
            fields,
        })
    }

    /// Export a self-contained [`HallCtSnapshot`] of the currently installed state.
    pub fn snapshot(&self) -> Result<HallCtSnapshot, HallCtError> {
        let spec = self.model().to_spec()?;
        let mut flux = Vec::new();
        flux.try_reserve_exact(self.flux().len())
            .map_err(|_| HallCtError::Allocation)?;
        flux.extend_from_slice(self.flux());
        Ok(HallCtSnapshot {
            spec,
            flux,
            time: self.time(),
            step: self.step(),
        })
    }

    /// Reconstruct and validate a [`HallCtState`] from a [`HallCtSnapshot`].
    ///
    /// Checks site count, flux shape, flux finiteness, time, divergence limit, and
    /// discrete flux divergence before allocating compiled periodic neighbor tables.
    /// Any snapshot exported by [`Self::snapshot`], including a terminal state at
    /// `step == u64::MAX`, restores cleanly for inspection; subsequent stepping past
    /// `u64::MAX` returns [`HallCtError::InvalidTimestep`].
    pub fn from_snapshot(
        snapshot: HallCtSnapshot,
        grid_limits: HallCtGridLimits,
        divergence_limit: f64,
    ) -> Result<Self, HallCtError> {
        let sites = checked_site_count(snapshot.spec.extents, grid_limits)?;
        super::solver::validate_state_inputs(
            sites,
            &snapshot.flux,
            snapshot.time,
            divergence_limit,
        )?;
        let divergence = max_divergence_for_extents(snapshot.spec.extents, &snapshot.flux)?;
        if divergence > divergence_limit {
            return Err(HallCtError::DivergenceExceeded {
                actual: divergence,
                limit: divergence_limit,
            });
        }
        let model = snapshot.spec.build(grid_limits)?;
        Self::from_validated(
            model,
            snapshot.flux,
            snapshot.time,
            snapshot.step,
            divergence,
        )
    }
}
