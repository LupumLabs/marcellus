#[cfg(any(test, feature = "rlvr"))]
use super::operator::magnetic_energy_fluctuation_gap;
use super::{
    HallCtBudget, HallCtError, HallCtGridLimits, HallCtModel, HallCtSpec, HallCtStage, HallCtState,
    arith::{ScaledPairErr, ScaledVal, exact_mul_pair, exact_sum_pair},
    operator::{
        backward_curl_weighted_at, cmp_terms_sq_exact, exact_cell_b_num_terms,
        exact_edge_j_num_terms, exact_guide_flux, exact_volume_den_terms, hodge_exact_scaled,
        magnetic_energy, magnetic_energy_fluctuation, max_divergence_for_extents,
        model_volume_exact, ohmic_power_exact, round_exact_ratio, scaled_norm3,
    },
    spec::{checked_site_count, spec_fingerprint},
    spectrum::{HallCtSpectrum, compute_spectrum},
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

/// Lightweight validated checkpoint bound to a specific compiled [`HallCtModel`].
///
/// Unlike [`HallCtSnapshot`], a checkpoint omits the model specification and can
/// be restored in place via [`HallCtState::restore_checkpoint`] without
/// allocating or recompiling periodic neighbor tables.
#[derive(Clone, Debug, PartialEq)]
pub struct HallCtCheckpoint {
    extents: [usize; 3],
    model_fingerprint: [u8; 32],
    flux: Vec<[f64; 3]>,
    time: f64,
    step: u64,
    divergence: f64,
}

impl HallCtCheckpoint {
    /// Grid extents `[nx, ny, nz]` of the captured state.
    pub const fn extents(&self) -> [usize; 3] {
        self.extents
    }
    /// Canonical SHA-256 fingerprint of the compiled [`HallCtModel`] that created this checkpoint.
    pub const fn model_fingerprint(&self) -> [u8; 32] {
        self.model_fingerprint
    }
    /// Captured lower-face magnetic flux in x-fastest order.
    pub fn flux(&self) -> &[[f64; 3]] {
        &self.flux
    }
    /// Captured simulation time in seconds.
    pub const fn time(&self) -> f64 {
        self.time
    }
    /// Captured installed step count.
    pub const fn step(&self) -> u64 {
        self.step
    }
    /// Captured maximum absolute cell flux divergence in Wb.
    pub const fn divergence(&self) -> f64 {
        self.divergence
    }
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

#[cfg(feature = "rlvr")]
/// Conservative outward upper bound on `max_{q,a} |J_{q,a}|` in A/m^2 for `flux`.
///
/// Rounds strictly upward at every intermediate step so an exact edge current
/// slightly exceeding a representable limit cannot round down and pass a safety gate.
pub(crate) fn max_current_density_upper(
    model: &HallCtModel,
    flux: &[[f64; 3]],
) -> Result<f64, HallCtError> {
    let spacing = model.spacing();
    let h_sv = spacing.map(ScaledVal::from_f64);
    let h2 = hodge_exact_scaled(model);
    let v_lo = h_sv[0].mul_abs_down(h_sv[1]).mul_abs_down(h_sv[2]);
    let v2_lo = v_lo.mul_abs_down(v_lo);
    let mut peak = ScaledVal::ZERO;
    for site in 0..model.site_count() {
        for (a, &ha) in h_sv.iter().enumerate() {
            let raw = backward_curl_weighted_at(model, flux, h2, site, a);
            let j_up = raw.abs_up().mul_abs_up(ha).div_abs_up(v2_lo);
            peak = peak.max_abs(j_up);
        }
    }
    peak.to_abs_f64_up(HallCtStage::Operator)
}

#[cfg(any(test, feature = "rlvr"))]
/// Distance in J from the band `[lo, hi]` to the fluctuation energy of `flux`.
///
/// Zero exactly when the unrounded energy lies in the band.
pub(crate) fn fluctuation_band_distance(
    model: &HallCtModel,
    flux: &[[f64; 3]],
    [lo, hi]: [f64; 2],
) -> Result<f64, HallCtError> {
    let guide = exact_guide_flux(flux)?;
    let energy = magnetic_energy_fluctuation(model, flux, guide, &mut || Ok(()))?;
    // Rounding is monotone, so the nearest value decides unless it is the bound itself.
    let compare = |bound: f64| {
        if energy == bound {
            magnetic_energy_fluctuation_gap(model, flux, guide, bound)
        } else {
            Ok((energy.total_cmp(&bound), (energy - bound).abs()))
        }
    };
    let (below, short) = compare(lo)?;
    let (above, excess) = compare(hi)?;
    let distance = if below.is_lt() {
        short
    } else if above.is_gt() {
        excess
    } else {
        return Ok(0.0);
    };
    Ok(distance.max(f64::from_bits(1)))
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

/// Cell samples and norms rounded independently from the same physical vector.
pub(crate) struct CellSamples {
    pub(crate) vectors: Vec<[f64; 3]>,
    pub(crate) magnitudes: Vec<f64>,
}

/// Four parallel incident edges contribute at most 32 exact terms each.
fn cell_current_terms(
    model: &HallCtModel,
    flux: &[[f64; 3]],
    site: usize,
    a: usize,
) -> ([ScaledVal; 128], usize) {
    let (j, k) = ((a + 1) % 3, (a + 2) % 3);
    let plus = model.plus(site);
    let mut terms = [ScaledVal::ZERO; 128];
    let mut len = 0;
    for edge in [site, plus[j], plus[k], model.plus(plus[j])[k]] {
        let (part, count) = exact_edge_j_num_terms(model, flux, edge, a);
        terms[len..len + count].copy_from_slice(&part[..count]);
        len += count;
    }
    (terms, len)
}

/// Average curl(B) / mu before compressing any individual edge to two words.
pub(crate) fn cell_centered_current_for_flux(
    model: &HallCtModel,
    flux: &[[f64; 3]],
    permeability: f64,
) -> Result<CellSamples, HallCtError> {
    let sites = model.site_count();
    let (_, _, _, v2, n) = exact_volume_den_terms(model.spacing());
    let four_mu = ScaledVal::from_f64(permeability).scale_exp(2);
    let mut den = [ScaledVal::ZERO; 40];
    for (pair, &v) in den.as_chunks_mut::<2>().0.iter_mut().zip(&v2[..n]) {
        let (hi, lo) = exact_mul_pair(four_mu, v);
        *pair = [hi, lo];
    }
    let den = &den[..2 * n];
    let scale = ScaledPairErr::sum_exact_vals(den, ScaledVal::ZERO);
    let mut vectors = try_vec_filled(sites, [0.0; 3])?;
    let mut magnitudes = try_vec_filled(sites, 0.0)?;
    for site in 0..sites {
        let terms = [0, 1, 2].map(|a| cell_current_terms(model, flux, site, a));
        let parts = terms.each_ref().map(|(words, n)| &words[..*n]);
        let scaled =
            parts.map(|v| ScaledPairErr::sum_exact_vals(v, ScaledVal::ZERO).div_exact(scale));
        for a in 0..3 {
            vectors[site][a] =
                round_exact_ratio(scaled[a], || terms[a], den, HallCtStage::Operator)?;
        }
        magnitudes[site] = scaled_norm3(
            scaled,
            |mid| cmp_terms_sq_exact(parts, den, mid),
            HallCtStage::Operator,
        )?;
    }
    Ok(CellSamples {
        vectors,
        magnitudes,
    })
}

pub(crate) fn average_pair_exact(a: f64, b: f64) -> Result<f64, HallCtError> {
    if !(a.is_finite() && b.is_finite()) {
        return Err(HallCtError::NonFinite(HallCtStage::Operator));
    }
    ScaledPairErr::from_pair(exact_sum_pair(a, b))
        .mul_scaled(ScaledVal::new(1.0, -1))
        .to_f64_checked(HallCtStage::Operator)
}

pub(crate) fn cell_magnetic_for_flux(
    model: &HallCtModel,
    flux: &[[f64; 3]],
) -> Result<CellSamples, HallCtError> {
    let sites = model.site_count();
    let spacing = model.spacing();
    let h_s = spacing.map(ScaledPairErr::from_f64);
    let two_v = model_volume_exact(model).mul_exact(ScaledPairErr::from_f64(2.0));
    let (_, two_v_terms, two_v_len, _, _) = exact_volume_den_terms(spacing);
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

    Ok(CellSamples {
        vectors: cell_b,
        magnitudes: cell_b_mag,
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
    let v2_ex = v_ex.mul_exact(v_ex);
    let (_, _, _, v2_terms, v2_len) = exact_volume_den_terms(spacing);

    let cell_b = cell_magnetic_for_flux(model, flux)?;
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
        cell_magnetic_field: cell_b.vectors,
        cell_magnetic_magnitude: cell_b.magnitudes,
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

    /// Capture a lightweight validated [`HallCtCheckpoint`] bound to this state's model.
    pub fn checkpoint(&self) -> Result<HallCtCheckpoint, HallCtError> {
        let mut flux = Vec::new();
        flux.try_reserve_exact(self.flux().len())
            .map_err(|_| HallCtError::Allocation)?;
        flux.extend_from_slice(self.flux());
        Ok(HallCtCheckpoint {
            extents: self.model().extents(),
            model_fingerprint: self.model().fingerprint(),
            flux,
            time: self.time(),
            step: self.step(),
            divergence: self.divergence(),
        })
    }

    /// Restore a [`HallCtCheckpoint`] in place without allocating or recompiling the model.
    ///
    /// Fails closed (leaving `self` untouched) if the checkpoint belongs to a different
    /// model geometry or parameter specification. Restoring clears prior-step provenance
    /// and mints a fresh run identity.
    pub fn restore_checkpoint(&mut self, checkpoint: &HallCtCheckpoint) -> Result<(), HallCtError> {
        let expected = self.model().extents();
        if checkpoint.extents != expected {
            return Err(HallCtError::ModelMismatch {
                expected,
                actual: checkpoint.extents,
            });
        }
        if checkpoint.model_fingerprint != self.model().fingerprint() {
            return Err(HallCtError::CheckpointModelMismatch);
        }
        if checkpoint.flux.len() != self.model().site_count() {
            return Err(HallCtError::FieldShape {
                expected: self.model().site_count(),
                actual: checkpoint.flux.len(),
            });
        }
        self.restore_validated_in_place(
            &checkpoint.flux,
            checkpoint.time,
            checkpoint.step,
            checkpoint.divergence,
        );
        Ok(())
    }

    /// Validate and restore a [`HallCtSnapshot`] in place, reusing the compiled model.
    ///
    /// Rejects snapshots whose specification does not match the installed model or whose
    /// fields violate finiteness or `divergence_limit`, leaving `self` untouched on failure.
    pub fn restore_from_snapshot(
        &mut self,
        snapshot: &HallCtSnapshot,
        divergence_limit: f64,
    ) -> Result<(), HallCtError> {
        let expected = self.model().extents();
        if snapshot.spec.extents != expected {
            return Err(HallCtError::ModelMismatch {
                expected,
                actual: snapshot.spec.extents,
            });
        }
        if spec_fingerprint(&snapshot.spec) != self.model().fingerprint() {
            return Err(HallCtError::CheckpointModelMismatch);
        }
        let sites = self.model().site_count();
        super::solver::validate_state_inputs(
            sites,
            &snapshot.flux,
            snapshot.time,
            divergence_limit,
        )?;
        let divergence = max_divergence_for_extents(expected, &snapshot.flux)?;
        if divergence > divergence_limit {
            return Err(HallCtError::DivergenceExceeded {
                actual: divergence,
                limit: divergence_limit,
            });
        }
        self.restore_validated_in_place(&snapshot.flux, snapshot.time, snapshot.step, divergence);
        Ok(())
    }

    /// Compute a compact deterministic 3D Fourier spectral summary of the magnetic field.
    pub fn spectral_summary(&self, max_modes: usize) -> Result<HallCtSpectrum, HallCtError> {
        compute_spectrum(self, max_modes, None)
    }

    /// Compute a compact deterministic 3D Fourier spectral summary while billing `budget`.
    pub fn spectral_summary_metered(
        &self,
        max_modes: usize,
        budget: &mut HallCtBudget,
    ) -> Result<HallCtSpectrum, HallCtError> {
        compute_spectrum(self, max_modes, Some(budget))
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
