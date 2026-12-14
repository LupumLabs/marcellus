//! A drift-aware reference over the wind-drift layer, and the kinetic load it
//! declares on itself. Floats; a proposer: nothing here is a bound, and the
//! exact kernels check every returned word.
//!
//! The layer is the half-space step profile of `profile.rs` (shear `S`,
//! onset `t_w`, `delta = sqrt(nu (t - t_w))`). Per radius cell `[t0, t1]`:
//!
//! * The surrogate `c~(theta)`, at `theta = 0, 1/3, 1`: per along-wind mode
//!   the eight Lean kernels of `DriftCoefficients` read by the volume terms
//!   (speed `U`, shear `g`, jet `(J_x, U chi)`, lift `(C_x, C_z/alpha)`, real
//!   and imaginary parts), each degree six per element of the depth mesh,
//!   the rounded `L2(ds)` projection of the profile's kernel; the surface
//!   speed is the profile's `U_s` (not declared, not approximated).
//! * The reference: the Galerkin T9 equation with the volume terms of Lean
//!   `driftVolume c~` (`galerkin.rs`) as a load, stepped by two-stage Radau
//!   IIA with the drift at the stage times `t0 + D/3` and `t1`; the turn of
//!   the drift couples the phases (`coupled.rs`). The tangential traction is
//!   left out of the equation: it is charged as its own word, and a reference
//!   that solved it would carry it again in its residual.
//! * The declared load `Lambda(theta) = M^-1 b(c~(theta), C(theta))` at the
//!   three nodes, `M` the T9 mass form `rho h (<w, w> + <v, v> / Q)` and
//!   `b_i` the volume terms tested on coordinate `i`: the slope vector of
//!   Lean `declaredLoad`, quadratic in time through its nodes, so that the
//!   residual against the load plus `massDual lambda` is the poloidal
//!   residual at the rate `C' - Lambda`.
//!
//! The crosswind mode has no drift load (`driftLoad_crosswind`) and keeps the
//! drift-free step with zero declared and surrogate words.
use super::super::charge::PiecewiseChargeError;
use super::super::charge::radius::kernel::drift::sharp::{
    CROSSWIND, DeclaredLoadWordsV1, DeclaredModeWordsV1, SHARP_MODES,
};
use super::super::operator::PiecewiseModeMatrices;
use super::super::{
    PIECEWISE_FLOW_STEP_WORK, PiecewiseCellWordsV1, PiecewiseCoefficients, PiecewiseDiagnostics,
    PiecewiseFlowError, PiecewiseFlowLimits, PiecewiseOperator, PiecewiseRadauPlan,
    PiecewiseReceipt, PiecewiseState, PiecewiseTractionCell, T9_DEGREE, T9_DOF, T9_ELEMENTS,
    charge, linalg, validate_limits, validate_values,
};
use super::interpolate;
use crate::free_surface::response::{Budget, Loads, MODES, Phase};

mod coupled;
mod dual;
mod galerkin;
mod premise;
mod profile;
mod surrogate;
#[cfg(test)]
mod tests;

pub use dual::DriftDualPlan;
pub use premise::{DepthNode, DriftPremiseProposal, DriftPremiseRefusal};
pub use surrogate::{DriftTerms, KernelPieces, LEAN_KERNELS, ModeSurrogate, kernel};

use galerkin::{DriftOperator, NormalizedDrift};
use profile::{Kernels, StepProfile};

/// Number of mode-free kernels the surrogate is fit from, in the order
/// `U, g, J_x, U chi, A0, A2, B0, U^2 chi', U^2 chi` (`profile.rs`).
pub const MODE_FREE_KERNELS: usize = Kernels::COUNT;

/// The time nodes `theta = 0, 1/3, 1` of a cell.
pub const NODES: usize = 3;

#[derive(Debug, thiserror::Error)]
pub enum DriftReferenceError {
    #[error(transparent)]
    Flow(#[from] PiecewiseFlowError),
    #[error(transparent)]
    Charge(#[from] PiecewiseChargeError),
    #[error("drift layer needs a finite nonnegative shear and a finite onset")]
    Layer,
    #[error("certificate cells need a finite start, a positive duration and a cell")]
    Certificate,
    #[error("radius cell [{start}, {end}] lies in no single certificate cell")]
    Outside { start: f64, end: f64 },
}

/// The step profile of a wind stress switched on at `onset`: surface shear
/// `S = tau / mu` in 1/s, `delta = sqrt(nu (t - onset))`, no layer before.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct DriftLayer {
    shear: f64,
    onset: f64,
}

impl DriftLayer {
    pub fn new(shear: f64, onset: f64) -> Result<Self, DriftReferenceError> {
        if !shear.is_finite() || shear < 0.0 || !onset.is_finite() {
            return Err(DriftReferenceError::Layer);
        }
        Ok(Self { shear, onset })
    }
    pub const fn shear(&self) -> f64 {
        self.shear
    }
    pub const fn onset(&self) -> f64 {
        self.onset
    }
}

/// The sharp certificate's cells `[start + n D, start + (n + 1) D]`,
/// `n < count`: every radius cell lies in one of them.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct CertificateCells {
    start: f64,
    duration: f64,
    count: usize,
}

impl CertificateCells {
    pub fn new(start: f64, duration: f64, count: usize) -> Result<Self, DriftReferenceError> {
        let end = start + duration * count as f64;
        if !start.is_finite()
            || !duration.is_finite()
            || duration <= 0.0
            || count == 0
            || !end.is_finite()
        {
            return Err(DriftReferenceError::Certificate);
        }
        Ok(Self {
            start,
            duration,
            count,
        })
    }

    /// End `n` of the cells in binary64, `start + D n` rounded once.
    fn boundary(&self, n: usize) -> f64 {
        self.start + self.duration * n as f64
    }

    /// The cell holding `[start, end]` against its binary64 ends. The ends
    /// are nondecreasing in the index, so the last cell whose start end is at
    /// most `start` holds the interval if any cell does; a bisection over
    /// the index finds it in at most 64 halvings.
    fn containing(&self, start: f64, end: f64) -> Option<usize> {
        if start.is_nan() || self.boundary(0) > start {
            return None;
        }
        // Invariant: `boundary(low) <= start` and `high == count` or
        // `boundary(high) > start`.
        let (mut low, mut high) = (0, self.count);
        while high - low > 1 {
            let middle = low + (high - low) / 2;
            if self.boundary(middle) <= start {
                low = middle;
            } else {
                high = middle;
            }
        }
        (end <= self.boundary(low + 1)).then_some(low)
    }
}

/// The surrogate of one time node.
#[derive(Clone, Copy, Debug)]
struct NodeSurrogate {
    modes: [ModeSurrogate; MODES],
    surface: f64,
    fit_error: [f64; MODE_FREE_KERNELS],
}

impl NodeSurrogate {
    /// Every word of the node is finite (a finite but huge shear is not).
    fn is_finite(&self) -> bool {
        self.surface.is_finite()
            && self
                .modes
                .iter()
                .flat_map(|mode| mode.kernels.iter().flatten().flatten())
                .all(|v| v.is_finite())
    }
}

/// Reusable drift-aware Radau plan: the drift-free plan of the same operator
/// and duration, the layer, the declared terms, the certificate cells and
/// the normalized strain `L^-1 A L^-T` of each along-wind mode.
#[derive(Debug)]
pub struct DriftRadauPlan<'o> {
    base: PiecewiseRadauPlan<'o>,
    layer: DriftLayer,
    terms: DriftTerms,
    certificate: CertificateCells,
    strain: [Option<Vec<f64>>; MODES],
}

impl<'o> DriftRadauPlan<'o> {
    pub fn new(
        operator: &'o PiecewiseOperator,
        duration: f64,
        layer: DriftLayer,
        terms: DriftTerms,
        certificate: CertificateCells,
        limits: PiecewiseFlowLimits,
        budget: &mut Budget,
    ) -> Result<Self, DriftReferenceError> {
        let base = PiecewiseRadauPlan::new(operator, duration, limits, budget)?;
        let mut strain = [None, None, None];
        for (m, mat) in operator.matrices.iter().enumerate() {
            if along_wind(mat) {
                strain[m] = Some(linalg::normalized(&mat.strain, &mat.mass_cholesky, budget)?);
            }
        }
        Ok(Self {
            base,
            layer,
            terms,
            certificate,
            strain,
        })
    }

    pub const fn operator(&self) -> &'o PiecewiseOperator {
        self.base.operator
    }
    pub const fn duration(&self) -> f64 {
        self.base.duration
    }
    pub const fn layer(&self) -> DriftLayer {
        self.layer
    }
    pub const fn terms(&self) -> DriftTerms {
        self.terms
    }
    pub const fn certificate(&self) -> CertificateCells {
        self.certificate
    }

    fn profile(&self, time: f64) -> StepProfile {
        let [h, rho, mu, ..] = self.operator().parameters.values();
        StepProfile::new(self.layer.shear, mu / rho, h, time - self.layer.onset)
    }

    fn node_surrogate(&self, time: f64) -> NodeSurrogate {
        let operator = self.operator();
        let profile = self.profile(time);
        let fit = surrogate::fit(&profile);
        let [_, rho, mu, ..] = operator.parameters.values();
        let modes = std::array::from_fn(|m| {
            let mat = &operator.matrices[m];
            if along_wind(mat) {
                surrogate::mode_kernels(&fit, mat.wave[0], mat.square, mu / rho, self.terms)
            } else {
                ModeSurrogate::ZERO
            }
        });
        NodeSurrogate {
            modes,
            surface: profile.surface_speed(),
            fit_error: fit.relative_error,
        }
    }

    /// Prepares one drift-aware cell from `state` under the affine traction
    /// of `cell`. Refuses as the drift-free `prepare` does, a radius cell in
    /// no single certificate cell, and a stage residual (`residual`) above
    /// `limits.relative_stage_residual`.
    pub fn prepare<'s>(
        &self,
        state: &'s mut PiecewiseState<'o>,
        cell: &PiecewiseTractionCell<'o>,
        limits: PiecewiseFlowLimits,
        budget: &mut Budget,
    ) -> Result<DriftPrepared<'s, 'o>, DriftReferenceError> {
        let operator = self.operator();
        if !std::ptr::eq(state.operator, operator) || !std::ptr::eq(cell.operator, operator) {
            return Err(PiecewiseFlowError::Owner.into());
        }
        if state.time.to_bits() != cell.start.to_bits()
            || state.steps == u64::MAX
            || self.duration().to_bits() != cell.duration.to_bits()
        {
            return Err(PiecewiseFlowError::Time.into());
        }
        validate_limits(limits)?;
        charge(budget, PIECEWISE_FLOW_STEP_WORK)?;
        let end = cell.start + cell.duration;
        let stage_times = [cell.start + cell.duration / 3.0, end];
        if stage_times[0] <= cell.start || stage_times[0] >= end {
            return Err(PiecewiseFlowError::Time.into());
        }
        let certificate_cell =
            self.certificate
                .containing(cell.start, end)
                .ok_or(DriftReferenceError::Outside {
                    start: cell.start,
                    end,
                })?;
        let surrogates = [cell.start, stage_times[0], end].map(|t| self.node_surrogate(t));
        if surrogates.iter().any(|node| !node.is_finite()) {
            return Err(PiecewiseFlowError::Range("drift surrogate").into());
        }
        let drift: [[Option<DriftOperator>; NODES]; MODES] = std::array::from_fn(|m| {
            std::array::from_fn(|n| {
                self.strain[m]
                    .is_some()
                    .then(|| DriftOperator::assemble(operator, m, &surrogates[n].modes[m]))
                    .filter(|op| !op.is_zero())
            })
        });
        let stage_loads = [cell.at(1.0 / 3.0)?, cell.end_load];
        let source = state.values;
        // The landed step gives the transverse sectors and the crosswind
        // mode; the along-wind poloidal blocks are replaced below.
        let mut stages = super::proposal(&self.base, &source, &stage_loads, budget)?;
        for m in 0..MODES {
            let Some(strain) = &self.strain[m] else {
                continue;
            };
            if drift[m][1].is_none() && drift[m][2].is_none() {
                continue;
            }
            charge(budget, 0)?;
            let mat = &operator.matrices[m];
            let normalized = [&drift[m][1], &drift[m][2]].map(|op| {
                op.as_ref().map_or_else(NormalizedDrift::zero, |op| {
                    op.normalized(&mat.mass_cholesky, mat.restoring)
                })
            });
            let blocks = coupled::stages(
                &self.base,
                strain,
                m,
                &source[m],
                &stage_loads,
                [&normalized[0], &normalized[1]],
                budget,
            )?;
            for (stage, (slopes, height)) in stages.iter_mut().zip(blocks) {
                stage[m].poloidal = slopes;
                stage[m].height = height;
            }
        }
        validate_values(&stages[0])?;
        validate_values(&stages[1])?;
        let nodes = [&source, &stages[0], &stages[1]];
        let mut declared = [[[[0.0; 2]; T9_DOF]; MODES]; NODES];
        let mut identity: f64 = 0.0;
        for m in 0..MODES {
            let mat = &operator.matrices[m];
            for n in 0..NODES {
                let Some(op) = &drift[m][n] else { continue };
                let b = op.load(&nodes[n][m].poloidal, nodes[n][m].height);
                for p in 0..2 {
                    let lambda = linalg::upper(
                        &mat.mass_cholesky,
                        &linalg::lower(&mat.mass_cholesky, &b[p]),
                    );
                    for i in 0..T9_DOF {
                        declared[n][m][i][p] = finite_or(lambda[i])?;
                    }
                    identity = identity.max(mass_identity(mat, &lambda, &b[p]));
                }
            }
        }
        let residual = self.residual(
            &source,
            &stages,
            &stage_loads,
            &drift,
            cell.duration,
            budget,
        )?;
        if residual > limits.relative_stage_residual {
            return Err(PiecewiseFlowError::Diagnostic {
                quantity: "scaled drift-aware stage residual",
                value: residual,
                limit: limits.relative_stage_residual,
            }
            .into());
        }
        let drift_free = operator.measure(&source, &stages, cell, &stage_loads, budget)?;
        charge(budget, 0)?;
        Ok(DriftPrepared {
            receipt: DriftReceipt {
                inner: PiecewiseReceipt {
                    operator,
                    source,
                    stages,
                    start: cell.start,
                    duration: cell.duration,
                    stage_times,
                    start_load: cell.start_load,
                    end_load: cell.end_load,
                    stage_loads,
                    diagnostics: drift_free,
                },
                layer: self.layer,
                terms: self.terms,
                declared,
                surrogates,
                diagnostics: DriftDiagnostics {
                    certificate_cell,
                    maximum_scaled_residual: residual,
                    declared_identity: identity,
                    fit_error: surrogates.map(|s| s.fit_error),
                    drift_free,
                },
            },
            state,
        })
    }

    /// Largest scaled row of the stage equations of every sector, from the
    /// physical matrices, independently of the solves: poloidal
    /// `M C' + A C + R eta w(1) - f - b(c~, C)`, kinematic `eta' - w(1)` and
    /// transverse `M_t B' + A_t B - f_t v(1)`. The landed work balances are
    /// not checked: the drift does work.
    fn residual(
        &self,
        source: &PiecewiseCoefficients,
        stages: &[PiecewiseCoefficients; 2],
        stage_loads: &[Loads; 2],
        drift: &[[Option<DriftOperator>; NODES]; MODES],
        duration: f64,
        budget: &mut Budget,
    ) -> Result<f64, PiecewiseFlowError> {
        let operator = self.operator();
        let h = operator.parameters.values()[0];
        let top_w = &operator.geometry.top_w;
        let top_v = &operator.geometry.top_v;
        let mut maximum: f64 = 0.0;
        for (s, theta) in [1.0 / 3.0, 1.0].into_iter().enumerate() {
            let rate = interpolate(source, stages, theta, duration, true);
            for m in 0..MODES {
                charge(budget, 0)?;
                let mat = &operator.matrices[m];
                let value = &stages[s][m];
                let b = drift[m][s + 1]
                    .as_ref()
                    .map(|op| op.load(&value.poloidal, value.height));
                for p in 0..2 {
                    let f = super::super::operator::loads(mat, stage_loads[s][m], p, h);
                    let mass = product(&mat.mass, &rate[m].poloidal, p);
                    let strain = product(&mat.strain, &value.poloidal, p);
                    let mut w_top = 0.0;
                    for i in 0..T9_DOF {
                        w_top += top_w[i] * value.poloidal[i][p];
                        let spring = mat.restoring * value.height[p] * top_w[i];
                        let load = f[0] * top_w[i] + f[1] * top_v[i];
                        let volume = b.map_or(0.0, |b| b[p][i]);
                        let row = mass[i] + strain[i] + spring - load - volume;
                        let scale = 1.0
                            + mass[i].abs()
                            + strain[i].abs()
                            + spring.abs()
                            + load.abs()
                            + volume.abs();
                        maximum = maximum.max(row.abs() / scale);
                    }
                    let kinematic = rate[m].height[p] - w_top;
                    let scale = 1.0 + rate[m].height[p].abs() + w_top.abs();
                    maximum = maximum.max(kinematic.abs() / scale);
                    let mass = product(&mat.transverse_mass, &rate[m].transverse, p);
                    let strain = product(&mat.transverse_strain, &value.transverse, p);
                    for i in 0..T9_DOF {
                        let load = f[2] * top_v[i];
                        let row = mass[i] + strain[i] - load;
                        let scale = 1.0 + mass[i].abs() + strain[i].abs() + load.abs();
                        maximum = maximum.max(row.abs() / scale);
                    }
                }
            }
        }
        if !maximum.is_finite() {
            return Err(PiecewiseFlowError::Range("drift-aware stage residual"));
        }
        Ok(maximum)
    }
}

fn along_wind(mat: &PiecewiseModeMatrices) -> bool {
    mat.wave[0] != 0.0
}

fn finite_or(value: f64) -> Result<f64, PiecewiseFlowError> {
    if value.is_finite() {
        Ok(value)
    } else {
        Err(PiecewiseFlowError::Range("declared load"))
    }
}

/// `(A c)_i` for a row-major `T9_DOF` matrix and phase `p` of `c`.
fn product(matrix: &[f64], c: &[Phase; T9_DOF], p: usize) -> [f64; T9_DOF] {
    std::array::from_fn(|i| {
        matrix[i * T9_DOF..(i + 1) * T9_DOF]
            .iter()
            .zip(c)
            .map(|(a, v)| a * v[p])
            .sum()
    })
}

/// `max_i |M Lambda - b|_i / (|M||Lambda| + |b|)_i`: the declared identity.
fn mass_identity(mat: &PiecewiseModeMatrices, lambda: &[f64; T9_DOF], b: &[f64; T9_DOF]) -> f64 {
    (0..T9_DOF)
        .map(|i| {
            let row = &mat.mass[i * T9_DOF..(i + 1) * T9_DOF];
            let value: f64 = row.iter().zip(lambda).map(|(a, l)| a * l).sum();
            let scale: f64 = row
                .iter()
                .zip(lambda)
                .map(|(a, l)| (a * l).abs())
                .sum::<f64>()
                + b[i].abs();
            if scale > 0.0 {
                (value - b[i]).abs() / scale
            } else {
                0.0
            }
        })
        .fold(0.0, f64::max)
}

/// Approximate diagnostics of one drift-aware cell.
#[derive(Clone, Copy, Debug)]
pub struct DriftDiagnostics {
    /// Index of the certificate cell holding the radius cell.
    pub certificate_cell: usize,
    /// Largest scaled row of the drift-aware stage equations.
    pub maximum_scaled_residual: f64,
    /// Largest scaled row of `M Lambda = b` at the three nodes.
    pub declared_identity: f64,
    /// Relative `L2(ds)` error of each mode-free kernel's fit per node.
    pub fit_error: [[f64; MODE_FREE_KERNELS]; NODES],
    /// The landed diagnostics of the same stages against the drift-free
    /// equation, where the drift is a residual.
    pub drift_free: PiecewiseDiagnostics,
}

/// Owned drift-aware source, stages, declared load and surrogate of one
/// cell. A proposal receipt: no bound, residual or continuum privilege.
#[derive(Debug)]
pub struct DriftReceipt<'o> {
    inner: PiecewiseReceipt<'o>,
    layer: DriftLayer,
    terms: DriftTerms,
    declared: [[[Phase; T9_DOF]; MODES]; NODES],
    surrogates: [NodeSurrogate; NODES],
    diagnostics: DriftDiagnostics,
}

impl<'o> DriftReceipt<'o> {
    pub const fn operator(&self) -> &'o PiecewiseOperator {
        self.inner.operator
    }
    pub const fn source(&self) -> &PiecewiseCoefficients {
        &self.inner.source
    }
    pub const fn stages(&self) -> &[PiecewiseCoefficients; 2] {
        &self.inner.stages
    }
    pub const fn endpoint(&self) -> &PiecewiseCoefficients {
        &self.inner.stages[1]
    }
    pub const fn start(&self) -> f64 {
        self.inner.start
    }
    pub const fn duration(&self) -> f64 {
        self.inner.duration
    }
    pub const fn diagnostics(&self) -> &DriftDiagnostics {
        &self.diagnostics
    }
    /// `Lambda` at node `n` (`theta = 0, 1/3, 1`): per mode, coordinate,
    /// phase, in the units of the poloidal slope words per second.
    pub fn declared(&self, node: usize) -> Option<&[[Phase; T9_DOF]; MODES]> {
        self.declared.get(node)
    }
    /// The Lean kernels of mode `m` at node `n`.
    pub fn surrogate(&self, node: usize, mode: usize) -> Option<&ModeSurrogate> {
        self.surrogates.get(node)?.modes.get(mode)
    }
    /// The profile's surface speed `U_s` at node `n`.
    pub fn surface_speed(&self, node: usize) -> Option<f64> {
        Some(self.surrogates.get(node)?.surface)
    }

    pub fn capture(&self) -> DriftCellWordsV1 {
        DriftCellWordsV1 {
            packet: self.inner.capture(),
            declared: declared_words(&self.declared),
            surrogate: SurrogateWordsV1 {
                layer: [self.layer.shear, self.layer.onset].map(f64::to_bits),
                terms: self.terms,
                kernels: self.surrogates.map(|node| {
                    node.modes
                        .map(|mode| mode.kernels.map(|k| k.map(|piece| piece.map(f64::to_bits))))
                }),
                surface: self.surrogates.map(|node| node.surface.to_bits()),
            },
        }
    }
}

/// Exclusive installation authority for one drift-aware cell, as
/// `PiecewisePrepared`: commit installs the endpoint, drop keeps the source.
#[derive(Debug)]
#[must_use = "commit installs the candidate; drop/cancel preserves the source"]
pub struct DriftPrepared<'s, 'o> {
    state: &'s mut PiecewiseState<'o>,
    receipt: DriftReceipt<'o>,
}

impl<'o> DriftPrepared<'_, 'o> {
    pub const fn receipt(&self) -> &DriftReceipt<'o> {
        &self.receipt
    }
    pub fn cancel(self) {}
    pub fn commit(self) -> DriftReceipt<'o> {
        self.state.values = *self.receipt.endpoint();
        self.state.time = self.receipt.inner.stage_times[1];
        self.state.steps += 1;
        self.receipt
    }
}

// The along-wind modes and the crosswind mode are the catalogue.
const _: () = assert!(MODES == 3 && SHARP_MODES[0] != SHARP_MODES[1]);
const _: () = assert!(CROSSWIND != SHARP_MODES[0] && CROSSWIND != SHARP_MODES[1]);
const _: () = assert!(SHARP_MODES[0] < MODES && SHARP_MODES[1] < MODES && CROSSWIND < MODES);

/// The kernel's words of the declared load `Lambda` held by node, mode,
/// coordinate and phase in the layout of the packet's poloidal words (units
/// per second): node `n` is `theta = 0, 1/3, 1`, `values[n][position]` the
/// mode `SHARP_MODES[position]` and `crosswind[n]` the mode `CROSSWIND`,
/// each value rounded once to its binary64 word. The one conversion.
fn declared_words(declared: &[[[Phase; T9_DOF]; MODES]; NODES]) -> DeclaredLoadWordsV1 {
    let words = |n: usize, m: usize| DeclaredModeWordsV1 {
        poloidal: declared[n][m].map(|v| v.map(f64::to_bits)),
    };
    DeclaredLoadWordsV1 {
        values: std::array::from_fn(|n| SHARP_MODES.map(|m| words(n, m))),
        crosswind: std::array::from_fn(|n| words(n, CROSSWIND)),
    }
}

/// The surrogate of one cell: `kernels[n][m][k][e]` holds the seven
/// low-to-high monomial words, in the local coordinate of element `e`, of
/// Lean kernel `k` (order of [`kernel`]) of mode `m` at node `n`, physical
/// units; zero for the crosswind mode and for terms left out. `surface[n]`
/// is the profile's `U_s` and `layer` the shear and onset words.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SurrogateWordsV1 {
    pub layer: [u64; 2],
    pub terms: DriftTerms,
    pub kernels: [[[[[u64; T9_DEGREE + 1]; T9_ELEMENTS]; LEAN_KERNELS]; MODES]; NODES],
    pub surface: [u64; NODES],
}

/// One drift-aware cell's words, bound together: the packet of the
/// reference, its declared load in the words of the declared kernels (zero
/// for the crosswind mode) and the surrogate the load was formed from.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DriftCellWordsV1 {
    pub packet: PiecewiseCellWordsV1,
    pub declared: DeclaredLoadWordsV1,
    pub surrogate: SurrogateWordsV1,
}
