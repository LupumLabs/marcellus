use super::linalg::{self, Factor, Matrix};
use super::*;

/// Rounded physical-form entries used by the numerical proposer. Exact
/// descriptor/parameter words, not these entries, define a future checker.
#[derive(Debug)]
pub struct PiecewiseModeMatrices {
    pub(super) mass: Matrix,
    pub(super) strain: Matrix,
    pub(super) transverse_mass: Matrix,
    pub(super) transverse_strain: Matrix,
    pub(super) mass_cholesky: Matrix,
    pub(super) transverse_cholesky: Matrix,
    pub(super) wave: [f64; 2],
    pub(super) square: f64,
    pub(super) relative: f64,
    pub(super) restoring: f64,
}

impl PiecewiseModeMatrices {
    /// Flat row-major 54 by 54 approximate matrix.
    pub fn mass(&self) -> &[f64] {
        &self.mass
    }
    pub fn strain(&self) -> &[f64] {
        &self.strain
    }
    pub fn transverse_mass(&self) -> &[f64] {
        &self.transverse_mass
    }
    pub fn transverse_strain(&self) -> &[f64] {
        &self.transverse_strain
    }
    pub const fn wave(&self) -> [f64; 2] {
        self.wave
    }
    pub const fn wave_square(&self) -> f64 {
        self.square
    }
    pub const fn relative_square(&self) -> f64 {
        self.relative
    }
    pub const fn restoring(&self) -> f64 {
        self.restoring
    }
}

#[derive(Debug)]
pub struct PiecewiseOperator {
    pub(super) parameters: Parameters,
    pub(super) geometry: basis::Geometry,
    pub(super) matrices: Vec<PiecewiseModeMatrices>,
}

impl PiecewiseOperator {
    /// Bounded numerical setup for all three existing waves and both sectors.
    pub fn new(
        parameters: Parameters,
        limits: PiecewiseFlowLimits,
        budget: &mut Budget,
    ) -> Result<Self, PiecewiseFlowError> {
        validate_limits(limits)?;
        charge(budget, PIECEWISE_FLOW_OPERATOR_WORK)?;
        let [h, rho, mu, g, gamma, k0] = parameters.values();
        let h2 = positive(h * h, "depth square")?;
        let k02 = positive(k0 * k0, "wave square")?;
        let mass_scale = positive(rho * h, "mass scale")?;
        let strain_scale = positive(mu / h, "strain scale")?;
        let geometry = basis::Geometry::new(budget)?;
        let mut matrices = Vec::with_capacity(MODES);
        for wave in WAVES {
            charge(budget, 0)?;
            let n = T9_DOF;
            let square = positive(
                k02 * f64::from(wave[0] * wave[0] + wave[1] * wave[1]),
                "physical wave square",
            )?;
            let relative = positive(square * h2, "relative depth")?;
            let restoring = positive(rho * g + gamma * square, "restoring weight")?;
            let mut mass = linalg::zero(n);
            let mut strain = linalg::zero(n);
            let mut transverse_mass = linalg::zero(n);
            let mut transverse_strain = linalg::zero(n);
            for point in &geometry.points {
                charge(budget, 0)?;
                for i in 0..n {
                    let ci = point.dv[i] + relative * point.w[i];
                    for j in 0..=i {
                        let slot = i * n + j;
                        let cj = point.dv[j] + relative * point.w[j];
                        mass[slot] += point.weight
                            * mass_scale
                            * (point.w[i] * point.w[j] + point.v[i] * point.v[j] / relative);
                        strain[slot] += point.weight
                            * strain_scale
                            * (4.0 * point.v[i] * point.v[j] + ci * cj / relative);
                        transverse_mass[slot] +=
                            point.weight * mass_scale * square * point.v[i] * point.v[j];
                        transverse_strain[slot] += point.weight
                            * strain_scale
                            * square
                            * (point.dv[i] * point.dv[j] + relative * point.v[i] * point.v[j]);
                    }
                }
            }
            for matrix in [
                &mut mass,
                &mut strain,
                &mut transverse_mass,
                &mut transverse_strain,
            ] {
                for i in 0..n {
                    positive(matrix[i * n + i], "physical matrix diagonal")?;
                    for j in 0..=i {
                        let v = finite(matrix[i * n + j], "physical matrix entry")?;
                        matrix[j * n + i] = v;
                    }
                }
            }
            let mass_cholesky = linalg::cholesky(&mass, budget)?;
            let transverse_cholesky = linalg::cholesky(&transverse_mass, budget)?;
            matrices.push(PiecewiseModeMatrices {
                mass,
                strain,
                transverse_mass,
                transverse_strain,
                mass_cholesky,
                transverse_cholesky,
                wave: [k0 * f64::from(wave[0]), k0 * f64::from(wave[1])],
                square,
                relative,
                restoring,
            });
        }
        charge(budget, 0)?;
        Ok(Self {
            parameters,
            geometry,
            matrices,
        })
    }

    pub const fn parameters(&self) -> Parameters {
        self.parameters
    }
    pub const fn descriptor(&self) -> DepthDescriptorV1 {
        DepthDescriptorV1
    }
    pub fn matrices(&self, mode: usize) -> Option<&PiecewiseModeMatrices> {
        self.matrices.get(mode)
    }
    /// Approximate traces of the declared rational basis; not stored state.
    pub const fn top_w_trace(&self) -> &[f64; T9_DOF] {
        &self.geometry.top_w
    }
    pub const fn top_v_trace(&self) -> &[f64; T9_DOF] {
        &self.geometry.top_v
    }
    pub fn heap_scalar_values(&self) -> usize {
        MODES * 6 * T9_DOF * T9_DOF + self.geometry.points.len() * (3 * T9_DOF + 2)
    }

    pub fn state(
        &self,
        values: PiecewiseCoefficients,
        time: f64,
    ) -> Result<PiecewiseState<'_>, PiecewiseFlowError> {
        validate_values(&values)?;
        if !time.is_finite() {
            return Err(PiecewiseFlowError::Time);
        }
        Ok(PiecewiseState {
            operator: self,
            values,
            time,
            steps: 0,
        })
    }

    pub fn rest(&self, time: f64) -> Result<PiecewiseState<'_>, PiecewiseFlowError> {
        self.state([PiecewiseModeCoefficients::ZERO; MODES], time)
    }

    pub fn traction_cell(
        &self,
        start: f64,
        duration: f64,
        start_load: Loads,
        end_load: Loads,
    ) -> Result<PiecewiseTractionCell<'_>, PiecewiseFlowError> {
        if !start.is_finite()
            || !duration.is_finite()
            || duration <= 0.0
            || !(start + duration).is_finite()
            || start + duration <= start
        {
            return Err(PiecewiseFlowError::Time);
        }
        validate_loads(&start_load)?;
        validate_loads(&end_load)?;
        Ok(PiecewiseTractionCell {
            operator: self,
            start,
            duration,
            start_load,
            end_load,
        })
    }
}

pub(super) struct PlanMode {
    pub poloidal: Factor,
    pub transverse: Factor,
    pub normal: [f64; T9_DOF],
    pub shear: [f64; T9_DOF],
    pub transverse_load: [f64; T9_DOF],
}

impl std::fmt::Debug for PlanMode {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("PlanMode").finish_non_exhaustive()
    }
}

/// Reusable two-stage Radau IIA factors for one operator and original duration.
/// The four tableau entries are rational constants evaluated in binary64.
#[derive(Debug)]
pub struct PiecewiseRadauPlan<'o> {
    pub(super) operator: &'o PiecewiseOperator,
    pub(super) duration: f64,
    pub(super) modes: Vec<PlanMode>,
}

pub(super) const RADAU: [[f64; 2]; 2] = [[5.0 / 12.0, -1.0 / 12.0], [3.0 / 4.0, 1.0 / 4.0]];

impl<'o> PiecewiseRadauPlan<'o> {
    pub fn new(
        operator: &'o PiecewiseOperator,
        duration: f64,
        limits: PiecewiseFlowLimits,
        budget: &mut Budget,
    ) -> Result<Self, PiecewiseFlowError> {
        validate_limits(limits)?;
        positive(duration, "Radau duration")?;
        charge(budget, PIECEWISE_FLOW_PLAN_WORK)?;
        let mut modes = Vec::with_capacity(MODES);
        for mat in &operator.matrices {
            charge(budget, 0)?;
            let h = linalg::normalized(&mat.strain, &mat.mass_cholesky, budget)?;
            let ht = linalg::normalized(&mat.transverse_strain, &mat.transverse_cholesky, budget)?;
            let normal = linalg::lower(&mat.mass_cholesky, &operator.geometry.top_w);
            let shear = linalg::lower(&mat.mass_cholesky, &operator.geometry.top_v);
            let transverse_load = linalg::lower(&mat.transverse_cholesky, &operator.geometry.top_v);
            let root_r = mat.restoring.sqrt();
            let np = T9_DOF + 1;
            let mut p = linalg::zero(2 * np);
            let mut t = linalg::zero(2 * T9_DOF);
            for (s, row) in RADAU.iter().enumerate() {
                for (u, &a) in row.iter().enumerate() {
                    for i in 0..T9_DOF {
                        for j in 0..T9_DOF {
                            p[(s * np + i) * (2 * np) + u * np + j] =
                                duration * a * h[i * T9_DOF + j];
                            t[(s * T9_DOF + i) * (2 * T9_DOF) + u * T9_DOF + j] =
                                duration * a * ht[i * T9_DOF + j];
                        }
                        p[(s * np + i) * (2 * np) + u * np + T9_DOF] =
                            duration * a * root_r * normal[i];
                        p[(s * np + T9_DOF) * (2 * np) + u * np + i] =
                            -duration * a * root_r * normal[i];
                    }
                }
            }
            for i in 0..2 * np {
                p[i * (2 * np) + i] += 1.0;
            }
            for i in 0..2 * T9_DOF {
                t[i * (2 * T9_DOF) + i] += 1.0;
            }
            modes.push(PlanMode {
                poloidal: Factor::new(p, 2 * np, budget)?,
                transverse: Factor::new(t, 2 * T9_DOF, budget)?,
                normal,
                shear,
                transverse_load,
            });
        }
        charge(budget, 0)?;
        Ok(Self {
            operator,
            duration,
            modes,
        })
    }

    pub const fn operator(&self) -> &'o PiecewiseOperator {
        self.operator
    }
    pub const fn duration(&self) -> f64 {
        self.duration
    }
    /// f64 payload of persistent factors/vectors, excluding index buffers.
    pub const fn heap_scalar_values(&self) -> usize {
        MODES * (T9_SYSTEM * T9_SYSTEM + 4 * T9_DOF * T9_DOF + T9_SYSTEM + 2 * T9_DOF + 3 * T9_DOF)
    }
}

pub(super) fn loads(mat: &PiecewiseModeMatrices, load: Traction, phase: usize, h: f64) -> [f64; 3] {
    let other = 1 - phase;
    [
        load.normal[phase],
        (if phase == 0 { -1.0 } else { 1.0 })
            * (mat.wave[0] * load.shear[0][other] + mat.wave[1] * load.shear[1][other])
            / (mat.square * h),
        -mat.wave[1] * load.shear[0][phase] + mat.wave[0] * load.shear[1][phase],
    ]
}
