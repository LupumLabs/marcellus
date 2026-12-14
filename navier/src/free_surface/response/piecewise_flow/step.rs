use super::operator::{RADAU, loads};
use super::*;

pub mod drift;

fn proposal(
    plan: &PiecewiseRadauPlan<'_>,
    source: &PiecewiseCoefficients,
    stage_loads: &[Loads; 2],
    budget: &mut Budget,
) -> Result<[PiecewiseCoefficients; 2], PiecewiseFlowError> {
    let mut out = [[PiecewiseModeCoefficients::ZERO; MODES]; 2];
    let h = plan.operator.parameters.values()[0];
    for m in 0..MODES {
        charge(budget, 0)?;
        let mat = &plan.operator.matrices[m];
        let mode = &plan.modes[m];
        let np = T9_DOF + 1;
        for p in 0..2 {
            let f = [
                loads(mat, stage_loads[0][m], p, h),
                loads(mat, stage_loads[1][m], p, h),
            ];
            let poloidal_zero = source[m].height[p] == 0.0
                && source[m].poloidal.iter().all(|v| v[p] == 0.0)
                && f.iter().all(|v| v[0] == 0.0 && v[1] == 0.0);
            if !poloidal_zero {
                let z = linalg::encode(&mat.mass_cholesky, &source[m].poloidal, p);
                let mut rhs = vec![0.0; 2 * np];
                for (s, row) in RADAU.iter().enumerate() {
                    for i in 0..T9_DOF {
                        rhs[s * np + i] = z[i]
                            + plan.duration
                                * row
                                    .iter()
                                    .enumerate()
                                    .map(|(u, a)| {
                                        a * (mode.normal[i] * f[u][0] + mode.shear[i] * f[u][1])
                                    })
                                    .sum::<f64>();
                    }
                    rhs[s * np + T9_DOF] = mat.restoring.sqrt() * source[m].height[p];
                }
                let x = mode.poloidal.solve(&rhs, budget)?;
                for s in 0..2 {
                    let y = std::array::from_fn(|i| x[s * np + i]);
                    let c = linalg::upper(&mat.mass_cholesky, &y);
                    for (i, &v) in c.iter().enumerate() {
                        out[s][m].poloidal[i][p] = v;
                    }
                    out[s][m].height[p] = x[s * np + T9_DOF] / mat.restoring.sqrt();
                }
            }
            let transverse_zero =
                source[m].transverse.iter().all(|v| v[p] == 0.0) && f.iter().all(|v| v[2] == 0.0);
            if !transverse_zero {
                let z = linalg::encode(&mat.transverse_cholesky, &source[m].transverse, p);
                let mut rhs = vec![0.0; 2 * T9_DOF];
                for (s, row) in RADAU.iter().enumerate() {
                    for i in 0..T9_DOF {
                        rhs[s * T9_DOF + i] = z[i]
                            + plan.duration
                                * mode.transverse_load[i]
                                * (row[0] * f[0][2] + row[1] * f[1][2]);
                    }
                }
                let x = mode.transverse.solve(&rhs, budget)?;
                for s in 0..2 {
                    let y = std::array::from_fn(|i| x[s * T9_DOF + i]);
                    let c = linalg::upper(&mat.transverse_cholesky, &y);
                    for (i, &v) in c.iter().enumerate() {
                        out[s][m].transverse[i][p] = v;
                    }
                }
            }
        }
    }
    validate_values(&out[0])?;
    validate_values(&out[1])?;
    Ok(out)
}

impl<'o> PiecewiseState<'o> {
    pub fn prepare<'s>(
        &'s mut self,
        plan: &PiecewiseRadauPlan<'o>,
        cell: &PiecewiseTractionCell<'o>,
        limits: PiecewiseFlowLimits,
        budget: &mut Budget,
    ) -> Result<PiecewisePrepared<'s, 'o>, PiecewiseFlowError> {
        if !std::ptr::eq(self.operator, plan.operator)
            || !std::ptr::eq(self.operator, cell.operator)
        {
            return Err(PiecewiseFlowError::Owner);
        }
        if self.time.to_bits() != cell.start.to_bits()
            || self.steps == u64::MAX
            || plan.duration.to_bits() != cell.duration.to_bits()
        {
            return Err(PiecewiseFlowError::Time);
        }
        validate_limits(limits)?;
        charge(budget, PIECEWISE_FLOW_STEP_WORK)?;
        let end = cell.start + cell.duration;
        let stage_times = [cell.start + cell.duration / 3.0, end];
        if stage_times[0] <= cell.start || stage_times[0] >= end {
            return Err(PiecewiseFlowError::Time);
        }
        let stage_loads = [cell.at(1.0 / 3.0)?, cell.end_load];
        let stages = proposal(plan, &self.values, &stage_loads, budget)?;
        let diagnostics =
            self.operator
                .measure(&self.values, &stages, cell, &stage_loads, budget)?;
        for (quantity, value, limit) in [
            (
                "scaled stage residual",
                diagnostics.maximum_scaled_residual,
                limits.relative_stage_residual,
            ),
            (
                "stage work balance",
                diagnostics.stage_work.relative_balance,
                limits.relative_work_balance,
            ),
            (
                "polynomial work balance",
                diagnostics.cell_work.relative_balance,
                limits.relative_work_balance,
            ),
        ] {
            if value > limit {
                return Err(PiecewiseFlowError::Diagnostic {
                    quantity,
                    value,
                    limit,
                });
            }
        }
        charge(budget, 0)?;
        Ok(PiecewisePrepared {
            receipt: PiecewiseReceipt {
                operator: self.operator,
                source: self.values,
                stages,
                start: cell.start,
                duration: cell.duration,
                stage_times,
                start_load: cell.start_load,
                end_load: cell.end_load,
                stage_loads,
                diagnostics,
            },
            state: self,
        })
    }
}

pub(super) fn interpolate(
    source: &PiecewiseCoefficients,
    stages: &[PiecewiseCoefficients; 2],
    theta: f64,
    dt: f64,
    derivative: bool,
) -> PiecewiseCoefficients {
    let w = if derivative {
        [
            (6.0 * theta - 4.0) / dt,
            (4.5 - 9.0 * theta) / dt,
            (3.0 * theta - 0.5) / dt,
        ]
    } else if theta == 0.0 {
        return *source;
    } else if theta == 1.0 {
        return stages[1];
    } else {
        [
            3.0 * theta * theta - 4.0 * theta + 1.0,
            4.5 * theta * (1.0 - theta),
            1.5 * theta * theta - 0.5 * theta,
        ]
    };
    let mut out = [PiecewiseModeCoefficients::ZERO; MODES];
    for m in 0..MODES {
        for p in 0..2 {
            let combine = |a, b, c| w[0] * a + w[1] * b + w[2] * c;
            out[m].height[p] = combine(
                source[m].height[p],
                stages[0][m].height[p],
                stages[1][m].height[p],
            );
            for i in 0..T9_DOF {
                out[m].poloidal[i][p] = combine(
                    source[m].poloidal[i][p],
                    stages[0][m].poloidal[i][p],
                    stages[1][m].poloidal[i][p],
                );
                out[m].transverse[i][p] = combine(
                    source[m].transverse[i][p],
                    stages[0][m].transverse[i][p],
                    stages[1][m].transverse[i][p],
                );
            }
        }
    }
    out
}

impl PiecewiseReceipt<'_> {
    /// Approximate reconstruction of the exact stored-word Radau polynomial.
    pub fn sample(&self, theta: f64) -> Result<PiecewiseCoefficients, PiecewiseFlowError> {
        self.reconstruct(theta, false)
    }
    /// Approximate physical-time derivative, using original duration D.
    pub fn derivative(&self, theta: f64) -> Result<PiecewiseCoefficients, PiecewiseFlowError> {
        self.reconstruct(theta, true)
    }
    fn reconstruct(
        &self,
        theta: f64,
        derivative: bool,
    ) -> Result<PiecewiseCoefficients, PiecewiseFlowError> {
        if !theta.is_finite() || !(0.0..=1.0).contains(&theta) {
            return Err(PiecewiseFlowError::Time);
        }
        let values = interpolate(&self.source, &self.stages, theta, self.duration, derivative);
        validate_values(&values)?;
        Ok(values)
    }
}
