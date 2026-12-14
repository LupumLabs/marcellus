use super::*;

const SYSTEM: usize = 2 * (MAX_VERTICAL + 1);
type Matrix = [[f64; SYSTEM]; SYSTEM];

struct Factor {
    values: Matrix,
    permutation: [usize; SYSTEM],
    scale: [f64; SYSTEM],
    n: usize,
}
impl Factor {
    fn new(mut values: Matrix, n: usize, budget: &mut Budget) -> Result<Self, Error> {
        let mut permutation = [0; SYSTEM];
        let mut scale = [0.0; SYSTEM];
        for i in 0..n {
            budget.charge(n as u64)?;
            permutation[i] = i;
            scale[i] = values[i][..n].iter().fold(0.0_f64, |s, v| s.max(v.abs()));
            if !scale[i].is_finite() || scale[i] == 0.0 {
                return Err(Error::Pivot(i));
            }
            for v in &mut values[i][..n] {
                *v /= scale[i];
            }
        }
        for k in 0..n {
            budget.charge((n - k) as u64)?;
            let mut pivot = k;
            for i in k + 1..n {
                if values[i][k].abs() > values[pivot][k].abs() {
                    pivot = i;
                }
            }
            values.swap(k, pivot);
            permutation.swap(k, pivot);
            if !values[k][k].is_finite() || values[k][k] == 0.0 {
                return Err(Error::Pivot(k));
            }
            for i in k + 1..n {
                budget.charge((2 * (n - k)) as u64)?;
                values[i][k] = finite(values[i][k] / values[k][k], "LU multiplier")?;
                for j in k + 1..n {
                    values[i][j] = finite(values[i][j] - values[i][k] * values[k][j], "LU update")?;
                }
            }
        }
        Ok(Self {
            values,
            permutation,
            scale,
            n,
        })
    }
    fn solve(&self, rhs: [f64; SYSTEM], budget: &mut Budget) -> Result<[f64; SYSTEM], Error> {
        let mut x = [0.0; SYSTEM];
        for i in 0..self.n {
            budget.charge((2 * self.n) as u64)?;
            x[i] = rhs[self.permutation[i]] / self.scale[self.permutation[i]];
            for j in 0..i {
                x[i] -= self.values[i][j] * x[j];
            }
        }
        for i in (0..self.n).rev() {
            budget.charge((2 * self.n) as u64)?;
            for j in i + 1..self.n {
                x[i] -= self.values[i][j] * x[j];
            }
            x[i] = finite(x[i] / self.values[i][i], "back substitution")?;
        }
        Ok(x)
    }
}

fn proposal(
    op: &Operator,
    source: &Coefficients,
    cell: &TractionCell<'_>,
    method: Method,
    budget: &mut Budget,
) -> Result<[Coefficients; 2], Error> {
    let temporal = method.descriptor();
    let stages = method.stages();
    let np = op.order.poloidal;
    let nt = op.order.transverse;
    let dimension = np + 1;
    let mut candidate = [[ModeCoefficients::ZERO; MODES]; 2];
    let first = cell.at(if stages == 1 { 1.0 } else { 1.0 / 3.0 })?;
    let loads = [first, cell.end_load];
    let h = op.parameters.values()[0];
    for m in 0..MODES {
        let mat = &op.matrices[m];
        let mut matrix = [[0.0; SYSTEM]; SYSTEM];
        for s in 0..stages {
            for t in 0..stages {
                let rate =
                    f64::from(temporal.matrix[s][t]) / (f64::from(temporal.scale) * cell.duration);
                for i in 0..np {
                    for j in 0..np {
                        matrix[s * dimension + i][t * dimension + j] =
                            finite(rate * mat.mass[i][j], "temporal mass")?;
                    }
                }
                matrix[s * dimension + np][t * dimension + np] = rate;
            }
            for i in 0..np {
                for j in 0..np {
                    matrix[s * dimension + i][s * dimension + j] += mat.strain[i][j];
                }
                matrix[s * dimension + i][s * dimension + np] =
                    mat.restoring * basis::top(i, 0, false);
            }
            matrix[s * dimension + np][s * dimension] = -1.0;
        }
        let factor = Factor::new(matrix, stages * dimension, budget)?;
        for p in 0..2 {
            let mut rhs = [0.0; SYSTEM];
            for s in 0..stages {
                let rate =
                    f64::from(temporal.source[s]) / (f64::from(temporal.scale) * cell.duration);
                for i in 0..np {
                    budget.charge((2 * np + 16) as u64)?;
                    rhs[s * dimension + i] =
                        operator::generalized_load(mat, loads[s][m], i, p, false, h);
                    for j in 0..np {
                        rhs[s * dimension + i] += rate * mat.mass[i][j] * source[m].poloidal[j][p];
                    }
                }
                rhs[s * dimension + np] = rate * source[m].height[p];
            }
            let x = factor.solve(rhs, budget)?;
            for s in 0..stages {
                for i in 0..np {
                    candidate[s][m].poloidal[i][p] = x[s * dimension + i];
                }
                candidate[s][m].height[p] = x[s * dimension + np];
            }
        }
        let mut matrix = [[0.0; SYSTEM]; SYSTEM];
        for s in 0..stages {
            for t in 0..stages {
                let rate =
                    f64::from(temporal.matrix[s][t]) / (f64::from(temporal.scale) * cell.duration);
                for i in 0..nt {
                    for j in 0..nt {
                        matrix[s * nt + i][t * nt + j] = rate * mat.transverse_mass[i][j]
                            + if s == t {
                                mat.transverse_strain[i][j]
                            } else {
                                0.0
                            };
                    }
                }
            }
        }
        let factor = Factor::new(matrix, stages * nt, budget)?;
        for p in 0..2 {
            let mut rhs = [0.0; SYSTEM];
            for s in 0..stages {
                let rate =
                    f64::from(temporal.source[s]) / (f64::from(temporal.scale) * cell.duration);
                for i in 0..nt {
                    budget.charge((2 * nt + 16) as u64)?;
                    rhs[s * nt + i] = operator::generalized_load(mat, loads[s][m], i, p, true, h);
                    for j in 0..nt {
                        rhs[s * nt + i] +=
                            rate * mat.transverse_mass[i][j] * source[m].transverse[j][p];
                    }
                }
            }
            let x = factor.solve(rhs, budget)?;
            for s in 0..stages {
                for i in 0..nt {
                    candidate[s][m].transverse[i][p] = x[s * nt + i];
                }
            }
        }
    }
    Ok(candidate)
}

impl<'o> State<'o> {
    pub fn prepare<'s>(
        &'s mut self,
        cell: &TractionCell<'o>,
        method: Method,
        limits: Limits,
        budget: &mut Budget,
    ) -> Result<Prepared<'s, 'o>, Error> {
        budget.charge(1)?;
        if !std::ptr::eq(self.operator, cell.operator) {
            return Err(Error::Owner);
        }
        if self.time.to_bits() != cell.start.to_bits() || self.steps == u64::MAX {
            return Err(Error::Time);
        }
        if limits.workspace_values < 4096 {
            return Err(Error::Storage {
                required: 4096,
                limit: limits.workspace_values,
            });
        }
        if ![limits.relative_stage_residual, limits.relative_work_balance]
            .into_iter()
            .all(|v| v.is_finite() && v >= 0.0)
        {
            return Err(Error::Limits);
        }
        let end = cell.start + cell.duration;
        let stage_times = [
            if method == Method::BackwardEuler {
                end
            } else {
                cell.start + cell.duration / 3.0
            },
            end,
        ];
        if stage_times[0] <= cell.start || (method == Method::RadauIIA && stage_times[0] >= end) {
            return Err(Error::Time);
        }
        let stages = proposal(self.operator, &self.values, cell, method, budget)?;
        let diagnostics =
            self.operator
                .measure(self, cell, method, &stages[..method.stages()], budget)?;
        for (quantity, value, limit) in [
            (
                "scaled stage residual",
                diagnostics.maximum_scaled_residual,
                limits.relative_stage_residual,
            ),
            (
                "scaled stage work balance",
                diagnostics.stage_work.relative_balance,
                limits.relative_work_balance,
            ),
            (
                "scaled reconstructed work balance",
                diagnostics.cell_work.relative_balance,
                limits.relative_work_balance,
            ),
        ] {
            if value > limit {
                return Err(Error::Diagnostic {
                    quantity,
                    value,
                    limit,
                });
            }
        }
        let receipt = Receipt {
            operator: self.operator,
            source: self.values,
            stages,
            start: cell.start,
            duration: cell.duration,
            stage_times,
            method,
            start_load: cell.start_load,
            end_load: cell.end_load,
            diagnostics,
        };
        Ok(Prepared {
            state: self,
            receipt,
        })
    }
}

pub(super) fn interpolate_candidate(
    source: &Coefficients,
    stages: &[Coefficients],
    method: Method,
    theta: f64,
    derivative: bool,
    dt: f64,
) -> Coefficients {
    let weights = match (method, derivative) {
        (Method::BackwardEuler, false) => [1.0 - theta, theta, 0.0],
        (Method::BackwardEuler, true) => [-1.0 / dt, 1.0 / dt, 0.0],
        (Method::RadauIIA, false) => [
            3.0 * (theta - 1.0 / 3.0) * (theta - 1.0),
            4.5 * theta * (1.0 - theta),
            1.5 * theta * (theta - 1.0 / 3.0),
        ],
        (Method::RadauIIA, true) => [
            (6.0 * theta - 4.0) / dt,
            (4.5 - 9.0 * theta) / dt,
            (3.0 * theta - 0.5) / dt,
        ],
    };
    let mut result = [ModeCoefficients::ZERO; MODES];
    for m in 0..MODES {
        for p in 0..2 {
            let combine = |a: f64, b: f64, c: f64| weights[0] * a + weights[1] * b + weights[2] * c;
            let second = if stages.len() == 2 {
                stages[1][m]
            } else {
                ModeCoefficients::ZERO
            };
            result[m].height[p] = combine(
                source[m].height[p],
                stages[0][m].height[p],
                second.height[p],
            );
            for i in 0..MAX_VERTICAL {
                result[m].poloidal[i][p] = combine(
                    source[m].poloidal[i][p],
                    stages[0][m].poloidal[i][p],
                    second.poloidal[i][p],
                );
                result[m].transverse[i][p] = combine(
                    source[m].transverse[i][p],
                    stages[0][m].transverse[i][p],
                    second.transverse[i][p],
                );
            }
        }
    }
    result
}

impl Receipt<'_> {
    /// Polynomial at normalized time. The original duration, not rounded
    /// timestamp subtraction, defines its derivatives and temporal integrals.
    pub fn sample(&self, theta: f64) -> Result<Coefficients, Error> {
        if !theta.is_finite() || !(0.0..=1.0).contains(&theta) {
            return Err(Error::Time);
        }
        let result = interpolate_candidate(
            &self.source,
            self.stages(),
            self.method,
            theta,
            false,
            self.duration,
        );
        validate_values(&result, self.operator.order)?;
        Ok(result)
    }
    pub fn derivative(&self, theta: f64) -> Result<Coefficients, Error> {
        if !theta.is_finite() || !(0.0..=1.0).contains(&theta) {
            return Err(Error::Time);
        }
        let result = interpolate_candidate(
            &self.source,
            self.stages(),
            self.method,
            theta,
            true,
            self.duration,
        );
        validate_values(&result, self.operator.order)?;
        Ok(result)
    }
}
