//! Direct physical-form diagnostics, independently of rounded solve matrices.
use super::*;

#[derive(Clone, Copy, Debug, Default)]
pub struct Energy {
    pub kinetic: f64,
    pub potential: f64,
}
impl Energy {
    pub fn total(self) -> f64 {
        self.kinetic + self.potential
    }
}

/// Mean-area energies/work in J/m². A stage account includes temporal loss;
/// the continuous polynomial account has zero temporal loss and its own residuals.
#[derive(Clone, Copy, Debug, Default)]
pub struct Work {
    pub normal: f64,
    pub longitudinal: f64,
    pub transverse: f64,
    pub viscous: f64,
    pub temporal: f64,
    pub momentum_residual: f64,
    pub kinematic_residual: f64,
    /// Plain integral of |eta_dot-w_top|², in m²/s.
    pub kinematic_squared: f64,
    pub energy_change: f64,
    pub balance: f64,
    pub relative_balance: f64,
}
impl Work {
    fn accumulate(&mut self, other: Self, weight: f64) {
        self.normal += weight * other.normal;
        self.longitudinal += weight * other.longitudinal;
        self.transverse += weight * other.transverse;
        self.viscous += weight * other.viscous;
        self.momentum_residual += weight * other.momentum_residual;
        self.kinematic_residual += weight * other.kinematic_residual;
        self.kinematic_squared += weight * other.kinematic_squared;
    }
    fn finish(&mut self, change: f64) -> Result<(), Error> {
        self.energy_change = change;
        self.balance = change + self.viscous + self.temporal
            - self.normal
            - self.longitudinal
            - self.transverse
            - self.momentum_residual
            - self.kinematic_residual;
        let scale = 1.0
            + change.abs()
            + self.viscous.abs()
            + self.temporal.abs()
            + self.normal.abs()
            + self.longitudinal.abs()
            + self.transverse.abs()
            + self.momentum_residual.abs()
            + self.kinematic_residual.abs();
        let scale = finite(scale, "work normalization")?;
        self.relative_balance = finite(self.balance.abs() / scale, "work balance")?;
        for value in [
            self.normal,
            self.longitudinal,
            self.transverse,
            self.viscous,
            self.temporal,
            self.momentum_residual,
            self.kinematic_residual,
            self.kinematic_squared,
            change,
        ] {
            finite(value, "work account")?;
        }
        Ok(())
    }
}

#[derive(Clone, Copy, Debug)]
pub struct StageDiagnostics {
    /// Generalized momentum-force rows; height contains eta_dot-E, in m/s.
    pub residual: Coefficients,
    /// Each row is divided by 1 plus the absolute sizes of its physical terms.
    /// This is a numerical SI-row diagnostic, not a physical norm enclosure.
    pub maximum_scaled_residual: f64,
}
impl StageDiagnostics {
    const ZERO: Self = Self {
        residual: [ModeCoefficients::ZERO; MODES],
        maximum_scaled_residual: 0.0,
    };
}

#[derive(Clone, Copy, Debug)]
pub struct Diagnostics {
    pub initial_energy: Energy,
    pub endpoint_energy: Energy,
    pub stages: [StageDiagnostics; 2],
    pub maximum_scaled_residual: f64,
    pub stage_work: Work,
    pub cell_work: Work,
    /// Exact original-word timestamp discrepancy flags; false does not authenticate a physical clock.
    pub stage_clock_nonzero: [bool; 2],
}

pub(super) fn field(
    value: &ModeCoefficients,
    order: VerticalOrder,
    phase: usize,
    r: f64,
) -> [f64; 5] {
    let mut result = [0.0; 5];
    for (i, coefficient) in value.poloidal.iter().enumerate().take(order.poloidal) {
        for (d, out) in result[..3].iter_mut().enumerate() {
            *out += basis::evaluate(i, r, d, false) * coefficient[phase];
        }
    }
    for (i, coefficient) in value.transverse.iter().enumerate().take(order.transverse) {
        result[3] += basis::evaluate(i, r, 0, true) * coefficient[phase];
        result[4] += basis::evaluate(i, r, 1, true) * coefficient[phase];
    }
    result
}

impl Operator {
    pub fn energy(&self, values: &Coefficients) -> Result<Energy, Error> {
        validate_values(values, self.order)?;
        let [h, rho, _, g, gamma, k0] = self.parameters.values();
        let mut result = Energy::default();
        for m in 0..MODES {
            let n = WAVES[m];
            let square = k0 * k0 * f64::from(n[0] * n[0] + n[1] * n[1]);
            let qh2 = square * h * h;
            let restoring = rho * g + gamma * square;
            for p in 0..2 {
                result.potential += 0.5 * restoring * values[m].height[p] * values[m].height[p];
                for &(x, w) in &basis::GAUSS {
                    for sign in [-1.0, 1.0] {
                        let f = field(&values[m], self.order, p, 0.5 * (1.0 + sign * x));
                        result.kinetic += 0.25
                            * w
                            * rho
                            * h
                            * (f[0] * f[0] + f[1] * f[1] / qh2 + square * f[3] * f[3]);
                    }
                }
            }
        }
        finite(result.total(), "energy")?;
        Ok(result)
    }

    /// Measures any admitted candidate against original parameters and loads.
    /// No installation authority or physical error bound is returned.
    pub fn measure(
        &self,
        source: &State<'_>,
        cell: &TractionCell<'_>,
        method: Method,
        stages: &[Coefficients],
        budget: &mut Budget,
    ) -> Result<Diagnostics, Error> {
        budget.charge(1)?;
        if !std::ptr::eq(self, source.operator) || !std::ptr::eq(self, cell.operator) {
            return Err(Error::Owner);
        }
        if source.time.to_bits() != cell.start.to_bits() || stages.len() != method.stages() {
            return Err(Error::Time);
        }
        for state in stages {
            validate_values(state, self.order)?;
        }
        let temporal = method.descriptor();
        let initial_energy = self.energy(&source.values)?;
        let endpoint_energy = self.energy(&stages[stages.len() - 1])?;
        let change = endpoint_energy.total() - initial_energy.total();
        let mut diagnostics = Diagnostics {
            initial_energy,
            endpoint_energy,
            stages: [StageDiagnostics::ZERO; 2],
            maximum_scaled_residual: 0.0,
            stage_work: Work::default(),
            cell_work: Work::default(),
            stage_clock_nonzero: [false; 2],
        };
        for s in 0..method.stages() {
            let theta = if method == Method::BackwardEuler || s == 1 {
                1.0
            } else {
                1.0 / 3.0
            };
            let rate = stage_derivative(&source.values, stages, method, s, cell.duration);
            let (rows, power) = self.power(&stages[s], &rate, &cell.at(theta)?, budget)?;
            diagnostics.stages[s] = rows;
            diagnostics.maximum_scaled_residual = diagnostics
                .maximum_scaled_residual
                .max(rows.maximum_scaled_residual);
            diagnostics.stage_work.accumulate(
                power,
                cell.duration * f64::from(temporal.weights[s]) / f64::from(temporal.denominator),
            );
            let timestamp = if method == Method::RadauIIA && s == 0 {
                cell.start + cell.duration / 3.0
            } else {
                cell.start + cell.duration
            };
            let divisor: f64 = if method == Method::RadauIIA && s == 0 {
                3.0
            } else {
                1.0
            };
            budget.charge(50_000)?;
            let terms = [
                crate::reference::triple::Term {
                    factors: [timestamp.to_bits(), divisor.to_bits(), 1.0_f64.to_bits()],
                    subtract: false,
                },
                crate::reference::triple::Term {
                    factors: [cell.start.to_bits(), divisor.to_bits(), 1.0_f64.to_bits()],
                    subtract: true,
                },
                crate::reference::triple::Term {
                    factors: [
                        cell.duration.to_bits(),
                        1.0_f64.to_bits(),
                        1.0_f64.to_bits(),
                    ],
                    subtract: true,
                },
            ];
            let row = crate::reference::triple::evaluate(&terms)
                .map_err(|_| Error::Range("timestamp words"))?;
            diagnostics.stage_clock_nonzero[s] = !row.numerator().is_zero();
        }
        let difference = temporal_difference(&source.values, stages, method);
        diagnostics.stage_work.temporal = self.energy(&difference)?.total()
            * if method == Method::BackwardEuler {
                1.0
            } else {
                0.25
            };
        diagnostics.stage_work.finish(change)?;
        // Three-point Gauss integrates the degree-four work and kinematic-square
        // polynomials. Geometry is the fixed reference slab throughout.
        for (theta, weight) in [
            (0.1127016653792583, 5.0 / 18.0),
            (0.5, 4.0 / 9.0),
            (0.8872983346207417, 5.0 / 18.0),
        ] {
            let value = step::interpolate_candidate(
                &source.values,
                stages,
                method,
                theta,
                false,
                cell.duration,
            );
            let rate = step::interpolate_candidate(
                &source.values,
                stages,
                method,
                theta,
                true,
                cell.duration,
            );
            let (_, power) = self.power(&value, &rate, &cell.at(theta)?, budget)?;
            diagnostics
                .cell_work
                .accumulate(power, weight * cell.duration);
        }
        diagnostics.cell_work.finish(change)?;
        Ok(diagnostics)
    }

    fn power(
        &self,
        value: &Coefficients,
        rate: &Coefficients,
        loads: &Loads,
        budget: &mut Budget,
    ) -> Result<(StageDiagnostics, Work), Error> {
        let [h, rho, mu, g, gamma, k0] = self.parameters.values();
        let mut rows = StageDiagnostics::ZERO;
        let mut work = Work::default();
        for m in 0..MODES {
            let n = WAVES[m];
            let wave = [k0 * f64::from(n[0]), k0 * f64::from(n[1])];
            let square = k0 * k0 * f64::from(n[0] * n[0] + n[1] * n[1]);
            let restoring = rho * g + gamma * square;
            let qh2 = square * h * h;
            for p in 0..2 {
                let kinetic = rate[m].height[p] - value[m].poloidal[0][p];
                rows.residual[m].height[p] = finite(kinetic, "kinematic residual")?;
                rows.maximum_scaled_residual = rows.maximum_scaled_residual.max(scaled_row(
                    kinetic,
                    [rate[m].height[p], value[m].poloidal[0][p], 0.0, 0.0],
                )?);
                work.kinematic_residual += restoring * value[m].height[p] * kinetic;
                work.kinematic_squared += kinetic * kinetic;
                work.normal += loads[m].normal[p] * value[m].poloidal[0][p];
                let other = 1 - p;
                let shear_load = (if p == 0 { -1.0 } else { 1.0 })
                    * (wave[0] * loads[m].shear[0][other] + wave[1] * loads[m].shear[1][other])
                    / (square * h);
                let transverse_load =
                    -wave[1] * loads[m].shear[0][p] + wave[0] * loads[m].shear[1][p];
                work.longitudinal +=
                    shear_load * (2.0 * value[m].poloidal[0][p] + value[m].poloidal[1][p]);
                work.transverse += transverse_load * value[m].transverse[0][p];
                let mut mass = [0.0; MAX_VERTICAL];
                let mut viscous = [0.0; MAX_VERTICAL];
                let mut tmass = [0.0; MAX_VERTICAL];
                let mut tviscous = [0.0; MAX_VERTICAL];
                for &(x, w) in &basis::GAUSS {
                    for sign in [-1.0, 1.0] {
                        budget.charge(
                            (64 + 32 * (self.order.poloidal + self.order.transverse)) as u64,
                        )?;
                        let r = 0.5 * (1.0 + sign * x);
                        let weight = 0.5 * w;
                        let f = field(&value[m], self.order, p, r);
                        let fd = field(&rate[m], self.order, p, r);
                        let curvature = f[2] + qh2 * f[0];
                        work.viscous += weight * mu / h
                            * (4.0 * f[1] * f[1]
                                + curvature * curvature / qh2
                                + square * (f[4] * f[4] + qh2 * f[3] * f[3]));
                        for i in 0..self.order.poloidal {
                            let v = basis::evaluate(i, r, 0, false);
                            let d = basis::evaluate(i, r, 1, false);
                            let c = basis::evaluate(i, r, 2, false) + qh2 * v;
                            mass[i] += weight * rho * h * (fd[0] * v + fd[1] * d / qh2);
                            viscous[i] += weight * mu / h * (4.0 * f[1] * d + curvature * c / qh2);
                        }
                        for i in 0..self.order.transverse {
                            let v = basis::evaluate(i, r, 0, true);
                            let d = basis::evaluate(i, r, 1, true);
                            tmass[i] += weight * rho * h * square * fd[3] * v;
                            tviscous[i] += weight * mu / h * square * (f[4] * d + qh2 * f[3] * v);
                        }
                    }
                }
                for i in 0..self.order.poloidal {
                    let potential = restoring * value[m].height[p] * basis::top(i, 0, false);
                    let force = loads[m].normal[p] * basis::top(i, 0, false)
                        + shear_load * basis::top(i, 1, false);
                    let residual = finite(
                        mass[i] + viscous[i] + potential - force,
                        "poloidal original row",
                    )?;
                    rows.residual[m].poloidal[i][p] = residual;
                    rows.maximum_scaled_residual = rows.maximum_scaled_residual.max(scaled_row(
                        residual,
                        [mass[i], viscous[i], potential, force],
                    )?);
                    work.momentum_residual += residual * value[m].poloidal[i][p];
                }
                for i in 0..self.order.transverse {
                    let force = transverse_load * basis::top(i, 0, true);
                    let residual =
                        finite(tmass[i] + tviscous[i] - force, "transverse original row")?;
                    rows.residual[m].transverse[i][p] = residual;
                    rows.maximum_scaled_residual = rows
                        .maximum_scaled_residual
                        .max(scaled_row(residual, [tmass[i], tviscous[i], force, 0.0])?);
                    work.momentum_residual += residual * value[m].transverse[i][p];
                }
            }
        }
        Ok((rows, work))
    }
}

fn scaled_row(residual: f64, terms: [f64; 4]) -> Result<f64, Error> {
    let mut scale = 1.0;
    for term in terms {
        scale = finite(scale + finite(term, "row term")?.abs(), "row normalization")?;
    }
    finite(residual.abs() / scale, "scaled residual")
}

fn stage_derivative(
    source: &Coefficients,
    stages: &[Coefficients],
    method: Method,
    stage: usize,
    dt: f64,
) -> Coefficients {
    let descriptor = method.descriptor();
    let mut result = [ModeCoefficients::ZERO; MODES];
    for m in 0..MODES {
        for p in 0..2 {
            let derivative = |old: f64, first: f64, second: f64| {
                (f64::from(descriptor.matrix[stage][0]) * first
                    + f64::from(descriptor.matrix[stage][1]) * second
                    - f64::from(descriptor.source[stage]) * old)
                    / (f64::from(descriptor.scale) * dt)
            };
            let second = if stages.len() == 2 {
                stages[1][m]
            } else {
                ModeCoefficients::ZERO
            };
            result[m].height[p] = derivative(
                source[m].height[p],
                stages[0][m].height[p],
                second.height[p],
            );
            for i in 0..MAX_VERTICAL {
                result[m].poloidal[i][p] = derivative(
                    source[m].poloidal[i][p],
                    stages[0][m].poloidal[i][p],
                    second.poloidal[i][p],
                );
                result[m].transverse[i][p] = derivative(
                    source[m].transverse[i][p],
                    stages[0][m].transverse[i][p],
                    second.transverse[i][p],
                );
            }
        }
    }
    result
}

fn temporal_difference(
    source: &Coefficients,
    stages: &[Coefficients],
    method: Method,
) -> Coefficients {
    let mut result = [ModeCoefficients::ZERO; MODES];
    for m in 0..MODES {
        for p in 0..2 {
            let difference = |old: f64, a: f64, b: f64| {
                if method == Method::BackwardEuler {
                    a - old
                } else {
                    3.0 * a - b - 2.0 * old
                }
            };
            let second = if stages.len() == 2 {
                stages[1][m]
            } else {
                ModeCoefficients::ZERO
            };
            result[m].height[p] = difference(
                source[m].height[p],
                stages[0][m].height[p],
                second.height[p],
            );
            for i in 0..MAX_VERTICAL {
                result[m].poloidal[i][p] = difference(
                    source[m].poloidal[i][p],
                    stages[0][m].poloidal[i][p],
                    second.poloidal[i][p],
                );
                result[m].transverse[i][p] = difference(
                    source[m].transverse[i][p],
                    stages[0][m].transverse[i][p],
                    second.transverse[i][p],
                );
            }
        }
    }
    result
}
