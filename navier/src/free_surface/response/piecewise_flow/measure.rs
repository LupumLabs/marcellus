use super::operator::loads;
use super::*;

#[derive(Clone, Copy, Debug, Default)]
pub struct PiecewiseEnergy {
    pub kinetic: f64,
    pub potential: f64,
}
impl PiecewiseEnergy {
    pub fn total(self) -> f64 {
        self.kinetic + self.potential
    }
}

/// Approximate mean-area work in J/m^2, independently integrated from fields.
/// Momentum/kinematic residual work closes the polynomial energy identity;
/// it is a signed diagnostic, not an all-test dual residual norm.
#[derive(Clone, Copy, Debug, Default)]
pub struct PiecewiseWork {
    pub normal: f64,
    pub longitudinal: f64,
    pub transverse: f64,
    pub viscous: f64,
    pub temporal: f64,
    pub momentum_residual: f64,
    pub kinematic_residual: f64,
    pub kinematic_squared: f64,
    pub energy_change: f64,
    pub balance: f64,
    pub relative_balance: f64,
}
impl PiecewiseWork {
    fn accumulate(&mut self, other: Self, weight: f64) {
        self.normal += weight * other.normal;
        self.longitudinal += weight * other.longitudinal;
        self.transverse += weight * other.transverse;
        self.viscous += weight * other.viscous;
        self.momentum_residual += weight * other.momentum_residual;
        self.kinematic_residual += weight * other.kinematic_residual;
        self.kinematic_squared += weight * other.kinematic_squared;
    }
    fn finish(&mut self, change: f64) -> Result<(), PiecewiseFlowError> {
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
        self.relative_balance = finite(
            self.balance.abs() / finite(scale, "work scale")?,
            "work balance",
        )?;
        for v in [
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
            finite(v, "work diagnostic")?;
        }
        Ok(())
    }
}

#[derive(Clone, Copy, Debug, Default)]
pub struct PiecewiseDiagnostics {
    pub initial_energy: PiecewiseEnergy,
    pub endpoint_energy: PiecewiseEnergy,
    pub maximum_scaled_residual: f64,
    pub stage_work: PiecewiseWork,
    pub cell_work: PiecewiseWork,
}

fn inactive(
    value: &PiecewiseModeCoefficients,
    rate: &PiecewiseModeCoefficients,
    phase: usize,
    force: [f64; 3],
) -> bool {
    value.height[phase] == 0.0
        && rate.height[phase] == 0.0
        && value
            .poloidal
            .iter()
            .chain(&value.transverse)
            .chain(&rate.poloidal)
            .chain(&rate.transverse)
            .all(|v| v[phase] == 0.0)
        && force.iter().all(|v| *v == 0.0)
}

impl PiecewiseOperator {
    /// Approximate physical-form energy of an admitted finite field.
    /// No matrix norm or energy-error certificate is returned.
    pub fn energy(
        &self,
        values: &PiecewiseCoefficients,
    ) -> Result<PiecewiseEnergy, PiecewiseFlowError> {
        validate_values(values)?;
        let [h, rho, _, _, _, _] = self.parameters.values();
        let mut out = PiecewiseEnergy::default();
        for (m, value) in values.iter().enumerate() {
            let mat = &self.matrices[m];
            for p in 0..2 {
                out.potential += 0.5 * mat.restoring * value.height[p] * value.height[p];
                if value
                    .poloidal
                    .iter()
                    .chain(&value.transverse)
                    .all(|v| v[p] == 0.0)
                {
                    continue;
                }
                let field = basis::Field::new(value, p);
                for point in &self.geometry.points {
                    let f = field.at(point.element, point.s);
                    out.kinetic += 0.5
                        * point.weight
                        * rho
                        * h
                        * (f[0] * f[0] + f[1] * f[1] / mat.relative + mat.square * f[3] * f[3]);
                }
            }
        }
        finite(out.total(), "energy")?;
        Ok(out)
    }

    pub(super) fn measure(
        &self,
        source: &PiecewiseCoefficients,
        stages: &[PiecewiseCoefficients; 2],
        cell: &PiecewiseTractionCell<'_>,
        stage_loads: &[Loads; 2],
        budget: &mut Budget,
    ) -> Result<PiecewiseDiagnostics, PiecewiseFlowError> {
        let initial_energy = self.energy(source)?;
        let endpoint_energy = self.energy(&stages[1])?;
        let change = endpoint_energy.total() - initial_energy.total();
        let mut out = PiecewiseDiagnostics {
            initial_energy,
            endpoint_energy,
            ..PiecewiseDiagnostics::default()
        };
        for (s, &theta) in [1.0 / 3.0, 1.0].iter().enumerate() {
            let rate = step::interpolate(source, stages, theta, cell.duration, true);
            let (residual, work) = self.power(&stages[s], &rate, &stage_loads[s], true, budget)?;
            out.maximum_scaled_residual = out.maximum_scaled_residual.max(residual);
            out.stage_work
                .accumulate(work, cell.duration * [0.75, 0.25][s]);
        }
        let mut difference = [PiecewiseModeCoefficients::ZERO; MODES];
        for m in 0..MODES {
            for p in 0..2 {
                difference[m].height[p] = radau_difference(
                    source[m].height[p],
                    stages[0][m].height[p],
                    stages[1][m].height[p],
                );
                for i in 0..T9_DOF {
                    difference[m].poloidal[i][p] = radau_difference(
                        source[m].poloidal[i][p],
                        stages[0][m].poloidal[i][p],
                        stages[1][m].poloidal[i][p],
                    );
                    difference[m].transverse[i][p] = radau_difference(
                        source[m].transverse[i][p],
                        stages[0][m].transverse[i][p],
                        stages[1][m].transverse[i][p],
                    );
                }
            }
        }
        out.stage_work.temporal = self.energy(&difference)?.total() * 0.25;
        out.stage_work.finish(change)?;
        // Spatial products have degree <=14; this 16-point rule is ample.
        // Temporal work products have degree <=4; the 3-point rule suffices.
        // Both rules are still binary64 numerical diagnostics.
        for (theta, weight) in [
            (0.1127016653792583, 5.0 / 18.0),
            (0.5, 4.0 / 9.0),
            (0.8872983346207417, 5.0 / 18.0),
        ] {
            charge(budget, 0)?;
            let value = step::interpolate(source, stages, theta, cell.duration, false);
            let rate = step::interpolate(source, stages, theta, cell.duration, true);
            let (_, work) = self.power(&value, &rate, &cell.at(theta)?, false, budget)?;
            out.cell_work.accumulate(work, cell.duration * weight);
        }
        out.cell_work.finish(change)?;
        Ok(out)
    }

    fn power(
        &self,
        values: &PiecewiseCoefficients,
        rates: &PiecewiseCoefficients,
        loads_at_time: &Loads,
        rows: bool,
        budget: &mut Budget,
    ) -> Result<(f64, PiecewiseWork), PiecewiseFlowError> {
        let [h, rho, mu, _, _, _] = self.parameters.values();
        let mut work = PiecewiseWork::default();
        let mut maximum = 0.0_f64;
        for m in 0..MODES {
            let mat = &self.matrices[m];
            for p in 0..2 {
                charge(budget, 0)?;
                let force = loads(mat, loads_at_time[m], p, h);
                if inactive(&values[m], &rates[m], p, force) {
                    continue;
                }
                let field = basis::Field::new(&values[m], p);
                let rate = basis::Field::new(&rates[m], p);
                let top = field.at(T9_ELEMENTS - 1, 1.0);
                let kappa = rates[m].height[p] - top[0];
                maximum = maximum.max(scaled(kappa, [rates[m].height[p], top[0], 0.0, 0.0])?);
                work.kinematic_residual += mat.restoring * values[m].height[p] * kappa;
                work.kinematic_squared += kappa * kappa;
                work.normal += force[0] * top[0];
                work.longitudinal += force[1] * top[1];
                work.transverse += force[2] * top[3];
                let mut mass = [0.0; T9_DOF];
                let mut strain = [0.0; T9_DOF];
                let mut tmass = [0.0; T9_DOF];
                let mut tstrain = [0.0; T9_DOF];
                let mut mass_power = 0.0;
                let mut dissipation = 0.0;
                for point in &self.geometry.points {
                    charge(budget, 0)?;
                    let f = field.at(point.element, point.s);
                    let fd = rate.at(point.element, point.s);
                    let curvature = f[2] + mat.relative * f[0];
                    mass_power += point.weight
                        * rho
                        * h
                        * (fd[0] * f[0] + fd[1] * f[1] / mat.relative + mat.square * fd[3] * f[3]);
                    dissipation += point.weight * mu / h
                        * (4.0 * f[1] * f[1]
                            + curvature * curvature / mat.relative
                            + mat.square * (f[4] * f[4] + mat.relative * f[3] * f[3]));
                    if rows {
                        for i in 0..T9_DOF {
                            mass[i] += point.weight
                                * rho
                                * h
                                * (fd[0] * point.w[i] + fd[1] * point.v[i] / mat.relative);
                            strain[i] += point.weight * mu / h
                                * (4.0 * f[1] * point.v[i]
                                    + curvature * (point.dv[i] + mat.relative * point.w[i])
                                        / mat.relative);
                            tmass[i] += point.weight * rho * h * mat.square * fd[3] * point.v[i];
                            tstrain[i] += point.weight * mu / h
                                * mat.square
                                * (f[4] * point.dv[i] + mat.relative * f[3] * point.v[i]);
                        }
                    }
                }
                work.viscous += dissipation;
                work.momentum_residual +=
                    mass_power + dissipation + mat.restoring * values[m].height[p] * top[0]
                        - force[0] * top[0]
                        - force[1] * top[1]
                        - force[2] * top[3];
                if rows {
                    for i in 0..T9_DOF {
                        let spring = mat.restoring * values[m].height[p] * self.geometry.top_w[i];
                        let load =
                            force[0] * self.geometry.top_w[i] + force[1] * self.geometry.top_v[i];
                        let residual = mass[i] + strain[i] + spring - load;
                        maximum =
                            maximum.max(scaled(residual, [mass[i], strain[i], spring, load])?);
                        let tload = force[2] * self.geometry.top_v[i];
                        maximum = maximum.max(scaled(
                            tmass[i] + tstrain[i] - tload,
                            [tmass[i], tstrain[i], tload, 0.0],
                        )?);
                    }
                }
            }
        }
        finite(maximum, "maximum row residual")?;
        Ok((maximum, work))
    }
}

fn scaled(residual: f64, terms: [f64; 4]) -> Result<f64, PiecewiseFlowError> {
    let scale = 1.0 + terms.iter().map(|v| v.abs()).sum::<f64>();
    finite(
        residual.abs() / finite(scale, "stage row scale")?,
        "stage row residual",
    )
}

fn radau_difference(source: f64, first: f64, second: f64) -> f64 {
    3.0 * first - second - 2.0 * source
}

#[cfg(test)]
mod tests {
    use super::radau_difference;

    #[test]
    fn scalar_radau_temporal_loss_has_the_energy_normalization() {
        // Exact independent solution of y'=-y, D=1, y0=1:
        // Y1=8/11, Y2=4/11. Delta E=-105/242, dissipation=104/242.
        let d = radau_difference(1.0, 8.0 / 11.0, 4.0 / 11.0);
        let temporal = (0.5 * d * d) / 4.0;
        assert!((temporal - 1.0 / 242.0).abs() < 1e-16);
        assert!((-105.0 / 242.0 + 104.0 / 242.0 + temporal).abs() < 1e-16);
    }
}
