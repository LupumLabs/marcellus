use super::*;

/// Rounded entries used only by the numerical proposer. Original parameters and
/// rational basis descriptors, rather than these entries, define the equations.
#[derive(Clone, Copy, Debug)]
pub struct ModeMatrices {
    pub(super) mass: [[f64; MAX_VERTICAL]; MAX_VERTICAL],
    pub(super) strain: [[f64; MAX_VERTICAL]; MAX_VERTICAL],
    pub(super) transverse_mass: [[f64; MAX_VERTICAL]; MAX_VERTICAL],
    pub(super) transverse_strain: [[f64; MAX_VERTICAL]; MAX_VERTICAL],
    pub(super) wave: [f64; 2],
    pub(super) square: f64,
    pub(super) restoring: f64,
}
impl ModeMatrices {
    pub const fn mass(&self) -> &[[f64; MAX_VERTICAL]; MAX_VERTICAL] {
        &self.mass
    }
    pub const fn strain(&self) -> &[[f64; MAX_VERTICAL]; MAX_VERTICAL] {
        &self.strain
    }
    pub const fn transverse_mass(&self) -> &[[f64; MAX_VERTICAL]; MAX_VERTICAL] {
        &self.transverse_mass
    }
    pub const fn transverse_strain(&self) -> &[[f64; MAX_VERTICAL]; MAX_VERTICAL] {
        &self.transverse_strain
    }
    pub const fn wave(&self) -> [f64; 2] {
        self.wave
    }
    pub const fn wave_square(&self) -> f64 {
        self.square
    }
    pub const fn restoring(&self) -> f64 {
        self.restoring
    }
}

fn positive(value: f64, context: &'static str) -> Result<f64, Error> {
    if value.is_finite() && value > 0.0 {
        Ok(value)
    } else {
        Err(Error::Range(context))
    }
}

impl Operator {
    /// Bounded setup, with no heap allocation. Unsafe numerical ranges refuse
    /// separately from the integer-only physical-parameter admission.
    pub fn new(parameters: Parameters, order: VerticalOrder) -> Result<Self, Error> {
        let [h, rho, mu, g, gamma, k0] = parameters.values();
        let k02 = positive(k0 * k0, "wavenumber square")?;
        positive(h * h, "depth square")?;
        positive(h * h * h, "depth cube")?;
        let zero = ModeMatrices {
            mass: [[0.0; MAX_VERTICAL]; MAX_VERTICAL],
            strain: [[0.0; MAX_VERTICAL]; MAX_VERTICAL],
            transverse_mass: [[0.0; MAX_VERTICAL]; MAX_VERTICAL],
            transverse_strain: [[0.0; MAX_VERTICAL]; MAX_VERTICAL],
            wave: [0.0; 2],
            square: 0.0,
            restoring: 0.0,
        };
        let mut matrices = [zero; MODES];
        for (m, out) in matrices.iter_mut().enumerate() {
            let n = WAVES[m];
            out.wave = [k0 * f64::from(n[0]), k0 * f64::from(n[1])];
            out.square = positive(
                k02 * f64::from(n[0] * n[0] + n[1] * n[1]),
                "physical wave square",
            )?;
            out.restoring = positive(rho * g + gamma * out.square, "restoring weight")?;
            let qh2 = positive(out.square * h * h, "relative depth")?;
            let mass_scale = positive(rho * h, "mass scale")?;
            let strain_scale = positive(mu / h, "strain scale")?;
            for &(x, w) in &basis::GAUSS {
                for sign in [-1.0, 1.0] {
                    let r = (1.0 + sign * x) * 0.5;
                    let weight = w * 0.5;
                    for i in 0..order.poloidal {
                        let vi = basis::evaluate(i, r, 0, false);
                        let di = basis::evaluate(i, r, 1, false);
                        let ci = basis::evaluate(i, r, 2, false) + qh2 * vi;
                        for j in 0..order.poloidal {
                            let vj = basis::evaluate(j, r, 0, false);
                            let dj = basis::evaluate(j, r, 1, false);
                            let cj = basis::evaluate(j, r, 2, false) + qh2 * vj;
                            out.mass[i][j] += weight * mass_scale * (vi * vj + di * dj / qh2);
                            out.strain[i][j] +=
                                weight * strain_scale * (4.0 * di * dj + ci * cj / qh2);
                        }
                    }
                    for i in 0..order.transverse {
                        let vi = basis::evaluate(i, r, 0, true);
                        let di = basis::evaluate(i, r, 1, true);
                        for j in 0..order.transverse {
                            let vj = basis::evaluate(j, r, 0, true);
                            let dj = basis::evaluate(j, r, 1, true);
                            out.transverse_mass[i][j] += weight * mass_scale * out.square * vi * vj;
                            out.transverse_strain[i][j] +=
                                weight * strain_scale * out.square * (di * dj + qh2 * vi * vj);
                        }
                    }
                }
            }
            for i in 0..order.poloidal {
                positive(out.mass[i][i], "poloidal mass")?;
                positive(out.strain[i][i], "poloidal strain")?;
                for j in 0..order.poloidal {
                    finite(out.mass[i][j], "mass entry")?;
                    finite(out.strain[i][j], "strain entry")?;
                }
            }
            for i in 0..order.transverse {
                positive(out.transverse_mass[i][i], "transverse mass")?;
                positive(out.transverse_strain[i][i], "transverse strain")?;
                for j in 0..order.transverse {
                    finite(out.transverse_mass[i][j], "transverse mass entry")?;
                    finite(out.transverse_strain[i][j], "transverse strain entry")?;
                }
            }
        }
        Ok(Self {
            parameters,
            order,
            matrices,
        })
    }
    pub const fn parameters(&self) -> Parameters {
        self.parameters
    }
    pub const fn order(&self) -> VerticalOrder {
        self.order
    }
    pub fn matrices(&self, mode: usize) -> Option<&ModeMatrices> {
        self.matrices.get(mode)
    }
    pub fn state(&self, values: Coefficients, time: f64) -> Result<State<'_>, Error> {
        validate_values(&values, self.order)?;
        if !time.is_finite() {
            return Err(Error::Time);
        }
        Ok(State {
            operator: self,
            values,
            time,
            steps: 0,
            history: None,
        })
    }
    pub fn rest(&self, time: f64) -> Result<State<'_>, Error> {
        self.state([ModeCoefficients::ZERO; MODES], time)
    }
    pub fn traction_cell(
        &self,
        start: f64,
        duration: f64,
        start_load: Loads,
        end_load: Loads,
    ) -> Result<TractionCell<'_>, Error> {
        if !start.is_finite()
            || !duration.is_finite()
            || duration <= 0.0
            || !(start + duration).is_finite()
            || start + duration <= start
        {
            return Err(Error::Time);
        }
        validate_loads(&start_load)?;
        validate_loads(&end_load)?;
        Ok(TractionCell {
            operator: self,
            start,
            duration,
            start_load,
            end_load,
        })
    }
}

pub(super) fn generalized_load(
    matrix: &ModeMatrices,
    load: Traction,
    index: usize,
    phase: usize,
    transverse: bool,
    h: f64,
) -> f64 {
    if transverse {
        basis::top(index, 0, true)
            * (-matrix.wave[1] * load.shear[0][phase] + matrix.wave[0] * load.shear[1][phase])
    } else {
        let other = 1 - phase;
        let longitudinal =
            matrix.wave[0] * load.shear[0][other] + matrix.wave[1] * load.shear[1][other];
        basis::top(index, 0, false) * load.normal[phase]
            + if phase == 0 { -1.0 } else { 1.0 } * basis::top(index, 1, false) * longitudinal
                / (matrix.square * h)
    }
}
