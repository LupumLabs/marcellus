use super::super::stretching::{CenteredGradient, Curl, curl_difference, curl_dot};
use super::{
    Axis3, CenteredTransport3Error, CenteredTransport3Outcome, CenteredVorticityOperands3, Error,
    FaceVelocity3, Grid3, Scaled, Stokes3Error, Stokes3Stage, WorkSum, accumulate, flux,
    phase_operands,
};

const AXES: [Axis3; 3] = [Axis3::X, Axis3::Y, Axis3::Z];

/// Native mean centered-curl enstrophy rates from one completed centered step.
///
/// Enstrophy is half the cell mean of squared curl magnitude. All fields are
/// signed rates in s⁻³.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct CenteredEnstrophy3 {
    /// Change from the source to the committed field, divided by the timestep.
    pub change: f64,
    /// Negative pairing of the committed curl with the curl of its centered
    /// convection, evaluated using the same rounded face averages as the residual.
    pub advection: f64,
    /// Negative mean of the committed curl's squared forward jumps, weighted
    /// by the stored diffusion rates.
    pub diffusion: f64,
    /// Negative half the mean squared curl increment, divided by the timestep.
    pub backward_euler: f64,
    /// Committed curl paired with the curl of the original body acceleration.
    pub force: f64,
    /// Committed curl paired with the curl of the retained nonlinear momentum
    /// residual. This includes the discrepancy from using a Picard iterate
    /// to construct the committed candidate.
    pub residual: f64,
    /// Change minus the five signed contributions, computed before output
    /// rounding. This includes the effects of floating arithmetic in the
    /// momentum residual and in the observer. The exact pressure gradient is
    /// curl-free.
    pub defect: f64,
}

impl CenteredTransport3Outcome<'_, '_> {
    /// Measures the budget of the accepted backward-Euler equation with spatial
    /// centered convection. The outcome supplies its original source and
    /// committed velocities, timestep, force, coefficients and momentum residual.
    ///
    /// The observer runs outside the solver budget. It gathers one carried
    /// convection value per face and evaluates eight curls per cell. A carried
    /// rate that overflows or rounds from nonzero to zero returns an arithmetic
    /// error.
    pub fn enstrophy_rates(&self) -> Result<CenteredEnstrophy3, Error> {
        let operands = phase_operands(self).ok_or(Stokes3Error::Arithmetic(Stokes3Stage::Work))?;
        measure(&operands)
    }
}

impl FaceVelocity3<'_> {
    /// Signed advection contribution to mean centered-curl enstrophy, in s⁻³.
    ///
    /// Pairs the curl of this field with the curl of its centered convection,
    /// negates the pairing and averages over the cells. The curl and convection
    /// rows use the same stored coefficients as
    /// [`CenteredTransport3Outcome::enstrophy_rates`].
    ///
    /// This observer gathers one carried convection value per face. It returns
    /// an error if that allocation fails, if a face average or mean rounds
    /// from nonzero to zero, or if the mean overflows.
    pub fn mean_centered_enstrophy_advection(&self) -> Result<f64, CenteredTransport3Error> {
        let op = self.operator();
        let grid = op.grid();
        let values = self.as_slice();
        let convection = CenteredConvection::gather(grid, op.inverse_spacing, values)?;
        let mut pairing = WorkSum::default();
        for cell in 0..grid.cells() {
            let curl = convection.stencil.curl(values, cell);
            accumulate(&mut pairing, convection.pair_curls(cell, curl));
        }
        let count = Scaled::new(grid.cells() as f64);
        Ok(WorkSum(mean_advection(pairing, count)).round()?)
    }
}

struct CenteredConvection<'a> {
    stencil: CenteredGradient<'a>,
    values: Vec<Option<Scaled>>,
}

impl<'a> CenteredConvection<'a> {
    fn gather(grid: &'a Grid3, inverse_spacing: [f64; 3], velocity: &[f64]) -> Result<Self, Error> {
        let cells = grid.cells();
        // Carry the gathered convection through curl, pairing and normalization.
        let mut values = Vec::new();
        values
            .try_reserve_exact(grid.face_count())
            .map_err(|_| Stokes3Error::Allocation)?;
        for face in 0..grid.face_count() {
            let row = flux::row_with_coefficients(
                grid,
                inverse_spacing,
                velocity,
                face / cells,
                face % cells,
            )?;
            values.push(row.convection);
        }
        Ok(Self {
            stencil: CenteredGradient::new(grid, inverse_spacing.map(Scaled::new)),
            values,
        })
    }

    fn pair_curls(&self, cell: usize, velocity_curl: Curl) -> Option<Scaled> {
        curl_dot(
            velocity_curl,
            self.stencil.curl_from(cell, |face| self.values[face]),
        )
    }
}

fn mean_advection(pairing: WorkSum, count: Scaled) -> Option<Scaled> {
    pairing.0.map(|value| value.neg().div(count))
}

#[derive(Default)]
struct Sums {
    change: WorkSum,
    advection: WorkSum,
    diffusion: WorkSum,
    backward_euler: WorkSum,
    force: WorkSum,
    residual: WorkSum,
}

fn measure(operands: &CenteredVorticityOperands3<'_>) -> Result<CenteredEnstrophy3, Error> {
    let grid = operands.grid;
    let cells = grid.cells();
    let inverse_spacing = operands.inverse_spacing.map(f64::from_bits);
    let convection = CenteredConvection::gather(grid, inverse_spacing, operands.committed)?;
    let stencil = &convection.stencil;
    let negative_rates = operands
        .rates
        .map(|word| Scaled::new(-f64::from_bits(word)));
    let mut sums = Sums::default();
    for cell in 0..cells {
        let previous = stencil.curl(operands.previous, cell);
        let committed = stencil.curl(operands.committed, cell);
        let increment = curl_difference(committed, previous);
        let endpoint_sum = std::array::from_fn(|i| Scaled::total([committed[i], previous[i]]));
        accumulate(&mut sums.change, curl_dot(increment, endpoint_sum));
        accumulate(&mut sums.backward_euler, curl_dot(increment, increment));
        accumulate(&mut sums.advection, convection.pair_curls(cell, committed));
        accumulate(
            &mut sums.force,
            curl_dot(committed, stencil.curl(operands.external, cell)),
        );
        accumulate(
            &mut sums.residual,
            curl_dot(committed, stencil.curl(operands.momentum_residual, cell)),
        );
        for axis in AXES {
            let ahead = grid.neighbor(cell, axis, true).expect("admitted cell");
            let jump = curl_difference(stencil.curl(operands.committed, ahead), committed);
            accumulate(
                &mut sums.diffusion,
                curl_dot(jump, jump).map(|value| value.mul(negative_rates[axis.index()])),
            );
        }
    }
    Ok(sums.finish(cells, f64::from_bits(operands.timestep))?)
}

impl Sums {
    fn finish(self, cells: usize, dt: f64) -> Result<CenteredEnstrophy3, Stokes3Error> {
        let count = Scaled::new(cells as f64);
        let twice_count_dt = count.mul(Scaled::new(dt)).mul(Scaled::new(2.0));
        let change = self.change.0.map(|value| value.div(twice_count_dt));
        let advection = mean_advection(self.advection, count);
        let diffusion = self.diffusion.0.map(|value| value.div(count));
        let backward_euler = self
            .backward_euler
            .0
            .map(|value| value.neg().div(twice_count_dt));
        let force = self.force.0.map(|value| value.div(count));
        let residual = self.residual.0.map(|value| value.div(count));
        let defect = Scaled::total(
            std::iter::once(change).chain(
                [advection, diffusion, backward_euler, force, residual]
                    .map(|term| term.map(Scaled::neg)),
            ),
        );
        Ok(CenteredEnstrophy3 {
            change: WorkSum(change).round()?,
            advection: WorkSum(advection).round()?,
            diffusion: WorkSum(diffusion).round()?,
            backward_euler: WorkSum(backward_euler).round()?,
            force: WorkSum(force).round()?,
            residual: WorkSum(residual).round()?,
            defect: WorkSum(defect).round()?,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::cartesian::{GridLimits, PeriodicStokes3};

    #[test]
    fn convection_can_exceed_binary64_before_signed_pairing() {
        let grid = Grid3::new(
            [3; 3],
            [3.0; 3],
            GridLimits {
                cells: 27,
                faces: 81,
            },
        )
        .unwrap();
        let cells = grid.cells();
        let mut velocity = vec![0.0; grid.face_count()];
        velocity[..cells].fill(2.0_f64.powi(800));
        for (cell, v) in velocity[cells..2 * cells].iter_mut().enumerate() {
            if grid.coordinates(cell).unwrap()[0] == 1 {
                *v = 2.0_f64.powi(300);
            }
        }
        let zero = vec![0.0; grid.face_count()];
        let measured = measure(&CenteredVorticityOperands3 {
            previous: &velocity,
            committed: &velocity,
            external: &zero,
            momentum_residual: &zero,
            grid: &grid,
            timestep: 1.0_f64.to_bits(),
            inverse_spacing: [1.0_f64.to_bits(); 3],
            rates: [1.0_f64.to_bits(); 3],
        })
        .unwrap();
        // The constant x flow gives y-convection of ±2^1099 at x=0 and x=2.
        // Its centered derivative has equal values at the two opposite curls,
        // so the signed pairing cancels while the squared jumps remain.
        assert_eq!(measured.advection, 0.0);
        assert_eq!(measured.diffusion, -2.0_f64.powi(599));
        let op = PeriodicStokes3::new(grid, 1.0).unwrap();
        let velocity = op.velocity(velocity).unwrap();
        assert_eq!(velocity.mean_centered_enstrophy_advection(), Ok(0.0));
    }
}
