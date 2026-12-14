use super::super::{
    WorkSum,
    stretching::{CenteredGradient, curl_difference, curl_dot},
};
use super::{MomentumTransport3Outcome, MomentumVorticityOperands3, accumulate, phase_operands};
use crate::cartesian::{Axis3, Stokes3Error, Stokes3Stage};
use crate::scaled::Scaled;

const AXES: [Axis3; 3] = [Axis3::X, Axis3::Y, Axis3::Z];

/// Native mean centered-curl enstrophy rates from one completed transport step.
///
/// Enstrophy is half the cell mean of squared curl magnitude. All fields are
/// signed rates in s⁻³.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct MomentumEnstrophy3 {
    /// Change from the source to the committed field, divided by the timestep.
    pub change: f64,
    /// Source curl paired with the predictor's curl increment per timestep.
    pub transport: f64,
    /// Half the mean squared predictor curl increment per timestep.
    pub forward_euler: f64,
    /// Negative mean of the committed curl's squared forward jumps, weighted
    /// by the stored diffusion rates.
    pub diffusion: f64,
    /// Negative half the mean squared curl increment from predictor to
    /// committed, divided by the timestep.
    pub backward_euler: f64,
    /// Committed curl paired with the curl of the original body acceleration.
    pub force: f64,
    /// Committed curl paired with the curl of the retained linear momentum
    /// residual, in rate form.
    pub residual: f64,
    /// Change minus the six signed contributions, computed before output rounding.
    pub defect: f64,
}

impl MomentumTransport3Outcome<'_, '_> {
    /// Measures the signed rates from this outcome's source, predictor, and
    /// committed velocity. Centered curl uses the operator's stored inverse
    /// spacings. The receipt supplies the timestep, original force, and
    /// measured linear momentum residual.
    ///
    /// The read evaluates eight curls per cell in one traversal with constant
    /// workspace and runs outside the solver budget. A carried rate that
    /// overflows or rounds from nonzero to zero returns an arithmetic error.
    pub fn enstrophy_rates(&self) -> Result<MomentumEnstrophy3, Stokes3Error> {
        let operands = phase_operands(self).ok_or(Stokes3Error::Arithmetic(Stokes3Stage::Work))?;
        measure(&operands)
    }
}

#[derive(Default)]
struct Sums {
    change: WorkSum,
    transport: WorkSum,
    forward_euler: WorkSum,
    diffusion: WorkSum,
    backward_euler: WorkSum,
    force: WorkSum,
    residual: WorkSum,
}

fn measure(operands: &MomentumVorticityOperands3<'_>) -> Result<MomentumEnstrophy3, Stokes3Error> {
    let stencil = CenteredGradient::new(
        operands.grid,
        operands
            .inverse_spacing
            .map(|word| Scaled::new(f64::from_bits(word))),
    );
    let negative_rates = operands
        .rates
        .map(|word| Scaled::new(-f64::from_bits(word)));
    let mut sums = Sums::default();
    for cell in 0..operands.grid.cells() {
        let previous = stencil.curl(operands.previous, cell);
        let predictor = stencil.curl(operands.predictor, cell);
        let committed = stencil.curl(operands.committed, cell);
        let predictor_increment = curl_difference(predictor, previous);
        let backward_increment = curl_difference(committed, predictor);
        let total_increment = curl_difference(committed, previous);
        let endpoint_sum = std::array::from_fn(|i| Scaled::total([committed[i], previous[i]]));
        accumulate(&mut sums.change, curl_dot(total_increment, endpoint_sum));
        accumulate(&mut sums.transport, curl_dot(previous, predictor_increment));
        accumulate(
            &mut sums.forward_euler,
            curl_dot(predictor_increment, predictor_increment),
        );
        accumulate(
            &mut sums.backward_euler,
            curl_dot(backward_increment, backward_increment),
        );
        accumulate(
            &mut sums.force,
            curl_dot(committed, stencil.curl(operands.external, cell)),
        );
        accumulate(
            &mut sums.residual,
            curl_dot(committed, stencil.curl(operands.linear_residual, cell)),
        );
        for axis in AXES {
            let ahead = operands
                .grid
                .neighbor(cell, axis, true)
                .expect("admitted cell");
            let jump = curl_difference(stencil.curl(operands.committed, ahead), committed);
            accumulate(
                &mut sums.diffusion,
                curl_dot(jump, jump).map(|value| value.mul(negative_rates[axis.index()])),
            );
        }
    }
    sums.finish(operands.grid.cells(), f64::from_bits(operands.timestep))
}

impl Sums {
    fn finish(self, cells: usize, dt: f64) -> Result<MomentumEnstrophy3, Stokes3Error> {
        let count = Scaled::new(cells as f64);
        let count_dt = count.mul(Scaled::new(dt));
        let twice_count_dt = count_dt.mul(Scaled::new(2.0));
        let change = self.change.0.map(|value| value.div(twice_count_dt));
        let transport = self.transport.0.map(|value| value.div(count_dt));
        let forward_euler = self.forward_euler.0.map(|value| value.div(twice_count_dt));
        let diffusion = self.diffusion.0.map(|value| value.div(count));
        let backward_euler = self
            .backward_euler
            .0
            .map(|value| value.neg().div(twice_count_dt));
        let force = self.force.0.map(|value| value.div(count));
        let residual = self.residual.0.map(|value| value.div(count));
        let defect = Scaled::total(
            std::iter::once(change).chain(
                [
                    transport,
                    forward_euler,
                    diffusion,
                    backward_euler,
                    force,
                    residual,
                ]
                .map(|term| term.map(Scaled::neg)),
            ),
        );
        Ok(MomentumEnstrophy3 {
            change: WorkSum(change).round()?,
            transport: WorkSum(transport).round()?,
            forward_euler: WorkSum(forward_euler).round()?,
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
    use crate::cartesian::{Grid3, GridLimits};

    fn grid() -> Grid3 {
        Grid3::new(
            [3; 3],
            [3.0; 3],
            GridLimits {
                cells: 27,
                faces: 81,
            },
        )
        .unwrap()
    }

    fn shear(grid: &Grid3, amplitude: f64) -> Vec<f64> {
        let mut words = vec![0.0; grid.face_count()];
        for (cell, word) in words[..grid.cells()].iter_mut().enumerate() {
            if grid.coordinates(cell).unwrap()[1] == 1 {
                *word = amplitude;
            }
        }
        words
    }

    #[test]
    fn signed_terms_use_stored_spacing_rates_and_the_rate_form_of_residual() {
        let grid = grid();
        let previous = shear(&grid, 2.0);
        let predictor = shear(&grid, 3.0);
        let committed = shear(&grid, 4.0);
        let external = shear(&grid, 5.0);
        let linear_residual = shear(&grid, -7.0);
        let measured = measure(&MomentumVorticityOperands3 {
            previous: &previous,
            predictor: &predictor,
            committed: &committed,
            external: &external,
            linear_residual: &linear_residual,
            grid: &grid,
            timestep: 0.125_f64.to_bits(),
            inverse_spacing: [1.0_f64, 2.0, 1.0].map(f64::to_bits),
            rates: [1.0_f64, 3.0, 1.0].map(f64::to_bits),
        });
        // For amplitudes A and B the curl pairing is c_y² AB/6. The mean
        // squared forward y jump is c_y² A²/2.
        assert_eq!(
            measured,
            Ok(MomentumEnstrophy3 {
                change: 32.0,
                transport: 32.0 / 3.0,
                forward_euler: 8.0 / 3.0,
                diffusion: -96.0,
                backward_euler: -8.0 / 3.0,
                force: 40.0 / 3.0,
                residual: -56.0 / 3.0,
                defect: 368.0 / 3.0,
            })
        );
    }

    #[test]
    fn carries_large_curl_squares_through_normalization_and_refuses_final_overflow() {
        let grid = grid();
        let zero = shear(&grid, 0.0);
        let committed = shear(&grid, 2.0_f64.powi(520));
        let mut operands = MomentumVorticityOperands3 {
            previous: &zero,
            predictor: &zero,
            committed: &committed,
            external: &zero,
            linear_residual: &zero,
            grid: &grid,
            timestep: 2.0_f64.powi(24).to_bits(),
            inverse_spacing: [1.0_f64.to_bits(); 3],
            rates: [2.0_f64.powi(-24).to_bits(); 3],
        };
        let measured = measure(&operands).unwrap();
        assert_eq!(measured.change, 2.0_f64.powi(1016) / 12.0);
        assert_eq!(measured.backward_euler, -measured.change);
        assert_eq!(measured.diffusion, -2.0_f64.powi(1015));
        operands.timestep = 1.0_f64.to_bits();
        assert_eq!(
            measure(&operands),
            Err(Stokes3Error::Arithmetic(Stokes3Stage::Work))
        );
    }
}
