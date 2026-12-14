//! Bounds on the form changes through the shell between two incoming charts.

use super::{
    super::super::{Problem, Slab, invalid},
    Posterior, sqrt_upper,
};
use crate::moving_graph_kinematics::spectrum::Wave;
use num_bigint::BigInt;
use num_rational::BigRational as Q;
use std::io;

pub(super) struct ChartChanges {
    pub(super) mass: Q,
    pub(super) strain: Q,
    pub(super) trace: Q,
    pub(super) convection: Q,
    pub(super) prior_velocity_gain: Q,
}

fn wave_square(wave: Wave) -> BigInt {
    wave.into_iter().map(|n| BigInt::from(n).pow(2)).sum()
}

impl ChartChanges {
    pub(super) fn new(
        slab: &Slab,
        problem: &Problem,
        posterior: &Posterior<'_>,
    ) -> io::Result<Self> {
        let h = slab.depth();
        let areal_mass = slab.mass_per_area();
        let wavenumber_square = slab.wavenumber().pow(2);
        let velocity_waves = slab.velocity_waves();
        let velocity_frequency_square = velocity_waves
            .iter()
            .copied()
            .map(wave_square)
            .max()
            .ok_or_else(|| invalid("frozen source family needs a nonempty velocity band"))?;
        let horizontal_square = &wavenumber_square * velocity_frequency_square;
        // Orthogonality gives the horizontal L2 gain C^(1/2) to grad(C eta).
        let pressure_gradient_square = problem
            .waves
            .iter()
            .copied()
            .flat_map(|wave| {
                let square = wave_square(wave);
                [square.clone(), square]
            })
            .zip(&problem.restoring)
            .map(|(wave, c)| c * wave * &wavenumber_square)
            .max()
            .ok_or_else(|| invalid("frozen source family needs a nonempty height band"))?;

        // Every intermediate graph is in this box. The column inequality
        // applies at a variable top before integrating over horizontal area.
        let top = Q::from_integer(2.into()) - &posterior.depth_lower / h;
        let evaluation = &posterior.column_evaluation;
        let value_square = evaluation.value_square(&top);
        let derivative_square = evaluation.derivative_square(&top);
        let mass_lower = &areal_mass * &posterior.incoming_mass_lower;
        let trace_velocity_square = &value_square / &mass_lower;
        let trace_gradient_square =
            (horizontal_square * value_square + derivative_square / h.pow(2)) / mass_lower;
        let phase_square = BigInt::from(2 * velocity_waves.len());
        let displacement = &posterior.height_displacement;
        let density = &areal_mass / h;
        let twice_viscosity = slab.viscosity_depth() * BigInt::from(2) / h;
        // A form change integrates its Cartesian column density between
        // the two tops. Its absolute value is at most the height displacement
        // times the supremum over intermediate graphs of the horizontal mean.
        // The same trace bounds B and its reciprocal B^T C. The first
        // argument of convection uses a pointwise bound via its phase gain.
        let mass = displacement * density * &trace_velocity_square;
        let strain = displacement * twice_viscosity * &trace_gradient_square;
        let trace = displacement * sqrt_upper(&(pressure_gradient_square * trace_velocity_square));
        let convection = &mass * sqrt_upper(&(trace_gradient_square * phase_square));
        let prior_velocity_gain =
            sqrt_upper(&(&posterior.incoming_mass_upper / &posterior.relative_mass_lower));
        Ok(Self {
            mass,
            strain,
            trace,
            convection,
            prior_velocity_gain,
        })
    }
}
