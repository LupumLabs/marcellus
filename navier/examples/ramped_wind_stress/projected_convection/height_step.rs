//! Reference-slab propagation of a unit height and zero velocity in one Fourier phase.

use super::{Galerkin, Parts, SurfaceBasis, Wave, nodes, solve_block, weak_forms, word_ratio};
use navier::free_surface::response::{Method, Receipt};
use num_bigint::BigInt;
use num_rational::BigRational as Q;
use std::io;

pub(crate) struct HeightStep {
    pub(crate) stages: Vec<Vec<Q>>,
    pub(crate) initial_energy: Q,
    pub(crate) endpoint_energy: Q,
}

impl HeightStep {
    pub(crate) fn from_cell(
        galerkin: &Galerkin,
        index: [i32; 2],
        cell: &Receipt<'_>,
    ) -> io::Result<Self> {
        let parameters = cell.operator().parameters().bits();
        let k0 = word_ratio(parameters[5]);
        let wave = Wave::new(index, &k0, &galerkin.inverse_depth);
        let ([form, _], restoring) =
            weak_forms(galerkin, &wave, &SurfaceBasis::new(galerkin), parameters);
        let method = cell.method();
        let duration = word_ratio(cell.duration().to_bits());

        // The poloidal-height system is the same for both normalized phases.
        // The homogeneous transverse block has zero source and stays zero.
        let poloidal = form.mass.len() - 1;
        let mut source = vec![Q::ZERO; form.mass.len()];
        source[poloidal] = Q::ONE;
        let packed: Vec<Parts> = source
            .iter()
            .map(|value| [value.clone(), Q::ZERO, Q::ZERO, Q::ZERO])
            .collect();
        let stages = solve_block(&form, &packed, None, method, &duration, &nodes(method))?;
        let stages: Vec<Vec<Q>> = stages
            .into_iter()
            .map(|stage| {
                stage
                    .into_iter()
                    .map(|[height_response, ..]| height_response)
                    .collect()
            })
            .collect();

        let energy = |state: &[Q]| {
            (quadratic(&form.mass[..poloidal], &state[..poloidal])
                + &restoring * state[poloidal].pow(2))
                / BigInt::from(2)
        };
        let viscous_rate = |state: &[Q]| quadratic(&form.spatial[..poloidal], &state[..poloidal]);
        let [viscous, temporal] =
            method_losses(method, &source, &stages, &duration, energy, viscous_rate);

        let initial_energy = energy(&source);
        let endpoint_energy = energy(stages.last().expect("stiffly accurate method has a stage"));
        if viscous < Q::ZERO
            || temporal < Q::ZERO
            || endpoint_energy < Q::ZERO
            || &initial_energy - &endpoint_energy != viscous + temporal
        {
            return Err(io::Error::other(
                "height response violates the exact perturbation energy balance",
            ));
        }
        Ok(Self {
            stages,
            initial_energy,
            endpoint_energy,
        })
    }
}

fn quadratic(matrix: &[Vec<Q>], state: &[Q]) -> Q {
    matrix
        .iter()
        .zip(state)
        .map(|(row, left)| left * row.iter().zip(state).map(|(a, right)| a * right).sum::<Q>())
        .sum()
}

fn method_losses(
    method: Method,
    source: &[Q],
    stages: &[Vec<Q>],
    duration: &Q,
    energy: impl Fn(&[Q]) -> Q,
    viscous_rate: impl Fn(&[Q]) -> Q,
) -> [Q; 2] {
    match method {
        Method::BackwardEuler => {
            let end = &stages[0];
            let delta: Vec<_> = end.iter().zip(source).map(|(y, y0)| y - y0).collect();
            [duration * viscous_rate(end), energy(&delta)]
        }
        Method::RadauIIA => {
            let first = &stages[0];
            let end = &stages[1];
            let four = BigInt::from(4);
            let viscous =
                duration * (viscous_rate(first) * BigInt::from(3) + viscous_rate(end)) / &four;
            // Radau's algebraic-stability matrix is [1,-1;-1,1]/16.
            // In the dense polynomial dt*(f1-f2) = -4*y0 + 6*Y1 - 2*Y2.
            let rate_difference: Vec<_> = source
                .iter()
                .zip(first)
                .zip(end)
                .map(|((y0, y1), y2)| y1 * BigInt::from(6) - y0 * &four - y2 * BigInt::from(2))
                .collect();
            [viscous, energy(&rate_difference) / BigInt::from(16)]
        }
    }
}
