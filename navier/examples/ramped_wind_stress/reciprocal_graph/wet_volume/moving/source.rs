//! The B4 posterior and metric bounds shared by the two B5 source families.

use super::super::{
    ExactState, I, Problem, Slab,
    convection::{
        CertifiedEndpoint,
        bounds::{check_flat_gram, polynomial},
    },
    invalid,
};
use crate::reciprocal_graph::{State, moving_decision::SCALE};
use num_bigint::BigInt;
use num_rational::BigRational as Q;
use std::io;

pub(in crate::reciprocal_graph::wet_volume) struct Posterior<'a> {
    center: &'a State,
    pub(in crate::reciprocal_graph::wet_volume) radius: Q,
    pub(in crate::reciprocal_graph::wet_volume) relative_mass_lower: Q,
    pub(in crate::reciprocal_graph::wet_volume) height_sup_gain: Q,
    pub(in crate::reciprocal_graph::wet_volume) height_displacement: Q,
    pub(in crate::reciprocal_graph::wet_volume) depth_lower: Q,
    pub(in crate::reciprocal_graph::wet_volume) incoming_mass_lower: Q,
    pub(in crate::reciprocal_graph::wet_volume) incoming_mass_upper: Q,
    pub(in crate::reciprocal_graph::wet_volume) incoming_mass_relative_change: Q,
    pub(in crate::reciprocal_graph::wet_volume) column_evaluation: ColumnEvaluation,
}

impl<'a> Posterior<'a> {
    pub(in crate::reciprocal_graph::wet_volume) fn new(
        slab: &Slab,
        problem: &Problem,
        prior: &'a CertifiedEndpoint,
    ) -> io::Result<Self> {
        if problem.waves.is_empty()
            || problem.restoring.len() != 2 * problem.waves.len()
            || problem.restoring.iter().any(|c| c <= &Q::ZERO)
            || slab.depth() <= &Q::ZERO
            || prior.energy_radius < Q::ZERO
            || prior.relative_mass_lower <= Q::ZERO
        {
            return Err(invalid(
                "wet source posterior needs matched positive energy metrics",
            ));
        }
        let center = ExactState::decode(
            &prior.words,
            slab.row_waves().count(),
            problem.restoring.len(),
        )?;
        // In each Fourier pair, both phases together have squared point
        // evaluation exactly two. Use the smaller restoring weight.
        let height_square: Q = problem
            .restoring
            .as_chunks::<2>()
            .0
            .iter()
            .map(|[cosine, sine]| Q::from_integer(2.into()) / cosine.min(sine))
            .sum();
        let height_sup_gain = I::exact(&height_square).sqrt_nonnegative().upper();
        let height_displacement = &height_sup_gain * &prior.energy_radius;
        let amplitude: Q = center.height.iter().map(|h| h.clone().max(-h)).sum();
        let center_depth_lower =
            slab.depth() - I::integer(2).sqrt_nonnegative().upper() * amplitude;
        let depth_lower = &center_depth_lower - &height_displacement;
        if depth_lower <= slab.depth() / BigInt::from(2) {
            return Err(invalid(
                "wet source posterior does not certify the common mid-depth plane",
            ));
        }

        let column_evaluation = ColumnEvaluation::new(slab, problem)?;
        let excursion = (slab.depth() - &center_depth_lower) / slab.depth();
        let incoming_mass_lower = Q::ONE - &excursion * column_evaluation.value_square(&Q::ONE);
        if incoming_mass_lower <= Q::ZERO {
            return Err(invalid(
                "wet source posterior lacks an incoming mass lower bound",
            ));
        }
        let displacement = &height_displacement / slab.depth();
        let top = Q::ONE + &excursion + &displacement;
        let evaluation = column_evaluation.value_square(&top);
        let incoming_mass_upper = Q::ONE + excursion * &evaluation;
        // The change in mass integrates only over the shell between the two
        // source graphs, with the same density on every column.
        let incoming_mass_relative_change = displacement * evaluation / &incoming_mass_lower;
        if incoming_mass_relative_change >= Q::ONE {
            return Err(invalid(
                "wet source posterior lacks a positive source mass comparison",
            ));
        }
        Ok(Self {
            center: &prior.words,
            radius: prior.energy_radius.clone(),
            relative_mass_lower: prior.relative_mass_lower.clone(),
            height_sup_gain,
            height_displacement,
            depth_lower,
            incoming_mass_lower,
            incoming_mass_upper,
            incoming_mass_relative_change,
            column_evaluation,
        })
    }

    pub(super) fn check_center(&self, source: &State) -> io::Result<()> {
        let same = |a: &[f64], b: &[f64]| {
            a.iter()
                .map(|x| x.to_bits())
                .eq(b.iter().map(|x| x.to_bits()))
        };
        if !same(&self.center.velocity, &source.velocity)
            || !same(&self.center.height, &source.height)
        {
            return Err(invalid(
                "wet source posterior center disagrees with the stored B4 source",
            ));
        }
        Ok(())
    }
}

/// Squared vertical evaluation gains relative to the flat unit-column L² norm.
pub(in crate::reciprocal_graph::wet_volume) struct ColumnEvaluation {
    basis: Vec<Vec<Q>>,
}

impl ColumnEvaluation {
    fn new(slab: &Slab, problem: &Problem) -> io::Result<Self> {
        let n = slab.row_waves().count();
        let mass_per_area = slab.mass_per_area();
        if n == 0
            || problem.mass.len() != n
            || problem.mass.iter().any(|row| row.len() != n)
            || mass_per_area <= Q::ZERO
        {
            return Err(invalid(
                "wet source posterior needs a positive flat mass on the admitted rows",
            ));
        }
        check_flat_gram(slab, &problem.mass, &mass_per_area)?;
        let basis = polynomial::checked_shifted_legendre(slab.degree)
            .ok_or_else(|| invalid("wet source posterior shifted Legendre Gram check failed"))?;
        Ok(Self { basis })
    }

    pub(super) fn value_square(&self, top: &Q) -> Q {
        weighted_squares(self.basis.iter().map(|row| polynomial::sup(row, top)))
    }

    /// The derivative is with respect to the unit-column coordinate r.
    pub(super) fn derivative_square(&self, top: &Q) -> Q {
        weighted_squares(
            self.basis
                .iter()
                .map(|row| polynomial::sup(&polynomial::derivative(row), top)),
        )
    }
}

fn weighted_squares(bounds: impl Iterator<Item = Q>) -> Q {
    bounds
        .enumerate()
        .map(|(i, value)| value.pow(2) * BigInt::from(2 * i + 1))
        .sum()
}

pub(super) fn q48_upper(bound: &Q) -> io::Result<u64> {
    if bound < &Q::ZERO {
        return Err(invalid("wet proof Q48 bound is negative"));
    }
    u64::try_from((bound * BigInt::from(SCALE)).ceil().to_integer())
        .map_err(|_| invalid("wet proof bound is outside the Q48 range"))
}

pub(in crate::reciprocal_graph::wet_volume) struct Family {
    pub(in crate::reciprocal_graph::wet_volume) ball_radius: Q,
    pub(in crate::reciprocal_graph::wet_volume) source_defect: Q,
    pub(in crate::reciprocal_graph::wet_volume) source_residual: Q,
    pub(in crate::reciprocal_graph::wet_volume) derivative_variation: Q,
    pub(in crate::reciprocal_graph::wet_volume) relative_defect: Q,
    pub(in crate::reciprocal_graph::wet_volume) contraction: Q,
    pub(in crate::reciprocal_graph::wet_volume) root_radius: Q,
    pub(in crate::reciprocal_graph::wet_volume) root_shift: Q,
    pub(in crate::reciprocal_graph::wet_volume) endpoint_velocity_radius: Q,
    pub(in crate::reciprocal_graph::wet_volume) endpoint_height_radius: Q,
    /// Joint second-stage energy projection rounded upward on the interval grid.
    pub(super) endpoint_energy_radius: Q,
    pub(in crate::reciprocal_graph::wet_volume) endpoint_velocity_shift: Q,
    pub(in crate::reciprocal_graph::wet_volume) endpoint_height_shift: Q,
    pub(in crate::reciprocal_graph::wet_volume) admission_words: [u64; 3],
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn column_evaluation_checks_the_flat_gram_and_extension() {
        let column = ColumnEvaluation {
            basis: polynomial::checked_shifted_legendre(2).unwrap(),
        };
        let top = Q::new(9.into(), 8.into());
        let l1 = Q::new(5.into(), 4.into());
        let l2 = Q::new(59.into(), 32.into());
        assert_eq!(column.value_square(&Q::ONE), Q::from_integer(9.into()));
        assert!(
            column.value_square(&top)
                >= Q::ONE + l1.pow(2) * BigInt::from(3) + l2.pow(2) * BigInt::from(5)
        );
        assert_eq!(
            column.derivative_square(&Q::ONE),
            Q::from_integer(192.into())
        );
    }

    #[test]
    fn q48_ceil_preserves_zero_and_rounds_fractional_words_outward() {
        let word = Q::new(9.into(), SCALE.into());
        let below = &word - Q::new(1.into(), (2 * SCALE).into());
        let above = &word + Q::new(1.into(), (2 * SCALE).into());
        assert_eq!(q48_upper(&Q::ZERO).unwrap(), 0);
        assert_eq!(q48_upper(&below).unwrap(), 9);
        assert_eq!(q48_upper(&word).unwrap(), 9);
        assert_eq!(q48_upper(&above).unwrap(), 10);
        assert!(q48_upper(&(-below)).is_err());
        assert!(q48_upper(&Q::from_integer(u64::MAX.into())).is_err());
    }
}
