//! Outward substitution of the stored Cartesian states on their stage charts.

use super::super::{
    ExactState, I, Ldl, Problem, Rows, forms,
    row_audit::{StageEquation, radau_weights, restoring_square},
    state_rows,
    successor::{expansion::Primitives, trace},
};
use crate::reciprocal_graph::{
    State,
    assembly::{Geometry, Slab},
    wet_volume::convection::WeakRows,
};
use std::{array::from_fn, io};

pub(super) struct StageForms {
    pub(super) mass: Rows,
    pub(super) strain: Rows,
    pub(super) trace: Rows,
    pub(super) primitives: Primitives,
}

impl StageForms {
    pub(super) fn new(slab: &Slab, problem: &Problem, words: &State) -> io::Result<Self> {
        let geometry = Geometry::new(&problem.waves, &words.height, slab.depth())?;
        let degree = slab.degree;
        let primitives = Primitives::new(geometry.relative_height(), 3 * degree)?;
        let [mass, strain] = forms::enclose(
            slab,
            &primitives.centers[..=2 * degree],
            primitives.tail_through(2 * degree),
        );
        let trace = trace::enclose(slab, &problem.waves, &primitives)?;
        Ok(Self {
            mass,
            strain,
            trace,
            primitives,
        })
    }
}

pub(super) struct AuditedStages {
    pub(super) states: [ExactState; 2],
    pub(super) forms: [StageForms; 2],
    pub(super) raw: [[Vec<I>; 2]; 2],
}

pub(super) struct AuditedFrozenStages<'a> {
    source: &'a State,
    pub(super) initial: ExactState,
    pub(super) states: [ExactState; 2],
    pub(super) forms: StageForms,
    pub(super) raw: [[Vec<I>; 2]; 2],
}

impl<'a> AuditedFrozenStages<'a> {
    pub(super) fn new(
        slab: &Slab,
        problem: &Problem,
        source: &'a State,
        stages: &[State; 2],
    ) -> io::Result<Self> {
        let initial = ExactState::decode(source, problem.mass.len(), problem.restoring.len())?;
        let states = decode_stages(problem, stages)?;
        let forms = StageForms::new(slab, problem, source)?;
        let raw = substitute(slab, problem, &initial, &states, [&forms; 2])?;
        Ok(Self {
            source,
            initial,
            states,
            forms,
            raw,
        })
    }

    pub(super) fn source(&self) -> &State {
        self.source
    }
}

fn decode_stages(problem: &Problem, stages: &[State; 2]) -> io::Result<[ExactState; 2]> {
    let [first, second] = stages
        .each_ref()
        .map(|stage| ExactState::decode(stage, problem.mass.len(), problem.restoring.len()));
    Ok([first?, second?])
}

fn substitute(
    slab: &Slab,
    problem: &Problem,
    initial: &ExactState,
    states: &[ExactState; 2],
    forms: [&StageForms; 2],
) -> io::Result<[[Vec<I>; 2]; 2]> {
    let source = state_rows(initial);
    let rows = states.each_ref().map(state_rows);
    let restoring: Vec<_> = problem.restoring.iter().map(I::exact).collect();
    let duration = I::exact(&problem.duration);
    let stage = |j: usize| {
        let StageForms {
            mass,
            strain,
            trace,
            primitives,
        } = forms[j];
        let weak = WeakRows::borrowing_primitives(slab, &primitives.centers);
        let load = weak.enclosed_load(&states[j], primitives.tail_through(3 * slab.degree))?;
        let wind: Vec<_> = problem.wind[j]
            .iter()
            .zip(&load)
            .map(|(wind, convection)| I::exact(wind).subtract(convection))
            .collect();
        Ok::<_, io::Error>(
            StageEquation {
                mass,
                viscosity: strain,
                trace,
                restoring: &restoring,
                duration: &duration,
                wind: &wind,
            }
            .residual(&source, &rows, j),
        )
    };
    Ok([stage(0)?, stage(1)?])
}

impl AuditedStages {
    pub(super) fn new(
        slab: &Slab,
        problem: &Problem,
        initial: &ExactState,
        stages: &[State; 2],
    ) -> io::Result<Self> {
        let states = decode_stages(problem, stages)?;
        let [first, second] = stages
            .each_ref()
            .map(|stage| StageForms::new(slab, problem, stage));
        let forms = [first?, second?];
        let raw = substitute(slab, problem, initial, &states, forms.each_ref())?;
        Ok(Self { states, forms, raw })
    }

    pub(super) fn norm(&self, problem: &Problem, reference: &Ldl) -> super::Residual {
        let restoring: Vec<_> = problem.restoring.iter().map(I::exact).collect();
        let weights = radau_weights();
        let squares: [[I; 2]; 2] = from_fn(|j| {
            let [momentum, kinematic] = &self.raw[j];
            [
                reference.dual_square(momentum),
                restoring_square(&restoring, kinematic),
            ]
            .map(|square| weights[j].multiply(&square))
        });
        let combined = squares
            .iter()
            .flatten()
            .fold(I::default(), |sum, x| sum.add(x));
        super::Residual {
            combined: combined.sqrt_nonnegative(),
            stages: squares.map(|stage| stage.map(|square| square.sqrt_nonnegative())),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::reciprocal_graph::wet_volume::row_audit::StateRows;
    use num_rational::BigRational as Q;

    #[test]
    fn stage_mass_multiplies_the_entire_velocity_time_row() {
        let state = |velocity, height| StateRows {
            velocity: vec![I::integer(velocity)],
            height: vec![I::integer(height)],
        };
        let source = state(1, 2);
        let stages = [state(2, 4), state(5, 9)];
        let row = |mass, viscosity, trace, wind, convection, stage| {
            StageEquation {
                mass: &[vec![I::integer(mass)]],
                viscosity: &[vec![I::integer(viscosity)]],
                trace: &[vec![I::integer(trace)]],
                restoring: &[I::integer(2)],
                duration: &I::integer(1),
                wind: &[I::integer(wind).subtract(&I::integer(convection))],
            }
            .residual(&source, &stages, stage)
        };
        let half = |numerator: i64| vec![I::exact(&Q::new(numerator.into(), 2.into()))];
        assert_eq!(row(2, 3, 4, 9, 5, 0), [half(82), half(-3)]);
        assert_eq!(row(7, 1, -2, 1, -3, 1), [half(7), half(37)]);
    }
}
