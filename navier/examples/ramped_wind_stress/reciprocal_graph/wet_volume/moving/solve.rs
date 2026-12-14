//! Generate a candidate by updating both stage charts and Cartesian convection.

use crate::reciprocal_graph::{
    Problem, State,
    advance::{A, Lu, approximate, inverse_tableau},
    assembly::Slab,
    invalid,
};
use std::{array::from_fn, io};

#[path = "solve/geometry.rs"]
mod geometry;
#[path = "solve/moments.rs"]
mod moments;

use geometry::{Assembly, Stage};

const MAX_ITERATIONS: usize = 12;

fn dot(a: &[f64], b: &[f64]) -> f64 {
    a.iter().zip(b).map(|(a, b)| a * b).sum()
}

fn flux(trace: &[Vec<f64>], velocity: &[f64]) -> Vec<f64> {
    trace.iter().map(|row| dot(row, velocity)).collect()
}

fn height_from_flux(
    source: &[f64],
    duration: f64,
    stage: usize,
    fluxes: &[Vec<f64>; 2],
) -> Vec<f64> {
    source
        .iter()
        .zip(&fluxes[0])
        .zip(&fluxes[1])
        .map(|((&initial, first), second)| {
            initial + duration * (A[stage][0] * first + A[stage][1] * second)
        })
        .collect()
}

struct Step<'a> {
    source: &'a State,
    duration: f64,
    restoring: Vec<f64>,
    wind: [Vec<f64>; 2],
}

impl Step<'_> {
    fn solve(&self, charts: &[Stage; 2]) -> io::Result<[State; 2]> {
        let duration = self.duration;
        let nv = self.source.velocity.len();
        let temporal = inverse_tableau();
        let mut matrix = vec![vec![0.0; 2 * nv]; 2 * nv];
        let mut right = vec![0.0; 2 * nv];
        let base_fluxes = charts
            .each_ref()
            .map(|chart| flux(&chart.trace, &self.source.velocity));

        for (j, chart) in charts.iter().enumerate() {
            let rows = &mut matrix[j * nv..(j + 1) * nv];
            let base_height = height_from_flux(&self.source.height, duration, j, &base_fluxes);
            let rhs = &mut right[j * nv..(j + 1) * nv];
            for (i, out) in rhs.iter_mut().enumerate() {
                *out =
                    self.wind[j][i] - chart.load[i] - dot(&chart.strain[i], &self.source.velocity);
            }
            for ((row, c), height) in chart.trace.iter().zip(&self.restoring).zip(base_height) {
                for (out, trace) in rhs.iter_mut().zip(row) {
                    *out -= trace * c * height;
                }
            }
            rhs.iter_mut().for_each(|out| *out *= duration);

            for (k, other) in charts.iter().enumerate() {
                // With height eliminated by the two kinematic rows, the
                // (j,k) pressure block uses B_j^T C B_k. M_j multiplies
                // both terms of the Cartesian time row at stage j.
                for (i, row) in rows.iter_mut().enumerate() {
                    let block = &mut row[k * nv..(k + 1) * nv];
                    for (column, entry) in block.iter_mut().enumerate() {
                        *entry = temporal[j][k] * chart.mass[i][column];
                        if j == k {
                            *entry += duration * chart.strain[i][column];
                        }
                    }
                }
                for ((left, c), right) in chart.trace.iter().zip(&self.restoring).zip(&other.trace)
                {
                    let scale = duration * duration * A[j][k] * c;
                    for (row, test) in rows.iter_mut().zip(left) {
                        let factor = scale * test;
                        for (out, trial) in row[k * nv..(k + 1) * nv].iter_mut().zip(right) {
                            *out += factor * trial;
                        }
                    }
                }
            }
        }

        let increments = Lu::factor(matrix)?.solve(&right);
        let velocity: [Vec<_>; 2] = from_fn(|j| {
            self.source
                .velocity
                .iter()
                .zip(&increments[j * nv..(j + 1) * nv])
                .map(|(source, increment)| source + increment)
                .collect()
        });
        let fluxes = from_fn(|j| flux(&charts[j].trace, &velocity[j]));
        let [v1, v2] = velocity;
        let stages = [
            State {
                velocity: v1,
                height: height_from_flux(&self.source.height, duration, 0, &fluxes),
            },
            State {
                velocity: v2,
                height: height_from_flux(&self.source.height, duration, 1, &fluxes),
            },
        ];
        if !stages
            .iter()
            .flat_map(|stage| stage.velocity.iter().chain(&stage.height))
            .all(|x| x.is_finite())
        {
            return Err(invalid("nonfinite moving wet stage candidate"));
        }
        Ok(stages)
    }
}

pub(super) fn candidate(
    slab: &Slab,
    problem: &Problem,
    source: &State,
    seed: &[State; 2],
) -> io::Result<([State; 2], usize)> {
    iterate(slab, problem, source, seed, |assembly, stage| {
        assembly.stage(stage)
    })
}

pub(super) fn frozen_candidate(
    slab: &Slab,
    problem: &Problem,
    source: &State,
) -> io::Result<[State; 2]> {
    let seed = [source.clone(), source.clone()];
    let (stages, _) = iterate(slab, problem, source, &seed, |assembly, stage| {
        assembly.stage_on(&source.height, &stage.velocity)
    })?;
    Ok(stages)
}

fn iterate(
    slab: &Slab,
    problem: &Problem,
    source: &State,
    seed: &[State; 2],
    assemble: impl Fn(&Assembly<'_>, &State) -> io::Result<Stage>,
) -> io::Result<([State; 2], usize)> {
    let assembly = Assembly::new(slab, problem)?;
    let [first, second] = problem
        .wind
        .each_ref()
        .map(|wind| wind.iter().map(approximate).collect::<Result<Vec<_>, _>>());
    let step = Step {
        source,
        duration: approximate(&problem.duration)?,
        restoring: problem
            .restoring
            .iter()
            .map(approximate)
            .collect::<Result<_, _>>()?,
        wind: [first?, second?],
    };
    let mut stages = seed.clone();
    for iteration in 1..=MAX_ITERATIONS {
        let charts = [
            assemble(&assembly, &stages[0])?,
            assemble(&assembly, &stages[1])?,
        ];
        let next = step.solve(&charts)?;
        // The iteration limit and componentwise precision test only choose
        // words for the separate raw-equation and whole-ball checks.
        let precise = next.iter().zip(&stages).all(|(new, old)| {
            new.velocity
                .iter()
                .chain(&new.height)
                .zip(old.velocity.iter().chain(&old.height))
                .all(|(new, old)| (new - old).abs() <= 32.0 * f64::EPSILON * (1.0 + new.abs()))
        });
        stages = next;
        if precise {
            return Ok((stages, iteration));
        }
    }
    Ok((stages, MAX_ITERATIONS))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn schur_update_solves_both_stage_chart_equations() {
        let source = State {
            velocity: vec![0.75],
            height: vec![0.125],
        };
        let duration = 0.0625;
        let step = Step {
            source: &source,
            duration,
            restoring: vec![2.0],
            wind: [vec![5.0], vec![9.0]],
        };
        let stage = |mass, strain, trace, load| Stage {
            mass: vec![vec![mass]],
            strain: vec![vec![strain]],
            trace: vec![vec![trace]],
            load: vec![load],
        };
        let charts = [stage(2.0, 0.25, 1.5, 0.375), stage(1.0, 0.5, -0.5, 1.0)];
        let states = step.solve(&charts).unwrap();
        let [first, second] = states
            .each_ref()
            .map(|stage| stage.velocity[0] - source.velocity[0]);
        let [h_first, h_second] = states
            .each_ref()
            .map(|stage| stage.height[0] - source.height[0]);
        let derivative = [[1.5, 0.5], [-4.5, 2.5]];
        for (j, (state, chart)) in states.iter().zip(&charts).enumerate() {
            let [a, b] = derivative[j];
            let velocity = state.velocity[0];
            let height = state.height[0];
            let mass_rate = chart.mass[0][0] * (a * first + b * second);
            let spatial =
                chart.strain[0][0] * velocity + chart.trace[0][0] * 2.0 * height + chart.load[0]
                    - step.wind[j][0];
            let kinematic = a * h_first + b * h_second - duration * chart.trace[0][0] * velocity;
            assert!((mass_rate + duration * spatial).abs() < 1e-14);
            assert!(kinematic.abs() < 1e-14);
        }
    }
}
