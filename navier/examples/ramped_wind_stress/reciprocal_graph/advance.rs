use super::decision::{RADAU_INVERSE_DENOMINATOR, RADAU_INVERSE_NUMERATORS};
use super::{Matrix, Problem, State, Step, TraceInterval};
use crate::stretching::word_ratio;
use num_rational::BigRational as Q;
use std::{array::from_fn, io};

pub(super) const A: [[f64; 2]; 2] = [[5.0 / 12.0, -1.0 / 12.0], [3.0 / 4.0, 1.0 / 4.0]];

#[derive(Debug, Eq, PartialEq, thiserror::Error)]
pub(super) enum Error {
    #[error("inconsistent reciprocal velocity stage dimensions")]
    Dimensions,
    #[error("reciprocal stage operator cannot be represented in binary64")]
    OperatorRange,
    #[error("reference velocity mass is not numerically positive definite")]
    NumericalMass,
    #[error("singular reciprocal velocity stage system")]
    Singular,
    #[error("nonfinite reciprocal stage candidate")]
    NonFiniteCandidate,
}

impl From<Error> for io::Error {
    fn from(error: Error) -> Self {
        Self::new(io::ErrorKind::InvalidData, error)
    }
}

fn dot(a: &[f64], b: &[f64]) -> f64 {
    a.iter().zip(b).map(|(a, b)| a * b).sum()
}

pub(super) fn approximate(value: &Q) -> Result<f64, Error> {
    Ok(TraceInterval::rational(value)
        .map_err(|_| Error::OperatorRange)?
        .midpoint())
}

fn approximate_matrix(rows: &Matrix<Q>) -> Result<Matrix<f64>, Error> {
    rows.iter()
        .map(|row| row.iter().map(approximate).collect())
        .collect()
}

pub(super) fn cholesky(matrix: &Matrix<f64>) -> Result<Matrix<f64>, Error> {
    let n = matrix.len();
    let mut lower = vec![vec![0.0; n]; n];
    for i in 0..n {
        for j in 0..=i {
            let updated = matrix[i][j] - dot(&lower[i][..j], &lower[j][..j]);
            if i == j {
                if updated <= 0.0 || !updated.is_finite() {
                    return Err(Error::NumericalMass);
                }
                lower[i][j] = updated.sqrt();
            } else {
                lower[i][j] = updated / lower[j][j];
            }
        }
    }
    Ok(lower)
}

fn lower_solve(lower: &Matrix<f64>, rhs: &[f64]) -> Vec<f64> {
    let mut x = vec![0.0; rhs.len()];
    for (i, row) in lower.iter().enumerate() {
        x[i] = (rhs[i] - dot(&row[..i], &x[..i])) / row[i];
    }
    x
}

fn lower_transpose_solve(lower: &Matrix<f64>, rhs: &[f64]) -> Vec<f64> {
    let mut x = rhs.to_vec();
    for i in (0..x.len()).rev() {
        x[i] /= lower[i][i];
        let pivot = x[i];
        for (out, entry) in x[..i].iter_mut().zip(&lower[i][..i]) {
            *out -= entry * pivot;
        }
    }
    x
}

fn lower_transpose_apply(lower: &Matrix<f64>, vector: &[f64]) -> Vec<f64> {
    (0..vector.len())
        .map(|i| {
            lower[i..]
                .iter()
                .zip(&vector[i..])
                .map(|(row, x)| row[i] * x)
                .sum()
        })
        .collect()
}

pub(super) struct Lu {
    rows: Matrix<f64>,
    permutation: Vec<usize>,
}

impl Lu {
    pub(super) fn factor(mut rows: Matrix<f64>) -> Result<Self, Error> {
        let n = rows.len();
        let mut permutation: Vec<_> = (0..n).collect();
        for i in 0..n {
            let pivot = (i..n)
                .max_by(|&j, &k| rows[j][i].abs().total_cmp(&rows[k][i].abs()))
                .expect("nonempty pivot range");
            rows.swap(i, pivot);
            permutation.swap(i, pivot);
            let (top, remaining) = rows.split_at_mut(i + 1);
            let pivot = &top[i];
            if pivot[i] == 0.0 || !pivot[i].is_finite() {
                return Err(Error::Singular);
            }
            for row in remaining {
                let factor = row[i] / pivot[i];
                row[i] = factor;
                for (entry, p) in row[i + 1..].iter_mut().zip(&pivot[i + 1..]) {
                    *entry -= factor * p;
                }
            }
        }
        Ok(Self { rows, permutation })
    }

    pub(super) fn solve(&self, right: &[f64]) -> Vec<f64> {
        let mut rhs: Vec<_> = self.permutation.iter().map(|&i| right[i]).collect();
        for i in 0..rhs.len() {
            let (processed, remaining) = rhs.split_at_mut(i + 1);
            for (value, row) in remaining.iter_mut().zip(&self.rows[i + 1..]) {
                *value -= row[i] * processed[i];
            }
        }
        for i in (0..rhs.len()).rev() {
            rhs[i] = (rhs[i] - dot(&self.rows[i][i + 1..], &rhs[i + 1..])) / self.rows[i][i];
        }
        rhs
    }

    fn solve_transpose(&self, mut rhs: Vec<f64>) -> Vec<f64> {
        // P S = L U, so solve U^T and L^T in that order and undo P.
        for i in 0..rhs.len() {
            rhs[i] /= self.rows[i][i];
            let pivot = rhs[i];
            for (value, &entry) in rhs[i + 1..].iter_mut().zip(&self.rows[i][i + 1..]) {
                *value -= entry * pivot;
            }
        }
        for i in (0..rhs.len()).rev() {
            let pivot = rhs[i];
            for (value, &entry) in rhs[..i].iter_mut().zip(&self.rows[i][..i]) {
                *value -= entry * pivot;
            }
        }
        let mut result = vec![0.0; rhs.len()];
        for (&i, value) in self.permutation.iter().zip(rhs) {
            result[i] = value;
        }
        result
    }
}

fn finite_stages(stages: [State; 2]) -> Result<[State; 2], Error> {
    if stages
        .iter()
        .flat_map(|stage| stage.velocity.iter().chain(&stage.height))
        .all(|x| x.is_finite())
    {
        Ok(stages)
    } else {
        Err(Error::NonFiniteCandidate)
    }
}

/// One numerical velocity Schur factor for every right-hand side on this chart.
pub(super) struct Prepared<'a> {
    pub(super) problem: &'a Problem,
    pub(super) trace: &'a [Vec<TraceInterval>],
    duration: f64,
    lower: Matrix<f64>,
    restoring: Vec<f64>,
    trace_scaled: Matrix<f64>,
    factor: Lu,
}

impl<'a> Prepared<'a> {
    pub(super) fn new(
        problem: &'a Problem,
        trace: &'a [Vec<TraceInterval>],
    ) -> Result<Self, Error> {
        let n = problem.mass.len();
        if n == 0
            || trace.len() != problem.restoring.len()
            || problem.viscosity.len() != n
            || problem.mass.iter().any(|row| row.len() != n)
            || problem.viscosity.iter().any(|row| row.len() != n)
            || trace.iter().any(|row| row.len() != n)
        {
            return Err(Error::Dimensions);
        }
        let duration = approximate(&problem.duration)?;
        if duration <= 0.0 {
            return Err(Error::OperatorRange);
        }
        let lower = cholesky(&approximate_matrix(&problem.mass)?)?;
        let viscosity = approximate_matrix(&problem.viscosity)?;
        let viscosity_right: Matrix<_> = viscosity
            .iter()
            .map(|row| lower_solve(&lower, row))
            .collect();
        let viscosity_scaled: Matrix<_> = (0..n)
            .map(|i| {
                let column: Vec<_> = viscosity_right.iter().map(|row| row[i]).collect();
                lower_solve(&lower, &column)
            })
            .collect();
        let restoring: Vec<_> = problem
            .restoring
            .iter()
            .map(approximate)
            .collect::<Result<_, _>>()?;
        let trace_scaled: Matrix<_> = trace
            .iter()
            .map(|row| {
                let center: Vec<_> = row.iter().map(|entry| entry.midpoint()).collect();
                lower_solve(&lower, &center)
            })
            .collect();
        let mut gram = vec![vec![0.0; n]; n];
        for (row, &c) in trace_scaled.iter().zip(&restoring) {
            if row.iter().all(|&coefficient| coefficient == 0.0) {
                continue;
            }
            for (i, &entry) in row.iter().enumerate() {
                let scaled = c * entry;
                for (target, &j) in gram[i][..=i].iter_mut().zip(row) {
                    *target += scaled * j;
                }
            }
        }
        for i in 1..n {
            let (earlier, current) = gram.split_at_mut(i);
            for (row, &entry) in earlier.iter_mut().zip(&current[0][..i]) {
                row[i] = entry;
            }
        }

        // Eliminate eta_i = eta_0 + D sum_j A_ij B u_j before building
        // the matrix. The reciprocal pressure block is the Gram of B
        // in mass coordinates. There are exactly two velocity row blocks.
        let mut matrix = vec![vec![0.0; 2 * n]; 2 * n];
        for (stage, (a, temporal)) in A.iter().zip(inverse_tableau()).enumerate() {
            for i in 0..n {
                for (other, &a) in a.iter().enumerate() {
                    let block = &mut matrix[stage * n + i][other * n..(other + 1) * n];
                    for (j, entry) in block.iter_mut().enumerate() {
                        *entry = duration * a * gram[i][j];
                        if stage == other {
                            *entry += viscosity_scaled[i][j];
                        }
                    }
                    block[i] += temporal[other] / duration;
                }
            }
        }
        let factor = Lu::factor(matrix)?;
        Ok(Self {
            problem,
            trace,
            duration,
            lower,
            restoring,
            trace_scaled,
            factor,
        })
    }

    pub(super) fn velocity_stage_rows(&self) -> usize {
        self.factor.rows.len()
    }

    pub(super) fn solve(&self, source: &State, wind: &[Vec<Q>; 2]) -> Result<[State; 2], Error> {
        let n = self.lower.len();
        if source.velocity.len() != n
            || source.height.len() != self.restoring.len()
            || wind.iter().any(|load| load.len() != n)
        {
            return Err(Error::Dimensions);
        }
        let energy_velocity = lower_transpose_apply(&self.lower, &source.velocity);
        let mut incoming_pressure = vec![0.0; n];
        for ((row, &c), &height) in self
            .trace_scaled
            .iter()
            .zip(&self.restoring)
            .zip(&source.height)
        {
            if row.iter().all(|&coefficient| coefficient == 0.0) {
                continue;
            }
            for (p, &entry) in incoming_pressure.iter_mut().zip(row) {
                *p += c * entry * height;
            }
        }
        let mut rhs = vec![0.0; 2 * n];
        for (stage, temporal) in inverse_tableau().into_iter().enumerate() {
            let load: Vec<_> = wind[stage]
                .iter()
                .map(approximate)
                .collect::<Result<_, _>>()?;
            let load = lower_solve(&self.lower, &load);
            let source_factor = temporal.iter().sum::<f64>() / self.duration;
            for i in 0..n {
                rhs[stage * n + i] =
                    load[i] + source_factor * energy_velocity[i] - incoming_pressure[i];
            }
        }
        let energy = self.factor.solve(&rhs);
        let (first, second) = energy.split_at(n);
        let stage_energy = [first, second];
        finite_stages(from_fn(|stage| {
            let height = self
                .trace_scaled
                .iter()
                .zip(&source.height)
                .map(|(row, &source)| {
                    let rates = stage_energy.map(|velocity| dot(row, velocity));
                    if rates == [0.0; 2] {
                        source
                    } else {
                        source + self.duration * dot(&A[stage], &rates)
                    }
                })
                .collect();
            State {
                velocity: lower_transpose_solve(&self.lower, stage_energy[stage]),
                height,
            }
        }))
    }

    pub(super) fn transpose(&self, observer: &[f64]) -> Result<[State; 2], Error> {
        if observer.len() != self.restoring.len() {
            return Err(Error::Dimensions);
        }
        let n = self.lower.len();
        let mut projected = vec![0.0; n];
        for (row, &weight) in self.trace_scaled.iter().zip(observer) {
            if weight != 0.0 {
                for (out, entry) in projected.iter_mut().zip(row) {
                    *out += entry * weight;
                }
            }
        }

        // R = A^-1. Eliminating the transpose height rows gives
        // S^T alpha_j = A[1][j] (B L^-T)^T observer for the same Schur S.
        let rhs = A[1]
            .into_iter()
            .flat_map(|a| projected.iter().map(move |p| a * p));
        let energy = self.factor.solve_transpose(rhs.collect());
        let (first, second) = energy.split_at(n);
        let stage_energy = [first, second];
        finite_stages(from_fn(|stage| {
            let height = self
                .trace_scaled
                .iter()
                .zip(&self.restoring)
                .zip(observer)
                .map(|((row, &c), &weight)| {
                    let [first, last] = stage_energy.map(|candidate| dot(row, candidate));
                    A[1][stage] * weight
                        - self.duration * c * (A[0][stage] * first + A[1][stage] * last)
                })
                .collect();
            State {
                velocity: lower_transpose_solve(&self.lower, stage_energy[stage]),
                height,
            }
        }))
    }
}

pub(super) fn inverse_tableau() -> [[f64; 2]; 2] {
    RADAU_INVERSE_NUMERATORS
        .map(|row| row.map(|entry| entry as f64 / RADAU_INVERSE_DENOMINATOR as f64))
}

pub(super) fn solve(
    problem: &Problem,
    source: &State,
    trace: Matrix<TraceInterval>,
) -> io::Result<Step> {
    let stages = Prepared::new(problem, &trace)?.solve(source, &problem.wind)?;
    Ok(Step { trace, stages })
}

pub(super) fn disconnected_heights_hold(source: &State, step: &Step) -> bool {
    step.trace.iter().enumerate().all(|(row, trace)| {
        !trace.iter().all(|entry| entry.is_zero())
            || step
                .stages
                .iter()
                .all(|stage| stage.height[row].to_bits() == source.height[row].to_bits())
    })
}

pub(super) fn generated_pressure_lower(
    problem: &Problem,
    source: &State,
    trace: &Matrix<TraceInterval>,
    incoming_pairs: usize,
) -> io::Result<f64> {
    let generated = 2 * navier::free_surface::response::WAVES.len()..2 * incoming_pairs;
    let mut momentum = vec![[Q::ZERO, Q::ZERO]; source.velocity.len()];
    for ((trace_row, &height), restoring) in trace[generated.clone()]
        .iter()
        .zip(&source.height[generated.clone()])
        .zip(&problem.restoring[generated])
    {
        if height == 0.0 {
            continue;
        }
        let pressure = word_ratio(height.to_bits()) * restoring;
        for (entry, [lower, upper]) in trace_row.iter().zip(&mut momentum) {
            if entry.is_zero() {
                continue;
            }
            let a = &pressure * word_ratio(entry.lower.to_bits());
            let b = &pressure * word_ratio(entry.upper.to_bits());
            if a <= b {
                *lower += a;
                *upper += b;
            } else {
                *lower += b;
                *upper += a;
            }
        }
    }
    for [lower, upper] in momentum {
        if lower > Q::ZERO || upper < Q::ZERO {
            return Ok(TraceInterval::rational(&lower.max(-upper))?.lower);
        }
    }
    Ok(0.0)
}
