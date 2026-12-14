use super::super::{
    Matrix, Problem, State, TraceInterval,
    assembly::Slab,
    certificate::{self, Audit, Bounds, Ldl, dot, sqrt_bounds},
    curl::curl_rows,
    velocity_descriptor::ADDED_VELOCITY_WAVES,
};
use crate::stretching::word_ratio;
use num_rational::BigRational as Q;
use std::io;

fn exact_words(values: &[f64]) -> Vec<Q> {
    values
        .iter()
        .map(|value| word_ratio(value.to_bits()))
        .collect()
}

fn quadratic(matrix: &Matrix<Q>, vector: &[Q]) -> Q {
    matrix
        .iter()
        .zip(vector)
        .filter(|(_, weight)| **weight != Q::ZERO)
        .map(|(row, weight)| dot(row, vector) * weight)
        .sum()
}

pub(super) struct Interval([Q; 2]);

impl Interval {
    fn rms(square: &Q, radius: &Q) -> Self {
        let [lower, upper] = sqrt_bounds(square);
        Self([(lower - radius).max(Q::ZERO), upper + radius])
    }

    pub(super) fn outward(&self) -> io::Result<[f64; 2]> {
        let [lower, upper] = self.0.each_ref();
        let lo = TraceInterval::rational(lower)?.lower;
        let hi = TraceInterval::rational(upper)?.upper;
        Ok([
            lo.next_down().max(0.0),
            if hi == 0.0 { 0.0 } else { hi.next_up() },
        ])
    }
}

pub(super) struct Norms {
    pub(super) speed: Interval,
    pub(super) curl: Interval,
}

pub(super) struct AddedVelocity<'a> {
    mass: &'a Matrix<Q>,
    factor: &'a Ldl,
    added_rows: std::ops::Range<usize>,
    mass_per_area: Q,
    rms_dual: Q,
    curl_rows: Matrix<Q>,
    curl_dual: Q,
}

impl<'a> AddedVelocity<'a> {
    pub(super) fn new(
        slab: &Slab,
        audit: &'a Audit<'_>,
        retained: usize,
    ) -> Result<Self, certificate::Error> {
        let mass = &audit.problem.mass;
        let factor = &audit.mass;
        let mass_per_area = slab.mass_per_area();
        let [mass_root, _] = sqrt_bounds(&mass_per_area);
        if mass_root <= Q::ZERO
            || mass
                .iter()
                .take(retained)
                .any(|row| row[retained..].iter().any(|entry| *entry != Q::ZERO))
        {
            return Err(certificate::Error::InvalidProblem);
        }
        let curl_rows = curl_rows(slab, &ADDED_VELOCITY_WAVES);
        // Bound the induced norm of the Cartesian curl readout by the
        // square root of the sum of the squared mass-dual row norms.
        let curl_dual_square: Q = curl_rows
            .iter()
            .map(|row| factor.dual_square_upper(row.iter().cloned().map(Bounds::point).collect()))
            .sum();
        Ok(Self {
            mass,
            factor,
            added_rows: retained..mass.len(),
            mass_per_area,
            rms_dual: mass_root.recip(),
            curl_rows,
            curl_dual: sqrt_bounds(&curl_dual_square)[1].clone(),
        })
    }

    pub(super) fn norms(&self, state: &State, energy_radius: &Q) -> Norms {
        let mut velocity = exact_words(&state.velocity);
        velocity[..self.added_rows.start].fill(Q::ZERO);
        let speed_square = quadratic(self.mass, &velocity) / &self.mass_per_area;
        let curl_square = self
            .curl_rows
            .iter()
            .map(|row| dot(row, &velocity).pow(2))
            .sum();
        Norms {
            speed: Interval::rms(&speed_square, &(energy_radius * &self.rms_dual)),
            curl: Interval::rms(&curl_square, &(energy_radius * &self.curl_dual)),
        }
    }

    pub(super) fn pressure_acceleration(
        &self,
        problem: &Problem,
        trace: &Matrix<TraceInterval>,
        source: &State,
    ) -> Interval {
        let mut force = vec![Bounds::ZERO; self.mass.len()];
        for ((row, &height), restoring) in trace.iter().zip(&source.height).zip(&problem.restoring)
        {
            if height == 0.0 {
                continue;
            }
            let pressure = -word_ratio(height.to_bits()) * restoring;
            for (entry, sum) in row[self.added_rows.clone()]
                .iter()
                .zip(&mut force[self.added_rows.clone()])
            {
                if !entry.is_zero() {
                    let entry = Bounds([entry.lower, entry.upper].map(|x| word_ratio(x.to_bits())));
                    sum.add_scaled(&entry, &pressure);
                }
            }
        }
        // The projected force on the added velocity rows is decoupled in M.
        // Its mass-dual norm is the mass norm of the pressure acceleration.
        let lower = self.factor.dual_square_lower(force.clone()) / &self.mass_per_area;
        let upper = self.factor.dual_square_upper(force) / &self.mass_per_area;
        Interval([
            sqrt_bounds(&lower)[0].clone(),
            sqrt_bounds(&upper)[1].clone(),
        ])
    }
}

pub(super) fn stage_superposition(
    problem: &Problem,
    states: [&[State; 2]; 3],
    radii: [&Q; 3],
) -> io::Result<Q> {
    let radius_square = radii.into_iter().sum::<Q>().pow(2);
    let difference = |a: &[f64], b: &[f64], c: &[f64]| {
        exact_words(a)
            .into_iter()
            .zip(exact_words(b))
            .zip(exact_words(c))
            .map(|((a, b), c)| a - b - c)
            .collect::<Vec<_>>()
    };
    let mut largest = Q::ZERO;
    for i in 0..2 {
        let [carry, reset, homogeneous] = states.map(|stages| &stages[i]);
        let velocity = difference(&carry.velocity, &reset.velocity, &homogeneous.velocity);
        let height = difference(&carry.height, &reset.height, &homogeneous.height);
        let surface: Q = height
            .iter()
            .zip(&problem.restoring)
            .filter(|(h, _)| **h != Q::ZERO)
            .map(|(h, c)| c * h.pow(2))
            .sum();
        let energy_square = quadratic(&problem.mass, &velocity) + surface;
        if energy_square > radius_square {
            return Err(super::super::invalid(
                "B5 carry minus reset does not close with the homogeneous stages",
            ));
        }
        largest = largest.max(energy_square);
    }
    Ok(sqrt_bounds(&largest)[1].clone())
}
