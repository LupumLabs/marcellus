//! Numerical mass, strain, trace and convection on a candidate stage graph.

use super::{
    dot,
    moments::{Grid, PhaseMoments, Primitives},
};
use crate::{
    moving_graph_kinematics::spectrum::{Spectrum, Wave},
    reciprocal_graph::{
        Matrix, Problem, State,
        advance::approximate,
        assembly::Slab,
        invalid,
        wet_volume::{convection::advect, forms, kinetic_surface::velocity_profiles},
    },
};
use num_rational::BigRational as Q;
use rustfft::num_complex::Complex64;
use std::{array::from_fn, f64::consts::SQRT_2, io};

type Phases = [Vec<f64>; 2];

struct Column {
    mode: usize,
    velocity: [Phases; 3],
    strain: [Phases; 6],
}

pub(super) struct Stage {
    pub(super) mass: Matrix<f64>,
    pub(super) strain: Matrix<f64>,
    pub(super) trace: Matrix<f64>,
    pub(super) load: Vec<f64>,
}

pub(super) struct Assembly<'a> {
    slab: &'a Slab,
    waves: &'a [Wave],
    grid: Grid,
    columns: Vec<Column>,
    flat_mass: Matrix<f64>,
    flat_strain: Matrix<f64>,
    mass: f64,
    strain: [f64; 6],
    depth: f64,
    trace_scale: f64,
}

impl<'a> Assembly<'a> {
    pub(super) fn new(slab: &'a Slab, problem: &'a Problem) -> io::Result<Self> {
        let grid = Grid::new(slab.velocity_waves(), &problem.waves, 3 * slab.degree);
        let mut columns = Vec::with_capacity(problem.mass.len());
        for column in forms::columns(slab) {
            columns.push(Column {
                mode: column.angle / 2,
                velocity: numerical_profile(&column.velocity)?,
                strain: numerical_profile(&column.strain)?,
            });
        }
        let depth = approximate(slab.depth())?;
        let numerical_matrix = |rows: &Matrix<Q>| {
            rows.iter()
                .map(|row| row.iter().map(approximate).collect())
                .collect::<Result<_, _>>()
        };
        let mut strain = [0.0; 6];
        for (output, weight) in strain.iter_mut().zip(forms::strain_weights(slab)) {
            *output = approximate(&weight)?;
        }
        Ok(Self {
            slab,
            waves: &problem.waves,
            grid,
            columns,
            flat_mass: numerical_matrix(&problem.mass)?,
            flat_strain: numerical_matrix(&problem.viscosity)?,
            mass: approximate(&slab.mass_per_area())?,
            strain,
            depth,
            trace_scale: depth * approximate(slab.wavenumber())?,
        })
    }

    pub(super) fn stage(&self, state: &State) -> io::Result<Stage> {
        self.stage_on(&state.height, &state.velocity)
    }

    pub(super) fn stage_on(&self, height: &[f64], velocity: &[f64]) -> io::Result<Stage> {
        let primitives = self.grid.primitives(self.waves, height, self.depth)?;
        let [mass, strain] = self.volume(&primitives);
        let trace = self.trace(&primitives);
        let load = self.convection(&primitives, velocity)?;
        Ok(Stage {
            mass,
            strain,
            trace,
            load,
        })
    }

    fn volume(&self, primitives: &Primitives) -> [Matrix<f64>; 2] {
        let waves = self.slab.velocity_waves();
        let moments: Vec<Vec<_>> = waves
            .iter()
            .map(|&left| {
                waves
                    .iter()
                    .map(|&right| {
                        primitives.phase_pair(left, right, 2 * self.slab.degree + 1, false)
                    })
                    .collect()
            })
            .collect();
        let mut mass = self.flat_mass.clone();
        let mut strain = self.flat_strain.clone();
        for (i, left) in self.columns.iter().enumerate() {
            for (j, right) in self.columns[..=i].iter().enumerate() {
                let moments = &moments[left.mode][right.mode];
                let m = pair_form(&left.velocity, &right.velocity, &[self.mass; 3], moments);
                let k = pair_form(&left.strain, &right.strain, &self.strain, moments);
                mass[i][j] += m;
                mass[j][i] = mass[i][j];
                strain[i][j] += k;
                strain[j][i] = strain[i][j];
            }
        }
        [mass, strain]
    }

    fn trace(&self, primitives: &Primitives) -> Matrix<f64> {
        self.waves
            .iter()
            .flat_map(|&height| {
                let moments: Vec<_> = self
                    .slab
                    .velocity_waves()
                    .iter()
                    .map(|&velocity| {
                        primitives.phase_pair(height, velocity, self.slab.degree, true)
                    })
                    .collect();
                // Test derivatives switch cosine to minus sine and sine to cosine.
                [(1, -1.0), (0, 1.0)].map(|(test, sign)| {
                    self.columns
                        .iter()
                        .map(|column| {
                            let integrals = &moments[column.mode][test];
                            let integral = |axis: usize| {
                                let [cos, sin]: &Phases = &column.velocity[axis];
                                dot(cos, &integrals[0]) + dot(sin, &integrals[1])
                            };
                            self.trace_scale
                                * sign
                                * (f64::from(height[0]) * integral(0)
                                    + f64::from(height[1]) * integral(1))
                        })
                        .collect()
                })
            })
            .collect()
    }

    fn convection(&self, primitives: &Primitives, velocity: &[f64]) -> io::Result<Vec<f64>> {
        let words = velocity
            .iter()
            .map(|&v| Q::from_float(v).ok_or_else(|| invalid("nonfinite moving wet velocity")))
            .collect::<io::Result<Vec<_>>>()?;
        let velocity = velocity_profiles(self.slab, &words)?;
        let acceleration = advect(
            &velocity,
            &velocity,
            self.slab.depth(),
            self.slab.wavenumber(),
        );
        let mut coefficients = Vec::with_capacity(3);
        for component in &acceleration {
            coefficients.push(
                component
                    .iter()
                    .map(numerical_spectrum)
                    .collect::<io::Result<Vec<_>>>()?,
            );
        }
        let tested = |wave: Wave, acceleration: &[Vec<(Wave, Complex64)>]| -> Phases {
            let mut moments: Phases = from_fn(|_| vec![0.0; self.slab.degree + 1]);
            let [cos, sin] = &mut moments;
            for (i, harmonic) in acceleration.iter().enumerate() {
                for (j, (cos, sin)) in cos.iter_mut().zip(&mut *sin).enumerate() {
                    let mean: Complex64 = harmonic
                        .iter()
                        .map(|(k, a)| {
                            let target = from_fn(|axis| -k[axis] - wave[axis]);
                            a * primitives.coefficient(target, i + j)
                        })
                        .sum();
                    *cos += SQRT_2 * mean.re;
                    *sin += SQRT_2 * mean.im;
                }
            }
            moments
        };
        let moments: Vec<Vec<_>> = self
            .slab
            .velocity_waves()
            .iter()
            .map(|&wave| {
                coefficients
                    .iter()
                    .map(|profile| tested(wave, profile))
                    .collect()
            })
            .collect();
        Ok(self
            .columns
            .iter()
            .map(|column| {
                self.mass
                    * column
                        .velocity
                        .iter()
                        .zip(&moments[column.mode])
                        .map(|([cos, sin], [c, s])| dot(cos, c) + dot(sin, s))
                        .sum::<f64>()
            })
            .collect())
    }
}

fn numerical_profile<const N: usize>(profile: &[[Vec<Q>; 2]; N]) -> io::Result<[Phases; N]> {
    let mut output = from_fn(|_| from_fn(|_| Vec::new()));
    for (component, out) in profile.iter().zip(&mut output) {
        for (phase, out) in component.iter().zip(out) {
            *out = phase.iter().map(approximate).collect::<Result<_, _>>()?;
        }
    }
    Ok(output)
}

fn numerical_spectrum(spectrum: &Spectrum) -> io::Result<Vec<(Wave, Complex64)>> {
    spectrum
        .waves()
        .map(|wave| {
            let [[a, b], [c, d]] = spectrum.coefficient(wave);
            let real = SQRT_2.mul_add(approximate(&c)?, approximate(&a)?);
            let imaginary = SQRT_2.mul_add(approximate(&d)?, approximate(&b)?);
            Ok((wave, Complex64::new(real, imaginary)))
        })
        .collect()
}

fn pair_form<const N: usize>(
    left: &[Phases; N],
    right: &[Phases; N],
    weights: &[f64; N],
    moments: &PhaseMoments,
) -> f64 {
    let mut form = 0.0;
    for ((left, right), &weight) in left.iter().zip(right).zip(weights) {
        for (left, moment) in left.iter().zip(moments) {
            for (right, moment) in right.iter().zip(moment) {
                for (degree, &a) in left.iter().enumerate().filter(|(_, a)| **a != 0.0) {
                    form += a * weight * dot(right, &moment[degree..]);
                }
            }
        }
    }
    form
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        PRESSURE_DEPTH, PRESSURE_POINT, WORK, commit_cell,
        reciprocal_graph::{
            certificate::ExactState,
            wet_volume::{convection::WeakRows, moving::equations::StageForms},
        },
        start_ramp,
    };
    use navier::free_surface::response::{Budget, Operator, Parameters, VerticalOrder};

    #[test]
    fn projected_wet_column_assembly_agrees_with_native_forms() {
        let parameters = Parameters::new([1.0, 1.0, 0.125, 1.0, 0.125, 1.0]).unwrap();
        let operator = Operator::new(parameters, VerticalOrder::STARTING).unwrap();
        let (mut fluid, mut probe) = start_ramp(&operator, PRESSURE_POINT, PRESSURE_DEPTH).unwrap();
        let cell = commit_cell(&mut fluid, &mut probe, None, 0, &mut Budget::new(WORK)).unwrap();
        let slab = Slab::enriched(cell.receipt());
        let (problem, _) = slab
            .problem(cell.receipt(), slab.velocity_waves().to_vec())
            .unwrap();
        let mut state = State {
            velocity: (0..problem.mass.len())
                .map(|j| (j % 5) as f64 / 128.0)
                .collect(),
            height: vec![0.0; problem.restoring.len()],
        };
        state.height[..4].copy_from_slice(&[0.0078125, -0.00390625, 0.001953125, 0.00390625]);

        let numerical = Assembly::new(&slab, &problem)
            .unwrap()
            .stage(&state)
            .unwrap();
        let exact = StageForms::new(&slab, &problem, &state).unwrap();
        let words = ExactState::decode(&state, state.velocity.len(), state.height.len()).unwrap();
        let load = WeakRows::borrowing_primitives(&slab, &exact.primitives.centers)
            .enclosed_load(&words, exact.primitives.tail_through(3 * slab.degree))
            .unwrap();
        for (numeric, exact) in numerical
            .mass
            .iter()
            .flatten()
            .chain(numerical.strain.iter().flatten())
            .chain(numerical.trace.iter().flatten())
            .chain(&numerical.load)
            .zip(
                exact
                    .mass
                    .iter()
                    .flatten()
                    .chain(exact.strain.iter().flatten())
                    .chain(exact.trace.iter().flatten())
                    .chain(&load),
            )
        {
            let expected = approximate(&exact.midpoint()).unwrap();
            assert!(
                (numeric - expected).abs() < 1e-13 * (1.0 + expected.abs()),
                "{numeric} != {expected}"
            );
        }
    }
}
