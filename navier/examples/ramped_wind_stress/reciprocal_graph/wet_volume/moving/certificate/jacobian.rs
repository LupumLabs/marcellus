//! Outward center derivative of the duration-scaled moving Radau equations.

use super::{
    super::super::{
        ExactState, I, Problem, Rows, Slab,
        convection::{WeakRows, advect, derivative},
        invalid,
        kinetic_surface::velocity_profiles,
        successor::expansion::Primitives,
    },
    super::equations::{AuditedFrozenStages, AuditedStages, StageForms},
};
use crate::moving_graph_kinematics::{
    evaluate_profile,
    spectrum::{ExactMean, Spectrum, Wave},
};
use num_bigint::BigInt;
use num_rational::BigRational as Q;
use std::{array::from_fn, io};

#[cfg(test)]
#[path = "jacobian_tests.rs"]
mod tests;

type Polynomial = Vec<Spectrum>;
type Velocity = [Polynomial; 3];
const STRAIN_PAIRS: [(usize, usize); 6] = [(0, 0), (1, 1), (2, 2), (0, 1), (0, 2), (1, 2)];

fn add(mut left: Polynomial, right: Polynomial) -> Polynomial {
    left.resize_with(left.len().max(right.len()), Spectrum::default);
    for (left, right) in left.iter_mut().zip(right) {
        left.add(right);
    }
    left
}

fn scale(field: &Polynomial, weight: &Q) -> Polynomial {
    field.iter().map(|x| x.clone().scaled(weight)).collect()
}

fn nonzero(field: &Polynomial) -> impl Iterator<Item = (usize, &Spectrum)> {
    field
        .iter()
        .enumerate()
        .filter(|(_, c)| c.first_wave().is_some())
}

fn add_product(out: &mut Polynomial, left: &Polynomial, right: &Polynomial) {
    out.resize_with(
        out.len().max(left.len() + right.len() - 1),
        Spectrum::default,
    );
    for (i, left) in nonzero(left) {
        for (j, right) in nonzero(right) {
            out[i + j].add(left.product(right));
        }
    }
}

fn strain(slab: &Slab, velocity: &Velocity) -> [Polynomial; 6] {
    STRAIN_PAIRS.map(|(i, j)| {
        let first = derivative(&velocity[j], i, slab.depth(), slab.wavenumber());
        if i == j {
            first
        } else {
            add(
                first,
                derivative(&velocity[i], j, slab.depth(), slab.wavenumber()),
            )
        }
    })
}

struct Boundary {
    powers: Vec<Spectrum>,
    tails: Vec<Q>,
    root_two: I,
}

impl Boundary {
    fn new(primitives: &Primitives, degree: usize) -> Self {
        let mut powers = vec![Spectrum::one()];
        let mut tails = vec![Q::ZERO];
        for n in 1..=degree {
            let exponent = BigInt::from(n);
            powers.push(
                primitives.centers[n - 1]
                    .clone()
                    .scaled(&Q::from_integer(exponent.clone())),
            );
            tails.push(primitives.tail_through(n - 1) * exponent);
        }
        Self {
            powers,
            tails,
            root_two: I::integer(2).sqrt_nonnegative(),
        }
    }

    fn tested(&self, field: &Polynomial, waves: &[Wave]) -> Vec<I> {
        let terms: Vec<_> = nonzero(field).collect();
        let radius: Q = terms
            .iter()
            .map(|&(n, c)| c.sup_upper() * &self.tails[n])
            .sum();
        let radius = radius * self.root_two.upper();
        let error = I::bounds(&-&radius, &radius);
        waves
            .iter()
            .flat_map(|&wave| {
                let mut result = [ExactMean::default(), ExactMean::default()];
                for &(n, c) in &terms {
                    for (out, coefficient) in result
                        .iter_mut()
                        .zip(c.product_phases(&self.powers[n], wave))
                    {
                        out.add_scaled(&coefficient, &Q::ONE);
                    }
                }
                result.map(|center| I::embed(center.parts(), &self.root_two).add(&error))
            })
            .collect()
    }
}

struct ShapeDerivative {
    momentum: Rows,
    kinematic: Rows,
}

impl ShapeDerivative {
    fn new(
        slab: &Slab,
        problem: &Problem,
        stage: &ExactState,
        velocity: &Velocity,
        acceleration: &[Q],
        basis: &[Velocity],
        boundary: &Boundary,
    ) -> io::Result<Self> {
        let acceleration = velocity_profiles(slab, acceleration)?;
        let density = slab.mass_per_area() / slab.depth();
        let viscosity = slab.viscosity_depth() / slab.depth();
        let convection = advect(velocity, velocity, slab.depth(), slab.wavenumber());
        let mass_and_advection: Velocity = from_fn(|i| {
            add(
                scale(&acceleration[i], &density),
                scale(&convection[i], &(&density * &problem.duration)),
            )
        });
        let strain_fields = strain(slab, velocity);
        let weighted_strain: [Polynomial; 6] = from_fn(|i| {
            let (a, b) = STRAIN_PAIRS[i];
            let weight = BigInt::from(if a == b { 2 } else { 1 });
            scale(
                &strain_fields[i],
                &(&viscosity * &problem.duration * weight),
            )
        });
        let pressure: Vec<_> = stage
            .height
            .as_chunks::<2>()
            .0
            .iter()
            .zip(problem.restoring.as_chunks::<2>().0)
            .map(|(h, c)| from_fn(|i| &h[i] * &c[i]))
            .collect();
        let pressure = Spectrum::from_wave_phases(&problem.waves, &pressure);
        let pressure_gradient: [_; 2] = from_fn(|i| {
            vec![
                pressure
                    .clone()
                    .derivative(i, slab.wavenumber())
                    .scaled(&problem.duration),
            ]
        });

        // Column shape derivatives insert the fixed-coordinate density at the
        // top. Integrating the weak normal trace by parts gives grad(C h)·v_h.
        let momentum = basis
            .iter()
            .map(|trial| {
                let mut form = Polynomial::new();
                for (a, b) in trial.iter().zip(&mass_and_advection) {
                    add_product(&mut form, a, b);
                }
                for (a, b) in strain(slab, trial).iter().zip(&weighted_strain) {
                    add_product(&mut form, a, b);
                }
                for (a, b) in trial.iter().zip(&pressure_gradient) {
                    add_product(&mut form, a, b);
                }
                boundary.tested(&form, &problem.waves)
            })
            .collect();

        if boundary.tails[..=slab.degree].iter().any(|q| *q != Q::ZERO) {
            return Err(invalid(
                "moving trace derivative requires exact trial surface powers",
            ));
        }
        let surface: [_; 2] = from_fn(|i| evaluate_profile(&velocity[i], &boundary.powers));
        let negative_dt = -&problem.duration;
        let kinematic = problem
            .waves
            .iter()
            .flat_map(|&wave| {
                [[Q::ONE, Q::ZERO], [Q::ZERO, Q::ONE]]
                    .map(|phase| Spectrum::from_wave_phases(&[wave], &[phase]))
            })
            .map(|test| {
                let projected: Spectrum = surface
                    .iter()
                    .enumerate()
                    .map(|(i, u)| test.clone().derivative(i, slab.wavenumber()).product(u))
                    .sum();
                boundary.tested(&vec![projected.scaled(&negative_dt)], &problem.waves)
            })
            .collect();
        Ok(Self {
            momentum,
            kinematic,
        })
    }
}

pub(super) fn assemble(
    slab: &Slab,
    problem: &Problem,
    audited: &AuditedStages,
    inverse: &[[Q; 2]; 2],
    acceleration: &[Vec<Q>; 2],
) -> io::Result<Rows> {
    assemble_columns(
        slab,
        problem,
        &audited.states,
        inverse,
        Charts::Moving {
            forms: &audited.forms,
            acceleration,
        },
    )
}

pub(super) fn assemble_frozen(
    slab: &Slab,
    problem: &Problem,
    audited: &AuditedFrozenStages<'_>,
    inverse: &[[Q; 2]; 2],
) -> io::Result<Rows> {
    assemble_columns(
        slab,
        problem,
        &audited.states,
        inverse,
        Charts::Frozen(&audited.forms),
    )
}

enum Charts<'a> {
    Moving {
        forms: &'a [StageForms; 2],
        acceleration: &'a [Vec<Q>; 2],
    },
    Frozen(&'a StageForms),
}

fn assemble_columns(
    slab: &Slab,
    problem: &Problem,
    stages: &[ExactState; 2],
    inverse: &[[Q; 2]; 2],
    charts: Charts<'_>,
) -> io::Result<Rows> {
    let nv = slab.row_waves().count();
    let nh = problem.restoring.len();
    let width = nv + nh;
    let basis = (0..nv)
        .map(|i| {
            let mut unit = vec![Q::ZERO; nv];
            unit[i] = Q::ONE;
            velocity_profiles(slab, &unit)
        })
        .collect::<io::Result<Vec<_>>>()?;
    let factors = inverse.each_ref().map(|row| row.each_ref().map(I::exact));
    let dt = I::exact(&problem.duration);
    let negative_dt = I::default().subtract(&dt);
    let c: Vec<_> = problem.restoring.iter().map(I::exact).collect();
    let mut jacobian = vec![vec![I::default(); 2 * width]; 2 * width];
    for j in 0..2 {
        let (forms, acceleration) = match &charts {
            Charts::Moving {
                forms,
                acceleration,
            } => (&forms[j], Some(&acceleration[j])),
            Charts::Frozen(forms) => (*forms, None),
        };
        let StageForms {
            mass,
            strain,
            trace,
            primitives,
        } = forms;
        let velocity = velocity_profiles(slab, &stages[j].velocity)?;
        let weak = WeakRows::borrowing_primitives(slab, &primitives.centers);
        let convection_columns: Rows = basis
            .iter()
            .map(|trial| {
                let first = advect(trial, &velocity, slab.depth(), slab.wavenumber());
                let second = advect(&velocity, trial, slab.depth(), slab.wavenumber());
                let tangent = from_fn(|i| add(first[i].clone(), second[i].clone()));
                weak.enclosed_projection(&tangent, primitives.tail_through(3 * slab.degree))
            })
            .collect();
        let shape = acceleration
            .map(|acceleration| {
                let boundary = Boundary::new(primitives, 3 * slab.degree);
                ShapeDerivative::new(
                    slab,
                    problem,
                    &stages[j],
                    &velocity,
                    acceleration,
                    &basis,
                    &boundary,
                )
            })
            .transpose()?;
        let rows = &mut jacobian[j * width..(j + 1) * width];
        for (i, row) in rows[..nv].iter_mut().enumerate() {
            for (k, block) in row.chunks_exact_mut(width).enumerate() {
                for (l, cell) in block[..nv].iter_mut().enumerate() {
                    *cell = factors[j][k].multiply(&mass[i][l]);
                    if k == j {
                        *cell =
                            cell.add(&dt.multiply(&strain[i][l].add(&convection_columns[l][i])));
                    }
                }
                if k == j {
                    for (l, cell) in block[nv..].iter_mut().enumerate() {
                        *cell = dt.multiply(&c[l].multiply(&trace[l][i]));
                        if let Some(shape) = &shape {
                            *cell = cell.add(&shape.momentum[i][l]);
                        }
                    }
                }
            }
        }
        for (i, row) in rows[nv..].iter_mut().enumerate() {
            for (k, block) in row.chunks_exact_mut(width).enumerate() {
                block[nv + i] = factors[j][k].clone();
                if k == j {
                    for (cell, entry) in block[..nv].iter_mut().zip(&trace[i]) {
                        *cell = negative_dt.multiply(entry);
                    }
                    if let Some(shape) = &shape {
                        for (cell, entry) in block[nv..].iter_mut().zip(&shape.kinematic[i]) {
                            *cell = cell.add(entry);
                        }
                    }
                }
            }
        }
    }
    Ok(jacobian)
}
