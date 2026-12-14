//! Cartesian mass and strain forms on a frozen water column.

use super::super::{
    Matrix,
    assembly::{Geometry, Slab},
    invalid, wet_descriptor,
};
use super::{I, row_audit::Rows};
use crate::moving_graph_kinematics::{
    graph_depth_powers,
    spectrum::{ExactMean, Spectrum, Wave},
};
use navier::free_surface::response::WAVES;
use num_bigint::BigInt;
use num_rational::BigRational as Q;
use std::{array::from_fn, io};

#[cfg(test)]
#[path = "forms_tests.rs"]
mod tests;

type Phases = [Vec<Q>; 2];
type Profile = [Phases; 3];

pub(super) fn coefficient_cap(phases: &Phases) -> Q {
    phases
        .iter()
        .flatten()
        .map(|value| value.clone().max(-value))
        .sum()
}

pub(in crate::reciprocal_graph) struct Forms {
    pub(in crate::reciprocal_graph) mass: Matrix<ExactMean>,
    pub(in crate::reciprocal_graph) viscosity: Matrix<ExactMean>,
}

pub(super) struct Column {
    pub(super) angle: usize,
    pub(super) velocity: Profile,
    pub(super) strain: [Phases; 6],
}

impl Column {
    fn new(angle: usize, velocity: Profile, wave: Wave, depth: &Q, k0: &Q) -> Self {
        let k = wave.map(|n| k0 * BigInt::from(n));
        // Cartesian derivatives hold the physical depth fixed.
        let gradient: [Profile; 3] = from_fn(|axis| {
            velocity.each_ref().map(|[cosine, sine]| {
                if axis == 2 {
                    [cosine, sine].map(|phase| {
                        phase
                            .iter()
                            .enumerate()
                            .skip(1)
                            .map(|(power, c)| c * BigInt::from(power) / depth)
                            .collect()
                    })
                } else {
                    [
                        sine.iter().map(|c| c * &k[axis]).collect(),
                        cosine.iter().map(|c| -c * &k[axis]).collect(),
                    ]
                }
            })
        });
        let strain = STRAIN_PAIRS.map(|(i, j)| {
            let first = &gradient[i as usize][j as usize];
            if i == j {
                return first.clone();
            }
            let second = &gradient[j as usize][i as usize];
            from_fn(|phase| {
                let mut sum = first[phase].clone();
                sum.resize(sum.len().max(second[phase].len()), Q::ZERO);
                for (out, value) in sum.iter_mut().zip(&second[phase]) {
                    *out += value;
                }
                sum
            })
        });
        Self {
            angle,
            velocity,
            strain,
        }
    }
}

const STRAIN_PAIRS: [(u32, u32); 6] = [(0, 0), (1, 1), (2, 2), (0, 1), (0, 2), (1, 2)];

struct Moments {
    by_angle: Matrix<Vec<ExactMean>>,
}

impl Moments {
    fn new(waves: &[Wave], primitives: &[Spectrum]) -> Self {
        let angle: Vec<_> = waves
            .iter()
            .flat_map(|wave| {
                [[Q::ONE, Q::ZERO], [Q::ZERO, Q::ONE]]
                    .map(|phases| Spectrum::from_wave_phases(&[*wave], &[phases]))
            })
            .collect();
        // Project the product of two real phases and each integrated depth
        // power onto DC only. Keep all signed harmonics in the depth powers.
        let mut by_angle = vec![vec![Vec::new(); angle.len()]; angle.len()];
        for (i, left) in angle.iter().enumerate() {
            for (j, right) in angle[..=i].iter().enumerate() {
                let product = left.product(right);
                let values: Vec<_> = primitives
                    .iter()
                    .map(|primitive| product.mean_product(primitive))
                    .collect();
                by_angle[j][i] = values.clone();
                by_angle[i][j] = values;
            }
        }
        Self { by_angle }
    }

    fn add_product(
        &self,
        out: &mut ExactMean,
        (left_angle, left): (usize, &Phases),
        (right_angle, right): (usize, &Phases),
        weight: &Q,
    ) {
        for (p, left) in left.iter().enumerate() {
            for (q, right) in right.iter().enumerate() {
                let moments = &self.by_angle[left_angle + p][right_angle + q];
                for (i, a) in left.iter().enumerate().filter(|(_, a)| **a != Q::ZERO) {
                    let a = a * weight;
                    for (j, b) in right.iter().enumerate().filter(|(_, b)| **b != Q::ZERO) {
                        out.add_scaled(&moments[i + j], &(&a * b));
                    }
                }
            }
        }
    }
}

/// Assemble over the graph with the same Cartesian trial polynomials as the
/// reciprocal trace. Values are per unit projected area and contain rho or mu.
pub(in crate::reciprocal_graph) fn assemble(
    slab: &Slab,
    geometry: &Geometry<'_>,
) -> io::Result<Forms> {
    if geometry.waves() != WAVES || !matches!(slab.degree, 3 | 5) {
        return Err(invalid(
            "wet volume requires a B4 frozen graph and trial order",
        ));
    }
    let powers = super::column_primitives(2 * slab.degree)?;
    let max_power = *powers.last().expect("constant moment") as usize;
    let primitives: Vec<_> = graph_depth_powers(geometry.relative_height(), max_power)
        .into_iter()
        .skip(1)
        .zip(powers)
        .map(|(depth, power)| depth.scaled(&Q::new(1.into(), power.into())))
        .collect();
    let moments = Moments::new(slab.velocity_waves(), &primitives);
    Ok(assemble_rows(
        &columns(slab),
        &moments,
        &slab.mass_per_area(),
        &strain_weights(slab),
    ))
}

pub(super) fn columns(slab: &Slab) -> Vec<Column> {
    let waves = slab.velocity_waves();
    slab.row_waves()
        .enumerate()
        .map(|(i, wave)| {
            let mode = waves
                .iter()
                .position(|&k| k == wave)
                .expect("slab row wave");
            Column::new(
                2 * mode,
                slab.profile(i),
                wave,
                slab.depth(),
                slab.wavenumber(),
            )
        })
        .collect()
}

pub(super) fn strain_weights(slab: &Slab) -> [Q; 6] {
    let scale = slab.viscosity_depth();
    // Diagonal slots store D_ii. Off-diagonal slots store 2 D_ij.
    STRAIN_PAIRS.map(|(i, j)| &scale * BigInt::from(wet_descriptor::strain_weight(i, j)))
}

fn assemble_rows(
    columns: &[Column],
    moments: &Moments,
    mass_scale: &Q,
    strain_weights: &[Q; 6],
) -> Forms {
    let n = columns.len();
    let mut mass = vec![vec![ExactMean::default(); n]; n];
    let mut viscosity = mass.clone();
    for (i, left) in columns.iter().enumerate() {
        for (j, right) in columns[..=i].iter().enumerate() {
            let mut m = ExactMean::default();
            for (u, v) in left.velocity.iter().zip(&right.velocity) {
                moments.add_product(&mut m, (left.angle, u), (right.angle, v), mass_scale);
            }
            let mut k = ExactMean::default();
            for ((u, v), weight) in left.strain.iter().zip(&right.strain).zip(strain_weights) {
                moments.add_product(&mut k, (left.angle, u), (right.angle, v), weight);
            }
            mass[j][i] = m.clone();
            mass[i][j] = m;
            viscosity[j][i] = k.clone();
            viscosity[i][j] = k;
        }
    }
    Forms { mass, viscosity }
}

/// Enclose the same Cartesian forms given column primitives and a uniform
/// pointwise error bound on each supplied primitive.
pub(super) fn enclose(slab: &Slab, primitives: &[Spectrum], tail: &Q) -> [Rows; 2] {
    let cols = columns(slab);
    let mass_scale = slab.mass_per_area();
    let weights = strain_weights(slab);
    let moments = Moments::new(slab.velocity_waves(), primitives);
    let Forms { mass, viscosity } = assemble_rows(&cols, &moments, &mass_scale, &weights);
    let caps: Vec<_> = cols
        .iter()
        .map(|col| {
            (
                col.velocity.each_ref().map(coefficient_cap),
                col.strain.each_ref().map(coefficient_cap),
            )
        })
        .collect();
    let root_two = I::integer(2).sqrt_nonnegative();
    let enclose = |center: &ExactMean, cap: Q| {
        // Each normalized phase has unit L2 norm, hence the mean of the
        // absolute product of any two phases is at most one.
        let radius = tail * cap;
        I::embed(center.parts(), &root_two).add(&I::bounds(&-&radius, &radius))
    };
    let mut enclosed_mass = vec![vec![I::default(); cols.len()]; cols.len()];
    let mut enclosed_viscosity = enclosed_mass.clone();
    for (i, (velocity, strain)) in caps.iter().enumerate() {
        for (j, (other_velocity, other_strain)) in caps[..=i].iter().enumerate() {
            let m_cap: Q = velocity
                .iter()
                .zip(other_velocity)
                .map(|(u, v)| u * v)
                .sum();
            let k_cap: Q = strain
                .iter()
                .zip(other_strain)
                .zip(&weights)
                .map(|((u, v), weight)| u * v * weight)
                .sum();
            let m = enclose(&mass[i][j], &mass_scale * m_cap);
            let k = enclose(&viscosity[i][j], k_cap);
            enclosed_mass[i][j] = m.clone();
            enclosed_mass[j][i] = m;
            enclosed_viscosity[i][j] = k.clone();
            enclosed_viscosity[j][i] = k;
        }
    }
    [enclosed_mass, enclosed_viscosity]
}
