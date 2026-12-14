//! Geometric kinetic work of a frozen terminal velocity on two B4 charts.

use super::{
    super::{
        assembly::{Geometry, Slab},
        certificate::ExactState,
        chart_moment::radau_excess,
        invalid,
    },
    I,
    kinetic_surface::velocity_profiles,
};
use crate::moving_graph_kinematics::spectrum::{Spectrum, Wave};
use navier::free_surface::response::WAVES;
use num_bigint::BigInt;
use num_rational::BigRational as Q;
use std::{collections::BTreeSet, io};

#[path = "sweep/cubature.rs"]
mod cubature;
#[path = "sweep/rounding.rs"]
pub(super) mod rounding;
#[cfg(test)]
#[path = "sweep/tests.rs"]
mod tests;

use cubature::{Grid, RealSeries};
use rounding::Rounded;

const MAX_HEIGHT_PAIRS: usize = 75;
const MAX_HEIGHT_WAVE: [u32; 2] = [7, 14];
const MAX_VELOCITY_DEGREE: usize = 5;
const MAX_KINETIC_DEGREE: usize = 2 * MAX_VELOCITY_DEGREE;

pub(super) struct Sweep {
    pub(super) swept: I,
    pub(super) radau: I,
    pub(super) excess: I,
    pub(super) signed_volume: I,
    pub(super) path_depth_lower: Q,
    pub(super) grid: [usize; 2],
}

pub(super) fn measure(
    slab: &Slab,
    original: &Geometry<'_>,
    waves: &[Wave],
    endpoint: &ExactState,
) -> io::Result<Sweep> {
    let depth = slab.depth();
    if original.waves() != WAVES
        || *depth <= Q::ZERO
        || !matches!(slab.degree, 3 | 5)
        || waves.len() > MAX_HEIGHT_PAIRS
        || !waves.starts_with(original.waves())
        || endpoint.height.len() != 2 * waves.len()
        || waves.iter().copied().collect::<BTreeSet<_>>().len() != waves.len()
        || waves.iter().any(|&wave| {
            wave <= [0, 0]
                || wave
                    .into_iter()
                    .zip(MAX_HEIGHT_WAVE)
                    .any(|(index, max)| index.unsigned_abs() > max)
        })
    {
        return Err(invalid("invalid B4 swept chart or endpoint dimensions"));
    }
    let phases: Vec<_> = endpoint.height.as_chunks::<2>().0.to_vec();
    let next = Spectrum::from_wave_phases(waves, &phases).scaled(&depth.recip());
    let velocity = velocity_profiles(slab, &endpoint.velocity)?;
    integrate(
        original.relative_height(),
        &next,
        &velocity,
        depth,
        &slab.mass_per_area(),
    )
}

fn integrate(
    old: &Spectrum,
    next: &Spectrum,
    velocity: &[Vec<Spectrum>; 3],
    depth: &Q,
    mass_per_area: &Q,
) -> io::Result<Sweep> {
    if *depth <= Q::ZERO || *mass_per_area <= Q::ZERO || old.has_dc() || next.has_dc() {
        return Err(invalid(
            "swept path requires positive physical scales and zero-mean charts",
        ));
    }
    // A convex combination of the two endpoint heights has the same DC
    // component and inherits their least pointwise depth lower bound.
    let path_depth_lower = depth * (Q::ONE - old.sup_upper().max(next.sup_upper()));
    if path_depth_lower <= Q::ZERO {
        return Err(invalid("swept path has no certified positive water depth"));
    }
    let degrees = velocity.each_ref().map(Vec::len);
    if degrees[0] == 0
        || degrees[0] > MAX_VELOCITY_DEGREE + 1
        || degrees[0] != degrees[1]
        || degrees[0] != degrees[2]
    {
        return Err(invalid(
            "swept velocity exceeds the polynomial degree bound",
        ));
    }

    let kinetic_degree = 2 * (degrees[0] - 1);
    let width = |wave: Wave| wave.map(|index| index.unsigned_abs() as usize);
    let maximum = |a: [usize; 2], b: [usize; 2]| [a[0].max(b[0]), a[1].max(b[1])];
    let height_width = old
        .waves()
        .chain(next.waves())
        .map(width)
        .fold([0; 2], maximum);
    let velocity_width = velocity
        .iter()
        .flatten()
        .flat_map(Spectrum::waves)
        .map(width)
        .fold([0; 2], maximum);
    // Every term has two velocity factors and at most kinetic_degree + 1
    // height factors, including the signed displacement outside the density.
    let harmonic = std::array::from_fn(|axis| {
        2 * velocity_width[axis] + (kinetic_degree + 1) * height_width[axis]
    });
    let grid = Grid::new(harmonic)?;

    let displacement = next.clone().subtract(old.clone());
    let root_two = I::integer(2).sqrt_nonnegative();
    let old = RealSeries::new(old, &root_two)?;
    let displacement = RealSeries::new(&displacement, &root_two)?;
    let density = kinetic_polynomial(velocity, kinetic_degree)
        .iter()
        .map(|coefficient| RealSeries::new(coefficient, &root_two))
        .collect::<io::Result<Vec<_>>>()?;
    let moments = (0..=kinetic_degree)
        .map(|degree| {
            let swept = Q::new(1.into(), (degree + 1).into());
            let (n, d) = radau_excess(degree as u32)
                .ok_or_else(|| invalid("missing Radau moment for swept kinetic work"))?;
            let excess = Q::new(n.into(), d.into());
            Ok([Rounded::rational(&swept)?, Rounded::rational(&excess)?])
        })
        .collect::<io::Result<Vec<_>>>()?;
    let [swept, excess] = grid.mean(|index| {
        let base = Rounded::ONE.add(old.sample(index));
        let change = displacement.sample(index);
        time_integrals(&density, &moments, index, base, change)
    });
    let scale = I::exact(&(mass_per_area / BigInt::from(2)));
    let swept = scale.multiply(&swept.fixed()?);
    let excess = scale.multiply(&excess.fixed()?);
    Ok(Sweep {
        radau: swept.add(&excess),
        swept,
        excess,
        signed_volume: I::default(),
        path_depth_lower,
        grid: grid.counts(),
    })
}

fn kinetic_polynomial(velocity: &[Vec<Spectrum>; 3], degree: usize) -> Vec<Spectrum> {
    let mut density = vec![Spectrum::default(); degree + 1];
    let two = Q::from_integer(2.into());
    for component in velocity {
        for (i, left) in component.iter().enumerate() {
            for (j, right) in component.iter().enumerate().skip(i) {
                let product = left.product(right);
                density[i + j].add(if i == j {
                    product
                } else {
                    product.scaled(&two)
                });
            }
        }
    }
    density
}

fn time_integrals(
    density: &[RealSeries],
    moments: &[[Rounded; 2]],
    node: cubature::Node<'_>,
    base: Rounded,
    change: Rounded,
) -> [Rounded; 2] {
    // Horner arithmetic in (base + t) extracts the derivatives divided by k!
    // of the kinetic polynomial. Substitute t = change * s afterwards.
    let mut taylor = [Rounded::ZERO; MAX_KINETIC_DEGREE + 1];
    for (entered, coefficient) in density.iter().rev().enumerate() {
        for k in (1..=entered).rev() {
            taylor[k] = taylor[k].multiply(base).add(taylor[k - 1]);
        }
        taylor[0] = taylor[0].multiply(base).add(coefficient.sample(node));
    }
    let mut work = [Rounded::ZERO; 2];
    for (&coefficient, weights) in taylor.iter().zip(moments).rev() {
        for (sum, &weight) in work.iter_mut().zip(weights) {
            *sum = sum.multiply(change).add(coefficient.multiply(weight));
        }
    }
    // Signed displacement dη = H * change. The physical H*rho/2 factor is
    // applied to the means. Normalizing the cell time has already absorbed dt.
    work.map(|mean| mean.multiply(change))
}
