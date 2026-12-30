//! Plane-averaged periodic magnetic helicity.

use num_bigint::{BigInt, BigUint};

use super::{MAX_GRID_EXTENT, MAX_GRID_SITES};
use crate::{
    Axis3,
    binary64::{self, ExactWordSum},
};

mod kernel;
#[cfg(test)]
mod tests;

/// Failure to evaluate a projected helicity.
#[derive(Clone, Copy, Debug, PartialEq, Eq, thiserror::Error)]
#[non_exhaustive]
pub enum AxialError {
    /// Zero, overflowing or excessive grid size.
    #[error("invalid axial helicity extents {0:?}")]
    Extents([usize; 3]),
    /// One flux triple is required per site.
    #[error("expected {expected} face flux triples, received {actual}")]
    Shape {
        /// Site count.
        expected: usize,
        /// Input length.
        actual: usize,
    },
    /// Nonfinite entry, including in a discarded channel.
    #[error("nonfinite flux at site {site}, component {component}")]
    NonFinite {
        /// X-fastest index.
        site: usize,
        /// Component in x/y/z order.
        component: usize,
    },
    /// The result overflows binary64.
    #[error("projected magnetic helicity exceeds the binary64 range")]
    Overflow,
}

/// Kuhn Whitney helicity in Wb² of a plane-averaged transverse fluctuation.
///
/// Supply face integrals in Wb at the three lower faces of each cell in
/// x-fastest Hall-CT order. On a uniform periodic grid, average each transverse
/// component over the planes normal to `axis`, subtract its global mean and
/// set the axial component to zero. This solenoidal projection retains only
/// nonconstant modes parallel to the axis. It discards oblique structure.
/// It makes no divergence or helicity claim about the unprojected field.
///
/// Each component of `extents` is bounded by [`super::MAX_GRID_EXTENT`] and
/// the product by [`super::MAX_GRID_SITES`]. Two passes use a constant number
/// of integer accumulators. Only the final result rounds, to nearest even.
pub fn axial_helicity(
    extents: [usize; 3],
    flux: &[[f64; 3]],
    axis: Axis3,
) -> Result<f64, AxialError> {
    if extents.iter().any(|&n| !(1..=MAX_GRID_EXTENT).contains(&n)) {
        return Err(AxialError::Extents(extents));
    }
    let sites = extents
        .into_iter()
        .try_fold(1usize, usize::checked_mul)
        .filter(|&n| n <= MAX_GRID_SITES)
        .ok_or(AxialError::Extents(extents))?;
    if flux.len() != sites {
        return Err(AxialError::Shape {
            expected: sites,
            actual: flux.len(),
        });
    }
    // Cyclic permutations preserve the orientation of the six tetrahedra.
    let z = axis.index();
    let (x, y) = ((z + 1) % 3, (z + 2) % 3);
    let mut total_x = ExactWordSum::new();
    let mut total_y = ExactWordSum::new();
    for (site, row) in flux.iter().enumerate() {
        if let Some(component) = row.iter().position(|v| !v.is_finite()) {
            return Err(AxialError::NonFinite { site, component });
        }
        total_x.add(row[x]);
        total_y.add(row[y]);
    }
    let (tx, ty) = (total_x.into_bigint(), total_y.into_bigint());
    let layers = extents[z];
    let count = BigInt::from(layers);
    let stride = extents[..z].iter().product::<usize>();
    let mut ax = BigInt::default();
    let mut ay = BigInt::default();
    let mut sum = BigInt::default();
    for layer in 0..layers {
        let mut plane_x = ExactWordSum::new();
        let mut plane_y = ExactWordSum::new();
        for block in flux.chunks_exact(layers * stride) {
            for row in &block[layer * stride..(layer + 1) * stride] {
                plane_x.add(row[x]);
                plane_y.add(row[y]);
            }
        }
        // Plane fluctuations and the integrated potential have common
        // unit 2^-1074 / sites. The guide cancels without rounding a mean.
        let fx = kernel::fluctuation(&count, &plane_x.into_bigint(), &tx);
        let fy = kernel::fluctuation(&count, &plane_y.into_bigint(), &ty);
        (ax, ay, sum) = kernel::accumulate(&ax, &ay, &sum, &fx, &fy);
    }
    debug_assert_eq!((ax, ay), (BigInt::default(), BigInt::default()));
    // Each layer has sites/layers identical cubes. One site factor cancels.
    let denominator = BigUint::from(sites) * layers;
    let value = binary64::nearest(sum, &denominator, -2148);
    if value.is_finite() {
        Ok(value)
    } else {
        Err(AxialError::Overflow)
    }
}

impl kernel::Ring for BigInt {
    fn plus(&self, rhs: &Self) -> Self {
        self + rhs
    }
    fn minus(&self, rhs: &Self) -> Self {
        self - rhs
    }
    fn times(&self, rhs: &Self) -> Self {
        self * rhs
    }
}
