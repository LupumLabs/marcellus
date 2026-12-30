//! Exact periodic reconstruction for the full three-dimensional field.

use std::array;

use num_bigint::{BigInt, BigUint};

use super::{MAX_GRID_EXTENT, MAX_GRID_SITES};
use crate::{
    Axis3,
    binary64::{self, ExactWordSum},
};

mod kernel;
#[cfg(test)]
mod tests;

use kernel::{Edges, advance, curl, pair};

/// Helicity of the reconstructed solenoidal fluctuation.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct PeriodicHelicity {
    whitney: f64,
    max_correction: f64,
}

impl PeriodicHelicity {
    /// Kuhn Whitney helicity in Wb², rounded once to nearest, ties to even.
    pub const fn whitney(&self) -> f64 {
        self.whitney
    }

    /// Least binary64 upper bound in Wb on the largest absolute face change.
    pub const fn max_correction(&self) -> f64 {
        self.max_correction
    }
}

/// Refusal to measure a periodic magnetic field.
#[derive(Debug, Clone, Copy, PartialEq, thiserror::Error)]
#[non_exhaustive]
pub enum HelicityError {
    /// One or more dimensions or their product are outside the periodic grid bounds.
    #[error("invalid periodic helicity extents {0:?}")]
    Extents([usize; 3]),
    /// The flux array length differs from the site count.
    #[error("expected {expected} flux triples, received {actual}")]
    Shape {
        /// Grid sites.
        expected: usize,
        /// Supplied rows.
        actual: usize,
    },
    /// The correction limit must be finite and nonnegative.
    #[error("invalid absolute flux correction limit")]
    Limit,
    /// An input face contains NaN or infinity.
    #[error("nonfinite flux at site {site}, axis {axis:?}")]
    NonFinite {
        /// X-fastest site index.
        site: usize,
        /// Normal axis.
        axis: Axis3,
    },
    /// Could not reserve the table of line starts.
    #[error("cannot allocate periodic potential offsets")]
    Allocation,
    /// The field needs a larger correction than requested.
    #[error("flux correction {required} Wb at site {site}, axis {axis:?} exceeds {limit} Wb")]
    Correction {
        /// X-fastest site index of a largest discrepancy.
        site: usize,
        /// Normal axis.
        axis: Axis3,
        /// Least upper binary64 bound in Wb, possibly infinity.
        required: f64,
        /// Caller ceiling in Wb.
        limit: f64,
    },
    /// The magnetic helicity overflows binary64.
    #[error("periodic magnetic helicity exceeds binary64")]
    Overflow,
}

/// Measure the full periodic Kuhn Whitney helicity from CT face flux in Wb.
///
/// Supply one xyz triple of lower-face integrals per cell, x fastest. The
/// uniform guide (componentwise global mean) is removed exactly. A periodic
/// edge potential is reconstructed by line integration. Its curl is compared
/// with every centered face. A zero `limit` requires exact equality. With a
/// positive limit the helicity belongs to the reconstructed field. The bound
/// is on individual flux changes in Wb, with no implied helicity error bound.
///
/// Integration starts at the coordinate origin along the longest axis (ties
/// in xyz order), followed by its cyclic successors. For inconsistent flux
/// the correction can depend on that choice. The scan takes linear work and
/// stores one offset triple per line. Grid bounds are [`super::MAX_GRID_EXTENT`]
/// and [`super::MAX_GRID_SITES`].
pub fn periodic_helicity(
    extents: [usize; 3],
    flux: &[[f64; 3]],
    limit: f64,
) -> Result<PeriodicHelicity, HelicityError> {
    if !limit.is_finite() || limit < 0.0 {
        return Err(HelicityError::Limit);
    }
    let field = Field::new(extents, flux)?;
    let starts = field.starts()?;
    let mut sum = BigInt::default();
    let mut peak = Peak::default();
    for z in 0..field.shape[2] {
        for y in 0..field.shape[1] {
            field.integrate(&starts, y, z, &mut sum, &mut peak);
        }
    }
    let n = BigUint::from(flux.len());
    let exact = peak.magnitude << field.shift;
    let rounded = binary64::nearest(BigInt::from(exact.clone()), &n, -1074);
    let max_correction = if rounded.is_finite() && binary64::units(rounded).magnitude() * &n < exact
    {
        rounded.next_up()
    } else {
        rounded
    };
    if max_correction > limit {
        return Err(HelicityError::Correction {
            site: peak.site,
            axis: AXES[peak.axis],
            required: max_correction,
            limit,
        });
    }
    let whitney = binary64::nearest(sum, &(&n * &n * 72u8), 2 * (i64::from(field.shift) - 1074));
    if !whitney.is_finite() {
        return Err(HelicityError::Overflow);
    }
    Ok(PeriodicHelicity {
        whitney,
        max_correction,
    })
}

const AXES: [Axis3; 3] = [Axis3::X, Axis3::Y, Axis3::Z];

#[derive(Default)]
struct Peak {
    magnitude: BigUint,
    site: usize,
    axis: usize,
}

struct Field<'a> {
    flux: &'a [[f64; 3]],
    axes: [usize; 3],
    shape: [usize; 3],
    strides: [usize; 3],
    total: [BigInt; 3],
    shift: u32,
}

impl<'a> Field<'a> {
    fn new(extents: [usize; 3], flux: &'a [[f64; 3]]) -> Result<Self, HelicityError> {
        if extents.iter().any(|n| !(1..=MAX_GRID_EXTENT).contains(n)) {
            return Err(HelicityError::Extents(extents));
        }
        let sites = extents
            .into_iter()
            .try_fold(1usize, usize::checked_mul)
            .filter(|&n| n <= MAX_GRID_SITES)
            .ok_or(HelicityError::Extents(extents))?;
        if flux.len() != sites {
            return Err(HelicityError::Shape {
                expected: sites,
                actual: flux.len(),
            });
        }
        let mut sums = [const { ExactWordSum::new() }; 3];
        let mut shift = u32::MAX;
        for (site, row) in flux.iter().enumerate() {
            for (i, &value) in row.iter().enumerate() {
                if !value.is_finite() {
                    return Err(HelicityError::NonFinite {
                        site,
                        axis: AXES[i],
                    });
                }
                sums[i].add(value);
                let (m, s) = binary64::split(value);
                if m != 0 {
                    shift = shift.min(s + m.trailing_zeros());
                }
            }
        }
        if shift == u32::MAX {
            shift = 0;
        }
        let first = if extents[0] >= extents[1].max(extents[2]) {
            0
        } else if extents[1] >= extents[2] {
            1
        } else {
            2
        };
        let axes = [first, (first + 1) % 3, (first + 2) % 3];
        let strides = [1, extents[0], extents[0] * extents[1]];
        Ok(Self {
            flux,
            axes,
            shift,
            shape: axes.map(|i| extents[i]),
            strides: axes.map(|i| strides[i]),
            total: sums.map(|s| s.into_bigint() >> shift),
        })
    }

    fn index(&self, x: usize, y: usize, z: usize) -> usize {
        x * self.strides[0] + y * self.strides[1] + z * self.strides[2]
    }

    // All flux numerators share unit 2^(shift - 1074) / sites.
    fn centered(&self, site: usize, i: usize) -> BigInt {
        let axis = self.axes[i];
        let (m, s) = binary64::split(self.flux[site][axis]);
        let value = if m == 0 {
            BigInt::default()
        } else if s >= self.shift {
            BigInt::from(m) << (s - self.shift)
        } else {
            BigInt::from(m >> (self.shift - s))
        };
        value * self.flux.len() - &self.total[axis]
    }

    // Gauge cuts carry the two periodic closure terms. Store Ax at the last
    // x-edge, Ay and Az at x = 0. Ax vanishes everywhere else.
    fn starts(&self) -> Result<Vec<[BigInt; 3]>, HelicityError> {
        let [nx, ny, nz] = self.shape;
        let mut lines = Vec::new();
        lines
            .try_reserve_exact(ny * nz)
            .map_err(|_| HelicityError::Allocation)?;
        let mut x_base = BigInt::default();
        let mut y_end = BigInt::default();
        for z in 0..nz {
            let mut ax = x_base.clone();
            let mut az = BigInt::default();
            for y in 0..ny {
                let ay = if y + 1 == ny {
                    y_end.clone()
                } else {
                    BigInt::default()
                };
                lines.push([ax.clone(), ay, az.clone()]);
                az += self.centered(self.index(0, y, z), 0);
                for x in 0..nx {
                    let site = self.index(x, y, z);
                    ax -= self.centered(site, 2);
                    if y == 0 {
                        x_base += self.centered(site, 1);
                    }
                }
            }
            y_end -= az;
        }
        Ok(lines)
    }

    fn integrate(
        &self,
        starts: &[[BigInt; 3]],
        y: usize,
        z: usize,
        sum: &mut BigInt,
        peak: &mut Peak,
    ) {
        let [nx, ny, nz] = self.shape;
        let (yp, zp) = ((y + 1) % ny, (z + 1) % nz);
        let rows = [(y, z), (yp, z), (y, zp), (yp, zp)];
        let line = rows.map(|(j, k)| &starts[j + ny * k]);
        let initial = || array::from_fn::<_, 3, _>(|i| (line[i][1].clone(), line[i][2].clone()));
        let mut front = initial();
        let zero = BigInt::default();
        for x in 0..nx {
            let site = self.index(x, y, z);
            let input = [0, 1, 2].map(|i| self.centered(site, i));
            let last = x + 1 == nx;
            let back = if last {
                initial()
            } else {
                array::from_fn(|i| {
                    let (j, k) = rows[i];
                    let r = self.index(x, j, k);
                    let (ay, az) = &front[i];
                    if i == 0 {
                        advance(ay, az, &input[1], &input[2])
                    } else {
                        advance(ay, az, &self.centered(r, 1), &self.centered(r, 2))
                    }
                })
            };
            let ax = line.map(|v| if last { &v[0] } else { &zero });
            let ex = Edges {
                origin: ax[0],
                b: ax[1],
                c: ax[2],
                bc: ax[3],
            };
            let ey = Edges {
                origin: &front[0].0,
                b: &front[2].0,
                c: &back[0].0,
                bc: &back[2].0,
            };
            let ez = Edges {
                origin: &front[0].1,
                b: &back[0].1,
                c: &front[1].1,
                bc: &back[1].1,
            };
            let faces = [curl(&ey, &ez), curl(&ez, &ex), curl(&ex, &ey)];
            for (i, edges) in [ex, ey, ez].iter().enumerate() {
                let diff = &faces[i].lower - &input[i];
                if diff.magnitude() > &peak.magnitude {
                    *peak = Peak {
                        magnitude: diff.into_parts().1,
                        site,
                        axis: self.axes[i],
                    };
                }
                if i != 0 || last {
                    *sum += pair(edges, &faces[i], &faces[(i + 1) % 3], &faces[(i + 2) % 3]);
                }
            }
            front = back;
        }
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
    fn scale(&self, coefficient: u8) -> Self {
        self * coefficient
    }
}
