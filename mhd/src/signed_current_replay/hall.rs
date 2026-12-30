//! Exact Hall tangent on a uniform collocated periodic grid.
//!
//! The grid uses unit spacing and unit mass weights. The centered curl uses
//! differences divided by two. The gather uses the x-axis weights (1, 2, 1)/4
//! on every component. Its adjoint scatter is the same stencil because the
//! weights are symmetric and the grid wraps periodically.
//!
//! The tangent uses a single uniform signed Hall coefficient. Computations
//! keep integer numerators with fixed power-of-two denominators.

use std::{error::Error, fmt};

use crate::cert::common::{PeriodicShape, PeriodicShapeError};

mod kernel;

#[cfg(test)]
mod fixtures;

#[cfg(test)]
mod tests;

/// A checked, nonempty periodic grid with x-fastest site order.
///
/// The site at `(x, y, z)` has index `x + nx * (y + ny * z)`. Vector
/// components appear in x, y, z order.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Shape {
    layout: kernel::Layout,
}

impl Shape {
    /// Check the extents in x, y, z order and the caller's site limit.
    ///
    /// Extents of one or two are valid. The two centered neighbors then
    /// coincide and their difference is zero.
    pub fn new(extents: [usize; 3], site_limit: u32) -> Result<Self, HallError> {
        let shape = PeriodicShape::new(extents, site_limit).map_err(|err| match err {
            PeriodicShapeError::EmptyAxis { axis } => HallError::EmptyAxis { axis },
            PeriodicShapeError::SiteCountOverflow => HallError::SiteCountOverflow,
            PeriodicShapeError::SiteLimit { count, limit } => HallError::SiteLimit { count, limit },
        })?;
        let [nx, ny, nz] = shape.extents();
        Ok(Self {
            layout: kernel::Layout {
                nx,
                ny,
                nz,
                plane: shape.plane(),
                sites: shape.site_count(),
            },
        })
    }

    /// Convert to the shared Tier-1 [`PeriodicShape`].
    pub const fn as_periodic_shape(self) -> PeriodicShape {
        PeriodicShape::from_checked_parts(
            self.layout.nx,
            self.layout.ny,
            self.layout.nz,
            self.layout.plane,
            self.layout.sites,
        )
    }

    /// Number of vector rows in every dense field on this grid.
    pub const fn site_count(self) -> usize {
        self.layout.sites
    }

    fn zeroed_field(self) -> Result<Vec<[i64; 3]>, HallError> {
        let sites = self.layout.sites;
        let mut field = Vec::new();
        field
            .try_reserve_exact(sites)
            .map_err(|_| HallError::Allocation { sites })?;
        field.resize(sites, [0; 3]);
        Ok(field)
    }
}

impl From<Shape> for PeriodicShape {
    fn from(shape: Shape) -> Self {
        shape.as_periodic_shape()
    }
}

/// Why a periodic Hall tangent could not be evaluated.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HallError {
    /// A periodic axis has zero extent.
    EmptyAxis {
        /// Axis number in x, y, z order, starting at zero.
        axis: usize,
    },
    /// The product of the extents exceeds the host index range.
    SiteCountOverflow,
    /// The grid exceeds the caller's site limit.
    SiteLimit {
        /// Product of the extents.
        count: usize,
        /// Maximum site count admitted by the caller.
        limit: u32,
    },
    /// The input must supply one vector potential row per site.
    PotentialCount {
        /// Number of rows in the checked shape.
        expected: usize,
        /// Number of rows supplied.
        actual: usize,
    },
    /// Storage for a dense field could not be reserved.
    Allocation {
        /// Number of vector rows requested.
        sites: usize,
    },
}

impl fmt::Display for HallError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::EmptyAxis { axis } => write!(f, "periodic Hall axis {axis} has zero extent"),
            Self::SiteCountOverflow => {
                f.write_str("periodic Hall site count exceeds the host index range")
            }
            Self::SiteLimit { count, limit } => {
                write!(f, "{count} periodic Hall sites exceed the limit of {limit}")
            }
            Self::PotentialCount { expected, actual } => {
                write!(f, "expected {expected} Hall potential rows, got {actual}")
            }
            Self::Allocation { sites } => write!(f, "could not reserve {sites} periodic Hall rows"),
        }
    }
}

impl Error for HallError {}

/// Exact fields in x-fastest site order, with total energy and helicity rates.
#[derive(Debug)]
pub struct HallTangent {
    /// Magnetic field B, in units of 1/2.
    pub magnetic_numerators: Vec<[i64; 3]>,
    /// Current J, in units of 1/4.
    pub current_numerators: Vec<[i64; 3]>,
    /// Hall electric field E after the adjoint scatter, in units of 1/512.
    pub electric_numerators: Vec<[i64; 3]>,
    /// Magnetic tangent dB/dt, in units of 1/1024.
    pub magnetic_rate_numerators: Vec<[i64; 3]>,
    /// Magnetic energy rate ⟨B, dB/dt⟩, in units of 1/2048.
    pub energy_rate_numerator: i128,
    /// Magnetic helicity rate ⟨A, dB/dt⟩ − ⟨B, E⟩, in units of 1/1024.
    ///
    /// This is `Some` for a zero guide and `None` when a nonzero guide gives
    /// the field mean flux.
    pub helicity_rate_numerator: Option<i128>,
}

/// Evaluate B = curl(A) + guide, J = curl(B), and the signed Hall tangent.
///
/// The potential supplies integer A at each site and the guide supplies a
/// uniform integer field. The adjoint scatter applies to the pointwise
/// product `coefficient * (G J × G B)`, yielding E. The magnetic tangent
/// is −curl(E), with zero tangent for a zero coefficient.
///
/// The work is linear in the site count. At most four dense fields are
/// resident in addition to the borrowed potential, with 24 bytes per row.
pub fn evaluate(
    shape: Shape,
    potential: &[[i16; 3]],
    guide: [i16; 3],
    coefficient: i16,
) -> Result<HallTangent, HallError> {
    if potential.len() != shape.site_count() {
        return Err(HallError::PotentialCount {
            expected: shape.site_count(),
            actual: potential.len(),
        });
    }

    let mut magnetic_numerators = shape.zeroed_field()?;
    let mut current_numerators = shape.zeroed_field()?;
    let mut electric_numerators = shape.zeroed_field()?;
    let mut magnetic_rate_numerators = shape.zeroed_field()?;
    let (energy_rate_numerator, helicity_rate_numerator) = kernel::replay(
        &shape.layout,
        potential,
        guide,
        coefficient,
        &mut magnetic_numerators,
        &mut current_numerators,
        &mut electric_numerators,
        &mut magnetic_rate_numerators,
    );

    Ok(HallTangent {
        magnetic_numerators,
        current_numerators,
        electric_numerators,
        magnetic_rate_numerators,
        energy_rate_numerator,
        helicity_rate_numerator,
    })
}
