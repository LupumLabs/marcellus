//! Exact tangent and work replay for constrained transport on a periodic MAC grid.
//!
//! A row stores the x, y, and z components anchored at one lower primal
//! vertex. Velocity and magnetic flux occupy the oriented faces. Velocity is
//! a normal speed and magnetic flux is integrated over the face. Voltages
//! and the adjoint current occupy the oriented primal edges, with positive
//! orientation along each component axis.
//!
//! For constant axis lengths h, let V be the cell volume, H = μV, and R =
//! σV, with positive permeability μ and conductivity σ. Replay uses the
//! face Hodge and edge resistance numerators hᵢ² and leaves H and R in the
//! output units. For the oriented edge-to-face incidence C and motional
//! operator M, the current numerator is q = Cᵀ diag(hᵢ²)b. The voltage
//! numerators are m = 2Mu and r = diag(hᵢ²)q. The full Faraday tangent is
//! Cm/2 − Cr/(HR) and the integrated Lorentz load is −Mᵀq/H.

use std::{error::Error, fmt};

use crate::cert::common::{PeriodicShape, PeriodicShapeError};

mod kernel;

pub mod battery;

pub mod flux_transport;

pub mod hall_exchange;

pub mod helicity;

#[cfg(test)]
mod fixtures;

#[cfg(test)]
mod fourier;

#[cfg(test)]
mod modal_controls;

pub use kernel::WorkLedger;

/// A checked, nonempty periodic grid in x-fastest site order.
///
/// The anchor at `(x, y, z)` has index `x + nx * (y + ny * z)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Shape {
    layout: kernel::Layout,
}

impl Shape {
    /// Check the extents in x, y, z order and the caller's site limit.
    ///
    /// Extents of one or two are valid. Each stencil uses the wrapped
    /// partners of the declared extent, including partners at the same site.
    pub fn new(extents: [usize; 3], site_limit: u32) -> Result<Self, NativeCtError> {
        let shape = PeriodicShape::new(extents, site_limit).map_err(|err| match err {
            PeriodicShapeError::EmptyAxis { axis } => NativeCtError::EmptyAxis { axis },
            PeriodicShapeError::SiteCountOverflow => NativeCtError::SiteCountOverflow,
            PeriodicShapeError::SiteLimit { count, limit } => {
                NativeCtError::SiteLimit { count, limit }
            }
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

    /// Number of rows in each dense field on this grid.
    pub const fn site_count(self) -> usize {
        self.layout.sites
    }

    fn zeroed_field(self) -> Result<Vec<[i64; 3]>, NativeCtError> {
        let sites = self.site_count();
        let mut field = Vec::new();
        field
            .try_reserve_exact(sites)
            .map_err(|_| NativeCtError::Allocation { sites })?;
        field.resize(sites, [0; 3]);
        Ok(field)
    }
}

impl From<Shape> for PeriodicShape {
    fn from(shape: Shape) -> Self {
        shape.as_periodic_shape()
    }
}

/// One of the dense input fields supplied for replay.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum InputField {
    /// Face-normal velocity.
    Velocity,
    /// Oriented magnetic face flux.
    MagneticFlux,
    /// Cell pressure numerators.
    Pressure,
}

impl fmt::Display for InputField {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Velocity => "velocity",
            Self::MagneticFlux => "magnetic flux",
            Self::Pressure => "pressure",
        })
    }
}

/// Why a native CT replay could not be evaluated.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NativeCtError {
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
    /// A cell axis has zero length.
    ZeroAxisLength {
        /// Axis number in x, y, z order, starting at zero.
        axis: usize,
    },
    /// The dense input must supply one row per site.
    CountMismatch {
        /// Field whose row count differs from the shape.
        field: InputField,
        /// Number of rows in the checked shape.
        expected: usize,
        /// Number of supplied rows.
        actual: usize,
    },
    /// Storage for a dense field could not be reserved.
    Allocation {
        /// Number of vector rows requested.
        sites: usize,
    },
}

impl fmt::Display for NativeCtError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::EmptyAxis { axis } => write!(f, "periodic CT axis {axis} has zero extent"),
            Self::SiteCountOverflow => {
                f.write_str("periodic CT site count exceeds the host index range")
            }
            Self::SiteLimit { count, limit } => {
                write!(f, "{count} periodic CT sites exceed the limit of {limit}")
            }
            Self::ZeroAxisLength { axis } => write!(f, "periodic CT axis {axis} has zero length"),
            Self::CountMismatch {
                field,
                expected,
                actual,
            } => write!(f, "expected {expected} CT {field} rows, got {actual}"),
            Self::Allocation { sites } => write!(f, "could not reserve {sites} periodic CT rows"),
        }
    }
}

impl Error for NativeCtError {}

/// Exact tangent fields in x-fastest site order and their signed work pairings.
#[derive(Debug)]
pub struct NativeCtTangent {
    /// Oriented edge current q in units of 1/H.
    pub current_numerators: Vec<[i64; 3]>,
    /// Ideal magnetic face-flux rate Cm in units of 1/2.
    pub ideal_rate_numerators: Vec<[i64; 3]>,
    /// Resistive magnetic face-flux rate −Cr in units of 1/(HR).
    pub resistive_rate_numerators: Vec<[i64; 3]>,
    /// Integrated Lorentz face load −2Mᵀq in units of 1/(2H).
    pub lorentz_numerators: Vec<[i64; 3]>,
    /// Independently paired edge, face, and cell powers.
    pub work: WorkLedger,
}

/// Evaluate the periodic CT tangent with a spatially uniform, signed guide.
///
/// The velocity and magnetic flux inputs are integral native values. The
/// pressure input supplies the cell pressure numerator at each anchor.
/// It may have a caller-supplied unit, for example
/// 1/2 when the array stores doubled pressure. Both pressure work entries
/// use that same unit. The pressure force uses the positive transpose of
/// the area-weighted forward velocity divergence.
///
/// The work is linear in the site count and uses at most five dense
/// buffers in addition to the borrowed fields, with 24 bytes per row.
pub fn evaluate(
    shape: Shape,
    axis_lengths: [u8; 3],
    velocity: &[[i16; 3]],
    magnetic_flux: &[[i16; 3]],
    pressure_numerators: &[i16],
    guide: [i16; 3],
) -> Result<NativeCtTangent, NativeCtError> {
    if let Some(axis) = axis_lengths.iter().position(|&length| length == 0) {
        return Err(NativeCtError::ZeroAxisLength { axis });
    }
    let expected = shape.site_count();
    for (field, actual) in [
        (InputField::Velocity, velocity.len()),
        (InputField::MagneticFlux, magnetic_flux.len()),
        (InputField::Pressure, pressure_numerators.len()),
    ] {
        if actual != expected {
            return Err(NativeCtError::CountMismatch {
                field,
                expected,
                actual,
            });
        }
    }

    let mut current_numerators = shape.zeroed_field()?;
    let mut motional_voltage = shape.zeroed_field()?;
    let mut ideal_rate_numerators = shape.zeroed_field()?;
    let mut resistive_rate_numerators = shape.zeroed_field()?;
    let mut lorentz_numerators = shape.zeroed_field()?;
    let work = kernel::replay(
        &shape.layout,
        axis_lengths,
        velocity,
        magnetic_flux,
        pressure_numerators,
        guide,
        &mut current_numerators,
        &mut motional_voltage,
        &mut ideal_rate_numerators,
        &mut resistive_rate_numerators,
        &mut lorentz_numerators,
    );

    Ok(NativeCtTangent {
        current_numerators,
        ideal_rate_numerators,
        resistive_rate_numerators,
        lorentz_numerators,
        work,
    })
}
