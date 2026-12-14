//! Exact one-cell transport of a magnetic flux label on a periodic axial strip.
//!
//! The unit-cell grid has one cell along x and y. Row i stores the potential
//! along the positive y edge and the resulting flux through the positive x
//! face, `B_x(i) = A(i) − A(i+1)`. A unit velocity along either z direction
//! sweeps exactly one layer in one time unit.
//!
//! The time-integrated motional circulation is `M_y(i) = A(departure) − A(i)`
//! on the same y edges. Its sign is that of `u × B`, so Faraday adds the
//! native curl of M to the starting flux. This is the swept circulation for
//! the declared shift.

use std::{error::Error, fmt};

use super::{
    NativeCtError, Shape,
    kernel::{curl, site_neighbors},
};

mod kernel;

#[cfg(test)]
mod tests;

/// Maximum number of axial layers in a verified strip.
pub const MAX_LAYERS: u32 = 4096;

/// The sign of the uniform unit velocity along the native z axis.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Direction {
    /// Velocity along positive z. The departure layer is the previous one.
    PositiveZ,
    /// Velocity along negative z. The departure layer is the next one.
    NegativeZ,
}

impl Direction {
    fn departure(self, previous: usize, next: usize) -> usize {
        match self {
            Self::PositiveZ => previous,
            Self::NegativeZ => next,
        }
    }
}

/// Supplied endpoint and integrated motional circulation in axial order.
#[derive(Clone, Copy, Debug)]
pub struct WholeCellReceipt<'a> {
    /// Signed endpoint y-edge potential in the starting unit, with independent constant gauge.
    pub potential: &'a [i16],
    /// Time-integrated positive y circulation of `u × B`, in the potential unit.
    pub motional_voltage: &'a [i32],
    /// Endpoint signed x-face flux, in the same unit.
    pub face_flux: &'a [i32],
}

/// A dense slice of the supplied transport receipt.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum InputField {
    /// Endpoint y-edge potential.
    Potential,
    /// Integrated motional circulation along y edges.
    MotionalVoltage,
    /// Endpoint x-face flux.
    FaceFlux,
}

impl fmt::Display for InputField {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Potential => "endpoint potential",
            Self::MotionalVoltage => "motional voltage",
            Self::FaceFlux => "endpoint face flux",
        })
    }
}

/// Rejection of the strip shape or a supplied transport receipt.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FluxTransportError {
    /// The starting potential does not define an admitted periodic strip.
    Grid(NativeCtError),
    /// Every supplied field must cover exactly the starting strip.
    CountMismatch {
        /// The supplied field.
        field: InputField,
        /// Number of starting layers.
        expected: usize,
        /// Number of supplied entries.
        actual: usize,
    },
    /// The signed circulation differs from the complete donor-layer sweep.
    MotionalVoltageMismatch {
        /// The axial edge index.
        layer: usize,
        /// Modeled signed circulation.
        expected: i32,
        /// Supplied signed circulation.
        actual: i32,
    },
    /// The endpoint potential differs from the transported label by a varying gauge.
    GaugeMismatch {
        /// The axial edge index.
        layer: usize,
        /// Gauge offset at layer zero.
        expected: i32,
        /// Gauge offset at this layer.
        actual: i32,
    },
    /// The signed endpoint face flux differs from the native Faraday update.
    FaceFluxMismatch {
        /// The axial face index.
        layer: usize,
        /// Modeled signed flux.
        expected: i64,
        /// Supplied signed flux.
        actual: i32,
    },
}

impl fmt::Display for FluxTransportError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::Grid(error) => error.fmt(f),
            Self::CountMismatch {
                field,
                expected,
                actual,
            } => write!(f, "expected {expected} {field} entries, got {actual}"),
            Self::MotionalVoltageMismatch {
                layer,
                expected,
                actual,
            } => write!(
                f,
                "layer {layer} motional voltage is {actual}, expected {expected}"
            ),
            Self::GaugeMismatch {
                layer,
                expected,
                actual,
            } => write!(
                f,
                "layer {layer} potential gauge offset is {actual}, expected {expected}"
            ),
            Self::FaceFluxMismatch {
                layer,
                expected,
                actual,
            } => write!(
                f,
                "layer {layer} endpoint face flux is {actual}, expected {expected}"
            ),
        }
    }
}

impl Error for FluxTransportError {
    fn source(&self) -> Option<&(dyn Error + 'static)> {
        match self {
            Self::Grid(error) => Some(error),
            _ => None,
        }
    }
}

/// Common gauge-independent potential range and magnetic energy of both endpoints.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TransportLedger {
    potential_range: u32,
    magnetic_energy_numerator: u64,
}

impl TransportLedger {
    /// Maximum minus minimum of the potential, in the supplied potential unit.
    pub const fn potential_range(self) -> u32 {
        self.potential_range
    }

    /// Sum of the squared signed face fluxes. In unit permeability and unit
    /// cell geometry, energy is half this value times the squared flux unit.
    pub const fn magnetic_energy_numerator(self) -> u64 {
        self.magnetic_energy_numerator
    }
}

/// Verify a one-cell shift against its signed swept motional circulation.
///
/// The endpoint potential is permitted one common gauge offset. The endpoint
/// face flux must also equal the starting flux plus the native oriented curl
/// of the integrated circulation. The replay uses constant scratch space and
/// linear work up to the fixed layer limit.
pub fn verify_whole_cell(
    direction: Direction,
    before: &[i16],
    receipt: WholeCellReceipt<'_>,
) -> Result<TransportLedger, FluxTransportError> {
    let shape = Shape::new([1, 1, before.len()], MAX_LAYERS).map_err(FluxTransportError::Grid)?;
    let layers = shape.site_count();
    for (field, actual) in [
        (InputField::Potential, receipt.potential.len()),
        (InputField::MotionalVoltage, receipt.motional_voltage.len()),
        (InputField::FaceFlux, receipt.face_flux.len()),
    ] {
        if actual != layers {
            return Err(FluxTransportError::CountMismatch {
                field,
                expected: layers,
                actual,
            });
        }
    }

    let ([_, _, previous], [_, _, next]) = site_neighbors(&shape.layout, 0);
    let gauge = kernel::difference(
        receipt.potential[0],
        before[direction.departure(previous, next)],
    );
    let (mut low, mut high) = (receipt.potential[0], receipt.potential[0]);
    for (layer, &potential) in receipt.potential.iter().enumerate() {
        let ([_, _, previous], [_, _, next]) = site_neighbors(&shape.layout, layer);
        let departure = before[direction.departure(previous, next)];
        let swept = kernel::difference(departure, before[layer]);
        let voltage = receipt.motional_voltage[layer];
        if voltage != swept {
            return Err(FluxTransportError::MotionalVoltageMismatch {
                layer,
                expected: swept,
                actual: voltage,
            });
        }
        let offset = kernel::difference(potential, departure);
        if offset != gauge {
            return Err(FluxTransportError::GaugeMismatch {
                layer,
                expected: gauge,
                actual: offset,
            });
        }
        low = low.min(potential);
        high = high.max(potential);
    }

    let mut energy = 0;
    for (layer, &flux) in receipt.face_flux.iter().enumerate() {
        let (_, [_, _, next]) = site_neighbors(&shape.layout, layer);
        let center = [0, i64::from(receipt.motional_voltage[layer]), 0];
        let upper = [0, i64::from(receipt.motional_voltage[next]), 0];
        let starting_flux = kernel::difference(before[layer], before[next]);
        let expected = i64::from(starting_flux) + curl(center, center, center, upper)[0];
        if i64::from(flux) != expected {
            return Err(FluxTransportError::FaceFluxMismatch {
                layer,
                expected,
                actual: flux,
            });
        }
        // The admitted gauge and Faraday checks make this an endpoint potential
        // difference. Its magnitude is at most 65535, so the sum fits in 44 bits.
        energy += kernel::squared_flux(flux);
    }

    Ok(TransportLedger {
        potential_range: kernel::difference(high, low) as u32,
        magnetic_energy_numerator: energy,
    })
}
