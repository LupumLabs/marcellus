//! Periodic display fields reconstructed from cell observations.
//!
//! Unit cubes identify flux in Wb with the corresponding component in T.
//! The VTI files omit the staggered solver state. These reconstructions
//! supply consistent cochains for visualization, never solver receipts.

mod packet;
mod sheet;
pub use packet::{MAX_PIN_BYTES, Packet, PacketPins, PinnedPacket, RecoveredPacket};
pub use sheet::Sheet;

use super::{Frame, Samples};
use alloc::vec::Vec;
use core::fmt;
use hce::{BudgetExceeded, ExactSum64, WorkMeter, WorkUsage};

/// Failures in the periodic, unit-spacing Hall observation model.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[non_exhaustive]
pub enum ReconstructionError {
    /// Unexpected grid, origin or spacing for this experiment.
    Grid,
    /// A magnetic vector channel is required.
    MissingField,
    /// Cell observations disagree with a periodic curl at this cell.
    Inconsistent(usize),
    /// A component exceeds the supported flux range or is lost on conversion.
    Range,
    /// Work could not be reserved for a complete reconstruction.
    Budget(BudgetExceeded),
    /// Bounded output or scratch storage was unavailable.
    Allocation,
}

impl fmt::Display for ReconstructionError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Grid => f.write_str("unexpected Hall grid"),
            Self::MissingField => f.write_str("expected magnetic_field vectors"),
            Self::Inconsistent(i) => write!(f, "inconsistent magnetic samples at cell {i}"),
            Self::Range => f.write_str("magnetic reconstruction outside supported range"),
            Self::Budget(error) => error.fmt(f),
            Self::Allocation => f.write_str("magnetic reconstruction allocation failed"),
        }
    }
}

impl core::error::Error for ReconstructionError {}

fn field<'a>(
    frame: &'a Frame,
    expected: [u32; 3],
    meter: &mut WorkMeter,
    passes: u64,
) -> Result<&'a [[f64; 3]], ReconstructionError> {
    if frame.grid().extents() != expected || frame.origin() != [0.; 3] || frame.spacing() != [1.; 3]
    {
        return Err(ReconstructionError::Grid);
    }
    let Some(Samples::Vector(b)) = frame.samples("magnetic_field") else {
        return Err(ReconstructionError::MissingField);
    };
    meter
        .charge(WorkUsage {
            read_words: 3 * b.len() as u64,
            rounds: passes,
            actions: passes * b.len() as u64,
        })
        .map_err(ReconstructionError::Budget)?;
    if b.iter().flatten().any(|v| v.abs() > 2.) {
        return Err(ReconstructionError::Range);
    }
    Ok(b)
}

// Compare the two unrounded face expressions with twice the recorded mean.
// Cancellation near the tolerance must not change admission.
fn matches_mean(value: f64, terms: &[f64]) -> Result<bool, ReconstructionError> {
    let range = |_| ReconstructionError::Range;
    let mut error = ExactSum64::ZERO;
    error.add_slice(terms).map_err(range)?;
    error.sub_product(2., value).map_err(range)?;
    if error.is_negative() {
        error.negate().map_err(range)?;
    }
    error.sub(4e-12).map_err(range)?;
    Ok(error.signum() <= 0)
}

fn storage<T>(count: usize) -> Result<Vec<T>, ReconstructionError> {
    let mut v = Vec::new();
    v.try_reserve_exact(count)
        .map_err(|_| ReconstructionError::Allocation)?;
    Ok(v)
}

// Round the potential before taking differences. A signed flux of at most
// 2^24 ticks converts to binary32 exactly, so the face sums telescope.
const SCALE: f64 = 8_388_608.;

fn ticks(value: f64) -> i64 {
    // Prefix sums on these fixed grids stay far inside the integer range.
    let scaled = value.abs() * SCALE;
    let whole = scaled as i64;
    let fraction = scaled - whole as f64;
    let up = fraction > 0.5 || (fraction == 0.5 && whole % 2 != 0);
    let nearest = whole + i64::from(up);
    if value < 0. { -nearest } else { nearest }
}

fn flux(units: i64) -> Result<f32, ReconstructionError> {
    if units.unsigned_abs() > (1 << 24) {
        return Err(ReconstructionError::Range);
    }
    Ok(units as f32 / SCALE as f32)
}
