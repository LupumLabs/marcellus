//! Recorded Hall experiments in the `mhd::io` VTK XML dialect.
//!
//! Input is the single-piece, zero-based ImageData or single-part Collection
//! written by the solver. Only printable ASCII identifiers and relative VTI
//! basenames are accepted. Cell samples have no staggered-flux authority.
//! The caller owns filesystem access and must bound reads before decoding.

mod array;
mod image;
mod ledger;
mod magnetic;
mod readout;
mod series;

pub use image::{Frame, Samples};
pub use ledger::{Ledger, MAX_LEDGER_BYTES, ObservationError, Report, Run, Signal};
pub use magnetic::{
    MAX_PIN_BYTES, Packet, PacketPins, PinnedPacket, ReconstructionError, RecoveredPacket, Sheet,
};
pub use readout::{FluxEstimate, Observation};
pub use series::{FrameRef, Series};

use core::{fmt, str};
use hce::{BudgetExceeded, WorkMeter, WorkUsage};

/// Maximum byte length of a single VTI input.
pub const MAX_IMAGE_BYTES: usize = 32 * 1024 * 1024;
/// Maximum byte length of a series index.
pub const MAX_SERIES_BYTES: usize = 1024 * 1024;
/// Maximum number of frames in one collection.
pub const MAX_FRAMES: usize = 4096;
/// Maximum named arrays per image.
pub const MAX_FIELDS: usize = 16;
/// Maximum number of decoded binary64 coordinates across the image.
pub const MAX_VALUES: usize = 2_097_152;

/// Redacted framing and admission failures.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[non_exhaustive]
pub enum RecordError {
    /// Input exceeds the document byte limit.
    Bytes,
    /// Unexpected XML spelling or unsupported variant on this line.
    Syntax(usize),
    /// Collection entries must be strictly increasing, finite single frames.
    Time(usize),
    /// The frame reference is not a single ASCII VTI basename.
    File(usize),
    /// A collection is empty or exceeds the frame limit.
    Frames,
    /// Invalid dimensions, spacing, origin or mismatched piece bounds.
    Grid,
    /// Empty, duplicate, unsupported or excessive field descriptors.
    Fields,
    /// An array violates the decoded value budget.
    Values,
    /// Invalid inline encoding or sample count in a zero-based field.
    Payload(usize),
    /// Non-finite data in a zero-based field.
    NonFinite(usize),
    /// Host work admission refused.
    Budget(BudgetExceeded),
    /// A bounded allocation failed.
    Allocation,
}

impl fmt::Display for RecordError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Bytes => f.write_str("VTK byte limit exceeded"),
            Self::Syntax(line) => write!(f, "unexpected VTK syntax at line {line}"),
            Self::Time(line) => write!(f, "invalid frame time at line {line}"),
            Self::File(line) => write!(f, "invalid frame basename at line {line}"),
            Self::Frames => f.write_str("invalid VTK frame count"),
            Self::Grid => f.write_str("invalid VTK image grid"),
            Self::Fields => f.write_str("invalid VTK field table"),
            Self::Values => f.write_str("VTK value limit exceeded"),
            Self::Payload(field) => write!(f, "invalid field {field} payload"),
            Self::NonFinite(field) => write!(f, "non-finite values in field {field}"),
            Self::Budget(reason) => reason.fmt(f),
            Self::Allocation => f.write_str("VTK allocation failed"),
        }
    }
}

impl core::error::Error for RecordError {}

impl From<BudgetExceeded> for RecordError {
    fn from(value: BudgetExceeded) -> Self {
        Self::Budget(value)
    }
}

// Fixed line grammar as emitted by mhd. No DTDs, entities or external XML.
struct Document<'a> {
    lines: str::Lines<'a>,
    line: usize,
}

impl<'a> Document<'a> {
    fn new(bytes: &'a [u8], ceiling: usize, meter: &mut WorkMeter) -> Result<Self, RecordError> {
        if bytes.len() > ceiling {
            return Err(RecordError::Bytes);
        }
        meter.charge(WorkUsage {
            read_words: (bytes.len() as u64).div_ceil(8),
            rounds: 1,
            actions: 0,
        })?;
        let xml = str::from_utf8(bytes).map_err(|e| {
            RecordError::Syntax(
                1 + bytes[..e.valid_up_to()]
                    .iter()
                    .filter(|&&c| c == b'\n')
                    .count(),
            )
        })?;
        if let Some(i) = bytes
            .iter()
            .position(|c| !matches!(c, b'\t' | b'\n' | b'\r' | b' '..=b'~'))
        {
            return Err(RecordError::Syntax(
                1 + bytes[..i].iter().filter(|&&c| c == b'\n').count(),
            ));
        }
        let mut doc = Self {
            lines: xml.lines(),
            line: 0,
        };
        doc.expect(r#"<?xml version="1.0"?>"#)?;
        Ok(doc)
    }

    fn next(&mut self) -> Result<&'a str, RecordError> {
        self.line += 1;
        self.lines
            .next()
            .map(|line| line.trim_matches([' ', '\t']))
            .ok_or(RecordError::Syntax(self.line))
    }

    fn expect(&mut self, tag: &str) -> Result<(), RecordError> {
        if self.next()? != tag {
            return Err(RecordError::Syntax(self.line));
        }
        Ok(())
    }

    fn finish(mut self) -> Result<(), RecordError> {
        self.expect("</VTKFile>")?;
        if self.lines.next().is_some() {
            return Err(RecordError::Syntax(self.line + 1));
        }
        Ok(())
    }
}

fn number(text: &str) -> Option<f64> {
    decimal(text).filter(|v| v.is_finite())
}

// Preserve parsed infinities and NaNs for field-specific diagnostics.
fn decimal(text: &str) -> Option<f64> {
    // The solver's shortest round-trippable decimal can include 324 zeros.
    if text.len() > 384 {
        return None;
    }
    let value = text.parse::<f64>().ok()?;
    if value == 0.0
        && text
            .split(['e', 'E'])
            .next()?
            .bytes()
            .any(|c| matches!(c, b'1'..=b'9'))
    {
        return None;
    }
    Some(value)
}

fn attribute<'a>(line: &mut &'a str, prefix: &str) -> Option<&'a str> {
    let (value, rest) = line.strip_prefix(prefix)?.split_once('"')?;
    *line = rest;
    Some(value)
}

fn identifier(name: &str) -> bool {
    (1..=64).contains(&name.len())
        && name.as_bytes()[0].is_ascii_alphanumeric()
        && name
            .bytes()
            .all(|c| c.is_ascii_alphanumeric() || matches!(c, b'_' | b'-'))
}
