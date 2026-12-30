//! Integer admission checks for checkpoint v1, before any grid allocation.

/// Little-endian `\x89NAVIER\n`. Text-mode transfers change the final byte.
pub(super) const MAGIC: u64 = 0x0a52_4549_5641_4e89;
pub(super) const VERSION: u64 = 1;
pub(super) const SCALAR: u64 = 1;
pub(super) const BODY: u64 = 2;
pub(super) const SOURCE: u64 = 4;

pub(super) enum PrefixError {
    Magic,
    Version,
    Dimension,
}

pub(super) fn prefix(
    magic: u64,
    version: u64,
    dimension: u64,
    expected: u64,
) -> Result<(), PrefixError> {
    if magic != MAGIC {
        return Err(PrefixError::Magic);
    }
    if version != VERSION {
        return Err(PrefixError::Version);
    }
    if dimension != expected {
        return Err(PrefixError::Dimension);
    }
    Ok(())
}

pub(super) fn valid_fields(fields: u64) -> bool {
    fields & !(SCALAR | BODY | SOURCE) == 0 && (fields & SOURCE == 0 || fields & SCALAR != 0)
}

/// The third extent is one for planes. The product of the first two always fits.
pub(super) fn count(x: u64, y: u64, z: u64) -> Option<u128> {
    let plane = x as u128 * y as u128;
    plane.checked_mul(z as u128)
}

pub(super) struct Frame {
    pub dimension: u8,
    pub held: u64,
    pub body: bool,
    pub scalar: bool,
    pub source: bool,
}

pub(super) enum Refused {
    Cells(u128),
    Held,
    Length(u128),
}

impl Frame {
    /// Ten fixed words, nine per axis, two wall vectors per axis, two checksums.
    pub(super) fn bytes(&self, count: u64) -> u128 {
        let d = self.dimension as u128;
        let fixed = 12 + 9 * d + 2 * d * d;
        let components = d * (1 + self.body as u128) + self.scalar as u128 + self.source as u128;
        8 * (fixed + 4 * self.held as u128 + components * count as u128)
    }

    pub(super) fn admit(
        &self,
        cells: Option<u128>,
        max_cells: u64,
        max_held: u64,
        length: u64,
    ) -> Result<(), Refused> {
        let Some(cells) = cells else {
            return Err(Refused::Cells(u128::MAX));
        };
        if cells > max_cells as u128 {
            return Err(Refused::Cells(cells));
        }
        if self.held > max_held {
            return Err(Refused::Held);
        }
        let expected = self.bytes(cells as u64);
        if expected != length as u128 {
            return Err(Refused::Length(expected));
        }
        Ok(())
    }
}
