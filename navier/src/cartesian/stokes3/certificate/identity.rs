//! Canonical byte identities of exact problem and surface data.
//!
//! An identity is the full encoding, not a digest: equality is exact
//! structural equality of the encoded operands. Fields appear in a fixed
//! order. A rational is a sign byte (`0` nonnegative, `1` negative) followed
//! by its reduced numerator magnitude and positive denominator, each as a
//! big-endian `u16` byte count and minimal big-endian bytes. Zero is `0, 0 0, 0 1 1`.

use super::arithmetic::{Capacity, CertificateRational};
use std::fmt;

/// Encoding version and kind; a later layout must change the tag.
pub(super) const PROBLEM_TAG: &[u8] = b"navier.stokes3.terminal-problem.v2";
pub(super) const SURFACE_TAG: &[u8] = b"navier.stokes3.sharp-surface.v1";
pub(super) const SUPPORT_TAG: &[u8] = b"navier.stokes3.support-lattice.v1";
pub(super) const CENTRE_TAG: &[u8] = b"navier.stokes3.energy-centre.v1";
pub(super) const PHYSICAL_SUPPORT_TAG: &[u8] = b"navier.stokes3.physical-support.v1";
/// Tag, then the axis byte, then the orientation byte.
const ORIENTATION_OFFSET: usize = SURFACE_TAG.len() + 1;
pub(super) const POSITIVE: u8 = 1;
pub(super) const NEGATIVE: u8 = 2;

// Problem: 34-byte tag, 20 rationals of i128 parts (at most 37 bytes each),
// six u32 turns (13 bytes), nine i32 frequencies, one count byte, two rule
// bytes and the field class byte: at most 892 bytes.
const PROBLEM_CAPACITY: usize = 1024;
// Surface: 31-byte tag, axis and orientation bytes, the prefixed problem id
// (at most 2 + 892 bytes), five u32 turns, an area below 2^320 (85 bytes) and
// one rule byte: at most 1078 bytes.
const SURFACE_CAPACITY: usize = 1280;
// Support: 33-byte tag, the prefixed problem id (at most 894 bytes), nine
// i32 frequencies, an i128 determinant and a u32 order: at most 987 bytes.
const SUPPORT_CAPACITY: usize = 1024;
// Physical support: 34-byte tag, the prefixed problem id (at most 894 bytes)
// and a u32 radius: at most 932 bytes.
const PHYSICAL_SUPPORT_CAPACITY: usize = 1024;
// Centre row: three i128 frequencies (48 bytes), three rationals of i128
// parts (at most 37 bytes each) and one u32 turn (13 bytes): at most 172 bytes.
const CENTRE_ROW_CAPACITY: usize = 256;

pub(super) struct Encoder<const N: usize> {
    bytes: [u8; N],
    len: usize,
}

impl<const N: usize> Encoder<N> {
    pub(super) fn new(tag: &[u8]) -> Result<Self, Capacity> {
        let mut encoder = Self {
            bytes: [0; N],
            len: 0,
        };
        encoder.slice(tag)?;
        Ok(encoder)
    }

    pub(super) fn byte(&mut self, value: u8) -> Result<(), Capacity> {
        let Some(slot) = self.bytes.get_mut(self.len) else {
            return Err(Capacity);
        };
        *slot = value;
        self.len += 1;
        Ok(())
    }

    fn slice(&mut self, values: &[u8]) -> Result<(), Capacity> {
        for &value in values {
            self.byte(value)?;
        }
        Ok(())
    }

    /// A `u16` byte count, then the bytes.
    pub(super) fn prefixed(&mut self, values: &[u8]) -> Result<(), Capacity> {
        let prefix = u16::try_from(values.len()).map_err(|_| Capacity)?;
        self.slice(&prefix.to_be_bytes())?;
        self.slice(values)
    }

    pub(super) fn integer(&mut self, value: i32) -> Result<(), Capacity> {
        self.slice(&value.to_be_bytes())
    }

    pub(super) fn wide(&mut self, value: i128) -> Result<(), Capacity> {
        self.slice(&value.to_be_bytes())
    }

    pub(super) fn natural32(&mut self, value: u32) -> Result<(), Capacity> {
        self.slice(&value.to_be_bytes())
    }

    fn natural(&mut self, limbs: &[u64]) -> Result<(), Capacity> {
        let mut count = limbs.len() * 8;
        while count != 0 && limbs[(count - 1) / 8] >> (8 * ((count - 1) % 8)) & 0xff == 0 {
            count -= 1;
        }
        let prefix = u16::try_from(count).map_err(|_| Capacity)?;
        self.slice(&prefix.to_be_bytes())?;
        while count != 0 {
            count -= 1;
            self.byte((limbs[count / 8] >> (8 * (count % 8))) as u8)?;
        }
        Ok(())
    }

    pub(super) fn rational(&mut self, value: &CertificateRational) -> Result<(), Capacity> {
        self.byte(u8::from(value.is_negative()))?;
        self.natural(value.numerator().limbs())?;
        self.natural(value.denominator().register().limbs())
    }

    fn finish(&self) -> &[u8] {
        &self.bytes[..self.len]
    }
}

fn hex(f: &mut fmt::Formatter<'_>, name: &str, bytes: &[u8]) -> fmt::Result {
    write!(f, "{name}(")?;
    for byte in bytes {
        write!(f, "{byte:02x}")?;
    }
    f.write_str(")")
}

/// Canonical encoding of a [`TerminalProblem3`](super::TerminalProblem3).
#[derive(Clone)]
pub struct ProblemId {
    bytes: [u8; PROBLEM_CAPACITY],
    len: usize,
}

impl ProblemId {
    pub(super) fn new(encoder: &Encoder<PROBLEM_CAPACITY>) -> Self {
        let mut bytes = [0; PROBLEM_CAPACITY];
        bytes[..encoder.len].copy_from_slice(encoder.finish());
        Self {
            bytes,
            len: encoder.len,
        }
    }

    pub(super) fn encoder() -> Result<Encoder<PROBLEM_CAPACITY>, Capacity> {
        Encoder::new(PROBLEM_TAG)
    }

    /// The canonical bytes, stable across constructions, for external pinning.
    pub fn as_bytes(&self) -> &[u8] {
        &self.bytes[..self.len]
    }
}

impl PartialEq for ProblemId {
    fn eq(&self, other: &Self) -> bool {
        self.as_bytes() == other.as_bytes()
    }
}
impl Eq for ProblemId {}

impl fmt::Debug for ProblemId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        hex(f, "ProblemId", self.as_bytes())
    }
}

/// Canonical encoding of a signed [`SharpSurface3`](super::SharpSurface3),
/// including the identity of the problem that fixes its area.
///
/// Orientation is one byte at a fixed offset, so the reversed surface has a
/// distinct identity obtained without re-encoding.
#[derive(Clone)]
pub struct SurfaceId {
    bytes: [u8; SURFACE_CAPACITY],
    len: usize,
}

impl SurfaceId {
    pub(super) fn new(encoder: &Encoder<SURFACE_CAPACITY>) -> Self {
        let mut bytes = [0; SURFACE_CAPACITY];
        bytes[..encoder.len].copy_from_slice(encoder.finish());
        Self {
            bytes,
            len: encoder.len,
        }
    }

    pub(super) fn encoder() -> Result<Encoder<SURFACE_CAPACITY>, Capacity> {
        Encoder::new(SURFACE_TAG)
    }

    /// The identity of the same surface with the opposite normal.
    pub fn reversed(&self) -> Self {
        let mut reversed = self.clone();
        reversed.bytes[ORIENTATION_OFFSET] = match self.bytes[ORIENTATION_OFFSET] {
            POSITIVE => NEGATIVE,
            _ => POSITIVE,
        };
        reversed
    }

    /// The canonical bytes, stable across constructions, for external pinning.
    pub fn as_bytes(&self) -> &[u8] {
        &self.bytes[..self.len]
    }
}

impl PartialEq for SurfaceId {
    fn eq(&self, other: &Self) -> bool {
        self.as_bytes() == other.as_bytes()
    }
}
impl Eq for SurfaceId {}

impl fmt::Debug for SurfaceId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        hex(f, "SurfaceId", self.as_bytes())
    }
}

/// Canonical encoding of a [`SupportLattice`](super::SupportLattice)
/// descriptor: the problem id (which carries the lengths), the frequency
/// matrix `K`, `det K` and the support order `n`.
#[derive(Clone)]
pub struct SupportId {
    bytes: [u8; SUPPORT_CAPACITY],
    len: usize,
    order: u32,
}

impl SupportId {
    pub(super) fn new(encoder: &Encoder<SUPPORT_CAPACITY>, order: u32) -> Self {
        let mut bytes = [0; SUPPORT_CAPACITY];
        bytes[..encoder.len].copy_from_slice(encoder.finish());
        Self {
            bytes,
            len: encoder.len,
            order,
        }
    }

    pub(super) fn encoder() -> Result<Encoder<SUPPORT_CAPACITY>, Capacity> {
        Encoder::new(SUPPORT_TAG)
    }

    /// The support order `n`, also encoded in the bytes.
    pub fn order(&self) -> u32 {
        self.order
    }

    /// The canonical bytes, stable across constructions, for external pinning.
    pub fn as_bytes(&self) -> &[u8] {
        &self.bytes[..self.len]
    }
}

impl PartialEq for SupportId {
    fn eq(&self, other: &Self) -> bool {
        self.as_bytes() == other.as_bytes()
    }
}
impl Eq for SupportId {}

impl fmt::Debug for SupportId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        hex(f, "SupportId", self.as_bytes())
    }
}

/// Canonical encoding of an energy centre: the tag, the prefixed problem id,
/// the row count as a `u32`, then per row the frequency `l` as three `i128`,
/// the velocity and the phase turn. Its length grows with the rows, so it is
/// held on the heap.
#[derive(Clone)]
pub struct CentreId {
    bytes: Vec<u8>,
}

impl CentreId {
    /// Rows as `(l, v, phase)`, encoded in the given order.
    pub(super) fn new<'a>(
        problem: &ProblemId,
        rows: impl ExactSizeIterator<
            Item = (
                [i64; 3],
                [&'a CertificateRational; 3],
                &'a CertificateRational,
            ),
        >,
    ) -> Result<Self, Capacity> {
        let mut head = Encoder::<PROBLEM_CAPACITY>::new(CENTRE_TAG)?;
        head.prefixed(problem.as_bytes())?;
        head.natural32(u32::try_from(rows.len()).map_err(|_| Capacity)?)?;
        let mut bytes = head.finish().to_vec();
        for (frequency, velocity, phase) in rows {
            let mut row = Encoder::<CENTRE_ROW_CAPACITY>::new(&[])?;
            for component in frequency {
                row.wide(i128::from(component))?;
            }
            for component in velocity {
                row.rational(component)?;
            }
            row.rational(phase)?;
            bytes.extend_from_slice(row.finish());
        }
        Ok(Self { bytes })
    }

    /// The canonical bytes, stable across constructions, for external pinning.
    pub fn as_bytes(&self) -> &[u8] {
        &self.bytes
    }
}

impl PartialEq for CentreId {
    fn eq(&self, other: &Self) -> bool {
        self.as_bytes() == other.as_bytes()
    }
}
impl Eq for CentreId {}

impl fmt::Debug for CentreId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        hex(f, "CentreId", self.as_bytes())
    }
}

/// Canonical encoding of a [`PhysicalSupport`](super::PhysicalSupport): the
/// tag, the prefixed problem id (which carries the lengths and the module)
/// and the radius `N_v` as a `u32`. It names the ball `q <= N_v`, not an
/// index order, so it never equals a [`SupportId`].
#[derive(Clone)]
pub struct PhysicalSupportId {
    bytes: [u8; PHYSICAL_SUPPORT_CAPACITY],
    len: usize,
    radius: u32,
}

impl PhysicalSupportId {
    pub(super) fn new(problem: &ProblemId, radius: u32) -> Result<Self, Capacity> {
        let mut encoder = Encoder::<PHYSICAL_SUPPORT_CAPACITY>::new(PHYSICAL_SUPPORT_TAG)?;
        encoder.prefixed(problem.as_bytes())?;
        encoder.natural32(radius)?;
        let mut bytes = [0; PHYSICAL_SUPPORT_CAPACITY];
        bytes[..encoder.len].copy_from_slice(encoder.finish());
        Ok(Self {
            bytes,
            len: encoder.len,
            radius,
        })
    }

    /// The radius `N_v`, also encoded in the bytes.
    pub fn radius(&self) -> u32 {
        self.radius
    }

    /// The canonical bytes, stable across constructions, for external pinning.
    pub fn as_bytes(&self) -> &[u8] {
        &self.bytes[..self.len]
    }
}

impl PartialEq for PhysicalSupportId {
    fn eq(&self, other: &Self) -> bool {
        self.as_bytes() == other.as_bytes()
    }
}
impl Eq for PhysicalSupportId {}

impl fmt::Debug for PhysicalSupportId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        hex(f, "PhysicalSupportId", self.as_bytes())
    }
}
