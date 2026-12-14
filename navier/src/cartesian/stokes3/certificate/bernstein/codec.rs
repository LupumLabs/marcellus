//! The byte record of a [`BernsteinReferenceData`].
//!
//! Version 1, every integer little-endian:
//!
//! ```text
//! magic     16 bytes "navier.bernstein"
//! version   u16 = 1
//! schema    u16 n, n bytes: BERNSTEIN_SCHEMA
//! problem   u16 n, n bytes: the ProblemId bytes
//! support   u32 N_v;  cells u32 C
//! width h, horizon b, radius rho: rational
//! scale     i32 e, u64 d odd: every control is m 2^e/d
//! rows      u32 R, then R x [i64; 3] representatives in canonical order
//! bounds    C x (V_c, D_c, H0_c): rational
//! defects   C x eps_c: rational
//! controls  u64 (6 C + 1) R, then that many [i64; 3], control-major
//! digest    SHA-256 of every byte before it
//! ```
//!
//! A rational is a sign byte (`0` or `1`), then the reduced numerator and
//! the positive denominator, each a `u16` byte count and minimal
//! little-endian magnitude bytes of at most `OPERAND_BITS / 8`. The mode list
//! is written, not implied: the decoder has no problem to rebuild the ball
//! from, and the list is 24 bytes per representative, about `2 10^-4` of a
//! support-32 record.
//!
//! Encoding and hashing check the schema, field lengths, list counts and
//! total wire size. Every decodable record re-encodes to the same bytes.
//! [`BernsteinReferenceData::decode`] verifies the trailer and fills
//! `digest` from it. Admission recomputes
//! [`BernsteinReferenceData::record_digest`] and refuses a mismatch.

use super::super::CertificateRefusal;
use super::super::arithmetic::{CERTIFICATE_LIMBS, CertificateRational, OPERAND_BITS};
use super::{BERNSTEIN_CELL_CAP, BERNSTEIN_DEGREE, BERNSTEIN_SCHEMA, PHYSICAL_SUPPORT_ROWS};
use super::{BernsteinBounds, BernsteinReferenceData, ControlScale};
use crate::reference::{NonZeroRegister, Register};
use std::num::NonZeroU64;

mod sha256;

use sha256::Sha256;

/// The record's leading bytes.
pub const BERNSTEIN_RECORD_MAGIC: [u8; 16] = *b"navier.bernstein";
/// The record layout version.
pub const BERNSTEIN_RECORD_VERSION: u16 = 1;
/// The largest encoded or decoded record, 1 GiB. A support-32 record to `b = 8` s is
/// about 137 MB, to `12` s about 205 MB.
pub const BERNSTEIN_RECORD_BYTES: usize = 1 << 30;

const DIGEST_BYTES: usize = 32;
const CONTROL_BYTES: usize = 24;
const RATIONAL_BYTES: usize = (OPERAND_BITS / 8) as usize;
const FIXED_BYTES: usize = BERNSTEIN_RECORD_MAGIC.len()
    + 2 // version
    + 2 + BERNSTEIN_SCHEMA.len() + 2 // schema and problem length prefixes
    + 4 + 4 // support and cells
    + 4 + 8 // scale
    + 4 + 8 // row and control counts
    + DIGEST_BYTES;

/// Why a Bernstein record could not be encoded or decoded.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BernsteinCodecDefect {
    /// More than [`BERNSTEIN_RECORD_BYTES`], or an unavailable codec buffer.
    Budget,
    /// The bytes end inside a field.
    Truncated,
    /// The first 16 bytes are not [`BERNSTEIN_RECORD_MAGIC`].
    Magic,
    /// A version other than [`BERNSTEIN_RECORD_VERSION`].
    Version,
    /// A schema other than [`BERNSTEIN_SCHEMA`].
    Schema,
    /// A rational that is not reduced, minimal, positive-denominator and
    /// within `OPERAND_BITS`.
    Rational,
    /// A zero or even scale denominator, which no [`ControlScale`] has.
    Scale,
    /// A problem identifier longer than `u16::MAX` bytes, a cell count
    /// outside `1..=BERNSTEIN_CELL_CAP`, more than `PHYSICAL_SUPPORT_ROWS`
    /// rows, a bound or defect count other than `C`, or a control count
    /// other than `(6 C + 1) R`.
    Shape,
    /// Bytes after the digest.
    Trailing,
    /// The trailer is not the SHA-256 of the record, or, at admission, the
    /// data's `digest` is not the SHA-256 of its encoding.
    Digest,
}

fn refuse(defect: BernsteinCodecDefect) -> CertificateRefusal {
    CertificateRefusal::BernsteinCodec { defect }
}

fn reserved_buffer<T>(count: usize) -> Result<Vec<T>, CertificateRefusal> {
    let mut values = Vec::new();
    values
        .try_reserve_exact(count)
        .map_err(|_| refuse(BernsteinCodecDefect::Budget))?;
    Ok(values)
}

fn read_list<T>(
    count: u32,
    mut read: impl FnMut() -> Result<T, CertificateRefusal>,
) -> Result<Vec<T>, CertificateRefusal> {
    let mut values = Vec::new();
    for _ in 0..count {
        // Validate each variable-width entry before increasing retained capacity.
        let value = read()?;
        values
            .try_reserve(1)
            .map_err(|_| refuse(BernsteinCodecDefect::Budget))?;
        values.push(value);
    }
    Ok(values)
}

/// Where encoded bytes go: a buffer or a hasher.
trait Sink {
    fn put(&mut self, bytes: &[u8]);
}

impl Sink for Vec<u8> {
    fn put(&mut self, bytes: &[u8]) {
        self.extend_from_slice(bytes);
    }
}

impl Sink for Sha256 {
    fn put(&mut self, bytes: &[u8]) {
        self.update(bytes);
    }
}

fn prefixed(sink: &mut impl Sink, bytes: &[u8]) {
    let count = u16::try_from(bytes.len()).expect("encoding preflight bounds the field length");
    sink.put(&count.to_le_bytes());
    sink.put(bytes);
}

fn magnitude(sink: &mut impl Sink, limbs: &[u64; CERTIFICATE_LIMBS]) {
    // Preflight checks that all higher limbs are zero.
    let mut bytes = [0; RATIONAL_BYTES];
    for (chunk, limb) in bytes.as_chunks_mut::<8>().0.iter_mut().zip(limbs) {
        *chunk = limb.to_le_bytes();
    }
    let length = bytes.iter().rposition(|b| *b != 0).map_or(0, |i| i + 1);
    prefixed(sink, &bytes[..length]);
}

fn rational(sink: &mut impl Sink, value: &CertificateRational) {
    sink.put(&[u8::from(value.is_negative())]);
    magnitude(sink, value.numerator().limbs());
    magnitude(sink, value.denominator().register().limbs());
}

fn triple(sink: &mut impl Sink, value: &[i64; 3]) {
    let mut bytes = [0; CONTROL_BYTES];
    for (chunk, x) in bytes.as_chunks_mut::<8>().0.iter_mut().zip(value) {
        *chunk = x.to_le_bytes();
    }
    sink.put(&bytes);
}

fn header_rationals(data: &BernsteinReferenceData) -> [&CertificateRational; 3] {
    [&data.width, &data.horizon, &data.analytic_radius]
}

fn cell_rationals(data: &BernsteinReferenceData) -> impl Iterator<Item = &CertificateRational> {
    data.bounds
        .iter()
        .flat_map(|bound| [&bound.velocity, &bound.derivative, &bound.base])
        .chain(&data.defects)
}

fn record_size(
    problem_bytes: u16,
    rows: usize,
    controls: usize,
    rational_bytes: usize,
) -> Result<usize, CertificateRefusal> {
    rows.checked_add(controls)
        .and_then(|triples| triples.checked_mul(CONTROL_BYTES))
        .and_then(|payload| payload.checked_add(FIXED_BYTES + usize::from(problem_bytes)))
        .and_then(|bytes| bytes.checked_add(rational_bytes))
        .filter(|bytes| *bytes <= BERNSTEIN_RECORD_BYTES)
        .ok_or(refuse(BernsteinCodecDefect::Budget))
}

/// A validated wire layout, borrowing the fields until the write completes.
struct Encoding<'a> {
    data: &'a BernsteinReferenceData,
    bytes: usize,
}

impl<'a> Encoding<'a> {
    fn new(data: &'a BernsteinReferenceData) -> Result<Self, CertificateRefusal> {
        use BernsteinCodecDefect as Defect;
        if data.schema != BERNSTEIN_SCHEMA {
            return Err(refuse(Defect::Schema));
        }
        let problem_bytes = u16::try_from(data.problem.len()).map_err(|_| refuse(Defect::Shape))?;
        let cells = data.cells as usize;
        let rows = data.modes.len();
        if !(1..=BERNSTEIN_CELL_CAP).contains(&data.cells)
            || rows > PHYSICAL_SUPPORT_ROWS
            || data.bounds.len() != cells
            || data.defects.len() != cells
        {
            return Err(refuse(Defect::Shape));
        }
        // The cell and row caps bound this product to 14401 * 4096.
        let controls = (BERNSTEIN_DEGREE * cells + 1) * rows;
        if data.controls.len() != controls {
            return Err(refuse(Defect::Shape));
        }
        // CertificateRational and ControlScale already enforce their canonical form.
        let mut rational_bytes = 0;
        for value in header_rationals(data)
            .into_iter()
            .chain(cell_rationals(data))
        {
            let (num, den) = value.bit_sizes();
            if num > OPERAND_BITS || den > OPERAND_BITS {
                return Err(refuse(Defect::Rational));
            }
            // The sign and two u16 lengths precede the two magnitudes.
            rational_bytes += 5 + (num.div_ceil(8) + den.div_ceil(8)) as usize;
        }
        let bytes = record_size(problem_bytes, rows, controls, rational_bytes)?;
        Ok(Self { data, bytes })
    }

    /// Every byte before the digest.
    fn body(&self, sink: &mut impl Sink) {
        let data = self.data;
        sink.put(&BERNSTEIN_RECORD_MAGIC);
        sink.put(&BERNSTEIN_RECORD_VERSION.to_le_bytes());
        prefixed(sink, data.schema.as_bytes());
        prefixed(sink, &data.problem);
        sink.put(&data.support.to_le_bytes());
        sink.put(&data.cells.to_le_bytes());
        for value in header_rationals(data) {
            rational(sink, value);
        }
        sink.put(&data.scale.exponent().to_le_bytes());
        sink.put(&data.scale.denominator().get().to_le_bytes());
        sink.put(&(data.modes.len() as u32).to_le_bytes());
        for mode in &data.modes {
            triple(sink, mode);
        }
        for value in cell_rationals(data) {
            rational(sink, value);
        }
        sink.put(&(data.controls.len() as u64).to_le_bytes());
        for control in &data.controls {
            triple(sink, control);
        }
    }
}

struct Reader<'a> {
    bytes: &'a [u8],
    at: usize,
}

impl<'a> Reader<'a> {
    fn take(&mut self, count: usize) -> Result<&'a [u8], CertificateRefusal> {
        let end = self
            .at
            .checked_add(count)
            .filter(|end| *end <= self.bytes.len())
            .ok_or(refuse(BernsteinCodecDefect::Truncated))?;
        let out = &self.bytes[self.at..end];
        self.at = end;
        Ok(out)
    }

    fn array<const N: usize>(&mut self) -> Result<[u8; N], CertificateRefusal> {
        let mut out = [0; N];
        out.copy_from_slice(self.take(N)?);
        Ok(out)
    }

    fn u16(&mut self) -> Result<u16, CertificateRefusal> {
        Ok(u16::from_le_bytes(self.array()?))
    }
    fn u32(&mut self) -> Result<u32, CertificateRefusal> {
        Ok(u32::from_le_bytes(self.array()?))
    }
    fn u64(&mut self) -> Result<u64, CertificateRefusal> {
        Ok(u64::from_le_bytes(self.array()?))
    }

    fn prefixed(&mut self) -> Result<&'a [u8], CertificateRefusal> {
        let count = self.u16()?;
        self.take(usize::from(count))
    }

    fn triples(&mut self, count: usize) -> Result<Vec<[i64; 3]>, CertificateRefusal> {
        // Callers bound count by 14401 * 4096.
        let triples = self
            .take(count * CONTROL_BYTES)?
            .as_chunks::<CONTROL_BYTES>()
            .0;
        let mut values = reserved_buffer(count)?;
        for bytes in triples {
            values.push(triple_from(*bytes));
        }
        Ok(values)
    }

    /// A minimal magnitude of at most `RATIONAL_BYTES` bytes.
    fn magnitude(&mut self) -> Result<Register<CERTIFICATE_LIMBS>, CertificateRefusal> {
        let bytes = self.prefixed()?;
        if bytes.len() > RATIONAL_BYTES || bytes.last() == Some(&0) {
            return Err(refuse(BernsteinCodecDefect::Rational));
        }
        let mut limbs = [0_u64; CERTIFICATE_LIMBS];
        for (i, byte) in bytes.iter().enumerate() {
            limbs[i / 8] |= u64::from(*byte) << (8 * (i % 8));
        }
        Ok(Register::from_limbs(limbs))
    }

    /// A canonical rational: reduced, nonnegative zero, sign byte `0` or `1`.
    fn rational(&mut self) -> Result<CertificateRational, CertificateRefusal> {
        let invalid = || refuse(BernsteinCodecDefect::Rational);
        let negative = match self.array::<1>()? {
            [0] => false,
            [1] => true,
            _ => return Err(invalid()),
        };
        let numerator = self.magnitude()?;
        let denominator = NonZeroRegister::new(self.magnitude()?).ok_or_else(invalid)?;
        let value = CertificateRational::from_parts(negative, &numerator, &denominator);
        if value.is_negative() != negative
            || value.numerator() != &numerator
            || value.denominator().register() != denominator.register()
        {
            return Err(invalid());
        }
        Ok(value)
    }
}

fn triple_from(bytes: [u8; CONTROL_BYTES]) -> [i64; 3] {
    let words = bytes.as_chunks::<8>().0;
    std::array::from_fn(|a| i64::from_le_bytes(words[a]))
}

impl BernsteinReferenceData {
    /// The canonical record with a computed digest trailer. Checks the schema,
    /// field lengths, list counts and byte budget before reserving the buffer.
    /// Wire refusals are reported as [`CertificateRefusal::BernsteinCodec`].
    pub fn encode(&self) -> Result<Vec<u8>, CertificateRefusal> {
        let encoding = Encoding::new(self)?;
        let mut bytes = reserved_buffer(encoding.bytes)?;
        encoding.body(&mut bytes);
        let digest = sha256::digest(&bytes);
        bytes.extend_from_slice(&digest);
        debug_assert_eq!(bytes.len(), encoding.bytes);
        Ok(bytes)
    }

    /// The SHA-256 of [`Self::encode`] before its trailer, streamed after
    /// the same wire validation. Admission requires this value in `digest`.
    pub fn record_digest(&self) -> Result<[u8; 32], CertificateRefusal> {
        let encoding = Encoding::new(self)?;
        let mut hasher = Sha256::new();
        encoding.body(&mut hasher);
        Ok(hasher.finish())
    }

    /// Reads a record and verifies its digest, which becomes `digest`.
    /// Refusals (`BernsteinCodec`), in reading order: `Budget` before any
    /// read; `Magic`, `Version`, `Schema`; `Rational` or `Scale` at the
    /// field; `Shape` at the counts; `Truncated` wherever the bytes end
    /// early and `Trailing` after the digest; then `Digest`, before the
    /// controls are parsed. An unavailable buffer also reports `Budget`.
    /// The data is not admitted: that is
    /// [`BernsteinReference::new`](super::BernsteinReference::new).
    pub fn decode(bytes: &[u8]) -> Result<Self, CertificateRefusal> {
        use BernsteinCodecDefect as Defect;
        if bytes.len() > BERNSTEIN_RECORD_BYTES {
            return Err(refuse(Defect::Budget));
        }
        let mut reader = Reader { bytes, at: 0 };
        if reader.array::<16>()? != BERNSTEIN_RECORD_MAGIC {
            return Err(refuse(Defect::Magic));
        }
        if reader.u16()? != BERNSTEIN_RECORD_VERSION {
            return Err(refuse(Defect::Version));
        }
        if reader.prefixed()? != BERNSTEIN_SCHEMA.as_bytes() {
            return Err(refuse(Defect::Schema));
        }
        let problem_bytes = reader.prefixed()?;
        let support = reader.u32()?;
        let cells = reader.u32()?;
        if cells == 0 || cells > BERNSTEIN_CELL_CAP {
            return Err(refuse(Defect::Shape));
        }
        let width = reader.rational()?;
        let horizon = reader.rational()?;
        let analytic_radius = reader.rational()?;
        let exponent = i32::from_le_bytes(reader.array()?);
        let scale = NonZeroU64::new(reader.u64()?)
            .and_then(|d| ControlScale::new(exponent, d).ok())
            .ok_or(refuse(Defect::Scale))?;
        let rows = reader.u32()? as usize;
        if rows > PHYSICAL_SUPPORT_ROWS {
            return Err(refuse(Defect::Shape));
        }
        let modes = reader.triples(rows)?;
        let bounds = read_list(cells, || {
            Ok(BernsteinBounds {
                velocity: reader.rational()?,
                derivative: reader.rational()?,
                base: reader.rational()?,
            })
        })?;
        let defects = read_list(cells, || reader.rational())?;
        // At most 14401 * 4096 controls, so neither product overflows.
        let expected = (BERNSTEIN_DEGREE * cells as usize + 1) * rows;
        if reader.u64()? != expected as u64 {
            return Err(refuse(Defect::Shape));
        }
        let payload = expected * CONTROL_BYTES;
        let remaining = bytes.len() - reader.at;
        if remaining < payload + DIGEST_BYTES {
            return Err(refuse(Defect::Truncated));
        }
        if remaining > payload + DIGEST_BYTES {
            return Err(refuse(Defect::Trailing));
        }
        let (record, trailer) = bytes.split_at(bytes.len() - DIGEST_BYTES);
        let mut digest = [0; DIGEST_BYTES];
        digest.copy_from_slice(trailer);
        if sha256::digest(record) != digest {
            return Err(refuse(Defect::Digest));
        }
        let mut schema = String::new();
        schema
            .try_reserve_exact(BERNSTEIN_SCHEMA.len())
            .map_err(|_| refuse(Defect::Budget))?;
        schema.push_str(BERNSTEIN_SCHEMA);
        let mut problem = reserved_buffer(problem_bytes.len())?;
        problem.extend_from_slice(problem_bytes);
        let controls = reader.triples(expected)?;
        Ok(Self {
            schema,
            problem,
            support,
            cells,
            width,
            horizon,
            analytic_radius,
            scale,
            modes,
            controls,
            bounds,
            defects,
            digest,
        })
    }
}

#[cfg(test)]
mod tests;
