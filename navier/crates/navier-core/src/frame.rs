//! Deterministic, domain-tagged canonical binary framing for exact identities.
//!
//! All integers are encoded big-endian; tags and byte slices carry explicit
//! `u16` length prefixes, and [`FrameReader::finish`] rejects trailing bytes.
//! Wire fields are not self-describing, so each domain tag must bind a single
//! fixed field schema and incompatible schema changes must use a new domain
//! tag. Under a fixed per-tag schema, identity byte equality is exact
//! structural equality of the framed operands.

use core::fmt;

#[cfg(feature = "alloc")]
use alloc::vec::Vec;

/// Errors produced while encoding or decoding a canonical identity frame.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FrameError {
    /// Writing the field would exceed the declared byte capacity.
    CapacityExceeded,
    /// Input ended before the expected field completed.
    UnexpectedEof,
    /// Framed domain tag did not match the expected tag.
    TagMismatch,
    /// A byte slice or tag exceeded `u16::MAX` bytes.
    LengthOverflow,
    /// Extra unread bytes remained when calling [`FrameReader::finish`].
    TrailingBytes,
    /// A boolean byte was neither `0` nor `1`.
    InvalidBool,
    /// A domain tag was empty.
    EmptyTag,
    /// Rational magnitude parts violated canonical encoding (zero denominator,
    /// leading zero bytes, or negative zero).
    InvalidRationalParts,
}

impl fmt::Display for FrameError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let msg = match self {
            Self::CapacityExceeded => "canonical frame capacity exceeded",
            Self::UnexpectedEof => "unexpected end of canonical frame",
            Self::TagMismatch => "canonical frame domain tag mismatch",
            Self::LengthOverflow => "canonical frame slice length exceeds u16::MAX",
            Self::TrailingBytes => "unexpected trailing bytes in canonical frame",
            Self::InvalidBool => "canonical frame bool byte must be 0 or 1",
            Self::EmptyTag => "canonical frame domain tag must be non-empty",
            Self::InvalidRationalParts => "invalid canonical rational magnitude parts",
        };
        f.write_str(msg)
    }
}

/// Validates canonical big-endian rational magnitude parts:
/// - `den_be` must be non-empty and start with a nonzero byte (strictly positive denominator);
/// - `num_be` must be empty (zero) or start with a nonzero byte (no leading zeros);
/// - negative zero (`negative && num_be.is_empty()`) is rejected.
///
/// Coprimality (`gcd(num, den) == 1`) is the caller's responsibility.
fn validate_rational_parts(negative: bool, num_be: &[u8], den_be: &[u8]) -> Result<(), FrameError> {
    if den_be.is_empty() || den_be[0] == 0 {
        return Err(FrameError::InvalidRationalParts);
    }
    if !num_be.is_empty() && num_be[0] == 0 {
        return Err(FrameError::InvalidRationalParts);
    }
    if negative && num_be.is_empty() {
        return Err(FrameError::InvalidRationalParts);
    }
    Ok(())
}

impl core::error::Error for FrameError {}

/// Fixed-capacity `no_std` canonical byte identity.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct FixedCanonicalId<const N: usize> {
    bytes: [u8; N],
    len: usize,
}

impl<const N: usize> FixedCanonicalId<N> {
    /// Canonical framed bytes.
    pub fn as_bytes(&self) -> &[u8] {
        &self.bytes[..self.len]
    }
}

/// Fixed-capacity `no_std` writer for canonical identity frames.
#[derive(Clone, Debug)]
pub struct FixedFrameWriter<const N: usize> {
    buf: [u8; N],
    len: usize,
}

impl<const N: usize> FixedFrameWriter<N> {
    /// Creates an empty writer and records the leading domain `tag`.
    pub fn new(tag: &str) -> Result<Self, FrameError> {
        if tag.is_empty() {
            return Err(FrameError::EmptyTag);
        }
        let mut writer = Self {
            buf: [0; N],
            len: 0,
        };
        writer.write_bytes(tag.as_bytes())?;
        Ok(writer)
    }

    /// Bytes written so far.
    pub const fn len(&self) -> usize {
        self.len
    }

    /// Returns `true` if no bytes have been written.
    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }

    fn ensure_capacity(&self, additional: usize) -> Result<(), FrameError> {
        let next = self
            .len
            .checked_add(additional)
            .ok_or(FrameError::CapacityExceeded)?;
        if next > N {
            return Err(FrameError::CapacityExceeded);
        }
        Ok(())
    }

    fn push_raw(&mut self, slice: &[u8]) -> Result<(), FrameError> {
        self.ensure_capacity(slice.len())?;
        let next = self.len + slice.len();
        self.buf[self.len..next].copy_from_slice(slice);
        self.len = next;
        Ok(())
    }

    /// Writes a single byte.
    pub fn write_u8(&mut self, value: u8) -> Result<(), FrameError> {
        self.push_raw(&[value])
    }

    /// Writes a canonical boolean (`0` or `1`).
    pub fn write_bool(&mut self, value: bool) -> Result<(), FrameError> {
        self.write_u8(u8::from(value))
    }

    /// Writes a big-endian `u16`.
    pub fn write_u16(&mut self, value: u16) -> Result<(), FrameError> {
        self.push_raw(&value.to_be_bytes())
    }

    /// Writes a big-endian `u32`.
    pub fn write_u32(&mut self, value: u32) -> Result<(), FrameError> {
        self.push_raw(&value.to_be_bytes())
    }

    /// Writes a big-endian `u64`.
    pub fn write_u64(&mut self, value: u64) -> Result<(), FrameError> {
        self.push_raw(&value.to_be_bytes())
    }

    /// Writes a big-endian `i64`.
    pub fn write_i64(&mut self, value: i64) -> Result<(), FrameError> {
        self.push_raw(&value.to_be_bytes())
    }

    /// Writes a big-endian `i128`.
    pub fn write_i128(&mut self, value: i128) -> Result<(), FrameError> {
        self.push_raw(&value.to_be_bytes())
    }

    /// Writes a `u16`-length-prefixed byte slice atomically.
    pub fn write_bytes(&mut self, bytes: &[u8]) -> Result<(), FrameError> {
        let len = u16::try_from(bytes.len()).map_err(|_| FrameError::LengthOverflow)?;
        let total = 2usize
            .checked_add(bytes.len())
            .ok_or(FrameError::CapacityExceeded)?;
        self.ensure_capacity(total)?;
        self.push_raw(&len.to_be_bytes())?;
        self.push_raw(bytes)
    }

    /// Writes rational framing parts atomically after validating canonical sign,
    /// strictly positive denominator, and minimal big-endian magnitudes (no leading
    /// zeros). Coprimality (`gcd(num, den) == 1`) is the caller's responsibility.
    pub fn write_rational_parts(
        &mut self,
        negative: bool,
        num_be: &[u8],
        den_be: &[u8],
    ) -> Result<(), FrameError> {
        validate_rational_parts(negative, num_be, den_be)?;
        let num_len = u16::try_from(num_be.len()).map_err(|_| FrameError::LengthOverflow)?;
        let den_len = u16::try_from(den_be.len()).map_err(|_| FrameError::LengthOverflow)?;
        let total = 5usize
            .checked_add(num_be.len())
            .and_then(|n| n.checked_add(den_be.len()))
            .ok_or(FrameError::CapacityExceeded)?;
        self.ensure_capacity(total)?;
        self.push_raw(&[u8::from(negative)])?;
        self.push_raw(&num_len.to_be_bytes())?;
        self.push_raw(num_be)?;
        self.push_raw(&den_len.to_be_bytes())?;
        self.push_raw(den_be)
    }

    /// Finalizes the buffer into a [`FixedCanonicalId`].
    pub const fn finish(self) -> FixedCanonicalId<N> {
        FixedCanonicalId {
            bytes: self.buf,
            len: self.len,
        }
    }
}

/// Owned, domain-tagged canonical byte identity.
#[cfg(feature = "alloc")]
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct CanonicalId {
    bytes: Vec<u8>,
}

#[cfg(feature = "alloc")]
impl CanonicalId {
    /// Canonical framed bytes.
    pub fn as_bytes(&self) -> &[u8] {
        &self.bytes
    }

    /// Returns the leading domain tag bytes encoded in this identity.
    pub fn tag_bytes(&self) -> &[u8] {
        let mut reader = FrameReader::new(&self.bytes);
        reader
            .read_bytes()
            .expect("CanonicalId always begins with a valid tag")
    }
}

/// Heap-backed writer with an explicit maximum byte ceiling.
#[cfg(feature = "alloc")]
#[derive(Clone, Debug)]
pub struct FrameWriter {
    buf: Vec<u8>,
    max_bytes: usize,
}

#[cfg(feature = "alloc")]
impl FrameWriter {
    /// Creates a writer bounded by `max_bytes` and writes the leading domain `tag`.
    pub fn new(tag: &str, max_bytes: usize) -> Result<Self, FrameError> {
        if tag.is_empty() {
            return Err(FrameError::EmptyTag);
        }
        let mut writer = Self {
            buf: Vec::new(),
            max_bytes,
        };
        writer.write_bytes(tag.as_bytes())?;
        Ok(writer)
    }

    /// Bytes written so far.
    pub fn len(&self) -> usize {
        self.buf.len()
    }

    /// Returns `true` if no bytes have been written.
    pub fn is_empty(&self) -> bool {
        self.buf.is_empty()
    }

    fn ensure_capacity(&self, additional: usize) -> Result<(), FrameError> {
        let next = self
            .buf
            .len()
            .checked_add(additional)
            .ok_or(FrameError::CapacityExceeded)?;
        if next > self.max_bytes {
            return Err(FrameError::CapacityExceeded);
        }
        Ok(())
    }

    fn push_raw(&mut self, slice: &[u8]) -> Result<(), FrameError> {
        self.ensure_capacity(slice.len())?;
        self.buf.extend_from_slice(slice);
        Ok(())
    }

    /// Writes a single byte.
    pub fn write_u8(&mut self, value: u8) -> Result<(), FrameError> {
        self.push_raw(&[value])
    }

    /// Writes a canonical boolean (`0` or `1`).
    pub fn write_bool(&mut self, value: bool) -> Result<(), FrameError> {
        self.write_u8(u8::from(value))
    }

    /// Writes a big-endian `u16`.
    pub fn write_u16(&mut self, value: u16) -> Result<(), FrameError> {
        self.push_raw(&value.to_be_bytes())
    }

    /// Writes a big-endian `u32`.
    pub fn write_u32(&mut self, value: u32) -> Result<(), FrameError> {
        self.push_raw(&value.to_be_bytes())
    }

    /// Writes a big-endian `u64`.
    pub fn write_u64(&mut self, value: u64) -> Result<(), FrameError> {
        self.push_raw(&value.to_be_bytes())
    }

    /// Writes a big-endian `i64`.
    pub fn write_i64(&mut self, value: i64) -> Result<(), FrameError> {
        self.push_raw(&value.to_be_bytes())
    }

    /// Writes a big-endian `i128`.
    pub fn write_i128(&mut self, value: i128) -> Result<(), FrameError> {
        self.push_raw(&value.to_be_bytes())
    }

    /// Writes a `u16`-length-prefixed byte slice atomically.
    pub fn write_bytes(&mut self, bytes: &[u8]) -> Result<(), FrameError> {
        let len = u16::try_from(bytes.len()).map_err(|_| FrameError::LengthOverflow)?;
        let total = 2usize
            .checked_add(bytes.len())
            .ok_or(FrameError::CapacityExceeded)?;
        self.ensure_capacity(total)?;
        self.push_raw(&len.to_be_bytes())?;
        self.push_raw(bytes)
    }

    /// Writes rational framing parts atomically after validating canonical sign,
    /// strictly positive denominator, and minimal big-endian magnitudes (no leading
    /// zeros). Coprimality (`gcd(num, den) == 1`) is the caller's responsibility.
    pub fn write_rational_parts(
        &mut self,
        negative: bool,
        num_be: &[u8],
        den_be: &[u8],
    ) -> Result<(), FrameError> {
        validate_rational_parts(negative, num_be, den_be)?;
        let num_len = u16::try_from(num_be.len()).map_err(|_| FrameError::LengthOverflow)?;
        let den_len = u16::try_from(den_be.len()).map_err(|_| FrameError::LengthOverflow)?;
        let total = 5usize
            .checked_add(num_be.len())
            .and_then(|n| n.checked_add(den_be.len()))
            .ok_or(FrameError::CapacityExceeded)?;
        self.ensure_capacity(total)?;
        self.push_raw(&[u8::from(negative)])?;
        self.push_raw(&num_len.to_be_bytes())?;
        self.push_raw(num_be)?;
        self.push_raw(&den_len.to_be_bytes())?;
        self.push_raw(den_be)
    }

    /// Finalizes the framed bytes into a [`CanonicalId`].
    pub fn finish(self) -> CanonicalId {
        CanonicalId { bytes: self.buf }
    }
}

/// Zero-copy reader for canonical frames.
#[derive(Clone, Debug)]
pub struct FrameReader<'a> {
    rest: &'a [u8],
}

impl<'a> FrameReader<'a> {
    /// Wraps `bytes` for sequential decoding.
    pub const fn new(bytes: &'a [u8]) -> Self {
        Self { rest: bytes }
    }

    fn take(&mut self, n: usize) -> Result<&'a [u8], FrameError> {
        if self.rest.len() < n {
            return Err(FrameError::UnexpectedEof);
        }
        let (head, tail) = self.rest.split_at(n);
        self.rest = tail;
        Ok(head)
    }

    /// Verifies that the leading domain tag equals `expected`.
    ///
    /// Rejects empty `expected` or empty encoded tags with
    /// [`FrameError::EmptyTag`], matching both canonical frame writers. Leaves
    /// the reader cursor unchanged on any error so callers can retry domain
    /// selection safely.
    pub fn expect_tag(&mut self, expected: &str) -> Result<(), FrameError> {
        if expected.is_empty() {
            return Err(FrameError::EmptyTag);
        }
        let mut probe = self.clone();
        let actual = probe.read_bytes()?;
        if actual.is_empty() {
            return Err(FrameError::EmptyTag);
        }
        if actual != expected.as_bytes() {
            return Err(FrameError::TagMismatch);
        }
        *self = probe;
        Ok(())
    }

    /// Reads one byte.
    pub fn read_u8(&mut self) -> Result<u8, FrameError> {
        Ok(self.take(1)?[0])
    }

    /// Reads a canonical boolean (`0` or `1`).
    ///
    /// Leaves the reader cursor unchanged on [`FrameError::UnexpectedEof`] or
    /// [`FrameError::InvalidBool`].
    pub fn read_bool(&mut self) -> Result<bool, FrameError> {
        let Some(&byte) = self.rest.first() else {
            return Err(FrameError::UnexpectedEof);
        };
        let value = match byte {
            0 => false,
            1 => true,
            _ => return Err(FrameError::InvalidBool),
        };
        self.rest = &self.rest[1..];
        Ok(value)
    }

    /// Reads a big-endian `u16`.
    pub fn read_u16(&mut self) -> Result<u16, FrameError> {
        let b: [u8; 2] = self.take(2)?.try_into().expect("slice len 2");
        Ok(u16::from_be_bytes(b))
    }

    /// Reads a big-endian `u32`.
    pub fn read_u32(&mut self) -> Result<u32, FrameError> {
        let b: [u8; 4] = self.take(4)?.try_into().expect("slice len 4");
        Ok(u32::from_be_bytes(b))
    }

    /// Reads a big-endian `u64`.
    pub fn read_u64(&mut self) -> Result<u64, FrameError> {
        let b: [u8; 8] = self.take(8)?.try_into().expect("slice len 8");
        Ok(u64::from_be_bytes(b))
    }

    /// Reads a big-endian `i64`.
    pub fn read_i64(&mut self) -> Result<i64, FrameError> {
        let b: [u8; 8] = self.take(8)?.try_into().expect("slice len 8");
        Ok(i64::from_be_bytes(b))
    }

    /// Reads a big-endian `i128`.
    pub fn read_i128(&mut self) -> Result<i128, FrameError> {
        let b: [u8; 16] = self.take(16)?.try_into().expect("slice len 16");
        Ok(i128::from_be_bytes(b))
    }

    /// Reads a `u16`-length-prefixed byte slice.
    ///
    /// Leaves the reader cursor unchanged if the length prefix or payload is
    /// truncated (`FrameError::UnexpectedEof`).
    pub fn read_bytes(&mut self) -> Result<&'a [u8], FrameError> {
        let mut probe = self.clone();
        let len = usize::from(probe.read_u16()?);
        let bytes = probe.take(len)?;
        *self = probe;
        Ok(bytes)
    }

    /// Confirms no unread bytes remain.
    pub const fn finish(self) -> Result<(), FrameError> {
        if self.rest.is_empty() {
            Ok(())
        } else {
            Err(FrameError::TrailingBytes)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[cfg(feature = "alloc")]
    use proptest::prelude::*;

    #[test]
    fn fixed_writer_round_trips_and_leaves_frame_unchanged_on_overflow() {
        // Tag "t" takes 3 bytes (2-byte len + 1-byte payload). Capacity 10 leaves 7 bytes.
        let mut w = FixedFrameWriter::<10>::new("t").unwrap();
        assert_eq!(w.len(), 3);

        // 6-byte payload needs 8 bytes (2 + 6) > 7 remaining; must fail atomically.
        assert_eq!(w.write_bytes(&[9; 6]), Err(FrameError::CapacityExceeded));
        assert_eq!(w.len(), 3);

        // Rational (1 + 2 + 2 + 2 + 2 = 9 bytes > 7 remaining) must also fail atomically.
        assert_eq!(
            w.write_rational_parts(true, &[1, 2], &[3, 4]),
            Err(FrameError::CapacityExceeded)
        );
        assert_eq!(w.len(), 3);

        // Non-canonical rational parts are rejected atomically before modifying len.
        assert_eq!(
            w.write_rational_parts(false, &[1], &[]),
            Err(FrameError::InvalidRationalParts)
        );
        assert_eq!(
            w.write_rational_parts(false, &[1], &[0]),
            Err(FrameError::InvalidRationalParts)
        );
        assert_eq!(
            w.write_rational_parts(false, &[0, 1], &[1]),
            Err(FrameError::InvalidRationalParts)
        );
        assert_eq!(
            w.write_rational_parts(true, &[], &[1]),
            Err(FrameError::InvalidRationalParts)
        );
        assert_eq!(w.len(), 3);

        // Smaller retry (1 + 2 + 1 + 2 + 1 = 7 bytes) succeeds cleanly.
        w.write_rational_parts(true, &[5], &[7]).unwrap();
        assert_eq!(w.len(), 10);

        let id = w.finish();
        let mut r = FrameReader::new(id.as_bytes());
        r.expect_tag("t").unwrap();
        assert!(r.read_bool().unwrap());
        assert_eq!(r.read_bytes().unwrap(), &[5]);
        assert_eq!(r.read_bytes().unwrap(), &[7]);
        r.finish().unwrap();

        let mut wrong = FrameReader::new(id.as_bytes());
        assert_eq!(wrong.expect_tag("other"), Err(FrameError::TagMismatch));
    }

    #[cfg(feature = "alloc")]
    #[test]
    fn fixed_and_heap_writers_produce_identical_bytes_and_reject_trailing() {
        let mut fixed = FixedFrameWriter::<64>::new("navier.test.v1").unwrap();
        fixed.write_bool(true).unwrap();
        fixed.write_i64(-42).unwrap();
        fixed.write_bytes(&[1, 2, 3]).unwrap();
        let fixed_id = fixed.finish();

        let mut heap = FrameWriter::new("navier.test.v1", 64).unwrap();
        heap.write_bool(true).unwrap();
        heap.write_i64(-42).unwrap();
        heap.write_bytes(&[1, 2, 3]).unwrap();
        let heap_id = heap.finish();

        assert_eq!(fixed_id.as_bytes(), heap_id.as_bytes());
        assert_eq!(heap_id.tag_bytes(), b"navier.test.v1");

        // Failed composite write on heap writer leaves length untouched and permits retry.
        let mut capped = FrameWriter::new("t", 10).unwrap();
        assert_eq!(
            capped.write_bytes(&[1; 6]),
            Err(FrameError::CapacityExceeded)
        );
        assert_eq!(capped.len(), 3);
        assert_eq!(
            capped.write_rational_parts(false, &[1, 2], &[3, 4]),
            Err(FrameError::CapacityExceeded)
        );
        assert_eq!(capped.len(), 3);
        capped.write_bytes(&[7, 8]).unwrap();
        let capped_id = capped.finish();
        let mut cr = FrameReader::new(capped_id.as_bytes());
        cr.expect_tag("t").unwrap();
        assert_eq!(cr.read_bytes().unwrap(), &[7, 8]);
        cr.finish().unwrap();

        let mut with_extra = heap_id.as_bytes().to_vec();
        with_extra.push(0);
        let mut r = FrameReader::new(&with_extra);
        r.expect_tag("navier.test.v1").unwrap();
        let _ = r.read_bool().unwrap();
        let _ = r.read_i64().unwrap();
        let _ = r.read_bytes().unwrap();
        assert_eq!(r.finish(), Err(FrameError::TrailingBytes));
    }

    #[test]
    fn reader_rejects_empty_expected_or_encoded_tags() {
        // Hand-crafted frame with length-0 tag bytes (`[0, 0, 0, 0]`).
        let empty_tag_frame = [0u8, 0, 0, 0];
        let mut r1 = FrameReader::new(&empty_tag_frame);
        assert_eq!(r1.expect_tag(""), Err(FrameError::EmptyTag));

        let mut r2 = FrameReader::new(&empty_tag_frame);
        assert_eq!(r2.expect_tag("navier.tag.v1"), Err(FrameError::EmptyTag));

        // Non-empty encoded tag with empty expected tag also returns EmptyTag.
        let mut w: FixedFrameWriter<32> = FixedFrameWriter::new("ok").unwrap();
        w.write_u8(1).unwrap();
        let fixed_id = w.finish();
        let mut r3 = FrameReader::new(fixed_id.as_bytes());
        assert_eq!(r3.expect_tag(""), Err(FrameError::EmptyTag));
    }

    #[test]
    fn expect_tag_leaves_cursor_unchanged_on_mismatch_or_empty_tag() {
        let mut w: FixedFrameWriter<64> = FixedFrameWriter::new("domain.a").unwrap();
        w.write_bytes(b"domain.b").unwrap();
        w.write_u8(99).unwrap();
        let frame = w.finish();

        let mut r = FrameReader::new(frame.as_bytes());
        // Mismatched domain check must NOT consume "domain.a" and fall through
        // into the payload field "domain.b".
        assert_eq!(r.expect_tag("domain.b"), Err(FrameError::TagMismatch));
        assert_eq!(r.expect_tag("domain.b"), Err(FrameError::TagMismatch));
        assert_eq!(r.expect_tag(""), Err(FrameError::EmptyTag));

        // Retrying with the true leading tag succeeds and preserves payload.
        assert_eq!(r.expect_tag("domain.a"), Ok(()));
        assert_eq!(r.read_bytes().unwrap(), b"domain.b");
        assert_eq!(r.read_u8().unwrap(), 99);
        assert_eq!(r.finish(), Ok(()));

        // Empty encoded tag also leaves the cursor unchanged.
        let mut bad = FrameReader::new(&[0u8, 0, 0, 4, b'a', b'b', b'c', b'd']);
        assert_eq!(bad.expect_tag("abcd"), Err(FrameError::EmptyTag));
        assert_eq!(bad.expect_tag("abcd"), Err(FrameError::EmptyTag));
    }

    #[test]
    fn read_bool_leaves_cursor_unchanged_on_invalid_byte() {
        let mut r = FrameReader::new(&[2, 1]);
        assert_eq!(r.read_bool(), Err(FrameError::InvalidBool));
        assert_eq!(r.read_bool(), Err(FrameError::InvalidBool));
        assert_eq!(r.read_u8(), Ok(2));
        assert_eq!(r.read_bool(), Ok(true));
        assert_eq!(r.finish(), Ok(()));
    }

    #[cfg(feature = "alloc")]
    proptest! {
        #[test]
        fn round_trip_framing_is_injective(
            flag in any::<bool>(),
            a in any::<u32>(),
            b in any::<i64>(),
            c in any::<i128>(),
            payload in prop::collection::vec(any::<u8>(), 0..32),
        ) {
            let mut w = FrameWriter::new("navier.prop.v1", 256).unwrap();
            w.write_bool(flag).unwrap();
            w.write_u32(a).unwrap();
            w.write_i64(b).unwrap();
            w.write_i128(c).unwrap();
            w.write_bytes(&payload).unwrap();
            let id = w.finish();

            let mut r = FrameReader::new(id.as_bytes());
            r.expect_tag("navier.prop.v1").unwrap();
            prop_assert_eq!(r.read_bool().unwrap(), flag);
            prop_assert_eq!(r.read_u32().unwrap(), a);
            prop_assert_eq!(r.read_i64().unwrap(), b);
            prop_assert_eq!(r.read_i128().unwrap(), c);
            prop_assert_eq!(r.read_bytes().unwrap(), payload.as_slice());
            prop_assert_eq!(r.finish(), Ok(()));
        }
    }
}
