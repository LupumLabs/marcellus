//! Inline Float64 arrays with a canonical little-endian length prefix.

use super::{RecordError, decimal};
use alloc::vec::Vec;

#[derive(Clone, Copy)]
pub(super) enum Encoding {
    Ascii,
    Binary,
}

impl Encoding {
    pub(super) fn spelling(self) -> &'static str {
        match self {
            Self::Ascii => "ascii",
            Self::Binary => "binary",
        }
    }

    pub(super) fn values(
        self,
        data: &str,
        expected: usize,
        field: usize,
    ) -> Result<Vec<f64>, RecordError> {
        let invalid = RecordError::Payload(field);
        let mut values = Vec::new();
        // All encoded counts derive from the checked grid, never the prefix.
        if (matches!(self, Self::Binary) && data.len() != (4 + expected * 8).div_ceil(3) * 4)
            || (matches!(self, Self::Ascii) && data.len() < 2 * expected - 1)
        {
            return Err(invalid);
        }
        values
            .try_reserve_exact(expected)
            .map_err(|_| RecordError::Allocation)?;
        match self {
            Self::Ascii => {
                for token in data.split_ascii_whitespace() {
                    if values.len() == expected {
                        return Err(invalid);
                    }
                    let value = decimal(token).ok_or(invalid)?;
                    values.push(finite(value, field)?);
                }
            }
            Self::Binary => binary(data, expected, field, &mut values)?,
        }
        if values.len() != expected {
            return Err(invalid);
        }
        Ok(values)
    }
}

fn finite(value: f64, field: usize) -> Result<f64, RecordError> {
    value
        .is_finite()
        .then_some(value)
        .ok_or(RecordError::NonFinite(field))
}

fn digit(byte: u8) -> Option<u8> {
    Some(match byte {
        b'A'..=b'Z' => byte - b'A',
        b'a'..=b'z' => byte - b'a' + 26,
        b'0'..=b'9' => byte - b'0' + 52,
        b'+' => 62,
        b'/' => 63,
        _ => return None,
    })
}

fn binary(
    data: &str,
    expected: usize,
    field: usize,
    values: &mut Vec<f64>,
) -> Result<(), RecordError> {
    let invalid = RecordError::Payload(field);
    let bytes = 4 + expected * 8;
    let mut word = [0; 8];
    let mut offset = 0;
    for chunk in data.as_bytes().as_chunks::<4>().0 {
        let width = (bytes - offset).min(3);
        let mut digits = [0; 4];
        for (i, &byte) in chunk.iter().enumerate() {
            if i <= width {
                digits[i] = digit(byte).ok_or(invalid)?;
            } else if byte != b'=' {
                return Err(invalid);
            }
        }
        let [a, b, c, d] = digits;
        if (width == 1 && b & 15 != 0) || (width == 2 && c & 3 != 0) {
            return Err(invalid);
        }
        for octet in [(a << 2) | (b >> 4), (b << 4) | (c >> 2), (c << 6) | d]
            .into_iter()
            .take(width)
        {
            if offset < 4 {
                if octet != ((expected * 8) as u32).to_le_bytes()[offset] {
                    return Err(invalid);
                }
            } else {
                let k = (offset - 4) % 8;
                word[k] = octet;
                if k == 7 {
                    values.push(finite(f64::from_le_bytes(word), field)?);
                }
            }
            offset += 1;
        }
    }
    Ok(())
}
