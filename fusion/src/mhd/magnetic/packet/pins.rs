//! The packet reference's three lines of lower-face fluxes.
//! Each record has the same 63 columns in the same order.

use super::{NX, NY, NZ};
use crate::mhd::{ObservationError as Error, Run, number};
use alloc::vec::Vec;
use core::str;
use hce::{WorkMeter, WorkUsage};

/// Maximum accepted size of the packet sample table.
pub const MAX_PIN_BYTES: usize = 128 * 1024;

pub(super) const COUNT: usize = NZ + NY + NX - 1;
const RUNS: [Run; 3] = [Run::Alfven, Run::Uniform, Run::Inclusion];

/// A complete set of native samples from `packet-anchors.csv`.
///
/// The z and x lines use y-normal faces and share the origin. The y
/// line uses z-normal faces. All measurements are lower-face fluxes in Wb.
pub struct PacketPins(Vec<[f64; COUNT]>);

impl PacketPins {
    /// Reads the packet reference table with exact hexadecimal samples.
    /// Each lower-face flux must lie within ±2 Wb. Reserves one read per
    /// eight bytes (rounded up), 64 rounds and 63 × 63 actions.
    ///
    /// # Errors
    ///
    /// Requires all 63 frame rows and the prescribed x-fastest face labels.
    /// Refuses invalid, non-finite or out-of-range samples and insufficient work.
    pub fn decode(bytes: &[u8], meter: &mut WorkMeter) -> Result<Self, Error> {
        if bytes.len() > MAX_PIN_BYTES {
            return Err(Error::Document);
        }
        let rows = RUNS.len() * usize::from(Run::Alfven.frames());
        meter
            .charge(WorkUsage {
                read_words: (bytes.len() as u64).div_ceil(8),
                rounds: 1 + rows as u64,
                actions: (rows * COUNT) as u64,
            })
            .map_err(Error::Budget)?;
        let mut lines = str::from_utf8(bytes).map_err(|_| Error::Document)?.lines();
        let mut columns = lines
            .next()
            .and_then(|s| s.strip_prefix("case,step,time_s,"))
            .ok_or(Error::Document)?
            .split(',');
        for i in 0..COUNT {
            let (axis, site) = columns
                .next()
                .and_then(|s| s.split_once('_'))
                .ok_or(Error::Document)?;
            if decimal(axis).zip(decimal(site)) != Some(address(i)) {
                return Err(Error::Document);
            }
        }
        if columns.next().is_some() {
            return Err(Error::Document);
        }
        let mut samples = Vec::new();
        samples
            .try_reserve_exact(rows)
            .map_err(|_| Error::Allocation)?;
        for run in RUNS {
            for step in 0..run.frames() {
                let text = lines.next().ok_or(Error::Document)?;
                let row = parse(text, run, step).ok_or(Error::Row(samples.len() + 2))?;
                samples.push(row);
            }
        }
        if lines.next().is_some() {
            return Err(Error::Document);
        }
        Ok(Self(samples))
    }

    pub(super) fn get(&self, run: Run, step: u8) -> Option<&[f64; COUNT]> {
        let arm = RUNS.iter().position(|&r| r == run)?;
        if step >= run.frames() {
            return None;
        }
        self.0
            .get(arm * usize::from(run.frames()) + usize::from(step))
    }
}

pub(super) fn address(column: usize) -> (usize, usize) {
    if column < NZ {
        (1, NX * NY * column)
    } else if column < NZ + NY {
        (2, NX * (column - NZ))
    } else {
        (1, column - (NZ + NY) + 1)
    }
}

fn decimal(s: &str) -> Option<usize> {
    if s.len() > 4 || s.len() > 1 && s.starts_with('0') || !s.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    s.parse().ok()
}

fn parse(line: &str, run: Run, step: u8) -> Option<[f64; COUNT]> {
    let mut fields = line.split(',');
    if fields.next()? != run.name()
        || decimal(fields.next()?)? != usize::from(step)
        || number(fields.next()?)? != f64::from(step) * 0.25
    {
        return None;
    }
    let mut row = [0.; COUNT];
    for sample in &mut row {
        *sample = hex(fields.next()?)?;
        if sample.abs() > 2. {
            return None;
        }
    }
    fields.next().is_none().then_some(row)
}

// Python's float.hex spells the complete 52-bit fraction in 13 digits.
// Construct the IEEE bits directly, including for subnormal inputs.
fn hex(s: &str) -> Option<f64> {
    let (sign, s) = match s.strip_prefix('-') {
        Some(t) => (1u64 << 63, t),
        None => (0, s),
    };
    if s == "0x0.0p+0" {
        return Some(f64::from_bits(sign));
    }
    let (mantissa, exponent) = s.strip_prefix("0x")?.split_once('p')?;
    let (whole, digits) = mantissa.split_once('.')?;
    let power = exponent.strip_prefix(['+', '-'])?;
    if digits.len() != 13
        || !digits
            .bytes()
            .all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase())
        || decimal(power)? == 0 && exponent.starts_with('-')
    {
        return None;
    }
    let exp = exponent.parse::<i32>().ok()?;
    let fraction = u64::from_str_radix(digits, 16).ok()?;
    let biased = match (whole, exp) {
        ("1", -1022..=1023) => (exp + 1023) as u64,
        ("0", -1022) if fraction != 0 => 0,
        _ => return None,
    };
    Some(f64::from_bits(sign | (biased << 52) | fraction))
}

#[cfg(test)]
mod tests {
    use super::hex;
    extern crate std;
    use proptest::prelude::*;

    #[test]
    fn canonical_subnormals_and_invalid_hex() {
        assert_eq!(hex("-0x0.0p+0").unwrap().to_bits(), (-0_f64).to_bits());
        assert_eq!(hex("0x0.0000000000001p-1022"), Some(f64::from_bits(1)));
        for input in [
            "+0x0.0p+0",
            "0x1.0p+0",
            "0x1.0000000000000p-0",
            "0x1.0000000000000p+1024",
            "0x1.0000000000000p-1023",
            "0x0.0000000000000p-1022",
            "0x1.00000000+0000p+0",
            "nan",
        ] {
            assert_eq!(hex(input), None);
        }
    }

    proptest! {
        #[test]
        fn finite_words_round_trip(bits in any::<u64>()) {
            let sign=if bits>>63==0 {""}else{"-"};
            let exp=(bits>>52)&2047;
            let f=bits&((1<<52)-1);
            prop_assume!(exp<2047);
            let text=match (exp,f){
                (0,0)=>std::format!("{sign}0x0.0p+0"),
                (0,_)=>std::format!("{sign}0x0.{f:013x}p-1022"),
                _=>std::format!("{sign}0x1.{f:013x}p{:+}",exp as i64-1023),
            };
            prop_assert_eq!(hex(&text).map(f64::to_bits),Some(bits));
        }
    }
}
