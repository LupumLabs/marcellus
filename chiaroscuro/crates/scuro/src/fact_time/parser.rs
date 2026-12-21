use super::{FactTime, FactTimeBasis};
use crate::{CivilDate, Month};

pub(super) fn parse_fact_time(value: &str) -> Option<FactTime> {
    let (local, basis) = value
        .strip_suffix('Z')
        .map_or((value, FactTimeBasis::Local), |local| {
            (local, FactTimeBasis::Utc)
        });
    let [
        y0,
        y1,
        y2,
        y3,
        b'-',
        m0,
        m1,
        b'-',
        d0,
        d1,
        b'T',
        h0,
        h1,
        b':',
        min0,
        min1,
        b':',
        s0,
        s1,
        suffix @ ..,
    ] = local.as_bytes()
    else {
        return None;
    };

    let year = four_digits(*y0, *y1, *y2, *y3)?;
    let month = Month::new(two_digits(*m0, *m1)?).ok()?;
    let day = two_digits(*d0, *d1)?;
    let date = CivilDate::new(year, month, day).ok()?;
    let hour = two_digits(*h0, *h1)?;
    let minute = two_digits(*min0, *min1)?;
    let second = two_digits(*s0, *s1)?;
    let nanosecond = parse_fraction(suffix)?;
    FactTime::new(date, hour, minute, second, nanosecond, basis).ok()
}

fn parse_fraction(suffix: &[u8]) -> Option<u32> {
    if suffix.is_empty() {
        return Some(0);
    }
    let [b'.', digits @ ..] = suffix else {
        return None;
    };
    if !(1..=9).contains(&digits.len()) || digits.last() == Some(&b'0') {
        return None;
    }

    let mut nanosecond = 0u32;
    for digit in digits {
        nanosecond = nanosecond * 10 + u32::from(as_digit(*digit)?);
    }
    for _ in digits.len()..9 {
        nanosecond *= 10;
    }
    Some(nanosecond)
}

fn two_digits(a: u8, b: u8) -> Option<u8> {
    Some(as_digit(a)? * 10 + as_digit(b)?)
}

fn four_digits(a: u8, b: u8, c: u8, d: u8) -> Option<u16> {
    Some(
        u16::from(as_digit(a)?) * 1000
            + u16::from(as_digit(b)?) * 100
            + u16::from(as_digit(c)?) * 10
            + u16::from(as_digit(d)?),
    )
}

fn as_digit(byte: u8) -> Option<u8> {
    byte.checked_sub(b'0').filter(|digit| *digit <= 9)
}
