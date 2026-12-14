use super::{Error, PACKET_BYTES, Q44Phase, profile};
use crate::reference::free_surface as arithmetic;

pub(super) struct Piece {
    pub(super) force_start: Q44Phase,
    pub(super) force_end: Q44Phase,
    pub(super) swap: bool,
}

fn word(bytes: &[u8], offset: usize) -> u64 {
    let mut value = 0;
    let mut index = 0;
    while index < 8 {
        value |= u64::from(bytes[offset + index]) << (8 * index);
        index += 1;
    }
    value
}

fn header(bytes: &[u8]) -> Result<(), Error> {
    let magic = [82, 81, 49, 48, 51, 80, 48, 49];
    let mut index = 0;
    while index < 8 {
        if bytes[index] != magic[index] {
            return Err(Error::Header);
        }
        index += 1;
    }
    if bytes[10] != 1 {
        return Err(Error::Header);
    }
    Ok(())
}

fn reserved(bytes: &[u8]) -> Result<(), Error> {
    let mut index = 44;
    while index < PACKET_BYTES {
        if bytes[index] != 0 {
            return Err(Error::Reserved);
        }
        index += 1;
    }
    Ok(())
}

fn difference(
    force_start: Q44Phase,
    force_end: Q44Phase,
) -> Result<[arithmetic::Signed; 2], Error> {
    let mut values = [arithmetic::decode(0); 2];
    let mut index = 0;
    while index < 2 {
        values[index] = match arithmetic::add(
            arithmetic::decode(force_end.words[index]),
            arithmetic::negate(arithmetic::decode(force_start.words[index])),
        ) {
            Ok(value) => value,
            Err(_) => return Err(Error::Arithmetic),
        };
        index += 1;
    }
    Ok(values)
}

pub(super) fn amplitude(force: Q44Phase) -> Result<(), Error> {
    let values = [
        arithmetic::decode(force.words[0]),
        arithmetic::decode(force.words[1]),
    ];
    // Reject before square; even arbitrary packet bit patterns have bounded paths.
    if values[0].magnitude > u128::from(profile::AMPLITUDE)
        || values[1].magnitude > u128::from(profile::AMPLITUDE)
    {
        return Err(Error::Amplitude);
    }
    let squared = match arithmetic::norm_squared(values) {
        Ok(value) => value,
        Err(_) => return Err(Error::Arithmetic),
    };
    if squared > u128::from(profile::AMPLITUDE) * u128::from(profile::AMPLITUDE) {
        return Err(Error::Amplitude);
    }
    Ok(())
}

pub(super) fn admit(bytes: &[u8], sequence: u16, previous: Q44Phase) -> Result<Piece, Error> {
    if bytes.len() != PACKET_BYTES {
        return Err(Error::PacketSize);
    }
    header(bytes)?;
    if u16::from(bytes[8]) | (u16::from(bytes[9]) << 8) != sequence {
        return Err(Error::Sequence);
    }
    if bytes[11] > 1 {
        return Err(Error::EventEncoding);
    }
    reserved(bytes)?;
    let force_start = Q44Phase::from_words([word(bytes, 12), word(bytes, 20)]);
    let force_end = Q44Phase::from_words([word(bytes, 28), word(bytes, 36)]);
    if force_start.words[0] != previous.words[0] || force_start.words[1] != previous.words[1] {
        return Err(Error::Continuity);
    }
    amplitude(force_start)?;
    amplitude(force_end)?;
    let difference = difference(force_start, force_end)?;
    let squared = match arithmetic::norm_squared(difference) {
        Ok(value) => value,
        Err(_) => return Err(Error::Arithmetic),
    };
    if squared > u128::from(profile::CELL_SLEW) * u128::from(profile::CELL_SLEW) {
        return Err(Error::Slew);
    }
    Ok(Piece {
        force_start,
        force_end,
        swap: bytes[11] == 1,
    })
}
