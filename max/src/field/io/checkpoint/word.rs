//! The running checksum covers the data words of all sections, skipping the seals.

use super::Crc64;

pub(super) fn encode(crc: &mut Crc64, word: u64) -> [u8; 8] {
    let bytes = word.to_le_bytes();
    crc.add(&bytes);
    bytes
}

pub(super) fn decode(crc: &mut Crc64, bytes: [u8; 8]) -> u64 {
    crc.add(&bytes);
    u64::from_le_bytes(bytes)
}

pub(super) fn seal(crc: Crc64) -> [u8; 8] {
    crc.sum().to_le_bytes()
}

pub(super) fn accepts(crc: Crc64, bytes: [u8; 8]) -> bool {
    u64::from_le_bytes(bytes) == crc.sum()
}
