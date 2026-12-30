/// CRC-64/XZ: polynomial ECMA-182, reflected, inverted going in and coming out.
///
/// It finds every change confined to 64 consecutive bits.
#[derive(Clone, Copy)]
pub(super) struct Crc64(u64);

static TABLE: [u64; 256] = table();

const fn table() -> [u64; 256] {
    let mut table = [0; 256];
    let mut byte = 0;
    while byte < table.len() {
        let mut remainder = byte as u64;
        let mut bit = 0;
        while bit < 8 {
            remainder = (remainder >> 1) ^ (0xc96c_5795_d787_0f42 * (remainder & 1));
            bit += 1;
        }
        table[byte] = remainder;
        byte += 1;
    }
    table
}

impl Crc64 {
    pub(super) const EMPTY: Self = Self(u64::MAX);

    pub(super) fn add(&mut self, bytes: &[u8]) {
        for &byte in bytes {
            self.0 = TABLE[usize::from(self.0 as u8 ^ byte)] ^ (self.0 >> 8);
        }
    }

    pub(super) fn sum(self) -> u64 {
        !self.0
    }

    pub(super) fn accepts(self, word: u64) -> bool {
        self.sum() == word
    }
}

#[test]
fn crc_matches_the_published_check_value() {
    let mut crc = Crc64::EMPTY;
    assert_eq!(crc.sum(), 0);
    crc.add(b"1234");
    crc.add(b"56789");
    assert_eq!(crc.sum(), 0x995d_c9bb_df19_39fa);
}
