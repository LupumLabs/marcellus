//! Integer decisions on untrusted checkpoint words.

const OVERHEAD: u64 = 104;
const SIGN: u64 = 1 << 63;
const INFINITY: u64 = 0x7ff0_0000_0000_0000;

/// Division keeps the length check defined for arbitrary declared counts.
pub(crate) fn fits(sites: u64, stride: u64, cap: u64, bytes: u64) -> bool {
    sites > 0
        && sites <= cap
        && stride > 0
        && bytes >= OVERHEAD
        && sites <= (bytes - OVERHEAD) / stride
}

pub(crate) fn finite(word: u64) -> bool {
    word & !SIGN < INFINITY
}

/// Either encoding of zero anchors kinematic pressure.
pub(crate) fn gauge(word: u64) -> bool {
    word == 0 || word == SIGN
}

/// Inclusive comparison of nonnegative finite binary64 values. A sign
/// bit is permitted only on zero, whose two encodings compare equally.
pub(crate) fn within(measured: u64, limit: u64) -> bool {
    (measured < INFINITY || measured == SIGN)
        && (limit < INFINITY || limit == SIGN)
        && (measured & !SIGN) <= (limit & !SIGN)
}
