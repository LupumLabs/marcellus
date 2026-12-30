//! Upward binary64 encoding from an unsigned count of 2^-1074 units.

const HIDDEN: u64 = 1 << 52;
const INFINITY: u64 = 0x7ff0_0000_0000_0000;

/// Above the first binade the leading bit supplies one exponent unit.
/// Incrementing the truncated word also handles carry into the next binade.
pub(crate) fn encode(shift: u64, head: u64, tail: bool) -> Option<u64> {
    if shift > 2045 || head >= 2 * HIDDEN || (shift > 0 && head < HIDDEN) || (shift == 0 && tail) {
        return None;
    }
    let floor = shift * HIDDEN + head;
    let word = if tail { floor + 1 } else { floor };
    if word < INFINITY { Some(word) } else { None }
}
