//! Exact integer integrals of a periodic, piecewise constant profile.
//! The caller checks the period size, width and unwrapped time bounds.

#[derive(Clone, Copy, Debug)]
pub(crate) struct Segment {
    pub(crate) before: u128,
    pub(crate) height: u64,
}

pub(crate) fn extend(before: u128, height: u64) -> u128 {
    before + height as u128
}

// With t < 2^51 and heights below 2^64 the integral is below 2^115.
pub(crate) fn primitive(bins: &[Segment], sum: u128, width: u32, t: u64) -> u128 {
    let count = bins.len() as u64;
    let width = width as u64;
    let whole = t / width;
    let laps = whole / count;
    let bin = bins[(whole % count) as usize];
    (laps as u128 * sum + bin.before) * width as u128 + (t % width) as u128 * bin.height as u128
}

pub(crate) fn integral(bins: &[Segment], sum: u128, width: u32, start: u64, length: u64) -> u128 {
    primitive(bins, sum, width, start + length) - primitive(bins, sum, width, start)
}

pub(crate) mod enclosure;

pub(crate) struct Column<'a> {
    pub(crate) bins: &'a [Segment],
    pub(crate) sum: u128,
}

pub(crate) fn integrals(
    low: Column<'_>,
    high: Column<'_>,
    n: u32,
    bins: u16,
    periods: u32,
    phase: u64,
    center: u32,
) -> (u128, u128, u64) {
    let w = enclosure::window(n, bins, periods, phase, center);
    let a = integral(low.bins, low.sum, n, w.start, w.length);
    let b = integral(high.bins, high.sum, n, w.start, w.length);
    (a, b, w.length)
}

pub(crate) mod construction;

pub(crate) fn evaluate(
    low: Column<'_>,
    high: Column<'_>,
    n: u32,
    bins: u16,
    periods: u32,
    phase: u64,
    center: u32,
) -> enclosure::Band {
    let (a, b, len) = integrals(low, high, n, bins, periods, phase, center);
    enclosure::outward(a, b, len)
}
