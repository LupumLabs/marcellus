//! Integer phase reduction, directed division and interval prefixes.

/// A closed interval of reciprocal material values in numerator units.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Band {
    /// Lower endpoint.
    pub lower: u64,
    /// Upper endpoint.
    pub upper: u64,
}

#[derive(Clone, Copy)]
pub(crate) struct Window {
    pub(crate) start: u64,
    pub(crate) length: u64,
}

// One bin occupies n ticks. Reduce before multiplying by the bin count.
// A center at zero starts at node n-1. Never wrap the right endpoint.
pub(crate) fn window(n: u32, bins: u16, periods: u32, phase: u64, center: u32) -> Window {
    let left = if center == 0 { n - 1 } else { center - 1 };
    let offset = left as u64 * periods as u64 % n as u64;
    Window {
        start: offset * bins as u64 + phase,
        length: 2 * periods as u64 * bins as u64,
    }
}

// The sums are positive and at most length * u64::MAX.
pub(crate) fn outward(low: u128, high: u128, length: u64) -> Band {
    Band {
        lower: (low / length as u128) as u64,
        upper: ((high - 1) / length as u128 + 1) as u64,
    }
}

/// Cumulative discrete minus reference resistance on one connected chain.
/// Multiply by the physical resistance unit to obtain physical bounds.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Drift {
    /// Lower bound on the signed discrepancy over the complete chain.
    pub lower: i128,
    /// Upper bound on the signed discrepancy over the complete chain.
    pub upper: i128,
    /// Upper bound on absolute discrepancy at every prefix including the total.
    pub peak: u128,
}

fn magnitude(x: i128) -> u128 {
    if x < 0 { (-x) as u128 } else { x as u128 }
}

// At most u32::MAX links, each drift strictly below 2^64 in magnitude.
#[allow(dead_code)] // Extracted baseline for the prefix refinement theorem.
pub(crate) fn push(d: Drift, live: Band, reference: Band) -> Drift {
    let lower = d.lower + (live.lower as i128 - reference.upper as i128);
    let upper = d.upper + (live.upper as i128 - reference.lower as i128);
    let mut peak = d.peak;
    let lo = magnitude(lower);
    let hi = magnitude(upper);
    if peak < lo {
        peak = lo;
    }
    if peak < hi {
        peak = hi;
    }
    Drift { lower, upper, peak }
}
