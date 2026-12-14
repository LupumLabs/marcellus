//! Accumulate fractional reciprocal bounds before rounding each prefix.

pub(crate) const Q: u128 = 1 << 32;

/// Numerators on the common lattice with denominator `Q`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Range {
    pub(crate) lower: u128,
    pub(crate) upper: u128,
}

/// Signed discrepancy and absolute prefix bound in whole reciprocal units.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Bounds {
    pub(crate) lower: i128,
    pub(crate) upper: i128,
    pub(crate) peak: u128,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct State {
    live: Range,
    reference: Range,
    pub(crate) bounds: Bounds,
}

pub(crate) fn zero() -> State {
    let empty = Range { lower: 0, upper: 0 };
    State {
        live: empty,
        reference: empty,
        bounds: Bounds {
            lower: 0,
            upper: 0,
            peak: 0,
        },
    }
}

// At most 2^32 links of at most u64::MAX * Q per endpoint fit in u128.
fn add(sum: Range, term: Range) -> Range {
    Range {
        lower: sum.lower + term.lower,
        upper: sum.upper + term.upper,
    }
}

// Subtract before dividing, and divide before casting. Even for full-width
// inputs the rounded magnitude is at most 2^96.
fn floor_difference(a: u128, b: u128) -> i128 {
    if a < b {
        -(((b - a - 1) / Q + 1) as i128)
    } else {
        ((a - b) / Q) as i128
    }
}

fn magnitude(x: i128) -> u128 {
    if x < 0 { (-x) as u128 } else { x as u128 }
}

pub(crate) fn push(state: State, live: Range, reference: Range) -> State {
    let live = add(state.live, live);
    let reference = add(state.reference, reference);
    let lower = floor_difference(live.lower, reference.upper);
    let upper = -floor_difference(reference.lower, live.upper);
    let mut peak = state.bounds.peak;
    let lo = magnitude(lower);
    let hi = magnitude(upper);
    if peak < lo {
        peak = lo;
    }
    if peak < hi {
        peak = hi;
    }
    State {
        live,
        reference,
        bounds: Bounds { lower, upper, peak },
    }
}
