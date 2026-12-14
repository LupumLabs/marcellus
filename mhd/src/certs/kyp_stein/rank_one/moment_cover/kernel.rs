//! Closed boxes for the fixed-price degree-two certificate.

/// Both axes use this denominator. It accommodates all archived bisections.
pub const GRID: u32 = 192_000;

/// Closed interval in grid units.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Span {
    /// Inclusive lower endpoint.
    pub lo: u32,
    /// Inclusive upper endpoint.
    pub hi: u32,
}

/// Parameter domain of one common moment matrix.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Cell {
    /// Speed ratio.
    pub rho: Span,
    /// Transverse ratio V/Z.
    pub t: Span,
}

/// Regions at the rational ceiling 229268907503 / 10⁹.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Region {
    /// A, all transverse ratios at speeds from 503/500.
    Fast,
    /// B, through t = 3/10 at lower speeds.
    Low,
    /// C, from t = 379/1000 at lower speeds.
    High,
    /// Independent pilot rectangle.
    Pilot,
    /// The single pair (51/50, 17/50).
    Slice,
}

/// Ratio to bisect.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Axis {
    /// Speed ratio.
    Speed,
    /// Transverse ratio.
    Transverse,
}

/// Fixed roots prevent a proposed cover from narrowing its own obligation.
pub fn root(region: Region) -> Cell {
    let slow = Span {
        lo: GRID,
        hi: 193_152,
    };
    match region {
        Region::Fast => Cell {
            rho: Span {
                lo: 193_152,
                hi: 211_200,
            },
            t: Span {
                lo: 38_400,
                hi: 89_600,
            },
        },
        Region::Low => Cell {
            rho: slow,
            t: Span {
                lo: 38_400,
                hi: 57_600,
            },
        },
        Region::High => Cell {
            rho: slow,
            t: Span {
                lo: 72_768,
                hi: 89_600,
            },
        },
        Region::Pilot => Cell {
            rho: Span {
                lo: 193_152,
                hi: 195_840,
            },
            t: Span {
                lo: 57_600,
                hi: 72_960,
            },
        },
        Region::Slice => Cell {
            rho: Span {
                lo: 195_840,
                hi: 195_840,
            },
            t: Span {
                lo: 65_280,
                hi: 65_280,
            },
        },
    }
}

/// Both children include the cut. Reject splits that cannot shrink both.
pub fn bisect(cell: Cell, axis: Axis) -> Option<(Cell, Cell)> {
    let span = match axis {
        Axis::Speed => cell.rho,
        Axis::Transverse => cell.t,
    };
    if span.lo >= span.hi {
        return None;
    }
    let mid = span.lo + (span.hi - span.lo) / 2;
    if mid == span.lo {
        return None;
    }
    let mut left = cell;
    let mut right = cell;
    match axis {
        Axis::Speed => {
            left.rho.hi = mid;
            right.rho.lo = mid;
        }
        Axis::Transverse => {
            left.t.hi = mid;
            right.t.lo = mid;
        }
    }
    Some((left, right))
}
