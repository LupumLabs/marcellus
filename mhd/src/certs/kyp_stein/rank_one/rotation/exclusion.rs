//! A separating vector for an entire rotation cell and ratio interval.

use super::cell::{CellError, CutRange, RotationCell, locate_cell};
use super::kernel::Position;

/// Principal block at the upper frequency.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PencilBlock {
    /// Indices 1 and 4, followed by the scale coordinate.
    Block14,
    /// Indices 2 and 3, followed by the scale coordinate.
    Block23,
}

/// An untrusted trial vector for a lifted three by three matrix.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct CellProbe {
    /// Which upper-frequency block must fail.
    pub block: PencilBlock,
    /// First physical component.
    pub x: i16,
    /// Second physical component.
    pub y: i16,
    /// Scale component.
    pub z: i16,
    /// Lower bound for Y when yz > 0, upper bound when yz < 0.
    pub cut: i16,
}

/// Failure to exclude a rotation cell.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ExclusionError {
    /// A coefficient grid needs a positive denominator.
    ZeroGrid,
    /// The cell or cut is outside the chart.
    Cell(CellError),
    /// The proposed cut or vector fails to separate. Feasibility remains open.
    Inconclusive,
}

fn supports_cut(range: CutRange, yz: i128) -> bool {
    if yz > 0 {
        !matches!(range.at_minimum(), Position::Above)
    } else if yz < 0 {
        !matches!(range.at_maximum(), Position::Below)
    } else {
        true
    }
}

fn support(weight: i128, lo: i16, hi: i16) -> i128 {
    let end = if weight < 0 { lo } else { hi };
    weight * end as i128
}

// Maximize the affine part after collecting repeated coordinates. The
// coefficient of Z in block 14 can change sign between the two endpoints.
fn affine(cell: RotationCell, p: CellProbe, rate: i128) -> i128 {
    let lo = cell.lo;
    let hi = cell.hi;
    let x = p.x as i128;
    let y = p.y as i128;
    let z = p.z as i128;
    let a = rate * x * x;
    let b = rate * x * y;
    let d = rate * y * y;
    let e = 150 * x * z;
    match p.block {
        PencilBlock::Block14 => {
            support(a + e, lo.z, hi.z) + support(b, lo.h, hi.h)
                - a * lo.p as i128
                - d * lo.b as i128
        }
        PencilBlock::Block23 => {
            a * hi.p as i128
                + support(b, lo.k, hi.k)
                + d * (hi.b as i128 - lo.z as i128)
                + support(e, lo.v, hi.v)
        }
    }
}

// Multiply the quadratic form by 20 times the grid denominator. At ratios
// 1 and 11/10 the squared-frequency ceilings are cap/640 and cap/528.
// Even before validation the cleared scores have magnitude below 2^88.
fn separates(cell: RotationCell, p: CellProbe, grid: u16, cap: u16, yz: i128) -> bool {
    let n = grid as i128;
    let x = p.x as i128;
    let y = p.y as i128;
    let z = p.z as i128;
    let base = n * (28 * y * y - 20 * x * x) - 150 * yz * p.cut as i128;
    let scale = 75 * n * cap as i128 * z * z;
    640 * (base + affine(cell, p, 80)) + scale < 0 && 528 * (base + affine(cell, p, 88)) + scale < 0
}

/// Exclude every compatible PSD witness in this closed real cell for
/// 1 ≤ ρ ≤ 11/10 and cost ≤ cap_tenths/10. Cell entries and cut use units
/// of 1/grid. Both endpoint scores must be strictly negative.
pub fn verify_cell_exclusion(
    cell: RotationCell,
    grid: u16,
    cap_tenths: u16,
    probe: CellProbe,
) -> Result<(), ExclusionError> {
    if grid == 0 {
        return Err(ExclusionError::ZeroGrid);
    }
    let range = match locate_cell(cell, probe.cut) {
        Ok(range) => range,
        Err(error) => return Err(ExclusionError::Cell(error)),
    };
    let yz = probe.y as i128 * probe.z as i128;
    if supports_cut(range, yz) && separates(cell, probe, grid, cap_tenths, yz) {
        Ok(())
    } else {
        Err(ExclusionError::Inconclusive)
    }
}
