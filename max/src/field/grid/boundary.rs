//! Incidence on one axis. A grid has positive cell counts and room for both ghosts.

use std::ops::Range;

use super::Ends;

/// Tangential edges and normal faces lie on the endpoint planes.
pub(super) fn span(ends: Ends, cells: usize, on_planes: bool) -> Range<usize> {
    match (on_planes, ends) {
        (true, Ends::Conducting) => 1..cells,
        (true, Ends::Open) => 0..cells + 1,
        _ => 0..cells,
    }
}

/// The upper plane of a cell, identifying the periodic seam with plane zero.
pub(super) fn upper(ends: Ends, cells: usize, cell: usize) -> usize {
    let plane = cell + 1;
    if plane == cells && matches!(ends, Ends::Periodic) {
        0
    } else {
        plane
    }
}

/// Cells on the lower and upper sides of an active plane, in that order.
pub(super) fn beside(ends: Ends, cells: usize, plane: usize) -> [Option<usize>; 2] {
    let lower = match (plane, ends) {
        (0, Ends::Periodic) => Some(cells - 1),
        (0, _) => None,
        _ => Some(plane - 1),
    };
    let upper = if plane < cells { Some(plane) } else { None };
    [lower, upper]
}

pub(super) fn opening(ends: Ends, cells: usize, plane: usize) -> bool {
    matches!(ends, Ends::Open) && (plane == 0 || plane == cells)
}

fn varies((ends, cells): (Ends, usize)) -> bool {
    cells != 1 || matches!(ends, Ends::Open)
}

/// A face must exist and some pair of its opposite edges must be free to differ.
pub(super) fn carries_flux(
    (ends, cells): (Ends, usize),
    first: (Ends, usize),
    second: (Ends, usize),
) -> bool {
    let walls = cells == 1 && matches!(ends, Ends::Conducting);
    !walls && (varies(first) || varies(second))
}

#[cfg(feature = "field-io")]
pub(super) fn closes_flux(first: Ends, second: Ends) -> bool {
    !matches!(first, Ends::Open) && !matches!(second, Ends::Open)
}
