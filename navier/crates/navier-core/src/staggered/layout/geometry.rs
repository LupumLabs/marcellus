//! Row-major offsets for a validated shape. Each padded axis has one ghost
//! on either side. A dense cell field has neither.

/// The padded component must fit the allocation limit in entries.
pub(super) fn fits(cells: &[usize], limit: usize) -> bool {
    let mut size = 1usize;
    for &n in cells {
        let Some(width) = n.checked_add(2) else {
            return false;
        };
        let Some(product) = size.checked_mul(width) else {
            return false;
        };
        size = product;
    }
    size <= limit
}

/// The whole padded block from zero, or a stride from the next axis.
#[inline]
pub(super) fn span<const D: usize>(cells: &[usize; D], mut first: usize) -> usize {
    let mut size = 1;
    while first < D {
        size *= cells[first] + 2;
        first += 1;
    }
    size
}

/// A cell and its low face have the same logical index.
#[inline]
pub(super) fn offset<const D: usize>(
    cells: &[usize; D],
    index: &[usize; D],
    padded: bool,
) -> usize {
    let ghost = if padded { 1 } else { 0 };
    let mut at = 0;
    let mut axis = 0;
    while axis < D {
        at = at * (cells[axis] + 2 * ghost) + index[axis] + ghost;
        axis += 1;
    }
    at
}

/// Invert one digit of a padded offset known to hold data.
#[inline]
pub(super) fn coordinate(at: usize, stride: usize, n: usize) -> usize {
    at / stride % (n + 2) - 1
}

#[inline]
pub(super) fn contains<const D: usize>(cells: &[usize; D], index: &[usize; D]) -> bool {
    let mut axis = 0;
    while axis < D {
        if index[axis] >= cells[axis] {
            return false;
        }
        axis += 1;
    }
    true
}
