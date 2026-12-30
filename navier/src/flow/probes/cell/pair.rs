//! The component normal to a wall is zero. Only periodic axes wrap.

/// `cell < count`. The lower face of cell zero is stored, including at a wall.
#[inline]
pub(super) fn faces<T>(
    cell: usize,
    count: usize,
    periodic: bool,
    wall: T,
    read: impl Fn(usize) -> T,
) -> [T; 2] {
    let lower = read(cell);
    let next = cell + 1;
    let upper = if next < count {
        read(next)
    } else if periodic {
        read(0)
    } else {
        wall
    };
    [lower, upper]
}
