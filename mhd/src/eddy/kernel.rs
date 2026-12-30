//! Common arithmetic for the rational step and the extracted SI equations.

pub(crate) trait Scalar: Sized {
    fn plus(&self, rhs: &Self) -> Self;
    fn minus(&self, rhs: &Self) -> Self;
    fn times(&self, rhs: &Self) -> Self;
    fn over(&self, rhs: &Self) -> Self;
    fn same(&self, rhs: &Self) -> bool;
}

/// Solve for the increment from the old current to the midpoint.
pub(crate) fn coefficient<T: Scalar>(l: &T, r: &T, dt: &T) -> T {
    l.plus(l).plus(&dt.times(r))
}

pub(crate) fn load<T: Scalar>(drive: &T, drop: &T, dt: &T) -> T {
    dt.times(&drive.minus(drop))
}

pub(crate) fn step<T: Scalar>(before: &T, increment: &T) -> (T, T) {
    let mid = before.plus(increment);
    let after = mid.plus(increment);
    (mid, after)
}

pub(crate) fn faraday<T: Scalar>(before: &T, after: &T, dt: &T, induced: &T) -> bool {
    before.minus(after).same(&dt.times(induced))
}

pub(crate) fn restored<T: Scalar>(
    g: &T,
    drop: &T,
    source: &T,
    motion: &T,
    induced: &T,
    current: &T,
) -> bool {
    g.times(&drop.plus(source).plus(motion).plus(induced))
        .same(current)
}

pub(crate) fn heat<T: Scalar>(dt: &T, i: &T, g: &T) -> T {
    dt.times(i).times(i).over(g)
}

/// The two heat views describe one loss.
pub(crate) fn balanced<T: Scalar>(
    source: &T,
    mechanical: &T,
    magnetic: &T,
    links: &T,
    cells: &T,
) -> bool {
    links.same(cells) && source.same(&mechanical.plus(magnetic).plus(links))
}
