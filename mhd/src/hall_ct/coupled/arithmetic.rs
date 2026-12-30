//! Scalar operations shared by the scaled runtime and the exact Lean interpretation.
//! Preserve the grouping of compensated reductions, including the fused four-term sum.

pub(crate) trait Scalar: Copy {
    fn plus(self, other: Self) -> Self;
    fn times(self, other: Self) -> Self;
    fn sum4(a: Self, b: Self, c: Self, d: Self) -> Self;
    fn difference(a: Self, b: Self, c: Self, d: Self) -> Self;
}

/// Doubled edge voltage from the two incident faces of each transverse component.
pub(crate) fn motion<T: Scalar>(left: T, u: T, um: T, right: T, v: T, vm: T) -> T {
    T::difference(left, u.plus(um), right, v.plus(vm))
}

pub(crate) fn balance<T: Scalar>(kinetic: T, magnetic: T, viscous: T, resistive: T) -> T {
    T::sum4(kinetic, magnetic, viscous, resistive)
}

/// Common denominator and numerators of the transverse inverse. The u-spin term is subtracted.
pub(crate) struct Inverse<T> {
    pub(crate) denominator: T,
    pub(crate) u_diag: T,
    pub(crate) u_spin: T,
    pub(crate) ub_diag: T,
    pub(crate) ub_spin: T,
    pub(crate) b_diag: T,
    pub(crate) b_spin: T,
}

pub(crate) fn inverse<T: Scalar>(u: T, b: T, gamma: T, beta: T) -> Inverse<T> {
    let g2 = gamma.times(gamma);
    let delta = u.times(b).plus(g2);
    let c = u.times(beta);
    Inverse {
        denominator: delta.times(delta).plus(c.times(c)),
        u_diag: delta.times(b).plus(c.times(beta)),
        u_spin: g2.times(beta),
        ub_diag: gamma.times(delta),
        ub_spin: gamma.times(c),
        b_diag: u.times(delta),
        b_spin: u.times(c),
    }
}
