//! Integer numerators over a common flux denominator.

pub(crate) trait Ring: Sized {
    fn plus(&self, rhs: &Self) -> Self;
    fn minus(&self, rhs: &Self) -> Self;
    fn times(&self, rhs: &Self) -> Self;
}

pub(crate) fn fluctuation<T: Ring>(layers: &T, plane_sum: &T, total: &T) -> T {
    layers.times(plane_sum).minus(total)
}

/// The transverse difference of the potential is (fy, -fx).
pub(crate) fn accumulate<T: Ring>(ax: &T, ay: &T, helicity: &T, fx: &T, fy: &T) -> (T, T, T) {
    let pairing = ax.times(fx).plus(&ay.times(fy));
    (ax.plus(fy), ay.minus(fx), helicity.plus(&pairing))
}
