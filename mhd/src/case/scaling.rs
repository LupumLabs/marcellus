//! Squared fields avoid a rounding boundary before the final square root.

pub(crate) trait Scalar: Sized {
    fn times(&self, rhs: &Self) -> Self;
    fn over(&self, rhs: &Self) -> Self;
}

/// Kinematic viscosity and squared imposed induction.
pub(crate) fn hartmann<T: Scalar>(
    length: &T,
    speed: &T,
    density: &T,
    ha: &T,
    interaction: &T,
    sigma: &T,
) -> (T, T) {
    let rate = interaction.times(speed);
    (
        rate.times(length).over(&ha.times(ha)),
        rate.times(density).over(&sigma.times(length)),
    )
}

pub(crate) fn diffusivity<T: Scalar>(length: &T, speed: &T, rm: &T) -> T {
    length.times(speed).over(rm)
}

/// Squared guide field and squared Hall coefficient for nonnegative Hall length.
pub(crate) fn wave<T: Scalar>(
    speed: &T,
    density: &T,
    rm: &T,
    lundquist: &T,
    hall_length: &T,
    permeability: &T,
) -> (T, T) {
    let mu_rho = permeability.times(density);
    let alfven = lundquist.times(speed).over(rm);
    (
        alfven.times(&alfven).times(&mu_rho),
        hall_length.times(hall_length).over(&mu_rho),
    )
}

pub(crate) fn conductivity<T: Scalar>(rm: &T, mu: &T, speed: &T, length: &T) -> T {
    rm.over(&mu.times(speed).times(length))
}
