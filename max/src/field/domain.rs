use super::{FieldError, courant};

/// What bounds one axis of a [`Domain`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[non_exhaustive]
pub enum Ends {
    /// The last cell borders the first.
    Periodic,
    /// Two perfectly conducting walls. The electric field along them and the flux
    /// through them are zero at all times.
    Conducting,
    /// Two openings to the outside: sheets with the impedance `sqrt(μ / ε)` of the
    /// cells beside them, whose conductivity they ignore.
    ///
    /// Where one insulator lies before them they take in a plane wave that comes head
    /// on, but for an error of second order. Of one that comes at an angle `θ` they
    /// reflect `(1 - cos θ) / (1 + cos θ)` of the amplitude, 17 percent at 45 degrees.
    /// A wave in a conductor has another impedance, and they reflect some of any.
    Open,
}

/// A box of `D` axes, 2 or 3, that starts at the origin.
///
/// Lengths are in metres. In two dimensions nothing varies along z, and fluxes and
/// energies are those of a slab one metre deep.
#[derive(Debug, Clone, Copy, PartialEq)]
#[non_exhaustive]
pub struct Domain<const D: usize> {
    /// Finite and above zero.
    pub lengths: [f64; D],
    /// What bounds each axis.
    pub ends: [Ends; D],
}

impl<const D: usize> Domain<D> {
    /// Describe a box in metres with one boundary choice per axis.
    /// [`crate::field::Setup::new`] checks the lengths against the requested grid.
    pub const fn new(lengths: [f64; D], ends: [Ends; D]) -> Self {
        Self { lengths, ends }
    }

    /// Periodic along every axis.
    pub fn periodic(lengths: [f64; D]) -> Self {
        Self::new(lengths, [Ends::Periodic; D])
    }

    /// Open on every side.
    pub fn open(lengths: [f64; D]) -> Self {
        Self::new(lengths, [Ends::Open; D])
    }

    /// Conducting walls on every side.
    pub fn cavity(lengths: [f64; D]) -> Self {
        Self::new(lengths, [Ends::Conducting; D])
    }
}

/// A linear isotropic medium.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct Medium {
    permittivity: f64,
    permeability: f64,
    conductivity: f64,
}

impl Medium {
    /// Free space, with the CODATA 2022 magnetic constant and the exact speed of
    /// light, 299 792 458 m/s.
    pub const VACUUM: Self = Self {
        permittivity: 1.0 / (MAGNETIC_CONSTANT * SPEED_OF_LIGHT * SPEED_OF_LIGHT),
        permeability: MAGNETIC_CONSTANT,
        conductivity: 0.0,
    };

    /// An insulator, with its permittivity in F/m and permeability in H/m, both
    /// finite and above zero.
    ///
    /// # Errors
    ///
    /// [`FieldError::Medium`] otherwise, or if their product is not a normal number.
    pub fn new(permittivity: f64, permeability: f64) -> Result<Self, FieldError> {
        let positive = permittivity > 0.0 && permeability > 0.0;
        // A subnormal product would have lost digits of the speed.
        if positive && (permittivity * permeability).is_normal() {
            Ok(Self {
                permittivity,
                permeability,
                conductivity: 0.0,
            })
        } else {
            Err(FieldError::Medium)
        }
    }

    /// The same medium with a conductivity in S/m, finite and not negative. One below
    /// `1e-307` counts as zero.
    ///
    /// In a solver with time steps `dt` it damps an electric field from about
    /// `2^-53 ε / dt` on; a smaller one only makes heat. Above `2 ε / dt` a field that
    /// no magnetic field drives changes its sign at every step while it decays, and
    /// from about `2^55 ε / dt` on rounding can hide that it decays.
    ///
    /// # Errors
    ///
    /// [`FieldError::Medium`] otherwise.
    pub fn with_conductivity(self, conductivity: f64) -> Result<Self, FieldError> {
        if conductivity.is_finite() && conductivity >= 0.0 {
            let counts = conductivity >= LEAST_CONDUCTIVITY;
            Ok(Self {
                conductivity: if counts { conductivity } else { 0.0 },
                ..self
            })
        } else {
            Err(FieldError::Medium)
        }
    }

    /// In F/m.
    pub fn permittivity(self) -> f64 {
        self.permittivity
    }

    /// In H/m.
    pub fn permeability(self) -> f64 {
        self.permeability
    }

    /// In S/m.
    pub fn conductivity(self) -> f64 {
        self.conductivity
    }

    /// `sqrt(ε / μ)` in S, the inverse of the wave impedance without conductivity.
    ///
    /// Rounds as the scheme does to check its range. A quotient could be beyond it.
    pub(super) fn admittance(self) -> f64 {
        admittance(self.permittivity, self.permeability, f64::sqrt)
    }

    /// The speed of light in the medium without its conductivity, in m/s.
    pub fn speed(self) -> f64 {
        1.0 / (self.permittivity * self.permeability).sqrt()
    }
}

/// In S/m. A quarter of it is still a normal number, as the mean over four cells needs.
const LEAST_CONDUCTIVITY: f64 = 1e-307;
const SPEED_OF_LIGHT: f64 = 299_792_458.0;
const MAGNETIC_CONSTANT: f64 = 1.256_637_061_27e-6;

/// The length of a time step, fixed for the life of a solver.
///
/// The stability limit is `1 / (c sqrt(sum 1 / h²))`, with `c` the speed of light for
/// the least permittivity and permeability of all cells and `h` the spacing of each
/// axis. A step has to stay below it, where the discrete energy bounds the fields. The
/// solver takes the limit to be a part in `2^48` lower, which is more than its rounding.
#[derive(Debug, Clone, Copy, PartialEq)]
#[non_exhaustive]
pub enum TimeStep {
    /// In seconds.
    Fixed(f64),
    /// A fraction of the stability limit, above zero and below one.
    Cfl(f64),
}

impl TimeStep {
    /// In seconds, for a stability `limit` in seconds that is already lowered.
    pub(super) fn seconds(self, limit: f64) -> Result<f64, FieldError> {
        let dt = match self {
            Self::Fixed(dt) => dt,
            Self::Cfl(fraction) => courant::fraction(fraction, limit, f64::next_down, f64::min),
        };
        if courant::admits(dt, limit) {
            Ok(dt)
        } else {
            Err(FieldError::TimeStep { dt, limit })
        }
    }
}

/// Form the reluctivity first, in the same order as the open-boundary
/// range checks in the stepping scheme.
fn admittance<T>(permittivity: T, permeability: T, sqrt: impl FnOnce(T) -> T) -> T
where
    T: From<u8> + std::ops::Div<Output = T> + std::ops::Mul<Output = T>,
{
    sqrt(permittivity * (T::from(1) / permeability))
}
