//! Arithmetic boundary between the field scans and the stability policy.
//! The extracted policy runs over the same directed kernels as `Scaled`.

/// Nonnegative magnitudes. Round up unless the result is a denominator.
pub(crate) trait Bound: Copy {
    fn add(self, rhs: Self) -> Self;
    fn mul(self, rhs: Self) -> Self;
    fn div(self, rhs: Self) -> Self;
    fn max(self, rhs: Self) -> Self;
    fn hypot(self, rhs: Self) -> Self;
    fn sqrt(self) -> Self;
    fn sqrt_down(self) -> Self;
    fn cbrt(self) -> Self;
    fn cbrt_down(self) -> Self;
}

pub(super) struct Channels<T> {
    pub(super) advection: T,
    pub(super) viscosity: T,
    pub(super) diffusivity: T,
    pub(super) drag: T,
    /// Square root of G. Squaring it before combining terms can overflow binary64.
    pub(super) change_root: T,
    pub(super) flux: T,
}

pub(super) struct Region<T> {
    pub(super) real: T,
    pub(super) imaginary_squared: T,
    pub(super) change_weight: T,
}

pub(super) fn inverse_limit<T: Bound>(rates: Channels<T>, region: Region<T>) -> T {
    let damping = rates.viscosity.add(rates.drag).max(rates.diffusivity);
    let growth = region
        .change_weight
        .sqrt()
        .mul(rates.change_root.hypot(rates.flux));
    let imaginary = rates
        .advection
        .add(growth)
        .div(region.imaginary_squared.sqrt_down());
    damping.div(region.real).hypot(imaginary)
}

/// Include both the mathematical quotient and the inverse spacing used
/// by the stencil. Only a finite reciprocal can contribute a finite rate.
pub(super) fn advection<T: Bound>(sum: T, speed: T, spacing: T, inverse: Option<T>) -> T {
    let exact = speed.div(spacing);
    let term = match inverse {
        Some(g) => exact.max(g.mul(speed)),
        None => exact,
    };
    sum.add(term)
}

/// Accumulate before applying the common factor of four. The stencil
/// coefficient can underflow even when the mathematical term does not.
pub(super) fn diffusion<T: Bound>(sum: T, rate: T, spacing: T, stencil: T) -> T {
    let exact = rate.div(spacing).div(spacing);
    sum.add(exact.max(stencil))
}

/// The open face and the peak over all faces seen in the ordered merge.
pub(crate) struct DragRates<T> {
    current: T,
    pub(crate) peak: T,
}

impl<T: Bound> DragRates<T> {
    pub(crate) fn empty(zero: T) -> Self {
        Self {
            current: zero,
            peak: zero,
        }
    }

    pub(crate) fn include(self, same_face: bool, rate: T) -> Self {
        let current = if same_face {
            self.current.add(rate)
        } else {
            rate
        };
        Self {
            current,
            peak: self.peak.max(current),
        }
    }
}

/// The mathematical pull can exceed binary64. A finite rounded pull
/// can exceed the mathematical one in the subnormal range.
pub(crate) fn drag_pull<T: Bound>(peak: T, rate: T, distance: T, applied: Option<T>) -> T {
    let peak = peak.max(rate.mul(distance));
    match applied {
        Some(pull) => peak.max(pull),
        None => peak,
    }
}

/// The buoyancy kernel averages a pair of cells using a rounded half
/// coefficient. Doubling it can exceed the supplied magnitude.
pub(crate) fn buoyancy_norm<T: Bound>(sum: T, magnitude: T, half: T, two: T) -> T {
    sum.hypot(magnitude.max(two.mul(half)))
}

/// Take the root before summing over axes. This also covers injection
/// at a corner, even when the unscaled sum exceeds binary64.
pub(crate) fn injection<T: Bound>(sum: T, flux: T, spacing: T, applied: Option<T>) -> T {
    let rate = flux.div(spacing);
    let bound = match applied {
        Some(rounded) => rate.max(rounded),
        None => rate,
    };
    sum.add(bound.cbrt())
}

pub(super) fn flux_change<T: Bound>(sum: T, injection: T, spacing: T) -> T {
    sum.hypot(injection.div(spacing.cbrt_down()))
}

/// The spatial peak excludes the uniform pressure gradient between walls.
pub(super) fn spatial_change<T: Bound>(sum: T, peak: T, spacing: T) -> T {
    sum.hypot(peak.div(spacing).sqrt())
}

/// Corrections to the mathematical buoyancy product on one axis.
/// Endpoints are magnitudes after subtracting the signed reference.
pub(crate) enum Push<T> {
    Periodic {
        buoyancy: [T; 2],
        applied: [T; 2],
    },
    Walled {
        force: T,
        variation: Option<WallVariation<T>>,
    },
}

pub(crate) struct WallVariation<T> {
    pub(crate) slope: T,
    pub(crate) residual: [T; 2],
}

pub(crate) fn bound_push<T: Bound>(sum: T, coefficient: T, amplitude: T, terms: Push<T>) -> (T, T) {
    let exact = coefficient.mul(amplitude);
    let (bound, applied) = match terms {
        Push::Periodic {
            buoyancy: [lo, hi],
            applied: [a, b],
        } => (exact.max(lo).max(hi), a.max(b)),
        Push::Walled { force, variation } => {
            let bound = match variation {
                Some(WallVariation {
                    slope,
                    residual: [lo, hi],
                }) => exact.max(slope.mul(amplitude)).max(lo).max(hi),
                None => exact,
            };
            (bound, force)
        }
    };
    (sum.hypot(bound), applied)
}

/// Terms for the two competing bounds on the change in velocity.
/// Sum the force and buoyancy squares together, the applied squares separately.
pub(super) struct Change<T> {
    pub(super) force: T,
    pub(super) buoyancy: T,
    pub(super) applied: T,
}

pub(super) fn change_axis<T: Bound>(
    force: T,
    buoyancy_root: T,
    applied: T,
    spacing: T,
) -> Change<T> {
    let width = spacing.sqrt_down();
    Change {
        force: force.sqrt().div(width),
        buoyancy: buoyancy_root.div(width),
        applied: applied.sqrt().div(width),
    }
}

/// A cell can receive the source and all incident wall fluxes at once.
pub(crate) fn source_injection<T: Bound>(walls: T, source: Option<T>) -> T {
    match source {
        Some(rate) => walls.add(rate.cbrt()),
        None => walls,
    }
}
