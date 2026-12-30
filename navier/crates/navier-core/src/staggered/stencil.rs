//! Row arithmetic shared by the floating kernels and the exact stencils.

use core::ops::{Add, Mul, Sub};

/// Minus the divergence of two centred fluxes. Each average contributes a half.
#[inline]
pub(super) fn convection<T>(
    [down, u, up]: [T; 3],
    [l0, l1]: [T; 2],
    [u0, u1]: [T; 2],
    quarter: T,
) -> T
where
    T: Copy + Add<Output = T> + Sub<Output = T> + Mul<Output = T>,
{
    let inflow = (l0 + l1) * (down + u);
    let outflow = (u0 + u1) * (u + up);
    quarter * (inflow - outflow)
}

/// Forward difference for divergence, pressure gradient and linear drag.
#[inline]
pub(super) fn difference<T: Sub<Output = T> + Mul<Output = T>>(factor: T, low: T, high: T) -> T {
    factor * (high - low)
}

/// One axis of the viscous or scalar diffusion operator.
#[inline]
pub(super) fn diffusion<T>(rate: T, [down, u, up]: [T; 3]) -> T
where
    T: Copy + Add<Output = T> + Sub<Output = T> + Mul<Output = T>,
{
    rate * ((up - u) + (down - u))
}

/// A fixed value is met halfway to the ghost. An unforced ghost has zero jump.
#[inline]
pub(super) fn ghost<T>(beside: T, held: Option<T>) -> T
where
    T: From<u8> + Sub<Output = T> + Mul<Output = T>,
{
    match held {
        Some(wall) => T::from(2) * wall - beside,
        None => beside,
    }
}

/// A row runs along the last axis (`None`) and has a fixed coordinate on every other axis.
#[inline]
pub(super) fn at_wall(fixed: Option<usize>, width: usize, plane: usize) -> core::ops::Range<usize> {
    match fixed {
        None => plane..plane + 1,
        Some(index) if index == plane => 0..width,
        Some(_) => 0..0,
    }
}

/// The uniform part is combined with the drive, or balanced by pressure.
#[inline]
pub(super) fn buoyancy<T>(half: T, below: T, above: T, neutral: T) -> T
where
    T: Copy + Add<Output = T> + Sub<Output = T> + Mul<Output = T>,
{
    half * ((below - neutral) + (above - neutral))
}

/// Only the two end cells receive a last-axis wall flux.
#[inline]
pub(super) fn end_flux<T: From<u8>>(j: usize, last: usize, lower: T, upper: T) -> T {
    if j == 0 {
        lower
    } else if j == last {
        upper
    } else {
        T::from(0)
    }
}

/// Subtracts one component of the pressure gradient from a moving row.
#[inline]
pub(super) fn subtract_row<T>(factor: T, below: &[T], own: &[T], out: &mut [T])
where
    T: Copy + Sub<Output = T> + Mul<Output = T>,
{
    let n = out.len();
    let (below, own) = (&below[..n], &own[..n]);
    for x in 0..n {
        out[x] = out[x] - difference(factor, below[x], own[x]);
    }
}

/// A periodic last-axis row starts with the jump across the seam.
#[inline]
pub(super) fn subtract_periodic<T>(factor: T, own: &[T], out: &mut [T])
where
    T: Copy + Sub<Output = T> + Mul<Output = T>,
{
    let n = out.len();
    let own = &own[..n];
    out[0] = out[0] - difference(factor, own[n - 1], own[0]);
    subtract_row(factor, own, &own[1..], &mut out[1..]);
}

/// Start each cell at positive zero and accumulate in axis order.
#[inline]
#[expect(
    clippy::needless_range_loop,
    reason = "Both indices also address the face rows. Aeneas cannot lower enumerate on IterMut."
)]
pub(super) fn divergence_row<T, const D: usize>(
    out: &mut [T],
    inverse: [T; D],
    faces: impl Fn(usize, usize) -> (T, T),
) where
    T: Copy + From<u8> + Add<Output = T> + Sub<Output = T> + Mul<Output = T>,
{
    let n = out.len();
    for x in 0..n {
        let mut sum = T::from(0);
        for a in 0..D {
            let (low, high) = faces(a, x);
            sum = sum + difference(inverse[a], low, high);
        }
        out[x] = sum;
    }
}

/// Add one direction of convection to each running face or cell rate.
#[inline]
#[expect(
    clippy::needless_range_loop,
    reason = "The offset selects all seven samples. Aeneas cannot lower enumerate on IterMut."
)]
pub(super) fn convection_row<T>(
    out: &mut [T],
    quarter: T,
    samples: impl Fn(usize) -> ([T; 3], [T; 2], [T; 2]),
) where
    T: Copy + Add<Output = T> + Sub<Output = T> + Mul<Output = T>,
{
    let n = out.len();
    for x in 0..n {
        let (carried, lower, upper) = samples(x);
        out[x] = out[x] + convection(carried, lower, upper, quarter);
    }
}

/// Diffusion adds one sum to the existing rate, after reducing every axis.
#[inline]
#[expect(
    clippy::needless_range_loop,
    reason = "The axis selects the matching rate and both neighbor rows in the captured fold."
)]
pub(super) fn viscosity_row<T, const D: usize>(
    out: &mut [T],
    own: &[T],
    rates: [T; D],
    neighbors: impl Fn(usize, usize) -> (T, T),
) where
    T: Copy + From<u8> + Add<Output = T> + Sub<Output = T> + Mul<Output = T>,
{
    let n = out.len();
    for x in 0..n {
        let mut sum = T::from(0);
        for b in 0..D {
            let (down, up) = neighbors(b, x);
            sum = sum + diffusion(rates[b], [down, own[x], up]);
        }
        out[x] = out[x] + sum;
    }
}

/// Apply a prescribed flux to the cells selected by `at_wall`.
#[inline]
pub(super) fn add_flux<T>(out: &mut [T], plane: core::ops::Range<usize>, rate: T)
where
    T: Copy + Add<Output = T>,
{
    for x in plane {
        out[x] = out[x] + rate;
    }
}

/// A source row meets at most one last-axis wall per cell. The other
/// incident walls span the row and are included in `corner`.
#[inline]
pub(super) fn inject_row<T>(
    out: &mut [T],
    source: &[T],
    edge: [T; 2],
    common: bool,
    corner: impl Fn(T, T, T) -> T,
) where
    T: Copy + From<u8> + PartialEq + Add<Output = T>,
{
    let n = out.len();
    let source = &source[..n];
    let last = n - 1;
    for x in 0..n {
        let side = end_flux(x, last, edge[0], edge[1]);
        out[x] = if !common && side == T::from(0) {
            out[x] + source[x]
        } else {
            corner(out[x], source[x], side)
        };
    }
}

/// Sum a row before adding it to the plane. Match the negative zero
/// seed of Rust's floating-point iterator sum.
#[inline]
#[expect(
    clippy::needless_range_loop,
    reason = "The captured loop uses a range to index the slice."
)]
pub(super) fn held_row<T>(gaps: T, held: T, samples: &[T]) -> T
where
    T: Copy + From<u8> + core::ops::Neg<Output = T> + Add<Output = T> + Sub<Output = T>,
{
    let mut row = -T::from(0);
    for x in 0..samples.len() {
        row = row + (held - samples[x]);
    }
    gaps + row
}

/// Average before scaling by the inverse half-spacing.
#[inline]
pub(super) fn held_gradient<T>(inverse: T, gaps: T, faces: T) -> T
where
    T: From<u8> + Mul<Output = T> + core::ops::Div<Output = T>,
{
    T::from(2) * inverse * (gaps / faces)
}
