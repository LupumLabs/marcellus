//! Sparse face visits. Keep both products separate until the exact reduction.

use core::ops::{Mul, Neg, Sub};

#[derive(Clone, Copy, Debug, PartialEq)]
pub(super) struct Held<T> {
    /// Padded offset in the velocity component.
    pub at: usize,
    /// Finite and positive.
    pub rate: T,
    /// Finite target.
    pub velocity: T,
}

/// The force on the body has the opposite sign to the acceleration of the fluid.
#[inline]
pub(super) fn drag_force<T: Copy + Neg<Output = T>>(
    held: &[Held<T>],
    field: &[T],
    pair: &mut impl FnMut(T, T),
) {
    for face in held {
        difference_products(face.rate, field[face.at], face.velocity, pair);
    }
}

/// The same reduction handles one row, a layer range or an entire component.
#[inline]
pub(super) fn drag_power<T: Copy + Neg<Output = T>>(
    held: &[Held<T>],
    field: &[T],
    triple: &mut impl FnMut(T, T, T),
) {
    for face in held {
        let u = field[face.at];
        triple(face.rate, face.velocity, u);
        triple(face.rate, -u, u);
    }
}

/// The fast step bound tracks the largest magnitude of the applied pulls.
#[inline]
pub(super) fn highest_drag<T: Copy + Sub<Output = T> + Mul<Output = T>>(
    held: &[Held<T>],
    field: &[T],
    bits: impl Fn(T) -> u64,
) -> u64 {
    // Positive binary64 words compare in integer order. Keep NaNs above
    // infinity until the end so no later face can hide a nonfinite pull.
    let mut peak = 0;
    for face in held {
        let pull = face.rate * (face.velocity - field[face.at]);
        peak = core::cmp::max(peak, bits(pull) & 0x7fff_ffff_ffff_ffff);
    }
    peak.min(0x7ff0_0000_0000_0000)
}

/// A held row has at least one face, after the lower ghost layer.
#[inline]
pub(super) fn drag_work_row<T: Copy + Neg<Output = T>>(
    row: &[Held<T>],
    field: &[T],
    stride: usize,
    triple: &mut impl FnMut(T, T, T),
) -> usize {
    drag_power(row, field, triple);
    row[0].at / stride - 1
}

/// Exchange the operands for the opposite reaction on the body.
#[inline]
pub(crate) fn difference_products<T: Copy + Neg<Output = T>>(
    scale: T,
    high: T,
    low: T,
    pair: &mut impl FnMut(T, T),
) {
    pair(scale, high);
    pair(scale, -low);
}
