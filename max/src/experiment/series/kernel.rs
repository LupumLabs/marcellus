//! Implicit midpoint step, with current positive into the capacitor's positive plate.

use std::ops::{Add, Div, Mul, Sub};

/// Midpoint impedances in ohms.
#[derive(Clone, Copy, Debug)]
pub(super) struct Impedances<T> {
    pub inductive: T,
    pub capacitive: T,
    pub total: T,
}

pub(super) fn impedances<T>(r: T, l: T, c: T, dt: T) -> Impedances<T>
where
    T: Copy + From<u8> + Add<Output = T> + Div<Output = T>,
{
    let rate = l / dt;
    let inductive = rate + rate;
    let capacitive = (dt / c) / T::from(2);
    Impedances {
        inductive,
        capacitive,
        total: r + inductive + capacitive,
    }
}

/// Retain the scaled terms for the caller's underflow checks.
pub(super) struct Transition<T> {
    pub history: T,
    pub numerator: T,
    pub rise: T,
    pub midpoint: (T, T),
    pub end: (T, T),
}

pub(super) fn advance<T>(terms: Impedances<T>, old: (T, T), source: T) -> Transition<T>
where
    T: Copy + Add<Output = T> + Sub<Output = T> + Mul<Output = T> + Div<Output = T>,
{
    let (current, voltage) = old;
    let history = terms.inductive * current;
    let numerator = (source - voltage) + history;
    let mid = numerator / terms.total;
    let rise = terms.capacitive * mid;
    let next = (mid + (mid - current), voltage + (rise + rise));
    Transition {
        history,
        numerator,
        rise,
        midpoint: (mid, voltage + rise),
        end: next,
    }
}

pub(super) fn energy<T>(l: T, c: T, i: T, v: T) -> T
where
    T: Copy + From<u8> + Mul<Output = T> + Add<Output = T> + Div<Output = T>,
{
    let two = T::from(2);
    ((l * i) / two) * i + ((c * v) / two) * v
}

pub(super) fn exchange<T>(r: T, source: T, i: T, dt: T) -> (T, T)
where
    T: Copy + Mul<Output = T>,
{
    ((dt * source) * i, (dt * (r * i)) * i)
}
