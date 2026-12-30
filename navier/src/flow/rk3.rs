//! Shu-Osher stages and their share of each per-step ledger.

use core::ops::{Add, Div, Mul, Sub};

#[derive(Clone, Copy)]
pub(super) enum Stage {
    First,
    Second,
    Third,
}

impl Stage {
    pub(super) const ORDER: [Self; 3] = [Self::First, Self::Second, Self::Third];

    /// Only this stage supplies the samples reported at the end of the step.
    pub(super) const fn completes_step(self) -> bool {
        matches!(self, Self::Third)
    }

    /// Exact numerators avoid the binary-fraction deficit of separately rounded shares.
    pub(super) const fn weight(self) -> u32 {
        match self {
            Self::First | Self::Second => 1,
            Self::Third => 4,
        }
    }

    pub(super) const DIVISOR: u32 =
        Self::First.weight() + Self::Second.weight() + Self::Third.weight();

    /// Take an increment from the committed state to retain small changes near equilibrium.
    #[inline]
    fn advance<T>(self, base: T, current: T, dt: T, rate: T) -> T
    where
        T: Copy + From<u8> + Add<Output = T> + Sub<Output = T> + Mul<Output = T> + Div<Output = T>,
    {
        let share = match self {
            Self::First => return base + dt * rate,
            Self::Second => T::from(1) / T::from(4),
            Self::Third => T::from(2) / T::from(3),
        };
        base + share * ((current - base) + dt * rate)
    }

    #[inline]
    pub(super) fn update<T>(self, dt: T, current: &mut [T], base: &[T], rate: &[T])
    where
        T: Copy + From<u8> + Add<Output = T> + Sub<Output = T> + Mul<Output = T> + Div<Output = T>,
    {
        let n = current.len();
        let (base, rate) = (&base[..n], &rate[..n]);
        for i in 0..n {
            current[i] = self.advance(base[i], current[i], dt, rate[i]);
        }
    }
}

/// Greatest binary64 below 2.5127. Keep the bits in the capture so the
/// stability proof checks the same inward rounding used by the solver.
pub(super) const REAL_REACH_BITS: u64 = 0x4004_1a02_7525_460a;
pub(super) const IMAGINARY_REACH_SQUARED: u8 = 3;
pub(super) const CHANGE_WEIGHT: u8 = 10;

/// The scalar ledger uses the stored cell volume, divided before
/// multiplying by the number of faces.
#[inline]
pub(super) fn wall_area<T>(faces: T, volume: T, spacing: T) -> T
where
    T: Div<Output = T> + Mul<Output = T>,
{
    faces * (volume / spacing)
}
