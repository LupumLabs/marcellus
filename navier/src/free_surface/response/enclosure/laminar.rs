//! The laminar window of a step drift layer is where the layer Reynolds
//! number `Re_s(t) = U_s delta / nu = 2 S t / sqrt(pi)` stays at or below the
//! criterion `Re_c` up to the reading's end `t1`. The ledger checks the row
//! `4 S^2 t1^2 <= pi_lo Re_c^2` exactly on the binary64 words of the shear
//! `S` and the end `t1` and the lower pi word the kernels carry; `S` bounds
//! the shear from above and `pi_lo` pi from below, so an accepted row holds
//! at the true values. The row names a reading; it never admits or refuses
//! one, and the kernels do not see it.

use super::Regime;

/// `Re_c`: the first-waves threshold of Veron and Melville (2001), 370 less
/// its spread 10, on 20 s ramps in a tank. Transferred to a stress step, it
/// is a diagnostic criterion; the cell threshold 510 (530 less 20) is not
/// used.
pub(super) const CRITICAL_REYNOLDS: u32 = 360;

/// `m 2^e` of a finite positive binary64 word.
fn parts(word: u64) -> (u128, i32) {
    let field = ((word >> 52) & 0x7ff) as i32;
    let fraction = u128::from(word & ((1 << 52) - 1));
    if field == 0 {
        (fraction, -1074)
    } else {
        (fraction | (1 << 52), field - 1075)
    }
}

/// A 256-bit natural, high and low halves.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct Wide(u128, u128);

impl Wide {
    /// The full product of two 128-bit naturals.
    fn product(a: u128, b: u128) -> Self {
        let mask = u128::from(u64::MAX);
        let (a1, a0, b1, b0) = (a >> 64, a & mask, b >> 64, b & mask);
        let low = a0 * b0;
        let (middle, carry) = (a0 * b1).overflowing_add(a1 * b0);
        let (low, spill) = low.overflowing_add(middle << 64);
        let high = a1 * b1 + (middle >> 64) + (u128::from(carry) << 64) + u128::from(spill);
        Self(high, low)
    }

    fn bits(self) -> u32 {
        if self.0 != 0 {
            256 - self.0.leading_zeros()
        } else {
            128 - self.1.leading_zeros()
        }
    }

    /// `self 2^shift`, the result below `2^256`.
    fn shifted(self, shift: u32) -> Self {
        match shift {
            0 => self,
            1..128 => Self(
                (self.0 << shift) | (self.1 >> (128 - shift)),
                self.1 << shift,
            ),
            _ => Self(self.1 << (shift - 128), 0),
        }
    }
}

/// `a 2^p <= b 2^q` for positive `a` and `b`.
fn at_most(a: Wide, p: i32, b: Wide, q: i32) -> bool {
    let (top_a, top_b) = (a.bits() as i32 + p, b.bits() as i32 + q);
    if top_a != top_b {
        return top_a < top_b;
    }
    let (shift_a, shift_b) = (
        b.bits().saturating_sub(a.bits()),
        a.bits().saturating_sub(b.bits()),
    );
    a.shifted(shift_a) <= b.shifted(shift_b)
}

/// `4 S^2 t1^2 <= pi_lo Re_c^2` on the exact values of the words.
pub(super) fn inside(shear: u64, end: u64, pi_lower: u64) -> bool {
    let ((s, es), (t, et), (p, ep)) = (parts(shear), parts(end), parts(pi_lower));
    if s == 0 || t == 0 {
        return true;
    }
    // 2 S t1 = x 2^ex with x below 2^107, squared below 2^214.
    let x = 2 * s * t;
    let square = Wide::product(x, x);
    let critical = u128::from(CRITICAL_REYNOLDS);
    let bound = Wide(0, p * critical * critical);
    p != 0 && at_most(square, 2 * (es + et), bound, ep)
}

/// The regime of a reading whose layer has shear `S` up to the end `t1`.
/// The printed Reynolds number and closing time are diagnostic binary64
/// values at `pi_lo`.
pub(super) fn regime(shear: u64, end: u64, pi_lower: u64) -> Regime {
    let (s, t, pi) = (
        f64::from_bits(shear),
        f64::from_bits(end),
        f64::from_bits(pi_lower),
    );
    let reynolds = (2.0 * s * t / pi.sqrt()).to_bits();
    if inside(shear, end, pi_lower) {
        Regime::Laminar { reynolds }
    } else {
        let closed = (f64::from(CRITICAL_REYNOLDS) * pi.sqrt() / (2.0 * s)).to_bits();
        Regime::Extrapolated { reynolds, closed }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The intake's `pi_lo = 3.141592`, as its word.
    const PI_LO: f64 = f64::from_bits(0x4009_21fa_fc8b_007a);

    fn admits(shear: f64, end: f64) -> bool {
        inside(shear.to_bits(), end.to_bits(), PI_LO.to_bits())
    }

    /// The shear rates are `S = 36.75` and `147` 1/s at 5 and
    /// 10 m/s under the benchmark's drag.
    #[test]
    fn the_window_row_flips_at_the_intake_controls() {
        assert!(admits(36.75, 8.68) && !admits(36.75, 8.69));
        assert!(admits(147.0, 2.17) && !admits(147.0, 2.171) && !admits(147.0, 8.0));
        assert!(admits(147.0, 2.0) && admits(36.75, 8.0));
        // A word exactly on the row is inside: 2 S t1 = 2 Re_c with pi_lo = 4.
        assert!(inside(
            90.0_f64.to_bits(),
            4.0_f64.to_bits(),
            4.0_f64.to_bits()
        ));
        assert!(!inside(
            90.0_f64.to_bits(),
            4.0_f64.next_up().to_bits(),
            4.0_f64.to_bits()
        ));
    }

    #[test]
    fn wide_products_and_shifts_are_exact() {
        let max = u128::MAX;
        assert_eq!(Wide::product(max, max), Wide(max - 1, 1));
        assert_eq!(Wide::product(1 << 100, 1 << 100), Wide(1 << 72, 0));
        assert_eq!(Wide(0, 1).shifted(200), Wide(1 << 72, 0));
        assert_eq!(Wide(0, 3).shifted(127).bits(), 129);
        assert!(at_most(Wide(0, 3), 0, Wide(0, 3), 0));
        assert!(!at_most(Wide(0, 3), 1, Wide(0, 5), 0));
        assert!(at_most(Wide(0, 5), -1, Wide(0, 3), 0));
    }

    #[test]
    fn the_regime_prints_its_numbers() {
        let at = |end: f64| regime(147.0_f64.to_bits(), end.to_bits(), PI_LO.to_bits());
        assert!(matches!(at(2.0), Regime::Laminar { .. }));
        let Regime::Extrapolated { reynolds, closed } = at(8.0) else {
            panic!("8 s at 10 m/s is past the window");
        };
        assert!((f64::from_bits(reynolds) - 1326.97).abs() < 0.01);
        assert!((f64::from_bits(closed) - 2.1704).abs() < 1e-4);
    }
}
