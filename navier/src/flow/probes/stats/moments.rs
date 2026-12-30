//! The layer count and observation count are at most 64 bits each.
//! A midpoint is on the 2^-1075 grid. A saved sum spans bits -1075..1151.
//! A centered product over time spans bits -2150..2240.

use core::num::{NonZeroU32, NonZeroU64};
use navier_core::staggered::{CompactSum, ExactSum};

use super::kernel;
use crate::flow::ratio::weighted;

pub(super) type Sum = CompactSum<35>;
pub(super) type Products = CompactSum<70>;

pub(super) fn quotient(sum: &ExactSum, counts: &[NonZeroU64]) -> f64 {
    let short = counts
        .iter()
        .try_fold(1u32, |n, c| n.checked_mul(u32::try_from(c.get()).ok()?));
    match short.and_then(NonZeroU32::new) {
        Some(d) => sum.scaled_total_div(1.0, 1.0, d),
        None => sum.divided_total(counts),
    }
}

const LARGE: f64 = f64::from_bits((1023 + 65) << 52);

/// Remove a leading component of a sum of at most u64::MAX samples.
/// Only the two extreme ranges need an external power of two.
fn take_part(sum: &mut ExactSum) -> (f64, f64) {
    let x = sum.total();
    let (part, scale) = if x.is_infinite() {
        (sum.scaled_total(1.0 / LARGE, 1.0), LARGE)
    } else if x == 0.0 {
        (sum.scaled_total(2.0, 1.0), 0.5)
    } else {
        (x, 1.0)
    };
    sum.add_scaled_product(-part, scale, 1.0);
    (part, scale)
}

/// Compute n Sxy - Sx Sy before any division. One factor is a layer sum.
/// Each nearest rounding removes at least 53 leading bits, except for
/// a possible final half-subnormal. 42 passes cover all 2163 bits.
pub(super) fn centered(xy: &ExactSum, x: &ExactSum, y: &ExactSum, n: NonZeroU64) -> ExactSum {
    let mut result = weighted(xy, n.get());
    if !x.is_finite() || !y.is_finite() {
        result.add(f64::NAN);
        return result;
    }
    let mut rest = *y;
    for _ in 0..42 {
        if rest.sign() == 0 {
            break;
        }
        let (part, scale) = take_part(&mut rest);
        result.add_scaled_exact(-part, x, scale);
    }
    assert_eq!(rest.sign(), 0, "layer sum exceeds midpoint range");
    result
}

pub(super) fn merge(
    running: &mut Products,
    next: &Products,
    plane: NonZeroU64,
    samples: NonZeroU64,
) -> f64 {
    let mut sum = running.expand();
    sum.merge(&next.expand());
    *running = sum.compact().expect("bounded product sum");
    quotient(&sum, &[plane, plane, samples])
}

/// Accumulate squares in units of 2^-1600, 1 or 2^1600. A new observation
/// may increase the unit. Taking the root before rescaling preserves a
/// finite RMS even if reporting the variance gives zero or infinity.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord)]
enum Scale {
    #[default]
    Small,
    Middle,
    Large,
}

impl Scale {
    const SHIFT: f64 = f64::from_bits((1023 + 800) << 52);
    const SPLIT: f64 = f64::from_bits((1023 + 400) << 52);

    fn unit(self) -> f64 {
        match self {
            Self::Small => 1.0 / Self::SHIFT,
            Self::Middle => 1.0,
            Self::Large => Self::SHIFT,
        }
    }

    fn for_difference(diff: f64) -> Self {
        if diff.abs() < 1.0 / Self::SPLIT {
            Self::Small
        } else if diff.abs() <= Self::SPLIT {
            Self::Middle
        } else {
            Self::Large
        }
    }
}

#[derive(Clone, Copy, Debug, Default)]
pub(super) struct Fluctuation {
    squares: f64,
    scale: Scale,
}

impl Fluctuation {
    /// The exact numerator is n times the incoming sum minus the old
    /// running sum. Subtract before rounding either mean.
    fn observe(
        &mut self,
        sample: &ExactSum,
        running: &ExactSum,
        plane: NonZeroU64,
        new: NonZeroU64,
    ) {
        if !sample.is_finite() || !running.is_finite() {
            self.squares = f64::NAN;
            return;
        }
        let Some(old) = NonZeroU64::new(new.get() - 1) else {
            return;
        };
        let mut numerator = weighted(sample, old.get());
        numerator.merge_negated(running);
        if numerator.sign() == 0 {
            return;
        }
        let counts = [old, plane];
        let difference = quotient(&numerator, &counts);
        let scale = self.scale.max(Scale::for_difference(difference));
        if self.scale != scale {
            let ratio = self.scale.unit() / scale.unit();
            self.squares = (self.squares * ratio) * ratio;
            self.scale = scale;
        }
        let delta = if scale == Scale::Middle || difference.is_normal() {
            difference / scale.unit()
        } else {
            // The unscaled difference may be zero or infinite after conversion.
            let mut scaled = ExactSum::ZERO;
            scaled.add_scaled_exact(1.0 / scale.unit(), &numerator, 1.0);
            quotient(&scaled, &counts)
        };
        self.squares = kernel::update(self.squares, delta, old.get() as f64, new.get() as f64);
    }

    pub(super) fn record(
        &mut self,
        running: &mut Sum,
        sample: &Sum,
        plane: NonZeroU64,
        new: NonZeroU64,
    ) -> f64 {
        let mut total = running.expand();
        let sample = sample.expand();
        self.observe(&sample, &total, plane, new);
        total.merge(&sample);
        *running = total.compact().expect("bounded layer sum");
        quotient(&total, &[plane, new])
    }

    pub(super) fn variance(self, count: u64) -> f64 {
        let scaled = kernel::variance(self.squares, count as f64);
        scaled * self.scale.unit() * self.scale.unit()
    }

    pub(super) fn rms(self, count: u64) -> f64 {
        let scaled = kernel::variance(self.squares, count as f64);
        let value = scaled.sqrt() * self.scale.unit();
        // A finite population has RMS at most max |sample|. Rounding the
        // accumulated squares near that bound can push the result over it.
        if value.is_infinite() && scaled.is_finite() {
            f64::MAX
        } else {
            value
        }
    }
}

/// Stored separately from the five binary64 words to avoid padding every cell.
#[derive(Clone, Copy, Debug, Default)]
pub(super) struct CellUnits {
    large: u8,
    scale: Scale,
}

/// Four leading components per cell. A sum larger than binary64 stores
/// its leading components in units of 2^65, keeping small tails unscaled.
#[derive(Clone, Copy, Debug, Default)]
pub(super) struct CellMoment {
    parts: [f64; 4],
    squares: f64,
}

impl CellMoment {
    pub(super) fn fluctuation(&self, units: CellUnits) -> Fluctuation {
        Fluctuation {
            squares: self.squares,
            scale: units.scale,
        }
    }

    pub(super) fn record(&mut self, units: &mut CellUnits, value: f64, new: NonZeroU64) -> f64 {
        let mut total = ExactSum::ZERO;
        for &part in &self.parts[..usize::from(units.large)] {
            total.add_scaled_product(part, LARGE, 1.0);
        }
        for &part in &self.parts[usize::from(units.large)..] {
            total.add(part);
        }
        let mut sample = ExactSum::ZERO;
        sample.add(value);
        let mut deviation = self.fluctuation(*units);
        deviation.observe(&sample, &total, NonZeroU64::MIN, new);
        self.squares = deviation.squares;
        units.scale = deviation.scale;
        total.add(value);
        let mean = quotient(&total, &[new]);
        self.parts.fill(0.0);
        units.large = 0;
        if !total.is_finite() {
            self.parts[0] = mean;
            return mean;
        }
        for slot in &mut self.parts {
            if total.sign() == 0 {
                break;
            }
            let (part, scale) = take_part(&mut total);
            *slot = part;
            units.large += u8::from(scale == LARGE);
        }
        mean
    }
}
