//! R1 readings of the continuum tube, under the tube's written derivation.
//! Gated on the simulation stack, which the tube's exact rationals need.
//!
//! Each producer reads the tube's own radius of one of its cells. Its window
//! lies on the tube's chart, `t_(c+1) = t_c + D_c` exactly from the first
//! start word `t_0`, not at the recorded clocks: the start of a cell is the
//! exact sum of `t_0` and the earlier duration words, and a cell whose
//! start is no binary64 word has no reading. The state and height radii rest
//! on the state start, the rate radii on the rate start; all on the
//! solution's strong regularity. The tube checks the receipt chain itself.

use super::{
    Ground, Medium, Output, Premise, Premises, PrescribedTraction, Reading, Unbounded, Window,
    decimal, sealed,
};
use crate::free_surface::response::{
    PointHeight, Radius, RateCell, RateEnergy, ResponseTube, StateEnergy, TubeCell, TubeRefusal,
    TubeStart,
};
use core::fmt;
use num_bigint::Sign;
use num_rational::BigRational;

/// Why a tube radius has no reading.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TubeReadingRefusal {
    /// The tube's own refusal: no such cell or instant.
    Tube(TubeRefusal),
    /// The start of the cell on the tube's chart is no binary64 word.
    Chart { cell: usize },
}

impl From<TubeRefusal> for TubeReadingRefusal {
    fn from(value: TubeRefusal) -> Self {
        Self::Tube(value)
    }
}

impl fmt::Display for TubeReadingRefusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "tube reading refusal: {self:?}")
    }
}

impl core::error::Error for TubeReadingRefusal {}

impl sealed::Sealed for StateEnergy {}
impl sealed::Sealed for RateEnergy {}
impl sealed::Sealed for PointHeight {}

impl Output for StateEnergy {
    const NAME: &'static str = "tube state error root";
    const NORM: &'static str = "sqrt(E(U - U~)), the slab energy of the state error";
    const UNITS: &'static str = "sqrt(J/m^2)";
}

impl Output for RateEnergy {
    const NAME: &'static str = "tube rate error root";
    const NORM: &'static str = "sqrt(E(U_t - U~_t)), the slab energy of the rate error";
    const UNITS: &'static str = "sqrt(J/m^2)/s";
}

impl Output for PointHeight {
    const NAME: &'static str = "point height error";
    const NORM: &'static str = "|eta - eta~| at every horizontal point";
    const UNITS: &'static str = "m";
}

/// The start premise of one channel and the regularity premise.
fn premises(tube: &ResponseTube, rate: bool) -> Premises {
    let start = match (tube.start(), rate) {
        (TubeStart::Rest, _) => Premise::RestStart,
        (TubeStart::Supplied { .. }, false) => Premise::SuppliedState,
        (TubeStart::Supplied { .. }, true) => Premise::SuppliedRate,
    };
    Premises::of(&[Premise::Regularity, start])
}

fn record(tube: &ResponseTube, cell: usize) -> Result<&TubeCell, TubeReadingRefusal> {
    Ok(tube.cells().get(cell).ok_or(TubeRefusal::Cell)?)
}

/// The binary64 word of `m 2^e`, `0 < m < 2^53`, if it is one, built from
/// its fields: normal, subnormal when the low bits it drops are zero.
fn binary64(m: u64, e: i32) -> Option<u64> {
    let lead = m.leading_zeros() - 11;
    let (m, e) = (m << lead, e - lead as i32);
    let field = e.checked_add(1075)?;
    if field >= 2047 {
        return None;
    }
    if field >= 1 {
        return Some(((field as u64) << 52) | (m & ((1 << 52) - 1)));
    }
    let shift = 1 - i64::from(field);
    if shift >= 64 || m & ((1 << shift) - 1) != 0 {
        return None;
    }
    Some(m >> shift)
}

/// The exact sum of binary64 words as its binary64 word, `+0` for a zero
/// sum; `None` for a nonfinite word or a sum that is no binary64 value.
fn exact_sum(words: impl IntoIterator<Item = u64>) -> Option<u64> {
    let exact = |word: u64| BigRational::from_float(f64::from_bits(word));
    let mut sum = BigRational::default();
    for word in words {
        sum += exact(word)?;
    }
    // A sum of binary64 values is dyadic, `odd 2^(zeros - scale)`.
    let numerator = sum.numer();
    let Some(zeros) = numerator.trailing_zeros() else {
        return Some(0);
    };
    let (sign, digits) = (numerator >> zeros).to_u64_digits();
    let [magnitude] = digits[..] else {
        return None;
    };
    if magnitude >= 1 << 53 {
        return None;
    }
    let scale = sum.denom().trailing_zeros()?;
    let exponent = i32::try_from(i128::from(zeros) - i128::from(scale)).ok()?;
    let word = binary64(magnitude, exponent)?;
    let word = if sign == Sign::Minus {
        word | 1 << 63
    } else {
        word
    };
    (exact(word) == Some(sum)).then_some(word)
}

/// `t_0 + sum_(j < cell) D_j` exactly, as its binary64 word; `t_0` itself,
/// word for word (so `-0` stays `-0`), for the first cell.
fn chart_start(tube: &ResponseTube, cell: usize) -> Option<u64> {
    let cells = tube.cells();
    let origin = cells.first()?.defect().clock_words()[0];
    if cell == 0 {
        return Some(origin);
    }
    let durations = cells
        .get(..cell)?
        .iter()
        .map(|c| c.defect().clock_words()[1]);
    exact_sum(core::iter::once(origin).chain(durations))
}

/// The tube's medium: every cell has its first cell's parameter words.
fn medium(record: &TubeCell) -> Medium {
    Medium::new(record.defect().parameter_words())
}

/// The cell's chart start and duration words.
fn clock(tube: &ResponseTube, cell: usize) -> Result<[u64; 2], TubeReadingRefusal> {
    let duration = record(tube, cell)?.defect().clock_words()[1];
    let start = chart_start(tube, cell).ok_or(TubeReadingRefusal::Chart { cell })?;
    Ok([start, duration])
}

/// The tube's exact radius through its binary64 word at or above it.
fn read<O: Output>(
    medium: Medium,
    window: Window,
    radius: &Radius<O>,
    premises: Premises,
) -> Reading<O, PrescribedTraction> {
    match decimal::of_f64(radius.upper_f64()) {
        Some(words) => Reading::bounded(
            PrescribedTraction,
            medium,
            window,
            words,
            Ground::TubeDerivation,
            premises,
        ),
        None => Reading::unbounded(PrescribedTraction, medium, window, Unbounded::Overflow),
    }
}

impl Reading<StateEnergy, PrescribedTraction> {
    /// The state envelope of `cell`, on every time of the cell.
    pub fn tube_state(tube: &ResponseTube, cell: usize) -> Result<Self, TubeReadingRefusal> {
        let record = record(tube, cell)?;
        let [start, duration] = clock(tube, cell)?;
        let window = Window::Cell { start, duration };
        Ok(read(
            medium(record),
            window,
            record.state().envelope(),
            premises(tube, false),
        ))
    }
}

impl Reading<RateEnergy, PrescribedTraction> {
    /// The rate envelope of `cell`, or `unbounded` where the rate channel
    /// is.
    pub fn tube_rate(tube: &ResponseTube, cell: usize) -> Result<Self, TubeReadingRefusal> {
        let record = record(tube, cell)?;
        let [start, duration] = clock(tube, cell)?;
        let window = Window::Cell { start, duration };
        Ok(match record.rate() {
            RateCell::Bounded(rate) => read(
                medium(record),
                window,
                rate.envelope(),
                premises(tube, true),
            ),
            RateCell::Unbounded(_) => Reading::unbounded(
                PrescribedTraction,
                medium(record),
                window,
                Unbounded::RateChannel,
            ),
        })
    }
}

impl Reading<PointHeight, PrescribedTraction> {
    /// The height radius at the instant word `theta` of `cell`.
    pub fn tube_height(
        tube: &ResponseTube,
        cell: usize,
        theta: u64,
    ) -> Result<Self, TubeReadingRefusal> {
        let radii = tube.point_radii(cell, theta)?;
        let record = record(tube, cell)?;
        let [start, duration] = clock(tube, cell)?;
        let window = Window::Instant {
            start,
            duration,
            theta,
        };
        Ok(read(
            medium(record),
            window,
            radii.height(),
            premises(tube, false),
        ))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sum(values: &[f64]) -> Option<f64> {
        exact_sum(values.iter().map(|v| v.to_bits())).map(f64::from_bits)
    }

    #[test]
    fn exact_sums_reach_every_binary64_scale() {
        // A normal word near the subnormal range: no power of two underflows.
        let small = f64::from_bits(0x0170_0000_0000_0001);
        assert_eq!(sum(&[0.0, small]), Some(small));
        assert_eq!(sum(&[small, small]), Some(2.0 * small));
        // Subnormal and the least positive word.
        let least = f64::from_bits(1);
        assert_eq!(sum(&[least, least]), Some(f64::from_bits(2)));
        assert_eq!(sum(&[least, -least]).map(f64::to_bits), Some(0));
        // Wide spreads that close exactly, and ones that do not.
        let tiny = 2f64.powi(-64);
        assert_eq!(
            sum(&[tiny, 2f64.powi(-11) - tiny, 1.0]),
            Some(2049.0 / 2048.0)
        );
        assert_eq!(sum(&[0.1, 0.1, 0.1]), None);
        assert_eq!(sum(&[1.0, least]), None);
        // Negative sums and the top of the range.
        assert_eq!(sum(&[-1.5, 0.25]), Some(-1.25));
        assert_eq!(sum(&[f64::MAX, -f64::MAX, f64::MAX]), Some(f64::MAX));
        assert_eq!(sum(&[f64::MAX, f64::MAX]), None);
        assert_eq!(sum(&[f64::INFINITY]), None);
    }
}
