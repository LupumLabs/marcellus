//! Bounded spectral window certificates for a step of an admitted Euler word.

#![allow(
    clippy::question_mark,
    reason = "Keep refusal branches explicit for extraction."
)]

mod anchor_arithmetic;
mod anchors;
mod arithmetic;
mod grouped;

use std::fmt;

use self::anchors::{check_anchor_shape, check_anchors};
use self::arithmetic::{Fraction, taylor_bounds, taylor_lower};
use self::grouped::{check_group_shape, check_grouped};
use super::{Admitted, Duration, Generator, MAX_DIMENSION};

pub use self::anchor_arithmetic::SignedRatio;
pub use self::anchors::AnchorCertificate;
pub use self::grouped::GroupedCertificate;

/// The largest authorized Taylor order.
pub const MAX_TAYLOR_ORDER: u32 = 32;
/// The largest number of distinct positive degrees in a grouped record.
pub const MAX_GROUPED_DEGREES: usize = MAX_DIMENSION;
/// The largest number of shared support nodes in a grouped record.
pub const MAX_GROUPED_NODES: usize = 64;
/// The largest number of positive degrees in an anchor record.
pub const MAX_ANCHOR_DEGREES: usize = MAX_DIMENSION;
/// The largest anchor node table. Each record also has a cap of twice its degree count.
pub const MAX_ANCHOR_NODES: usize = 2 * MAX_ANCHOR_DEGREES;
/// The largest dyadic grid exponent. The product of two grid endpoints fits in `u128`.
pub const MAX_ANCHOR_PRECISION: u32 = 63;

/// A nonnegative rational input. Replay checks the denominator and reduces it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Ratio {
    /// The numerator.
    pub numerator: u128,
    /// The required positive denominator.
    pub denominator: u128,
}

/// A full orthogonal eigenbasis witness for the selected generator.
#[derive(Clone, Copy, Debug)]
pub struct SpectralFrame<'a> {
    /// The positive common spacing of the rates.
    pub spacing: Ratio,
    /// The rate multiples, one per column, with zero for a null mode.
    pub degrees: &'a [u64],
    /// The integer basis columns, packed consecutively in column order.
    pub vectors: &'a [i32],
}

/// The two positive degrees to test and the requested directed Taylor order.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TwoRateCertificate {
    /// The smaller positive degree.
    pub lower_degree: u64,
    /// The larger positive degree.
    pub upper_degree: u64,
    /// The largest Taylor degree in the submitted replay.
    pub taylor_order: u32,
}

/// An outcome of a successful two-rate evidence check.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DeadlineVerdict {
    /// The fixed two-rate law represents the operator in the requested window.
    Admitted,
    /// Both rates occur and the secant strictly separates their Euler moments.
    Excluded,
    /// The directed residual bounds do not certify either sign.
    UnresolvedSign,
    /// The sign refutes the covering moment problem but a tested rate is absent.
    UnresolvedSpectrum,
}

/// A checked request tied to one step of the exact borrowed trace.
#[derive(Clone, Copy, Debug)]
pub struct Window<'a> {
    admitted: Admitted<'a>,
    step_index: usize,
    deadline: Ratio,
    spacing: Ratio,
}

impl<'a> Window<'a> {
    /// The Euler trace used in the check.
    pub const fn word(&self) -> Admitted<'a> {
        self.admitted
    }

    /// The zero-based index of the checked step.
    pub const fn step_index(&self) -> usize {
        self.step_index
    }

    /// The requested physical window length.
    pub const fn deadline(&self) -> Ratio {
        self.deadline
    }

    /// The verified generator rate spacing.
    pub const fn spacing(&self) -> Ratio {
        self.spacing
    }
}

/// The bound request and the proved or unresolved two-rate decision.
#[derive(Clone, Copy, Debug)]
pub struct TwoRateReplay<'a> {
    window: Window<'a>,
    certificate: TwoRateCertificate,
    verdict: DeadlineVerdict,
}

impl<'a> TwoRateReplay<'a> {
    /// The request checked by replay.
    pub const fn window(&self) -> Window<'a> {
        self.window
    }

    /// The checked cutoff evidence.
    pub const fn certificate(&self) -> TwoRateCertificate {
        self.certificate
    }

    /// The outcome supported by the directed bounds and spectral scope.
    pub const fn verdict(&self) -> DeadlineVerdict {
        self.verdict
    }
}

/// A checked exact grouped law for a step of the borrowed trace.
#[derive(Clone, Copy, Debug)]
pub struct GroupedReplay<'a> {
    window: Window<'a>,
    certificate: GroupedCertificate<'a>,
}

impl<'a> GroupedReplay<'a> {
    /// The request checked by replay.
    pub const fn window(&self) -> Window<'a> {
        self.window
    }

    /// The checked local laws and their exact corrected group weights.
    pub const fn certificate(&self) -> GroupedCertificate<'a> {
        self.certificate
    }
}

/// A checked compact anchor law for a step of the borrowed trace.
#[derive(Clone, Copy, Debug)]
pub struct AnchorReplay<'a> {
    window: Window<'a>,
    certificate: AnchorCertificate<'a>,
}

impl<'a> AnchorReplay<'a> {
    /// The request checked by replay.
    pub const fn window(&self) -> Window<'a> {
        self.window
    }

    /// The checked anchor data on the original, distinct support nodes.
    pub const fn certificate(&self) -> AnchorCertificate<'a> {
        self.certificate
    }
}

/// A malformed, unsupported, or failed window certificate.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// The step index is outside the admitted word.
    StepOutOfBounds,
    /// The deadline or the step duration fails the positive time premise.
    InvalidTime,
    /// The eigenbasis buffers do not match the selected generator dimension.
    SpectralShape,
    /// The spacing, orthogonality, or exact eigenvector equations fail.
    InvalidSpectrum,
    /// A nonzero generator rate is outside the tested list.
    UncoveredSpectrum,
    /// The certificate's mathematical data or shape fails replay.
    InvalidCertificate,
    /// An input count exceeds the bounded replay profile.
    ProfileLimit,
    /// An exact intermediate could not be represented by the replay profile.
    ArithmeticLimit,
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::StepOutOfBounds => f.write_str("window step is outside the admitted word"),
            Self::InvalidTime => f.write_str("window deadline and step duration must be positive"),
            Self::SpectralShape => {
                f.write_str("eigenbasis buffers do not match the step dimension")
            }
            Self::InvalidSpectrum => f.write_str("exact spectral frame check failed"),
            Self::UncoveredSpectrum => f.write_str("tested degrees omit a nonzero generator rate"),
            Self::InvalidCertificate => f.write_str("window certificate check failed"),
            Self::ProfileLimit => f.write_str("window evidence exceeds the replay profile"),
            Self::ArithmeticLimit => f.write_str("window arithmetic exceeded the replay profile"),
        }
    }
}

impl std::error::Error for Error {}

/// Replay a directed deadline decision against a selected admitted step.
///
/// The pair must cover every nonzero rate. Exclusion also requires both rates
/// to occur. The result retains the exact selected word and time.
///
/// # Errors
/// Returns a refusal for malformed, unsupported, or false submitted evidence.
pub fn verify_two_rate<'a>(
    admitted: Admitted<'a>,
    step_index: usize,
    deadline: Ratio,
    frame: SpectralFrame<'_>,
    certificate: TwoRateCertificate,
) -> Result<TwoRateReplay<'a>, Error> {
    let lower = certificate.lower_degree;
    let upper = certificate.upper_degree;
    if lower == 0 || lower >= upper {
        return Err(Error::InvalidCertificate);
    }
    if certificate.taylor_order > MAX_TAYLOR_ORDER {
        return Err(Error::ProfileLimit);
    }
    let window = Window {
        admitted,
        step_index,
        deadline,
        spacing: frame.spacing,
    };
    let scales = match check_window(window, frame) {
        Ok(scales) => scales,
        Err(error) => return Err(error),
    };
    let both_present = match two_rate_cover(frame.degrees, lower, upper) {
        Ok(both_present) => both_present,
        Err(error) => return Err(error),
    };
    let Some(verdict) = check_residual(scales, certificate, both_present) else {
        return Err(Error::ArithmeticLimit);
    };
    Ok(TwoRateReplay {
        window,
        certificate,
        verdict,
    })
}

/// Replay a grouped correction and its common support window.
///
/// Each node-table entry has mass given by the sum of its local masses times
/// the checked group weights. Add the masses of equal-valued entries.
///
/// # Errors
/// Returns a refusal for false or malformed support, spectral, box, or moment
/// evidence, or if it exceeds the bounded replay profile.
pub fn verify_grouped<'a>(
    admitted: Admitted<'a>,
    step_index: usize,
    deadline: Ratio,
    frame: SpectralFrame<'_>,
    certificate: GroupedCertificate<'a>,
) -> Result<GroupedReplay<'a>, Error> {
    if let Err(error) = check_group_shape(certificate) {
        return Err(error);
    }
    let window = Window {
        admitted,
        step_index,
        deadline,
        spacing: frame.spacing,
    };
    let scales = match check_window(window, frame) {
        Ok(scales) => scales,
        Err(error) => return Err(error),
    };
    if let Err(error) = grouped_cover(frame.degrees, certificate.degrees) {
        return Err(error);
    }
    if let Err(error) = check_grouped(scales.gamma, scales.span, certificate) {
        return Err(error);
    }
    Ok(GroupedReplay {
        window,
        certificate,
    })
}

/// Replay a compact anchor law with at most twice as many nodes as listed degrees.
///
/// The exact node masses are the mixing matrix applied to the solution of
/// the true anchor equations, using the original powers of the submitted nodes.
///
/// # Errors
/// Returns a refusal for malformed evidence, a failed check, or an exceeded
/// replay limit.
pub fn verify_anchors<'a>(
    admitted: Admitted<'a>,
    step_index: usize,
    deadline: Ratio,
    frame: SpectralFrame<'_>,
    certificate: AnchorCertificate<'a>,
) -> Result<AnchorReplay<'a>, Error> {
    if let Err(error) = check_anchor_shape(certificate) {
        return Err(error);
    }
    let window = Window {
        admitted,
        step_index,
        deadline,
        spacing: frame.spacing,
    };
    let scales = match check_window(window, frame) {
        Ok(scales) => scales,
        Err(error) => return Err(error),
    };
    if let Err(error) = grouped_cover(frame.degrees, certificate.degrees) {
        return Err(error);
    }
    if let Err(error) = check_anchors(scales.gamma, scales.span, certificate) {
        return Err(error);
    }
    Ok(AnchorReplay {
        window,
        certificate,
    })
}

fn two_rate_cover(degrees: &[u64], lower: u64, upper: u64) -> Result<bool, Error> {
    let mut lower_present = false;
    let mut upper_present = false;
    let mut column = 0;
    while column < degrees.len() {
        let degree = degrees[column];
        if degree == lower {
            lower_present = true;
        } else if degree == upper {
            upper_present = true;
        } else if degree != 0 {
            return Err(Error::UncoveredSpectrum);
        }
        column += 1;
    }
    Ok(lower_present && upper_present)
}

fn grouped_cover(spectrum: &[u64], tested: &[u64]) -> Result<(), Error> {
    let mut column = 0;
    while column < spectrum.len() {
        let degree = spectrum[column];
        if degree != 0 && !contains_degree(tested, degree) {
            return Err(Error::UncoveredSpectrum);
        }
        column += 1;
    }
    Ok(())
}

fn contains_degree(degrees: &[u64], degree: u64) -> bool {
    let mut i = 0;
    while i < degrees.len() {
        if degrees[i] == degree {
            return true;
        }
        i += 1;
    }
    false
}

#[derive(Clone, Copy)]
struct Scales {
    gamma: Fraction,
    span: Fraction,
}

fn check_window(window: Window<'_>, frame: SpectralFrame<'_>) -> Result<Scales, Error> {
    let word = window.admitted.word();
    if window.step_index >= word.steps.len() {
        return Err(Error::StepOutOfBounds);
    }
    let header = word.steps[window.step_index];
    let Duration {
        numerator,
        denominator,
    } = header.duration;
    let Some(duration) = Fraction::new(Ratio {
        numerator: numerator as u128,
        denominator: denominator as u128,
    }) else {
        return Err(Error::InvalidTime);
    };
    let Some(deadline) = Fraction::new(window.deadline) else {
        return Err(Error::InvalidTime);
    };
    if duration.is_zero() || deadline.is_zero() {
        return Err(Error::InvalidTime);
    }
    let Some(spacing) = Fraction::new(window.spacing) else {
        return Err(Error::InvalidSpectrum);
    };
    if spacing.is_zero() {
        return Err(Error::InvalidSpectrum);
    }
    let dimension = word.initial.numerators.len();
    let width = dimension * dimension;
    if frame.degrees.len() != dimension || frame.vectors.len() != width {
        return Err(Error::SpectralShape);
    }
    let start = window.step_index * width;
    let generator = Generator {
        numerators: &word.generators[start..start + width],
        denominator: header.generator_denominator,
    };
    if let Err(error) = check_frame(generator, dimension, frame, spacing) {
        return Err(error);
    }
    let Some(gamma) = duration.mul(spacing) else {
        return Err(Error::ArithmeticLimit);
    };
    let Some(span) = deadline.mul(spacing) else {
        return Err(Error::ArithmeticLimit);
    };
    Ok(Scales { gamma, span })
}

fn check_frame(
    generator: Generator<'_>,
    dimension: usize,
    frame: SpectralFrame<'_>,
    spacing: Fraction,
) -> Result<(), Error> {
    let mut column = 0;
    while column < dimension {
        let start = column * dimension;
        if !check_basis_column(frame.vectors, dimension, column) {
            return Err(Error::InvalidSpectrum);
        }
        let Some(rate) = spacing.mul(Fraction::whole(frame.degrees[column] as u128)) else {
            return Err(Error::ArithmeticLimit);
        };
        if let Err(error) = check_eigenvector(generator, dimension, frame.vectors, start, rate) {
            return Err(error);
        }
        column += 1;
    }
    Ok(())
}

fn check_basis_column(vectors: &[i32], dimension: usize, column: usize) -> bool {
    let start = column * dimension;
    if basis_dot(vectors, dimension, start, start) == 0 {
        return false;
    }
    let mut prior = 0;
    while prior < column {
        if basis_dot(vectors, dimension, prior * dimension, start) != 0 {
            return false;
        }
        prior += 1;
    }
    true
}

fn basis_dot(vectors: &[i32], dimension: usize, left: usize, right: usize) -> i128 {
    let mut i = 0;
    let mut sum = 0_i128;
    while i < dimension {
        sum += vectors[left + i] as i128 * vectors[right + i] as i128;
        i += 1;
    }
    sum
}

fn check_eigenvector(
    generator: Generator<'_>,
    dimension: usize,
    vectors: &[i32],
    start: usize,
    rate: Fraction,
) -> Result<(), Error> {
    let mut row = 0;
    while row < dimension {
        let mut i = 0;
        let mut dot = 0_i128;
        while i < dimension {
            // The dimension cap puts every i64-by-i32 prefix below 2^100.
            dot += generator.numerators[row * dimension + i] as i128 * vectors[start + i] as i128;
            i += 1;
        }
        let coordinate = vectors[start + row] as i128;
        if dot != 0 && (dot < 0) != (coordinate < 0) {
            return Err(Error::InvalidSpectrum);
        }
        let Some(left) = Fraction::new(Ratio {
            numerator: magnitude(dot),
            denominator: generator.denominator as u128,
        }) else {
            return Err(Error::InvalidSpectrum);
        };
        let Some(right) = rate.mul(Fraction::whole(magnitude(coordinate))) else {
            return Err(Error::ArithmeticLimit);
        };
        if !left.same(right) {
            return Err(Error::InvalidSpectrum);
        }
        row += 1;
    }
    Ok(())
}

// Both call sites are strictly within the signed range by their input widths.
fn magnitude(value: i128) -> u128 {
    if value < 0 {
        (-value) as u128
    } else {
        value as u128
    }
}

fn check_residual(
    scales: Scales,
    certificate: TwoRateCertificate,
    both_present: bool,
) -> Option<DeadlineVerdict> {
    let Some(a) = scales
        .span
        .mul(Fraction::whole(certificate.lower_degree as u128))
    else {
        return None;
    };
    let Some(d) = scales.span.mul(Fraction::whole(
        (certificate.upper_degree - certificate.lower_degree) as u128,
    )) else {
        return None;
    };
    let Some(v) = scales
        .gamma
        .mul(Fraction::whole(certificate.upper_degree as u128))
    else {
        return None;
    };
    let Some(factor) = Fraction::whole(1).add(v) else {
        return None;
    };
    let Some((a_lower, a_upper)) = positive_increment(a, certificate.taylor_order) else {
        return None;
    };
    let Some((b_lower, b_upper)) = negative_increment(d, certificate.taylor_order) else {
        return None;
    };
    let Some(subtrahend_upper) = factor.mul(b_upper) else {
        return None;
    };
    if subtrahend_upper.le(a_lower) {
        return Some(DeadlineVerdict::Admitted);
    }
    if let Some(upper) = a_upper {
        let Some(subtrahend_lower) = factor.mul(b_lower) else {
            return None;
        };
        if upper.lt(subtrahend_lower) {
            if both_present {
                return Some(DeadlineVerdict::Excluded);
            }
            return Some(DeadlineVerdict::UnresolvedSpectrum);
        }
    }
    Some(DeadlineVerdict::UnresolvedSign)
}

fn exp_increment(exp: Fraction, argument: Fraction) -> Option<Fraction> {
    let Some(increment) = exp.sub(Fraction::whole(1)) else {
        return None;
    };
    increment.div(argument)
}

fn exp_decrement(exp: Fraction, argument: Fraction) -> Option<Fraction> {
    let one = Fraction::whole(1);
    let Some(reciprocal) = one.div(exp) else {
        return None;
    };
    let Some(decrement) = one.sub(reciprocal) else {
        return None;
    };
    decrement.div(argument)
}

fn positive_increment(x: Fraction, order: u32) -> Option<(Fraction, Option<Fraction>)> {
    if x.lt(Fraction::whole(order as u128 + 2)) {
        let Some((lower, upper)) = taylor_bounds(x, order) else {
            return None;
        };
        let Some(lower) = exp_increment(lower, x) else {
            return None;
        };
        let Some(upper) = exp_increment(upper, x) else {
            return None;
        };
        Some((lower, Some(upper)))
    } else {
        let Some(lower) = taylor_lower(x, order) else {
            return None;
        };
        let Some(lower) = exp_increment(lower, x) else {
            return None;
        };
        Some((lower, None))
    }
}

fn negative_increment(x: Fraction, order: u32) -> Option<(Fraction, Fraction)> {
    if x.lt(Fraction::whole(order as u128 + 2)) {
        let Some((lower, upper)) = taylor_bounds(x, order) else {
            return None;
        };
        let Some(lower) = exp_decrement(lower, x) else {
            return None;
        };
        let Some(upper) = exp_decrement(upper, x) else {
            return None;
        };
        Some((lower, upper))
    } else {
        // exp(x) >= 1 + x gives B(x) >= 1/(1+x). Its numerator is at most one.
        let one = Fraction::whole(1);
        let Some(next) = one.add(x) else {
            return None;
        };
        let Some(lower) = one.div(next) else {
            return None;
        };
        let Some(upper) = one.div(x) else {
            return None;
        };
        Some((lower, upper))
    }
}
