//! Derive the signed contributions and error radii consumed by the streaming verifier.
//!
//! The caller resolves the [`Query`]'s trajectory IDs and obtains all
//! [`PathEvidence`] and [`RateEvidence`] in one trusted trajectory namespace.
//! The IDs identify immutable runs within that namespace. For each side, the
//! whole-window record binds the exact projector and the slab records enclose
//! the rate of that same projected trajectory. The [`Producer`] derives integer
//! words and uses the [`Verifier`] to check the record metadata and the physical
//! coverage of each path.

use std::{fmt, num::NonZeroU32};

use super::{
    Certification, Cutoff, Ledger, PathBounds, Query, Side, Slab, SlabCertification, Subject,
    TimeWindow, Verifier,
};

mod kernel;

/// Certified whole-window physical premises for one native trajectory.
///
/// Divide the three cap words by `scale` to obtain `L`, `F` and `B`. On the
/// declared fluctuation sector, `L` bounds the operator norm of the symmetric
/// native guide form. The native norm of the target fluctuation `z(t)` is at
/// most `F` throughout the window. The integral of the squared native norm
/// of its true ungathered edge current `J(t)` is at most `B`.
///
/// The source binds the exact retained projector `P` to this trajectory in
/// the trusted namespace. It certifies that the target fluctuation stays in
/// this sector and that `P` at physical cutoff `K` is a linear map
/// from the sector into itself that contracts the native norm. It certifies
/// `‖z(t) - P z(t)‖ ≤ ‖J(t)‖ / K` and that the target helicity increment equals
/// the integral of the full native Hall rate. The full and projected rates,
/// current norm and its square must be integrable on the window. The source
/// also attests to the shared frame, oriented initial flux restriction and
/// common physical coefficient sampling of [`Certification`].
#[derive(Clone, Copy, Debug)]
pub struct PathEvidence {
    /// Subject identifying both immutable trajectories, native grids, units and full window.
    pub subject: Subject,
    /// Selects the trajectory and grid on which the caps hold.
    pub side: Side,
    /// Positive physical cutoff of the retained native true-curl band.
    pub cutoff: Cutoff,
    /// Numerator of the bilinear norm cap `L`.
    pub bilinear_norm: u32,
    /// Numerator of the pointwise fluctuation norm cap `F`.
    pub fluctuation_norm: u32,
    /// Numerator of the cap `B` on the integral of the squared true current norm.
    pub integrated_current_sq: u32,
    /// Common positive denominator of the three cap words.
    pub scale: NonZeroU32,
}

/// Certified enclosure of the actual retained rate throughout a physical slab.
///
/// The caller confirms that this record comes from the same trusted
/// trajectory namespace as the corresponding [`PathEvidence`] and covers the
/// native rate of the same target under the exact projector bound by that
/// record. With `D = query.helicity_denominator()`, the source certifies
/// `lower / D ≤ rate(t) ≤ upper / D` throughout the slab. Evidence based on
/// samples must cover the times between them and any arithmetic and
/// discretization error relative to that target.
#[derive(Clone, Copy, Debug)]
pub struct RateEvidence {
    /// Full comparison subject, including both immutable path IDs and grids.
    pub subject: Subject,
    /// Selects the trajectory carrying this retained rate.
    pub side: Side,
    /// Physical cutoff of the projector used to enclose the retained rate.
    pub cutoff: Cutoff,
    /// Exact positive-length slab on the subject's physical clock.
    pub window: TimeWindow,
    /// Signed lower rate bound in units of `1 / D` per clock unit.
    pub lower: i64,
    /// Signed upper rate bound in the same units.
    pub upper: i64,
}

/// Reason a producer could not derive and admit a receipt from the evidence.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// Whole-window evidence in this position has a different subject or side.
    PathEvidence(Side),
    /// A squared-bound intermediate or the whole-window radius exceeds its word range.
    TailLimit(Side),
    /// The lower retained-rate word exceeds the upper word.
    RateOrder(Side),
    /// The outward whole-slab enclosure exceeds the quadrature word range.
    SlabLimit(Side),
    /// The underlying stream verifier rejected the subject, slab, or completed comparison.
    Stream(super::Error),
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::PathEvidence(side) => write!(
                f,
                "{side:?} whole-window evidence has a different subject or side"
            ),
            Self::TailLimit(side) => write!(
                f,
                "{side:?} omitted-mode radius or an intermediate for its square exceeds the word range"
            ),
            Self::RateOrder(side) => write!(f, "{side:?} lower rate bound exceeds its upper bound"),
            Self::SlabLimit(side) => write!(f, "{side:?} slab quadrature exceeds the word range"),
            Self::Stream(source) => source.fmt(f),
        }
    }
}

impl std::error::Error for Error {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            Self::Stream(source) => Some(source),
            _ => None,
        }
    }
}

// TimeWindow guarantees that the ending i64 is strictly greater than the start.
fn tick_count(window: TimeWindow) -> u64 {
    let [start, end] = window.ticks();
    end.abs_diff(start)
}

fn gcd(mut n: u64, mut d: NonZeroU32) -> NonZeroU32 {
    // Every remainder is smaller than its positive u32 divisor.
    while let Some(remainder) = NonZeroU32::new((n % u64::from(d.get())) as u32) {
        n = u64::from(d.get());
        d = remainder;
    }
    d
}

impl PathEvidence {
    fn bounds(self, query: Query, side: Side) -> Result<PathBounds, Error> {
        if self.side != side || !query.subject.matches(self.subject) {
            return Err(Error::PathEvidence(side));
        }
        let window = query.subject.window;
        let ticks = tick_count(window);
        let duration_divisor = gcd(ticks, window.ticks_per_unit()).get();
        let cutoff_divisor = gcd(
            u64::from(self.cutoff.numerator.get()),
            self.cutoff.denominator,
        )
        .get();
        let cap_divisor = [
            self.bilinear_norm,
            self.fluctuation_norm,
            self.integrated_current_sq,
        ]
        .into_iter()
        .fold(self.scale, |d, word| gcd(u64::from(word), d))
        .get();
        let threshold = kernel::tail_square_threshold(
            self.bilinear_norm / cap_divisor,
            self.fluctuation_norm / cap_divisor,
            self.integrated_current_sq / cap_divisor,
            self.scale.get() / cap_divisor,
            self.cutoff.numerator.get() / cutoff_divisor,
            self.cutoff.denominator.get() / cutoff_divisor,
            ticks / u64::from(duration_divisor),
            window.ticks_per_unit().get() / duration_divisor,
            query.helicity_denominator(),
        )
        .ok_or(Error::TailLimit(side))?;
        let root = threshold.isqrt();
        // The floor root fits in u64. Rounding it up can yield 2^64.
        let proposed = root + u128::from(root * root < threshold);
        let radius = u64::try_from(proposed).map_err(|_| Error::TailLimit(side))?;
        if !kernel::covers_radius(threshold, radius) {
            return Err(Error::TailLimit(side));
        }
        Ok(PathBounds {
            cutoff: self.cutoff,
            omitted_modes: radius,
        })
    }
}

/// One-pass producer with a single verifier for both native paths.
#[derive(Debug)]
pub struct Producer {
    verifier: Verifier,
}

impl Producer {
    /// Bind the fine and coarse evidence, in that order, to the full query.
    /// The caller resolves the query IDs and obtains the path evidence in one
    /// trusted trajectory namespace.
    /// Derive each omitted-mode radius from `(2 D L F / K)² × duration × B`
    /// by rounding its square root up to a whole helicity word. Equivalent
    /// encodings of the cutoff, duration and common-scale caps use the same
    /// reduced operands for the checked calculation.
    pub fn new(query: Query, [fine, coarse]: [PathEvidence; 2]) -> Result<Self, Error> {
        let paths = [
            fine.bounds(query, Side::Fine)?,
            coarse.bounds(query, Side::Coarse)?,
        ];
        let certification = Certification {
            subject: query.subject,
            paths,
        };
        let verifier = Verifier::new(query, &certification, paths).map_err(Error::Stream)?;
        Ok(Self { verifier })
    }

    /// Integrate the signed rate bounds over their exact tick duration, round
    /// the endpoints outward and submit the resulting midpoint and radius.
    /// Supply evidence bound to the side's trusted trajectory and exact
    /// retained projector as specified by [`RateEvidence`].
    /// Each path advances independently. A rejected slab can be retried.
    pub fn push(&mut self, evidence: RateEvidence) -> Result<(), Error> {
        if evidence.lower > evidence.upper {
            return Err(Error::RateOrder(evidence.side));
        }
        let window = evidence.window;
        let words = kernel::slab_words(
            evidence.lower,
            evidence.upper,
            tick_count(window),
            window.ticks_per_unit().get(),
        )
        .ok_or(Error::SlabLimit(evidence.side))?;
        let slab = Slab {
            window,
            contribution: words.center,
            quadrature: words.quadrature,
        };
        let certification = SlabCertification {
            subject: evidence.subject,
            side: evidence.side,
            cutoff: evidence.cutoff,
            slab,
        };
        self.verifier
            .push(evidence.side, &certification, slab)
            .map_err(Error::Stream)
    }

    /// Obtain the existing signed ledger once both paths cover the full window.
    pub fn finish(&self) -> Result<Ledger, Error> {
        self.verifier.finish().map_err(Error::Stream)
    }
}
