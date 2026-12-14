//! Signed Hall exchange from streamed integrals of each native path's retained rate.
//!
//! The caller obtains [`Certification`] and each [`SlabCertification`] through
//! its trusted producer channel. [`Verifier`] checks the submitted words
//! against those records and checks exact coverage of the physical window on
//! each grid. The fine and coarse partitions can differ and their slabs can
//! arrive interleaved.

use std::{cmp::Ordering, fmt, num::NonZeroU32};

use super::{
    NativeError, Query, Restriction, Side, SignedInterval, Subject, Tick, TimeWindow, kernel,
};

pub mod producer;

pub use kernel::StreamSum;

/// Positive physical wavenumber threshold `K`, in the reciprocal of the
/// grids' common length unit. The retained native true-curl band includes
/// modes through `K`. Equality compares the exact rational values.
#[derive(Clone, Copy, Debug)]
pub struct Cutoff {
    /// Numerator of `K`.
    pub numerator: NonZeroU32,
    /// Denominator of `K`.
    pub denominator: NonZeroU32,
}

impl PartialEq for Cutoff {
    fn eq(&self, other: &Self) -> bool {
        u64::from(self.numerator.get()) * u64::from(other.denominator.get())
            == u64::from(other.numerator.get()) * u64::from(self.denominator.get())
    }
}

impl Eq for Cutoff {}

/// Retained band and certified whole-window allowance for one native path.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PathBounds {
    /// Physical cutoff on this grid.
    pub cutoff: Cutoff,
    /// Outward bound on the magnitude of exchange omitted over the full
    /// window, in units of `1 / query.helicity_denominator()`.
    pub omitted_modes: u64,
}

/// Producer record for the full physical window and the two ordered paths.
///
/// The producer binds the immutable run IDs, native grids, shared origin and
/// orientation, guide and cochain scale. It attests to the oriented initial
/// flux restriction and the sampling of the same physical coefficient on both
/// grids. On each path it binds the native projector at the declared physical
/// cutoff and certifies its true ungathered-current tail. With
/// `D = query.helicity_denominator()`, the resulting whole-window bound is
/// `|true exchange - true retained rate integral| ≤ omitted_modes / D`.
#[derive(Clone, Copy, Debug)]
pub struct Certification {
    /// Certified subject, including the ordered immutable trajectory IDs.
    pub subject: Subject,
    /// Certified cutoffs and omitted-mode radii in fine, coarse order.
    pub paths: [PathBounds; 2],
}

/// Signed integral word and its outward radius over a positive-length slab.
#[derive(Clone, Copy, Debug)]
pub struct Slab {
    /// Exact endpoints on the query's physical clock.
    pub window: TimeWindow,
    /// Signed quadrature for the retained rate in units of `1 / D`.
    pub contribution: i128,
    /// Outward error radius of the signed quadrature in units of `1 / D`.
    pub quadrature: u64,
}

/// Producer record for the exact words and physical support of one slab.
///
/// The producer attests
/// `|true retained rate integral on this slab - contribution / D| ≤ quadrature / D`,
/// where `D = query.helicity_denominator()`. The allowance covers arithmetic,
/// time quadrature and numerical error relative to the target path for that
/// retained band. Each integral uses the same rate as the path's full-window
/// certification.
#[derive(Clone, Copy, Debug)]
pub struct SlabCertification {
    /// Geometry, guide, scale, ordered path IDs and full comparison window.
    pub subject: Subject,
    /// Selects the certified trajectory and its native grid from the subject.
    pub side: Side,
    /// Physical cutoff for the retained rate on this trajectory.
    pub cutoff: Cutoff,
    /// The authoritative quadrature word, radius and slab window.
    pub slab: Slab,
}

/// Signed comparison after both native paths cover the full physical window.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Ledger {
    /// The checked subject and requested tolerance.
    pub query: Query,
    /// Certified cutoffs and omitted-mode radii in fine, coarse order.
    pub paths: [PathBounds; 2],
    /// Signed slab totals and quadrature radii in fine, coarse order.
    pub sums: [StreamSum; 2],
    /// Enclosure of fine exchange minus coarse exchange in units of `1 / D`.
    pub interval: SignedInterval,
}

/// Reason the stream or a proposed slab failed verification.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// The query differs from the certified full-window subject.
    UncertifiedSubject,
    /// The requested cutoff or omitted-mode radius differs from the producer record.
    UncertifiedBounds(Side),
    /// Fine and coarse grids failed the aligned native geometry check.
    Geometry(NativeError),
    /// The slab or its certification uses a different physical clock.
    Clock(Side),
    /// The slab's physical subject, side, cutoff, timestamps or words lack matching certification.
    UncertifiedSlab(Side),
    /// The slab starts after the accepted end of this path.
    Gap(Side),
    /// The slab starts before the accepted end of this path.
    Overlap(Side),
    /// The slab ends beyond the requested physical window.
    PastEnd(Side),
    /// This path still has part of the window to cover.
    Incomplete(Side),
    /// A path's accumulated word or quadrature allowance exceeded its range.
    AccumulationLimit(Side),
    /// The completed comparison's center or an interval endpoint exceeded its range.
    IntervalLimit,
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::UncertifiedSubject => {
                f.write_str("the requested subject differs from the certification")
            }
            Self::UncertifiedBounds(side) => {
                write!(f, "{side:?} path bounds differ from the certification")
            }
            Self::Geometry(source) => source.fmt(f),
            Self::Clock(side) => write!(f, "{side:?} slab clock differs from the query"),
            Self::UncertifiedSlab(side) => write!(f, "{side:?} slab lacks matching certification"),
            Self::Gap(side) => write!(f, "{side:?} slab leaves a gap"),
            Self::Overlap(side) => write!(f, "{side:?} slab overlaps the accepted path"),
            Self::PastEnd(side) => write!(f, "{side:?} slab extends beyond the query window"),
            Self::Incomplete(side) => write!(f, "{side:?} path has incomplete time coverage"),
            Self::AccumulationLimit(side) => write!(f, "{side:?} slab sum exceeds the word range"),
            Self::IntervalLimit => f.write_str("signed helicity interval exceeds the word range"),
        }
    }
}

impl std::error::Error for Error {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            Self::Geometry(source) => Some(source),
            _ => None,
        }
    }
}

#[derive(Clone, Copy, Debug)]
struct Progress {
    through: Tick,
    sum: StreamSum,
}

/// One-pass verifier holding a cursor and two running words per path.
#[derive(Debug)]
pub struct Verifier {
    query: Query,
    paths: [PathBounds; 2],
    progress: [Progress; 2],
    interval: Option<SignedInterval>,
}

impl Verifier {
    /// Match the requested subject, cutoffs and both omitted-mode radii
    /// against the trusted full-window certification and check native nesting.
    pub fn new(
        query: Query,
        certification: &Certification,
        paths: [PathBounds; 2],
    ) -> Result<Self, Error> {
        let subject = query.subject;
        if !subject.matches(certification.subject) {
            return Err(Error::UncertifiedSubject);
        }
        for side in [Side::Fine, Side::Coarse] {
            if paths[side.index()] != certification.paths[side.index()] {
                return Err(Error::UncertifiedBounds(side));
            }
        }
        Restriction::new(subject.fine_grid, subject.coarse_grid).map_err(Error::Geometry)?;
        Ok(Self {
            query,
            paths,
            progress: [Progress {
                through: subject.window.endpoints()[0],
                sum: StreamSum::default(),
            }; 2],
            interval: None,
        })
    }

    /// Append one certified contiguous slab to the given path. A rejected
    /// submission leaves both cursors and sums available for retry. The last
    /// slab also checks that the signed enclosure fits before it is accepted.
    pub fn push(
        &mut self,
        side: Side,
        certification: &SlabCertification,
        slab: Slab,
    ) -> Result<(), Error> {
        let subject = self.query.subject;
        let clock = subject.window.clock();
        if slab.window.clock() != clock
            || certification.slab.window.clock() != clock
            || certification.subject.window.clock() != clock
        {
            return Err(Error::Clock(side));
        }
        let i = side.index();
        if !subject.matches(certification.subject)
            || certification.side != side
            || certification.cutoff != self.paths[i].cutoff
            || !slab.window.matches(certification.slab.window)
            || slab.contribution != certification.slab.contribution
            || slab.quadrature != certification.slab.quadrature
        {
            return Err(Error::UncertifiedSlab(side));
        }
        let [start, end] = slab.window.endpoints();
        match start.compare(self.progress[i].through) {
            Ordering::Greater => return Err(Error::Gap(side)),
            Ordering::Less => return Err(Error::Overlap(side)),
            Ordering::Equal => {}
        }
        let terminal = subject.window.endpoints()[1];
        if end.compare(terminal).is_gt() {
            return Err(Error::PastEnd(side));
        }

        let sum =
            kernel::accumulate_stream(self.progress[i].sum, slab.contribution, slab.quadrature)
                .ok_or(Error::AccumulationLimit(side))?;
        let mut next = self.progress;
        next[i] = Progress { through: end, sum };
        if next.iter().all(|p| p.through.compare(terminal).is_eq()) {
            let [fine, coarse] = next.map(|p| p.sum);
            let interval = kernel::enclose_stream(
                fine,
                coarse,
                self.paths[0].omitted_modes,
                self.paths[1].omitted_modes,
                self.query.tolerance,
            )
            .ok_or(Error::IntervalLimit)?;
            self.interval = Some(interval);
        }
        self.progress = next;
        Ok(())
    }

    /// Return the completed ledger, or the first path that needs more slabs.
    pub fn finish(&self) -> Result<Ledger, Error> {
        let Some(interval) = self.interval else {
            let terminal = self.query.subject.window.endpoints()[1];
            let side = if self.progress[0].through.compare(terminal).is_eq() {
                Side::Coarse
            } else {
                Side::Fine
            };
            return Err(Error::Incomplete(side));
        };
        Ok(Ledger {
            query: self.query,
            paths: self.paths,
            sums: self.progress.map(|p| p.sum),
            interval,
        })
    }
}
