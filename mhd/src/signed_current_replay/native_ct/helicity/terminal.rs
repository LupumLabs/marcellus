//! Compare the change in fluctuation helicity on two native grids.
//!
//! The query declares the clock, box dimensions and cochain scale. The
//! caller obtains the certification through a trusted producer channel.
//! The producer attests that both paths share a physical origin and
//! orientation, that their coefficient tables sample the same physical
//! coefficient, and that the target coarse initial flux is the oriented
//! restriction of the target fine initial flux. It also certifies that the
//! radii cover the stated errors. Verification checks integer nesting and
//! matching box dimensions. [`verify`] matches the encoded checkpoint rows
//! and radii against the certified receipt. [`stream`]
//! compares signed integrals of the retained native Hall rate on two
//! independently partitioned paths. Its [producer]
//! derives both the quadrature and omitted-mode radii from trusted evidence.
//!
//! [`verify`]: crate::signed_current_replay::native_ct::helicity::terminal::verify
//! [`stream`]: crate::signed_current_replay::native_ct::helicity::terminal::stream
//! [producer]: crate::signed_current_replay::native_ct::helicity::terminal::stream::producer

use std::{
    cmp::Ordering,
    fmt,
    num::{NonZeroU16, NonZeroU32},
};

use super::{
    Checkpoint, Endpoint, Error as NativeError, FluctuationLedger, Grid, remap::Restriction,
    verify_fluctuation,
};

mod kernel;

pub mod stream;

#[cfg(test)]
mod tests;

pub use kernel::{Bounds, SignedInterval, Verdict};

#[derive(Clone, Copy, Debug)]
struct Tick {
    word: i64,
    ticks_per_unit: NonZeroU32,
}

impl Tick {
    // Both ticks must use the same physical clock. Each product fits in i128.
    fn compare(self, other: Self) -> Ordering {
        (i128::from(self.word) * i128::from(other.ticks_per_unit.get()))
            .cmp(&(i128::from(other.word) * i128::from(self.ticks_per_unit.get())))
    }
}

/// A positive-length interval on a declared physical clock.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TimeWindow {
    clock: u64,
    ticks: [i64; 2],
    ticks_per_unit: NonZeroU32,
}

impl TimeWindow {
    /// Use `clock` to identify the epoch and time unit. Each tick is
    /// `1 / ticks_per_unit` of that unit. The ending tick must follow the start.
    pub fn from_ticks(clock: u64, ticks: [i64; 2], ticks_per_unit: NonZeroU32) -> Option<Self> {
        (ticks[0] < ticks[1]).then_some(Self {
            clock,
            ticks,
            ticks_per_unit,
        })
    }

    /// Identifier of the epoch and common time unit.
    pub const fn clock(self) -> u64 {
        self.clock
    }

    /// Starting and ending tick, in that order.
    pub const fn ticks(self) -> [i64; 2] {
        self.ticks
    }

    /// Exact number of ticks per clock unit.
    pub const fn ticks_per_unit(self) -> NonZeroU32 {
        self.ticks_per_unit
    }

    fn endpoints(self) -> [Tick; 2] {
        self.ticks.map(|word| Tick {
            word,
            ticks_per_unit: self.ticks_per_unit,
        })
    }

    fn matches(self, other: Self) -> bool {
        self.clock == other.clock
            && self
                .endpoints()
                .into_iter()
                .zip(other.endpoints())
                .all(|(left, right)| left.compare(right).is_eq())
    }
}

/// Physical subject of one fine-minus-coarse helicity comparison.
///
/// The producer certifies a shared origin and orientation. The verifier
/// checks integer nesting from the grid dimensions. On each axis the fine
/// extent is divisible by the coarse extent, and the coarse cell length
/// equals the fine cell length times that ratio.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Subject {
    /// The physical window requested for both trajectories.
    pub window: TimeWindow,
    /// Identifiers of the fine and coarse trajectories, in that order. Each
    /// identifies one immutable run in the trusted producer's namespace,
    /// including its model, initial data and discretization.
    pub trajectories: [u128; 2],
    /// Native fine grid dimensions in the producer's certified frame.
    pub fine_grid: Grid,
    /// Native coarse grid on the same box, formed from whole fine cells.
    pub coarse_grid: Grid,
    /// Constant fine guide flux mantissas in positive face orientation.
    pub fine_guide: [i16; 3],
    /// Common positive denominator for the integrated flux and primitive words.
    pub cochain_scale: NonZeroU16,
}

impl Subject {
    fn matches(self, other: Self) -> bool {
        self.window.matches(other.window)
            && Self {
                window: other.window,
                ..self
            } == other
    }
}

/// Requested physical comparison and absolute tolerance.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Query {
    /// Physical context and the requested pair of trajectories.
    pub subject: Subject,
    /// Absolute tolerance in units of `1 / helicity_denominator()`.
    pub tolerance: u64,
}

impl Query {
    /// Positive denominator for the signed readouts, radii and tolerance.
    pub fn helicity_denominator(self) -> u64 {
        let scale = u64::from(self.subject.cochain_scale.get());
        8 * scale * scale
    }
}

/// Endpoint evidence and certified error radii for one named trajectory.
#[derive(Clone, Copy, Debug)]
pub struct Trajectory<'a> {
    /// Unique run identifier assigned by the trusted producer. A different
    /// model, initial state or executed trajectory requires a different ID.
    pub id: u128,
    /// Physical clock and the exact timestamps of `before` and `after`.
    pub window: TimeWindow,
    /// Native checkpoint at the start of the window. Uses its flux and primitive.
    pub before: Checkpoint<'a>,
    /// Native checkpoint at the end of the window. Uses its flux and primitive.
    pub after: Checkpoint<'a>,
    /// Outward radii in the query's helicity units.
    pub bounds: Bounds,
}

/// The two trajectory records used by the signed endpoint comparison.
#[derive(Clone, Copy, Debug)]
pub struct Receipt<'a> {
    /// Fine native endpoint evidence.
    pub fine: Trajectory<'a>,
    /// Coarse native endpoint evidence.
    pub coarse: Trajectory<'a>,
}

/// Authoritative reference record for the exact payload that a producer certified.
///
/// Supply it from the trusted producer side of the verification boundary. Its
/// authority comes from that channel. Verification checks the submitted
/// receipt against the reference rows and bounds by exact equality.
/// The producer certifies a single physical origin and orientation for both
/// sets of cochains and the `Mhd.HallTerminalReplay.Coverage` inequalities
/// for each path and its supplied [`Bounds`]. The caller chooses the query's
/// trajectory IDs and authoritative record from the same trusted producer
/// namespace.
///
/// At the initial physical time, the producer attests that the target
/// coarse face flux is the oriented sum of the target fine flux on the
/// fine faces that tile each coarse face. The producer binds both native
/// coefficient tables to samples of the same physical coefficient at the
/// respective cell centers. These conditions concern the target paths. The
/// encoded checkpoints can carry certified endpoint or omitted-mode errors.
#[derive(Clone, Copy, Debug)]
pub struct Certification<'a> {
    /// The producer's certified geometry, time window, paths and cochain scale.
    pub subject: Subject,
    /// The producer's certified endpoint cochains and error bounds.
    pub receipt: Receipt<'a>,
}

/// Verified endpoint readings and the signed enclosure for the query.
/// Divide the endpoint helicity and interval numerators by
/// [`Query::helicity_denominator`] to recover physical helicity units.
/// Divide each endpoint's cut mantissas by `query.subject.cochain_scale` to
/// decode the physical flux in the common flux unit.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Ledger {
    /// The window, trajectories, grid context, units and tolerance checked.
    pub query: Query,
    /// Fine readings at the start and end, in that order.
    pub fine: [FluctuationLedger; 2],
    /// Coarse readings at the start and end, in that order.
    pub coarse: [FluctuationLedger; 2],
    /// The certified allowances supplied for the fine and coarse paths, in that order.
    pub bounds: [Bounds; 2],
    /// Signed enclosure in units of `1 / query.helicity_denominator()`.
    pub interval: SignedInterval,
}

/// Native path in a fine-minus-coarse comparison.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Side {
    /// Fine native path.
    Fine,
    /// Coarse native path.
    Coarse,
}

impl Side {
    const fn index(self) -> usize {
        match self {
            Self::Fine => 0,
            Self::Coarse => 1,
        }
    }
}

/// Why the endpoint comparison receipt was refused.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// The queried physical subject differs from the certified one.
    UncertifiedSubject,
    /// The record identifies a trajectory different from the one requested.
    Trajectory(Side),
    /// The record's clock, start or end disagrees with the requested window.
    Window(Side),
    /// A trajectory's exact endpoint words or error bounds lack matching certification.
    UncertifiedPayload(Side),
    /// The grids failed the aligned native geometry check.
    Geometry(NativeError),
    /// A native endpoint failed its ledger checks.
    Checkpoint {
        /// Trajectory with the failing endpoint.
        side: Side,
        /// Time endpoint with the failing evidence.
        endpoint: Endpoint,
        /// Underlying native ledger refusal.
        source: NativeError,
    },
    /// The signed center or an interval endpoint exceeded the word range.
    ArithmeticLimit,
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::UncertifiedSubject => {
                f.write_str("the requested subject differs from the certification")
            }
            Self::Trajectory(side) => write!(f, "{side:?} trajectory differs from the query"),
            Self::Window(side) => write!(f, "{side:?} trajectory window differs from the query"),
            Self::UncertifiedPayload(side) => write!(
                f,
                "{side:?} endpoint payload differs from the certification"
            ),
            Self::Geometry(source) => source.fmt(f),
            Self::Checkpoint {
                side,
                endpoint,
                source,
            } => write!(
                f,
                "{side:?} trajectory {endpoint:?} checkpoint failed ({source})"
            ),
            Self::ArithmeticLimit => f.write_str("signed helicity interval exceeds the word range"),
        }
    }
}

impl std::error::Error for Error {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            Self::Geometry(source) | Self::Checkpoint { source, .. } => Some(source),
            _ => None,
        }
    }
}

/// Verify four native fluctuation helicities and compare their signed
/// difference of increments with the closed absolute tolerance band.
///
/// Along each axis the fine extent must be divisible by the coarse extent,
/// and the coarse cell length must equal the fine cell length times that ratio.
/// The coarse guide is the oriented face restriction of the fine guide in
/// the producer's certified frame. The shared helicity scale and the exact
/// endpoint words and allowances are bound to the trusted certification
/// before computing a verdict. Work is linear in the grid sizes with constant
/// scratch space.
pub fn verify(
    query: Query,
    certification: &Certification<'_>,
    receipt: Receipt<'_>,
) -> Result<Ledger, Error> {
    let subject = query.subject;
    if !subject.matches(certification.subject) {
        return Err(Error::UncertifiedSubject);
    }
    for (side, trajectory) in [(Side::Fine, receipt.fine), (Side::Coarse, receipt.coarse)] {
        if trajectory.id != subject.trajectories[side.index()] {
            return Err(Error::Trajectory(side));
        }
        if !subject.window.matches(trajectory.window) {
            return Err(Error::Window(side));
        }
    }
    let restriction =
        Restriction::new(subject.fine_grid, subject.coarse_grid).map_err(Error::Geometry)?;
    let fine_guide = subject.fine_guide.map(i64::from);
    let coarse_guide = restriction.coarse_guide(fine_guide);
    let fine = verify_ends(subject.fine_grid, fine_guide, Side::Fine, receipt.fine)?;
    let coarse = verify_ends(
        subject.coarse_grid,
        coarse_guide,
        Side::Coarse,
        receipt.coarse,
    )?;
    for (side, submitted, reference) in [
        (Side::Fine, receipt.fine, certification.receipt.fine),
        (Side::Coarse, receipt.coarse, certification.receipt.coarse),
    ] {
        if !matches_certified(submitted, reference) {
            return Err(Error::UncertifiedPayload(side));
        }
    }
    let interval = kernel::enclose(
        fine[0].helicity_eighths,
        fine[1].helicity_eighths,
        coarse[0].helicity_eighths,
        coarse[1].helicity_eighths,
        receipt.fine.bounds,
        receipt.coarse.bounds,
        query.tolerance,
    )
    .ok_or(Error::ArithmeticLimit)?;
    Ok(Ledger {
        query,
        fine,
        coarse,
        bounds: [receipt.fine.bounds, receipt.coarse.bounds],
        interval,
    })
}

fn matches_certified(submitted: Trajectory<'_>, reference: Trajectory<'_>) -> bool {
    submitted.id == reference.id
        && submitted.window.matches(reference.window)
        && submitted.bounds == reference.bounds
        && submitted.before.flux == reference.before.flux
        && submitted.before.potential == reference.before.potential
        && submitted.after.flux == reference.after.flux
        && submitted.after.potential == reference.after.potential
}

fn verify_ends(
    grid: Grid,
    guide: [i64; 3],
    side: Side,
    path: Trajectory<'_>,
) -> Result<[FluctuationLedger; 2], Error> {
    let read = |checkpoint: Checkpoint<'_>, endpoint| {
        verify_fluctuation(grid, guide, checkpoint.flux, checkpoint.potential, endpoint).map_err(
            |source| Error::Checkpoint {
                side,
                endpoint,
                source,
            },
        )
    };
    Ok([
        read(path.before, Endpoint::Before)?,
        read(path.after, Endpoint::After)?,
    ])
}
