//! The enclosure ledger: every reported number with what it bounds, when,
//! against which truth, how strongly and under which premises.
//!
//! A [`Reading`] is keyed by its output `O` and rung level `R` (types), by
//! its [`Medium`], which fixes the output's domain and norm, by its
//! [`Window`], by the rung's value (the [`Closure`] at R2, the [`Site`]
//! at R3) and by its [`Authority`]; its [`Grounds`] and [`Premises`]
//! qualify it. It has no public constructor: the producers below read
//! sealed results or make the kernel calls themselves, so a caller's word
//! enters a reading only as a named premise. [`Reading::sum`] adds two
//! readings of one key; a rung rises only through a named gap supplier
//! ([`MeasuredDefect`]), and without one the higher rung reads
//! `unbounded` ([`Reading::raised`]).
//!
//! | rung | truth | producers |
//! |------|-------|-----------|
//! | R0 [`FiniteReference`] | the exact finite reference | none yet |
//! | R1 [`PrescribedTraction`] | the continuum slab under the receipts' traction | `Reading::tube_state`, `tube_rate`, `tube_height` |
//! | R2 [`WindClosure`] | the continuum slab under a named closure | [`Reading::port_cell`], [`StoredCell`], [`DriftRun`], [`Reading::declared`] |
//! | R3 [`Physical`] | a physical sea or a wave tank | none: needs a [`MeasuredDefect`] |
//!
//! A calibrated statistical allowance is a [`Tolerance`]: a sentence, never
//! a reading or a radius.
//!
//! Every reading displays as one line, its fields separated by ` | `:
//!
//! ```text
//! <output> (<medium>) on <window>: <= <radius rounded up> <units> | <rung> | <authority> (<grounds>) | premises: <names, "; ">
//! <output> (<medium>) on <window>: unbounded | <rung> | <reason>
//! ```
//!
//! The ledger uses only `core` and the types it reads, so it needs no
//! dependency of its own: it compiles with the rest of `free_surface` under
//! the `surface` feature. The reading of the continuum tube, whose exact
//! rationals need the big-integer crates, is gated on the `tube` feature
//! with the tube itself.
//!
//! The tube's reading, with the `tube` feature:
//!
//! ```
//! # #[cfg(feature = "tube")]
//! # fn main() {
//! use navier::free_surface::response::enclosure::{Physical, Reading, Site};
//! use navier::free_surface::response::*;
//!
//! // One cell of 1/32 s from rest under a normal ramp on mode (1, 0).
//! let parameters = Parameters::new([1.0, 1.0, 0.1, 1.0, 0.2, 0.7]).unwrap();
//! let operator = Operator::new(parameters, VerticalOrder::new(4, 4).unwrap()).unwrap();
//! let mut end = [Traction::ZERO; MODES];
//! end[0].normal = [0.01, 0.0];
//! let traction = operator
//!     .traction_cell(0.0, 1.0 / 32.0, [Traction::ZERO; MODES], end)
//!     .unwrap();
//! let receipt = operator
//!     .rest(0.0)
//!     .unwrap()
//!     .prepare(&traction, Method::RadauIIA, Limits::default(), &mut Budget::new(100_000_000))
//!     .unwrap()
//!     .commit();
//! let mut work = Budget::new(u64::MAX);
//! let mut tube = ResponseTube::new(TubeStart::Rest).unwrap();
//! tube.extend(receipt.continuum_defect(&mut work).unwrap(), &mut work).unwrap();
//! let reading = Reading::tube_state(&tube, 0).unwrap();
//! assert_eq!(
//!     reading.to_string(),
//!     "tube state error root (h, rho, mu, g, gamma, k0 = 1, 1, 0.1, 1, 0.2, 0.7) on [0, 0.03125] s: <= 7.954e-6 sqrt(J/m^2) \
//!      | R1 continuum slab under prescribed traction \
//!      | certified computation (written continuum linear-slab tube derivation) \
//!      | premises: strong regularity; rest start"
//! );
//! assert_eq!(
//!     reading.raised(Physical::new(Site::Sea)).to_string(),
//!     "tube state error root (h, rho, mu, g, gamma, k0 = 1, 1, 0.1, 1, 0.2, 0.7) on [0, 0.03125] s: unbounded | R3 physical sea \
//!      | no gap supplier reaches this rung"
//! );
//! # }
//! # #[cfg(not(feature = "tube"))]
//! # fn main() {}
//! ```

use crate::free_surface::response::piecewise_flow::charge::ChargeRefusal;
use crate::free_surface::response::piecewise_flow::charge::radius::RadiusWordsV1;
use crate::free_surface::response::piecewise_flow::charge::radius::kernel::port::PortRefusal;
use crate::free_surface::response::piecewise_flow::charge::radius::kernel::port::allowance::AllowanceRefusal;
use crate::free_surface::response::piecewise_flow::charge::radius::kernel::port::stored::StoredRefusal;
use core::convert::Infallible;
use core::fmt;
use core::marker::PhantomData;

mod decimal;
mod drift;
mod laminar;
mod premise;
#[cfg(test)]
mod tests;
mod tolerance;
#[cfg(feature = "tube")]
mod tube;
mod wind;

#[cfg(feature = "tube")]
pub use tube::TubeReadingRefusal;

pub use drift::{DriftRun, DriftSteps};
pub use premise::{Ground, Grounds, Premise, Premises};
pub use tolerance::{TOLERANCE_MIN_STARTS, Tolerance};
pub use wind::{PortCellWords, StoredCell, StoredCellWords};

use decimal::Upward;

mod sealed {
    pub trait Sealed {}
}

/// What a reading bounds: the error of one quantity in one norm. Sealed.
pub trait Output: sealed::Sealed {
    /// The printed name of the bounded error.
    const NAME: &'static str;
    /// The norm, in the symbols of the producer's statement.
    const NORM: &'static str;
    /// SI units of the error, hence of its radius.
    const UNITS: &'static str;
}

/// Lean `jointErrorRoot`: the actual state against the reference in the
/// energy norm over the three modes. The wind lane's radius rows, which
/// charge `I / 4`, bound it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum JointErrorRoot {}

/// Lean `heightErrorRoot`: the height part of the error alone. The drift
/// lane's radius rows, which charge `I / 2`, bound it; it never meets
/// [`JointErrorRoot`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HeightErrorRoot {}

impl sealed::Sealed for JointErrorRoot {}
impl sealed::Sealed for HeightErrorRoot {}

impl Output for JointErrorRoot {
    const NAME: &'static str = "joint error root";
    const NORM: &'static str = "sqrt(sum_m ||U_m - C_m||^2 / 2)";
    const UNITS: &'static str = "sqrt(J/m^2)";
}

impl Output for HeightErrorRoot {
    const NAME: &'static str = "height error root";
    const NORM: &'static str = "sqrt(sum_m R_m ||eta_m - c_m||^2 / 2)";
    const UNITS: &'static str = "sqrt(J/m^2)";
}

/// The truth a ball encloses. The level is the type; the closure or site,
/// where a level has one, is its value. Sealed.
pub trait Rung: sealed::Sealed + Copy + Eq + fmt::Debug + fmt::Display {}

/// R0: the exact finite reference itself.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FiniteReference;

/// R1: the continuum linear slab under the receipts' prescribed traction.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PrescribedTraction;

/// R2: the continuum slab under a named wind closure.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WindClosure(Closure);

/// R3: a physical system at a site. A wave tank is a rung of its own site,
/// not a premise on the sea: its truth is another system, and as a premise
/// it would let a tank reading share a key with a sea reading.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Physical(Site);

impl WindClosure {
    pub const fn new(closure: Closure) -> Self {
        Self(closure)
    }

    pub const fn closure(self) -> Closure {
        self.0
    }
}

impl Physical {
    pub const fn new(site: Site) -> Self {
        Self(site)
    }

    pub const fn site(self) -> Site {
        self.0
    }
}

impl sealed::Sealed for FiniteReference {}
impl sealed::Sealed for PrescribedTraction {}
impl sealed::Sealed for WindClosure {}
impl sealed::Sealed for Physical {}
impl Rung for FiniteReference {}
impl Rung for PrescribedTraction {}
impl Rung for WindClosure {}
impl Rung for Physical {}

/// A rung above `R`: the targets of [`Reading::raised`].
pub trait Above<R: Rung>: Rung {}
impl Above<FiniteReference> for PrescribedTraction {}
impl Above<FiniteReference> for WindClosure {}
impl Above<FiniteReference> for Physical {}
impl Above<PrescribedTraction> for WindClosure {}
impl Above<PrescribedTraction> for Physical {}
impl Above<WindClosure> for Physical {}

impl fmt::Display for FiniteReference {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("R0 finite reference")
    }
}

impl fmt::Display for PrescribedTraction {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("R1 continuum slab under prescribed traction")
    }
}

impl fmt::Display for WindClosure {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "R2 {}", self.0)
    }
}

impl fmt::Display for Physical {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "R3 {}", self.0)
    }
}

/// `U10`, the wind speed at 10 m, as a binary64 word in m/s. It names a
/// closure; no kernel reads it, and the closure's premises tie it to the
/// kernel's words.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WindSpeed(u64);

impl WindSpeed {
    /// A finite positive speed.
    pub fn new(speed: f64) -> Option<Self> {
        (speed.is_finite() && speed > 0.0).then_some(Self(speed.to_bits()))
    }

    pub const fn word(self) -> u64 {
        self.0
    }
}

impl fmt::Display for WindSpeed {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", f64::from_bits(self.0))
    }
}

/// A named wind closure of R2 at one wind speed. Its premises are the
/// modelling choices that define its truth, printed with every reading.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Closure {
    /// The wave-coherent port law: normal load `-(Hc + G J) eta - beta v`.
    Port(WindSpeed),
    /// The three-term air law (stiffness, gyroscopic, added mass) on the
    /// stored reactive route.
    ThreeTermAir(WindSpeed),
    /// A drift layer under the drag law, in the base-state model `model`.
    /// The perturbation's viscosity is molecular in every model.
    Drift { wind: WindSpeed, model: DriftModel },
}

impl Closure {
    pub const fn wind(self) -> WindSpeed {
        match self {
            Self::Port(wind) | Self::ThreeTermAir(wind) | Self::Drift { wind, .. } => wind,
        }
    }

    /// The closure's modelling premises.
    pub const fn premises(self) -> Premises {
        match self {
            Self::Port(_) => Premises::of(&[Premise::WeakSolution, Premise::ConstantCoefficients]),
            Self::ThreeTermAir(_) => Premises::of(&[
                Premise::PairedSolution,
                Premise::AddedMass,
                Premise::ConstantCoefficients,
            ]),
            Self::Drift { model, .. } => Premises::of(&[
                Premise::Piola,
                Premise::WeakSolution,
                Premise::DragLaw,
                Premise::MolecularViscosity,
            ])
            .union(model.premises()),
        }
    }
}

impl fmt::Display for Closure {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Port(wind) => write!(f, "port law at U10 = {wind} m/s"),
            Self::ThreeTermAir(wind) => {
                write!(f, "three-term air law, stored route, at U10 = {wind} m/s")
            }
            Self::Drift { wind, model } => {
                write!(f, "{model} at U10 = {wind} m/s")?;
                match model {
                    DriftModel::LaminarStep(regime) => write!(f, ", {regime}"),
                    _ => Ok(()),
                }
            }
        }
    }
}

/// The base state of a drift closure. Only [`Self::LaminarStep`]
/// has producers; the other models carry their premises so that a supplier
/// can be added, and read nothing yet.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DriftModel {
    /// The laminar erfc layer of an impulsively started constant stress, in
    /// its regime against the laminar window.
    LaminarStep(Regime),
    /// A laminar layer under a nonnegative stress history, with the moment
    /// word `M <= Q^2 / pi`, `Q` the stress impulse.
    LaminarHistory,
    /// A post-transition layer of depth-uniform diffusivity; its only proved
    /// bound is `M <= Q^2 / pi`, `Q` the integrated kinematic stress.
    UniformDiffusivity,
    /// Profile words supplied as per-cell suprema of a measurement.
    MeasuredProfile,
}

impl DriftModel {
    pub const fn premises(self) -> Premises {
        match self {
            Self::LaminarStep(_) => Premises::of(&[Premise::Slice, Premise::StepProfile]),
            Self::LaminarHistory => Premises::of(&[Premise::StressHistory, Premise::HistoryMoment]),
            Self::UniformDiffusivity => Premises::of(&[
                Premise::DiffusivityBox,
                Premise::InheritedState,
                Premise::UnresolvedStress,
            ]),
            Self::MeasuredProfile => Premises::of(&[
                Premise::ProfileEnvelope,
                Premise::InheritedState,
                Premise::UnresolvedStress,
            ]),
        }
    }
}

impl fmt::Display for DriftModel {
    /// The model's name; a closure prints the regime after its wind.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::LaminarStep(_) => "laminar step drift layer",
            Self::LaminarHistory => "laminar history drift layer",
            Self::UniformDiffusivity => "uniform-diffusivity drift layer",
            Self::MeasuredProfile => "measured-profile drift layer",
        })
    }
}

/// A laminar reading against its window `Re_s(t) = 2 S t / sqrt(pi) <= 360`
/// (Veron and Melville 2001, first waves on rising-wind ramps, transferred
/// to a step: a diagnostic criterion). The ledger checks it exactly at the
/// reading's end and never refuses on it: past the window a reading prints
/// as extrapolated, and the two regimes are two keys, so they never add.
/// The numbers are diagnostic binary64 words.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Regime {
    /// `Re_s <= 360` at the end, so on the whole window.
    Laminar { reynolds: u64 },
    /// `Re_s > 360` at the end: the window closed at `closed` s.
    Extrapolated { reynolds: u64, closed: u64 },
}

impl fmt::Display for Regime {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let criterion = "Re_c 360 diagnostic";
        match *self {
            Self::Laminar { reynolds } => write!(
                f,
                "laminar window Re_s {:.1} <= {criterion}",
                f64::from_bits(reynolds)
            ),
            Self::Extrapolated { reynolds, closed } => write!(
                f,
                "EXTRAPOLATED past the laminar window: Re_s {:.1} > {criterion}, closed at {:.3} s",
                f64::from_bits(reynolds),
                f64::from_bits(closed)
            ),
        }
    }
}

/// The registry name of a laboratory facility.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FacilityId(&'static str);

impl FacilityId {
    pub const fn new(name: &'static str) -> Self {
        Self(name)
    }
}

impl fmt::Display for FacilityId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.0)
    }
}

/// The physical system of R3, part of the key: two sites, or two tanks,
/// are two truths and never add.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Site {
    /// The open sea.
    Sea,
    /// A laboratory wave tank: walls, finite fetch, fan wind.
    Tank(FacilityId),
}

impl fmt::Display for Site {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Sea => f.write_str("physical sea"),
            Self::Tank(facility) => write!(f, "wave tank {facility}"),
        }
    }
}

/// The six original parameter words `h, rho, mu, g, gamma, k0` of the
/// slab. They fix the domain and the norm of every output, so readings of
/// two media never add.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Medium([u64; 6]);

impl Medium {
    pub const fn new(words: [u64; 6]) -> Self {
        Self(words)
    }

    pub const fn words(self) -> [u64; 6] {
        self.0
    }
}

impl fmt::Display for Medium {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let [h, rho, mu, g, gamma, k0] = self.0.map(f64::from_bits);
        write!(
            f,
            "h, rho, mu, g, gamma, k0 = {h}, {rho}, {mu}, {g}, {gamma}, {k0}"
        )
    }
}

/// When a reading holds, as original binary64 time words in s: words, not
/// values, so `-0` and `0` are different windows. A word prints as its
/// shortest round-trip decimal.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Window {
    /// Every time of the cell `[start, start + duration]`.
    Cell { start: u64, duration: u64 },
    /// Every time of `[start, end]`.
    Span { start: u64, end: u64 },
    /// The instant `start + theta duration` of a cell, `theta` in `[0, 1]`.
    Instant {
        start: u64,
        duration: u64,
        theta: u64,
    },
}

/// `[a, a + d]` with the end as one word when the binary64 sum is exact
/// (its two-sum error vanishes), else as the sum of the two words.
struct CellText(u64, u64);

impl fmt::Display for CellText {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let (a, d) = (f64::from_bits(self.0), f64::from_bits(self.1));
        let sum = a + d;
        let back = sum - a;
        let exact = sum.is_finite() && (a - (sum - back)) + (d - back) == 0.0;
        if exact {
            write!(f, "[{a}, {sum}]")
        } else {
            write!(f, "[{a}, {a} + {d}]")
        }
    }
}

impl fmt::Display for Window {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::Cell { start, duration } => write!(f, "{} s", CellText(start, duration)),
            Self::Span { start, end } => {
                write!(f, "[{}, {}] s", f64::from_bits(start), f64::from_bits(end))
            }
            Self::Instant {
                start,
                duration,
                theta,
            } => write!(
                f,
                "theta {} of {} s",
                f64::from_bits(theta),
                CellText(start, duration)
            ),
        }
    }
}

/// How strongly a bound is established, weakest first.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Authority {
    /// A numerical observation without a bound; no reading carries it.
    Diagnostic,
    /// Exact checked arithmetic on actual words, under a written derivation
    /// or a Lean statement of what the check means.
    CertifiedComputation,
    /// A certified computation whose source a current proof profile pins.
    SourceQualified,
    /// A Lean theorem about the extracted kernel itself.
    LeanTheorem,
}

impl fmt::Display for Authority {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Diagnostic => "diagnostic",
            Self::CertifiedComputation => "certified computation",
            Self::SourceQualified => "source qualified",
            Self::LeanTheorem => "Lean theorem",
        })
    }
}

/// Why a reading has no bound at its rung.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Unbounded {
    /// No gap supplier reaches this rung from the producer's.
    NoSupplier,
    /// The tube's rate channel is unbounded on the cell: a rest start under
    /// load, a supplied start without a rate premise, or a load jump.
    RateChannel,
    /// No binary64 word lies above the producer's exact bound.
    Overflow,
}

impl fmt::Display for Unbounded {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::NoSupplier => "no gap supplier reaches this rung",
            Self::RateChannel => "the tube's rate channel is unbounded",
            Self::Overflow => "no binary64 word above the bound",
        })
    }
}

/// Which part of the key two readings disagree on.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum KeyMismatch {
    /// Another closure or site.
    Rung,
    Medium,
    Window,
    Authority,
}

impl fmt::Display for KeyMismatch {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "readings of another key: {self:?}")
    }
}

impl core::error::Error for KeyMismatch {}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Bound {
    radius: RadiusWordsV1,
    authority: Authority,
    grounds: Grounds,
    premises: Premises,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Claim {
    Bounded(Bound),
    Unbounded(Unbounded),
}

/// One reported number: an exact upper bound, at its authority and under
/// its premises, on output `O`'s error over its window against the truth of
/// rung `R`; or `unbounded`.
///
/// No public constructor, so no caller fabricates one:
///
/// ```compile_fail,E0451
/// use navier::free_surface::response::enclosure::*;
/// fn forged(other: &Reading<HeightErrorRoot, WindClosure>) -> Reading<HeightErrorRoot, WindClosure> {
///     Reading { ..*other }
/// }
/// ```
///
/// Readings of different outputs or rung levels do not add:
///
/// ```compile_fail,E0308
/// use navier::free_surface::response::enclosure::*;
/// fn wind_and_drift(
///     wind: &Reading<JointErrorRoot, WindClosure>,
///     drift: &Reading<HeightErrorRoot, WindClosure>,
/// ) {
///     let _ = wind.sum(drift);
/// }
/// ```
///
/// ```compile_fail,E0308
/// use navier::free_surface::response::enclosure::*;
/// fn closure_and_sea(
///     closure: &Reading<JointErrorRoot, WindClosure>,
///     sea: &Reading<JointErrorRoot, Physical>,
/// ) {
///     let _ = closure.sum(sea);
/// }
/// ```
///
/// and a rung never falls:
///
/// ```compile_fail,E0277
/// use navier::free_surface::response::enclosure::*;
/// fn lowered(closure: &Reading<JointErrorRoot, WindClosure>) -> Reading<JointErrorRoot, PrescribedTraction> {
///     closure.raised(PrescribedTraction)
/// }
/// ```
pub struct Reading<O: Output, R: Rung> {
    rung: R,
    medium: Medium,
    window: Window,
    claim: Claim,
    output: PhantomData<fn() -> O>,
}

impl<O: Output, R: Rung> Clone for Reading<O, R> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<O: Output, R: Rung> Copy for Reading<O, R> {}

impl<O: Output, R: Rung> PartialEq for Reading<O, R> {
    fn eq(&self, other: &Self) -> bool {
        let key = |r: &Self| (r.rung, r.medium, r.window, r.claim);
        key(self) == key(other)
    }
}

impl<O: Output, R: Rung> Eq for Reading<O, R> {}

impl<O: Output, R: Rung> fmt::Debug for Reading<O, R> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Reading")
            .field("output", &O::NAME)
            .field("rung", &self.rung)
            .field("medium", &self.medium)
            .field("window", &self.window)
            .field("claim", &self.claim)
            .finish()
    }
}

impl<O: Output, R: Rung> Reading<O, R> {
    /// A bound under `ground`: its authority is the ground's.
    fn bounded(
        rung: R,
        medium: Medium,
        window: Window,
        radius: RadiusWordsV1,
        ground: Ground,
        premises: Premises,
    ) -> Self {
        Self {
            rung,
            medium,
            window,
            claim: Claim::Bounded(Bound {
                radius,
                authority: ground.authority(),
                grounds: Grounds::of(ground),
                premises,
            }),
            output: PhantomData,
        }
    }

    fn unbounded(rung: R, medium: Medium, window: Window, why: Unbounded) -> Self {
        Self {
            rung,
            medium,
            window,
            claim: Claim::Unbounded(why),
            output: PhantomData,
        }
    }

    pub fn rung(&self) -> R {
        self.rung
    }

    pub fn medium(&self) -> Medium {
        self.medium
    }

    pub fn window(&self) -> Window {
        self.window
    }

    /// The exact upper bound as canonical dyadic words, or `None`.
    pub fn radius(&self) -> Option<RadiusWordsV1> {
        match self.claim {
            Claim::Bounded(bound) => Some(bound.radius),
            Claim::Unbounded(_) => None,
        }
    }

    pub fn authority(&self) -> Option<Authority> {
        match self.claim {
            Claim::Bounded(bound) => Some(bound.authority),
            Claim::Unbounded(_) => None,
        }
    }

    /// Empty when unbounded.
    pub fn grounds(&self) -> Grounds {
        match self.claim {
            Claim::Bounded(bound) => bound.grounds,
            Claim::Unbounded(_) => Grounds::default(),
        }
    }

    /// Empty when unbounded: nothing is claimed.
    pub fn premises(&self) -> Premises {
        match self.claim {
            Claim::Bounded(bound) => bound.premises,
            Claim::Unbounded(_) => Premises::NONE,
        }
    }

    pub fn unbounded_by(&self) -> Option<Unbounded> {
        match self.claim {
            Claim::Bounded(_) => None,
            Claim::Unbounded(why) => Some(why),
        }
    }

    /// The triangle inequality within one key: if the two readings bound
    /// errors `a` and `b`, the sum, rounded up, bounds `a + b`, under the
    /// union of the premises and grounds. Output and rung level agree by
    /// type; the rung's value, the medium, the window and the authority
    /// must agree here. An unbounded operand gives an unbounded sum.
    pub fn sum(&self, other: &Self) -> Result<Self, KeyMismatch> {
        if self.rung != other.rung {
            return Err(KeyMismatch::Rung);
        }
        if self.medium != other.medium {
            return Err(KeyMismatch::Medium);
        }
        if self.window != other.window {
            return Err(KeyMismatch::Window);
        }
        let (a, b) = match (self.claim, other.claim) {
            (Claim::Bounded(a), Claim::Bounded(b)) => (a, b),
            (Claim::Unbounded(_), _) => return Ok(*self),
            (_, Claim::Unbounded(_)) => return Ok(*other),
        };
        if a.authority != b.authority {
            return Err(KeyMismatch::Authority);
        }
        Ok(Self {
            claim: Claim::Bounded(Bound {
                radius: decimal::sum_up(a.radius, b.radius),
                authority: a.authority,
                grounds: a.grounds.union(b.grounds),
                premises: a.premises.union(b.premises),
            }),
            ..*self
        })
    }

    /// The same output and window at a higher rung without a gap supplier:
    /// `unbounded`.
    pub fn raised<T: Above<R>>(&self, to: T) -> Reading<O, T> {
        Reading::unbounded(to, self.medium, self.window, Unbounded::NoSupplier)
    }
}

/// The R2 to R3 gap supplier: a measured bound, for output `O` over one
/// window at one site, of the load discrepancy between the closure and the
/// physical air. Measurements include the modal residual norm, current history,
/// wind-on decrement, and phase and stress partition from onset, sampled
/// over at least 59 held-out starts per wind triplet. No dataset qualifies:
/// it has no constructor, and every R3 reading is [`Unbounded::NoSupplier`],
/// an unresolved turbulent stress included.
///
/// ```compile_fail,E0451
/// use navier::free_surface::response::enclosure::*;
/// fn forged(defect: &MeasuredDefect<HeightErrorRoot>) -> MeasuredDefect<HeightErrorRoot> {
///     MeasuredDefect { ..*defect }
/// }
/// ```
pub struct MeasuredDefect<O: Output> {
    absent: Infallible,
    output: PhantomData<fn() -> O>,
}

impl<O: Output> Reading<O, WindClosure> {
    /// The triangle inequality across the closure's gap: this bound plus the
    /// measured defect bounds the physical error.
    pub fn lift(&self, defect: MeasuredDefect<O>) -> Reading<O, Physical> {
        let _ = defect.output;
        match defect.absent {}
    }
}

impl<O: Output, R: Rung> fmt::Display for Reading<O, R> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{} ({}) on {}: ", O::NAME, self.medium, self.window)?;
        match self.claim {
            Claim::Bounded(bound) => write!(
                f,
                "<= {} {} | {} | {} ({}) | premises: {}",
                Upward(bound.radius),
                O::UNITS,
                self.rung,
                bound.authority,
                bound.grounds,
                bound.premises
            ),
            Claim::Unbounded(why) => write!(f, "unbounded | {} | {why}", self.rung),
        }
    }
}

/// A refused ledger producer: the kernel's refusal, or the ledger's own.
#[derive(Clone, Copy, Debug)]
pub enum LedgerRefusal {
    Charge(ChargeRefusal),
    Port(PortRefusal),
    Allowance(AllowanceRefusal),
    Stored(StoredRefusal),
    /// Fewer held-out starts than [`TOLERANCE_MIN_STARTS`].
    Starts(usize),
    /// A cell count that is not three positive runs of one length.
    Triplet(usize),
}

impl From<ChargeRefusal> for LedgerRefusal {
    fn from(value: ChargeRefusal) -> Self {
        Self::Charge(value)
    }
}

impl From<PortRefusal> for LedgerRefusal {
    fn from(value: PortRefusal) -> Self {
        Self::Port(value)
    }
}

impl From<AllowanceRefusal> for LedgerRefusal {
    fn from(value: AllowanceRefusal) -> Self {
        Self::Allowance(value)
    }
}

impl From<StoredRefusal> for LedgerRefusal {
    fn from(value: StoredRefusal) -> Self {
        Self::Stored(value)
    }
}

impl fmt::Display for LedgerRefusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "enclosure ledger refusal: {self:?}")
    }
}

impl core::error::Error for LedgerRefusal {}
