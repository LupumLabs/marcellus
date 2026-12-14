//! Radius rows of a history about references shifted by their time defect,
//! with no wind: the root form of Lean `ShiftedRadiusRows` at growth word one
//! and traction words zero, entered once, stepped once per radius cell and
//! read out once, with the Lean hypothesis of `calm_shifted_height_bound`
//! (`DeclaredShiftHistory`) each row gives.
//!
//! Invariant. Inside radius cell `n` the shifted radius bounds the error
//! against the shifted reference `U = C + D P(theta) psi`, `P = theta (theta -
//! 1)^2 / 3` (Lean `shifted`), not against the stored quadratic `C` that
//! consumers read; `U` and `C` agree at both cell ends (`shifted_start`,
//! `shifted_stop`), so the cells join on the stored snapshots. Only the
//! readout, which adds the size `(4/81) D Y` of the shift (`shifted_readout`),
//! bounds the stored quadratic. The types enforce it: `ShiftedRadius` has no
//! readout but `evaluate_shifted_readout`, and no conversion to or from the
//! unshifted radii, so it is never chained with an unshifted step.
//!
//! ```text
//! entry    R_0 >= e                                     entry, with the premise on e
//! step n   parameters(n) = the entry's, word for word   (History.Data parameters)
//!          source(n) = state(n), word for word          joined
//!          a(n) = s(n), exact rationals                 (times; no Lean row)
//!          I_m >= modeDeclaredI (C, Lambda)             charge
//!          2 S1^2 >= sum_m I_m                          charge
//!          D L_m^2 >= modeDeclaredI (shiftPacket, mu)   functional, by shiftPacket_functional
//!          1890 T1^2 >= D^3 sum_m L_m^2                 shift
//!          S >= S1 + T1                                 chargeSum
//!          A^2 >= R_n^2 + S^2                           combined, Ta = 0 (traction, T = 0)
//!          2 Bl^2 >= D KH                               height
//!          2 (36 Bp)^2 >= D^4 Q                         profile
//!          B >= Bl + Bp                                 kinematicSum
//!          rho_m^2 >= D declaredKinetic (Lambda + shiftWords beta)   price
//!          D^2 N_m^2 >= D declaredKinetic (mu)          size
//!          Z_m >= rho_m + D^2 N_m / 36                  mismatch (calm)
//!          2 Za^2 >= sum_m Z_m^2                        mismatch (rows)
//!          R_{n+1} >= A + B + Za                        next
//!          2 Y^2 >= Hh                                  readoutRow
//! readout  N >= 1;  H >= R_N + (4/81) D_k Y_k           readout, G = 1, k the step of
//!                                                       largest D Y
//! ```
//!
//! Per radius cell `n` and mode `m`: `modeDeclaredI (C, Lambda)` is that of
//! `evaluate_declared_charge` on packet `n`, its dual and the declared words
//! `Lambda` of the stored quadratic (Lean `words n m`, `charge`); `psi`, its
//! words `beta`, `h`, `mu` and the functionals `KH`, `Q`, `Hh` are
//! `evaluate_cell_shift` of packet `n` and the proposer's choice (Lean
//! `β n m`, `hw n m`, `μw n m` and `sums`; the intake's skew shift rounded to
//! binary64 words, which Lean admits as any words); the functional is
//! the declared charge of the shift packet with the proposer's shift dual
//! against `mu` (`shiftPacket_functional`); the price is
//! `evaluate_shifted_price` of `Lambda` and `beta`, and the size
//! `evaluate_declared_price` of `mu`, both at the packet's parameters and
//! duration. `D = h.duration n` is the packet's duration word. Words are
//! nonnegative; a zero target admits only the zero word. The step computes
//! every value inside, from the words it is given: no value is trusted.
//!
//! Times and joins are those of the drift radius (radius.rs) with no sharp
//! history: `s(0) = 0`, `s(n + 1) = a(n) + D(n)` is `semanticStart h 0`, and
//! with no wind every radius cell is a checked port of rate zero and growth
//! one (`calm_cellPort`), so no history words enter. The actual solution
//! with no drift (`DriftSolutionOn` at `cf = 0`) and the entry premise stay
//! the caller's.
//!
//! Lean. `calm_shifted_height_bound` reads the rows as `heightErrorRoot <=
//! H` on every radius cell, the joint height error root against the stored
//! quadratic. The file is proved and awaits its gate (worktree
//! `wind-extract`); the contact of the declared kernels to Lean is tested,
//! not proved. The wind lane's rows (`I / 4`) and the declared rows of a
//! drift history bound other roots; they must not be chained with these.
use crate::free_surface::response::MODES;
use crate::free_surface::response::piecewise_flow::PiecewiseModeWords;
use crate::free_surface::response::piecewise_flow::charge::radius::{
    RadiusStatistics, RadiusWordsV1,
};

mod ends;
mod step;
mod words;

pub use ends::{evaluate_shifted_entry, evaluate_shifted_readout};
pub use step::evaluate_shifted_step;
pub use words::{ShiftedStepCandidatesV1, ShiftedStepRefusal};

/// The value `R_n` of the shifted recursion at the radius time `s(n)`, in
/// sqrt(J/m^2). Lean `shifted_poloidal_history` (growth one) bounds by it the
/// joint poloidal error root against the stored quadratic at `s(n)`, and by
/// `R_{n+1}` the joint root against the SHIFTED reference inside cell `n`
/// (`shiftedErrorRoot`): inside a cell it is not a bound on the quadratic
/// consumers read. Only the shifted entry and step construct it; only the
/// shifted readout reads it out, adding the size of the shift.
///
/// It carries what the next step and the readout check: the entry's
/// parameter words, the state the radius ends at, the clock of the last
/// step, and the duration and readout words of the step of largest `D Y`.
/// It grants no height bound before the readout and no history installation
/// authority.
///
/// It has no public constructor and no conversion to or from the unshifted
/// radii:
///
/// ```compile_fail,E0451
/// use navier::free_surface::response::piecewise_flow::charge::radius::RadiusWordsV1;
/// use navier::free_surface::response::piecewise_flow::charge::radius::kernel::drift::sharp::ShiftedRadius;
/// fn forged(other: &ShiftedRadius) -> ShiftedRadius {
///     ShiftedRadius { words: RadiusWordsV1::ZERO, ..other.clone() }
/// }
/// ```
///
/// ```compile_fail,E0277
/// use navier::free_surface::response::piecewise_flow::charge::radius::kernel::drift::sharp::*;
/// fn shifted(radius: DeclaredRadius<'_>) -> ShiftedRadius {
///     radius.into()
/// }
/// ```
///
/// ```compile_fail,E0277
/// use navier::free_surface::response::piecewise_flow::charge::radius::kernel::drift::sharp::*;
/// fn unshifted(radius: ShiftedRadius) -> DriftRadius<'static> {
///     radius.into()
/// }
/// ```
///
/// ```compile_fail,E0277
/// use navier::free_surface::response::piecewise_flow::charge::radius::DimensionalRadius;
/// use navier::free_surface::response::piecewise_flow::charge::radius::kernel::drift::sharp::*;
/// fn wind(radius: ShiftedRadius) -> DimensionalRadius {
///     radius.into()
/// }
/// ```
///
/// An unshifted step does not take it, nor the shifted step an unshifted
/// radius:
///
/// ```compile_fail,E0308
/// use navier::free_surface::response::piecewise_flow::PiecewiseCellWordsV1;
/// use navier::free_surface::response::piecewise_flow::charge::DualNodeWords;
/// use navier::free_surface::response::piecewise_flow::charge::radius::kernel::drift::sharp::*;
/// fn unshifted<'b>(
///     prior: &ShiftedRadius,
///     packet: &PiecewiseCellWordsV1,
///     dual: &DualNodeWords,
///     declared: &DeclaredLoadWordsV1,
///     allowance: &DeclaredAllowance,
///     candidates: &DeclaredStepCandidatesV1,
/// ) -> Result<DeclaredRadius<'b>, DeclaredStepRefusal> {
///     evaluate_declared_step(prior, packet, dual, declared, allowance, candidates)
/// }
/// ```
///
/// ```compile_fail,E0308
/// use navier::free_surface::response::piecewise_flow::PiecewiseCellWordsV1;
/// use navier::free_surface::response::piecewise_flow::charge::DualNodeWords;
/// use navier::free_surface::response::piecewise_flow::charge::radius::kernel::drift::sharp::*;
/// fn mixed(
///     prior: &DeclaredRadius<'_>,
///     packet: &PiecewiseCellWordsV1,
///     dual: &DualNodeWords,
///     declared: &DeclaredLoadWordsV1,
///     choice: &ShiftChoiceV1,
///     candidates: &ShiftedStepCandidatesV1,
/// ) -> Result<ShiftedRadius, ShiftedStepRefusal> {
///     evaluate_shifted_step(prior, packet, dual, declared, choice, dual, candidates)
/// }
/// ```
///
/// Nor does an unshifted readout, which would omit the size of the shift:
///
/// ```compile_fail,E0308
/// use navier::free_surface::response::piecewise_flow::charge::radius::RadiusWordsV1;
/// use navier::free_surface::response::piecewise_flow::charge::radius::kernel::drift::sharp::*;
/// fn read(
///     last: &ShiftedRadius,
///     height: RadiusWordsV1,
/// ) -> Result<DeclaredHeightRadius<'static>, DeclaredStepRefusal> {
///     evaluate_declared_readout(last, height)
/// }
/// ```
#[derive(Clone, Debug)]
pub struct ShiftedRadius {
    words: RadiusWordsV1,
    stepped: usize,
    /// The start and duration words of the last step, `s = clock[0] +
    /// clock[1]`; `[+0, +0]` at the entry.
    clock: [u64; 2],
    state: [PiecewiseModeWords; MODES],
    parameters: [u64; 6],
    /// The duration word `D_k` and readout word `Y_k` of the step of largest
    /// `D Y`, the first of them on a tie; `(+0, 0)` at the entry, replaced by
    /// the first step.
    peak: (u64, RadiusWordsV1),
    statistics: RadiusStatistics,
}

impl ShiftedRadius {
    pub const fn words(&self) -> RadiusWordsV1 {
        self.words
    }

    /// Number of steps taken, `n`: the index of the next step.
    pub const fn stepped(&self) -> usize {
        self.stepped
    }

    /// The parameter words every step must carry.
    pub const fn parameters(&self) -> [u64; 6] {
        self.parameters
    }

    /// The duration and readout words of the step of largest `D Y`.
    pub const fn peak(&self) -> (u64, RadiusWordsV1) {
        self.peak
    }

    /// Statistics of the rows that checked these words; the kernels the step
    /// calls keep their own.
    pub const fn statistics(&self) -> RadiusStatistics {
        self.statistics
    }
}

/// Upper bound `H` of Lean `heightErrorRoot`, the joint height error root
/// `sqrt(sum_m R_m ||eta_m||^2 / 2)` against the STORED quadratic, at every
/// time of every radius cell of its history, in sqrt(J/m^2): Lean
/// `calm_shifted_height_bound`, through `shifted_readout`. Only the shifted
/// readout constructs it:
///
/// ```compile_fail,E0451
/// use navier::free_surface::response::piecewise_flow::charge::radius::RadiusWordsV1;
/// use navier::free_surface::response::piecewise_flow::charge::radius::kernel::drift::sharp::ShiftedHeightRadius;
/// fn forged(other: &ShiftedHeightRadius) -> ShiftedHeightRadius {
///     ShiftedHeightRadius { words: RadiusWordsV1::ZERO, ..*other }
/// }
/// ```
///
/// ```compile_fail,E0277
/// use navier::free_surface::response::piecewise_flow::charge::radius::kernel::drift::sharp::*;
/// fn declared(height: ShiftedHeightRadius) -> DeclaredHeightRadius<'static> {
///     height.into()
/// }
/// ```
///
/// Conditional on the premises of the radius it was read from. It grants no
/// bound past the last radius cell, no bound against the shifted reference,
/// no poloidal or transverse bound, nothing with wind, and no history
/// installation authority.
#[derive(Clone, Copy, Debug)]
pub struct ShiftedHeightRadius {
    words: RadiusWordsV1,
    steps: usize,
    statistics: RadiusStatistics,
}

impl ShiftedHeightRadius {
    pub const fn words(&self) -> RadiusWordsV1 {
        self.words
    }

    /// The number `N` of radius cells it bounds.
    pub const fn steps(&self) -> usize {
        self.steps
    }

    pub const fn statistics(&self) -> RadiusStatistics {
        self.statistics
    }
}
