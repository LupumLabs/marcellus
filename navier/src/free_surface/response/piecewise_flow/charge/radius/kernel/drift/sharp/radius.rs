//! Radius rows of a sharp drift history: the growth-free recursion of Lean
//! `DriftHistory` on radius cells that refine the sharp cells, entered once,
//! stepped once per radius cell in time order and read out once, with the
//! Lean hypothesis each row gives.
//!
//! ```text
//! entry    R_0 >= e;  s(0) = 0, c(0) = 0              entry, with the premise on e
//! step n   c(n) < C                                   (sharp cells remain)
//!          source(n) = state(n), word for word        joined
//!          parameters(n) = basis parameters           parameters
//!          a(n) = s(n), exact rationals               times, start
//!          a(n) + D(n) <= t1(c(n)), exact rationals   times, end
//!          2^10 D(n) >= t1(c(n)) - t0(c(n))           (capacity)
//!          A^2 >= R_n^2 + I(n) / 2                    outward, through hA
//!          B^2 >= D(n) K(n) / 2                       outward, through hB
//!          R_{n+1} >= A + B + Ba(n)                   outward, through hBa
//!          s(n + 1) = a(n) + D(n);  c(n + 1) = c(n) + 1 if s(n + 1) = t1(c(n)),
//!          else c(n)
//! readout  c(N) = C, so s(N) = T;  H >= G R_N         drift_height_history_final
//! ```
//!
//! `Ba(n)` is the step's allowance word: checked by `evaluate_drift_allowance`
//! on the exact reader moments of packet `n` (allowance.rs), which gives Lean
//! `allowed` under its layer premise and `hBa` through `quadrature_of_row`,
//! or assumed (`DriftAllowancePremise`), `hBa` then the caller's.
//!
//! `I(n)` and `K(n)` are the momentum and kinematic charges `evaluate_cell`
//! returns for packet `n` and its dual inside the step, so they belong to that
//! packet. They are the sums over all three modes and both phases, Lean
//! `(h.cell n).I` and `(h.cell n).K` (`Evaluation.original_words_successful`),
//! the crosswind mode included, as `drift_outward_cell_bound` sums them; the
//! per-mode `modeI`, `modeK` of `drift_mode_cell_bound` add up to them. Its
//! admission (catalogue waves, positive parameters and duration) gives Lean
//! `h.Valid` (`Evaluation.original_cell_valid`).
//! `a(n)` and `D(n)` are the packet's start and duration words, `D(n)` Lean
//! `h.duration n`. `state(0)` is the source the entry premise names and
//! `state(n + 1)` is `stages[1]` of packet `n`; word equality implies Lean
//! `joined`, `h.states n 2 = h.states (n + 1) 0`, on the rationals of the
//! words. `G` is the history's growth word. The packet's stage clocks and
//! stage loads are not read; they do not enter Lean `CellData`.
//!
//! Times. `t0(c)`, `t1(c)` are the words of the history's sharp cell `c`,
//! `C` its number of cells and `T = t1(C - 1)` its horizon. `s(n)` is the
//! radius time, Lean `semanticStart h 0 n`: `s(0) = 0` and `s(n + 1) = s(n) +
//! D(n)` is `semanticStart_real_succ`. The start row binds the packet's start
//! word to it; that word does not enter Lean `CellData`. A sharp cell is
//! entered at `0 = t0(0)` or at `t1(c - 1) = t0(c)` (the history's contact
//! row), so by induction `t0(c(n)) <= s(n)`, and the end row gives
//! `s(n + 1) <= t1(c(n))`: Lean `inside` per radius cell
//! (`RadiusTiling.history_inside`). A step never crosses a sharp boundary and
//! the sharp cell advances exactly at its end, so the radius cells of each
//! sharp cell partition it: `sum_{n : c(n) = c} D(n) = t1(c) - t0(c)`
//! (`RadiusTiling.exponent_eq`). With one step per sharp cell,
//! `c(n) = n` and `times` is the equality of `sharp_kernel_height_history`.
//!
//! Inherited rate. Radius cell `n` carries the rate words `K_{c(n),m}` of its
//! sharp cell, Lean `kappa n m`, and `rho n = max_m K_{c(n),m}`; by the
//! partition `sum_n rho n D(n) = sum_c max_m K_{c,m} (t1(c) - t0(c))`, the sum
//! the history's exponent row bounds, so Lean `exponent`, `range` and
//! `growth` are the history's words unchanged. The `CellPort` of radius cell
//! `n` is that of its sharp cell restricted to `[s(n), s(n + 1)]`, with
//! growth word `exp(K D(n))`. The restriction is sound because the port of a
//! `CellPort` holds at almost every time of the sharp cell at one constant
//! rate; Lean `CellPort.restrict` (`DriftRefinement`) restricts it.
//!
//! Capacity. Every step covers at least `1 / DRIFT_STEPS_PER_CELL = 2^-10`
//! of its sharp cell, so a sharp cell takes at most `2^10` steps.
//!
//! Lean. The root rows on real words are `DriftRadiusRows` and the time rows
//! `RadiusTiling`; `route_height_bound` (`DriftFamilyRoutes`) reads them,
//! with the history's cell rows on its route (`RouteRows`: curvature or
//! kinetic matrix cells, or atlas cells of one atlas), the basis and history
//! rows and the allowance words, as `heightErrorRoot <= H` on every radius
//! cell, through the port family of the route (`portFamily_of_route`,
//! `family_radius_height_bound`); with checked allowances and layers,
//! `route_step_checked_height_bound` and its instances. A route changes only
//! the cell rows the history assessment checked, so these rows read every
//! route. The start and capacity rows have no Lean counterpart.
//!
//! Every acceptance is an equality or a polynomial inequality on exact words.
//! A zero target admits only the zero word. The wind lane's radius rows
//! (`kernel.rs`, `port.rs`, `mixed.rs`, `stored.rs`) bound another root with
//! `I / 4`; they must not be chained with these.
use super::allowance::DriftAllowance;
use super::{SharpBasisV1, SharpCellWordsV1, SharpHistoryAssessment};
use crate::free_surface::response::MODES;
use crate::free_surface::response::piecewise_flow::charge::arithmetic::{Context, decoded, visit};
use crate::free_surface::response::piecewise_flow::charge::kernel::evaluate_cell;
use crate::free_surface::response::piecewise_flow::charge::radius::kernel::drift::definite::signed_at_least;
use crate::free_surface::response::piecewise_flow::charge::radius::kernel::port::parameter;
use crate::free_surface::response::piecewise_flow::charge::radius::kernel::{
    Checked, Ratio, Targets, add, at_least, divided, duration, original_ratio, product,
    represented, root_check, square, sum_check, zero,
};
use crate::free_surface::response::piecewise_flow::charge::radius::{
    RadiusRefusal, RadiusStatistics, RadiusWordsV1, validate,
};
use crate::free_surface::response::piecewise_flow::charge::{
    ChargeRefusal, ChargeStage, DualNodeWords, ExactCellCharge,
};
use crate::free_surface::response::piecewise_flow::{
    PiecewiseCellWordsV1, PiecewiseModeWords, T9_DOF,
};

mod declared;

pub use declared::{
    DeclaredHeightRadius, DeclaredRadius, DeclaredStepCandidatesV1, DeclaredStepRefusal,
    evaluate_declared_entry, evaluate_declared_readout, evaluate_declared_step,
};

/// The caller's premise on the entry: the joint error root of the actual
/// solution against the reference state `source` at `t = 0`, Lean
/// `errorRoot h hv 0 U 0 0`, is at most `discrepancy`, in sqrt(J/m^2); zero
/// for an exact start. UNCHECKED: no row here establishes it, and the first
/// step refuses a packet whose source is not `source`.
#[derive(Clone, Debug)]
pub struct DriftEntryPremise {
    source: [PiecewiseModeWords; MODES],
    discrepancy: RadiusWordsV1,
}

impl DriftEntryPremise {
    /// Assumes the premise. Only the canonical form of `discrepancy` is
    /// checked.
    pub fn assumed(
        source: [PiecewiseModeWords; MODES],
        discrepancy: RadiusWordsV1,
    ) -> Result<Self, DriftRadiusRefusal> {
        validate(discrepancy)?;
        Ok(Self {
            source,
            discrepancy,
        })
    }

    pub const fn source(&self) -> &[PiecewiseModeWords; MODES] {
        &self.source
    }

    pub const fn discrepancy(&self) -> RadiusWordsV1 {
        self.discrepancy
    }
}

/// The caller's premise on the drift allowance of the radius step that
/// starts at the exact time `start` inside the sharp cell at position `cell`:
/// with `allowance_m` bounding Lean `driftAllowance` of mode `m` on that
/// radius cell (Lean `allowed`), `sqrt(sum_m allowance_m^2) / sqrt 2 <=
/// words`, in sqrt(J/m^2) (Lean `hBa`). A step admits only the premise whose
/// `start` is its packet's start word, word for word, and whose `cell` is the
/// sharp cell the step lies in. Start times name the steps of a radius
/// uniquely. UNCHECKED: the assumed route of `DriftStepAllowance`;
/// `evaluate_drift_allowance` checks the same bound on exact words.
#[derive(Clone, Copy, Debug)]
pub struct DriftAllowancePremise {
    cell: usize,
    start: u64,
    words: RadiusWordsV1,
}

impl DriftAllowancePremise {
    /// Assumes the premise for the step starting at the time word `start` in
    /// the sharp cell at position `cell`. Only the canonical form of `words`
    /// is checked.
    pub fn assumed(
        cell: usize,
        start: u64,
        words: RadiusWordsV1,
    ) -> Result<Self, DriftRadiusRefusal> {
        validate(words)?;
        Ok(Self { cell, start, words })
    }

    pub const fn cell(&self) -> usize {
        self.cell
    }

    pub const fn start(&self) -> u64 {
        self.start
    }

    pub const fn words(&self) -> RadiusWordsV1 {
        self.words
    }
}

/// The allowance a step adds, `Ba` of Lean `hBa`.
#[derive(Clone, Copy, Debug)]
pub enum DriftStepAllowance<'a> {
    /// Checked on the step's packet by `evaluate_drift_allowance`, the only
    /// constructor of `DriftAllowance`: admitted for that packet, word for
    /// word, in the sharp cell and at the start it names.
    Checked(&'a DriftAllowance),
    /// The caller's premise, unchecked, admitted at the sharp cell and start
    /// it names.
    Assumed(DriftAllowancePremise),
}

/// Untrusted uppers of `sqrt(R_n^2 + I / 2)`, `sqrt(D K / 2)` and
/// `R_{n+1} >= A + B + Ba`.
#[derive(Clone, Copy, Debug)]
pub struct DriftStepCandidatesV1 {
    pub combined_root: RadiusWordsV1,
    pub kinematic_root: RadiusWordsV1,
    pub next: RadiusWordsV1,
}

/// The most radius steps one sharp cell takes: a step is refused unless
/// `DRIFT_STEPS_PER_CELL D >= t1 - t0` for its sharp cell.
pub const DRIFT_STEPS_PER_CELL: u64 = 1 << 10;

/// One refusal per failing check. `step` is the running index `n` of the
/// step, the `stepped()` of its prior radius.
#[derive(Clone, Copy, Debug)]
pub enum DriftRadiusRefusal {
    /// `R_0 < e`.
    InsufficientEntry,
    /// The radius has left every sharp cell: its time is the horizon.
    Complete,
    /// The allowance names another step: another sharp cell (its position,
    /// or for a checked allowance its cell or basis words) or another start
    /// word.
    Allowance {
        step: usize,
    },
    /// The checked allowance was computed from another packet: its duration,
    /// parameter or state words differ.
    Packet {
        step: usize,
    },
    /// The packet's parameters are not the basis parameters, word for word.
    Foreign {
        step: usize,
    },
    /// The packet's source is not the state the radius ends at, word for word.
    Join {
        step: usize,
    },
    /// `a != s` on exact rationals: the packet starts after the radius time
    /// (a gap) or before it (an overlap).
    Time {
        step: usize,
    },
    /// `a + D > t1` on exact rationals: the step would cross the end of its
    /// sharp cell.
    Crossing {
        step: usize,
    },
    /// `DRIFT_STEPS_PER_CELL D < t1 - t0`.
    Capacity {
        step: usize,
    },
    /// `evaluate_cell` refused the packet or its dual.
    Charge {
        step: usize,
        refusal: ChargeRefusal,
    },
    InsufficientCombinedRoot {
        step: usize,
    },
    InsufficientKinematicRoot {
        step: usize,
    },
    InsufficientNext {
        step: usize,
    },
    /// The readout of a radius still inside the sharp cell at position
    /// `cell`, before the horizon.
    Incomplete {
        cell: usize,
    },
    /// `H < G R_N`.
    InsufficientHeight,
    /// A word is noncanonical or out of range, a nonzero word bounds an exact
    /// zero, the duration word is not positive, or an exact intermediate
    /// exceeds its register.
    Radius(RadiusRefusal),
}

impl From<RadiusRefusal> for DriftRadiusRefusal {
    fn from(value: RadiusRefusal) -> Self {
        Self::Radius(value)
    }
}

impl From<ChargeRefusal> for DriftRadiusRefusal {
    fn from(value: ChargeRefusal) -> Self {
        Self::Radius(RadiusRefusal::Arithmetic(value))
    }
}

impl std::fmt::Display for DriftRadiusRefusal {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "drift radius refusal: {self:?}")
    }
}

impl std::error::Error for DriftRadiusRefusal {}

type Drift<T> = Result<T, DriftRadiusRefusal>;

/// The value `R_n` of the growth-free recursion of Lean `DriftHistory` at
/// the radius time `s(n)`, in sqrt(J/m^2), where `n` is the number of steps
/// taken and `s(n)` lies in the sharp cell at position `cell()`, at its start
/// if the last step ended on a boundary. It is not itself an error bound:
/// Lean `drift_poloidal_history` bounds `poloidalErrorRoot`, the joint
/// poloidal error root `sqrt(sum_m ||poloidalX (U_m - C_m)||^2 / 2)`, at
/// `s(n)` by `exp(sum_{j < n} rho_j D_j) R_n`, `rho_j` the maximal rate
/// inherited by radius cell `j`, and only the readout, through the history's
/// growth word, gives a bound. Only the entry and the step construct it. It
/// carries its history: every step reads its sharp cell from it and the
/// readout its growth word.
///
/// For Lean `family_radius_height_bound` at the port family of the
/// history's route (`portFamily_of_route`), whose cell rows the history
/// carries, it gives `entry` under the entry premise; for every radius cell
/// `parameters`, `inside` its sharp cell, the inherited rate, and `outward`
/// under the step's allowance premise; `joined` between consecutive
/// packets, the first one's source being the entry premise's; and the
/// partition of every sharp cell it has left (module documentation). The
/// pi words are the basis row `PiSeparated`; the analytic premise
/// (`CellProfilePremise`, or on the step profile its modelling premise
/// `profile`), the slices and the actual solution stay the caller's; Lean
/// `CellPort.restrict` restricts a sharp `CellPort` to a radius cell. It
/// grants no height bound before the readout and no history installation
/// authority.
///
/// It has no public constructor and no conversion to or from
/// `DimensionalRadius`, whose rows bound another root with `I / 4`:
///
/// ```compile_fail,E0277
/// use navier::free_surface::response::piecewise_flow::charge::radius::DimensionalRadius;
/// use navier::free_surface::response::piecewise_flow::charge::radius::kernel::drift::sharp::DriftRadius;
/// fn wind(radius: DriftRadius<'_>) -> DimensionalRadius {
///     radius.into()
/// }
/// ```
///
/// ```compile_fail,E0277
/// use navier::free_surface::response::piecewise_flow::charge::radius::DimensionalRadius;
/// use navier::free_surface::response::piecewise_flow::charge::radius::kernel::drift::sharp::DriftRadius;
/// fn drift(radius: DimensionalRadius) -> DriftRadius<'static> {
///     radius.into()
/// }
/// ```
///
/// ```compile_fail,E0599
/// use navier::free_surface::response::piecewise_flow::charge::radius::RadiusWordsV1;
/// use navier::free_surface::response::piecewise_flow::charge::radius::kernel::drift::sharp::DriftRadius;
/// fn forged() -> DriftRadius<'static> {
///     DriftRadius::admit(RadiusWordsV1::ZERO).unwrap()
/// }
/// ```
#[derive(Clone, Debug)]
pub struct DriftRadius<'b> {
    history: SharpHistoryAssessment<'b>,
    words: RadiusWordsV1,
    stepped: usize,
    cell: usize,
    /// The start and duration words of the last step, `s = clock[0] +
    /// clock[1]` exactly; `[+0, +0]` at the entry.
    clock: [u64; 2],
    state: [PiecewiseModeWords; MODES],
    statistics: RadiusStatistics,
}

impl<'b> DriftRadius<'b> {
    pub const fn words(&self) -> RadiusWordsV1 {
        self.words
    }

    /// Number of steps taken, `n`: the index of the next step.
    pub const fn stepped(&self) -> usize {
        self.stepped
    }

    /// Position of the sharp cell the next step lies in: the number of sharp
    /// cells the radius has left, the history's `cells()` at the horizon.
    pub const fn cell(&self) -> usize {
        self.cell
    }

    pub const fn history(&self) -> &SharpHistoryAssessment<'b> {
        &self.history
    }

    /// Statistics of the rows that checked these words; `evaluate_cell`
    /// keeps its own.
    pub const fn statistics(&self) -> RadiusStatistics {
        self.statistics
    }
}

/// Upper bound `H` of Lean `heightErrorRoot`, the joint height error root
/// `sqrt(sum_m R_m ||eta_m||^2 / 2)`, at every time of every cell of its
/// history, in sqrt(J/m^2): Lean `drift_height_history_final` gives
/// `heightErrorRoot <= G R_N <= H`. Only the readout constructs it.
///
/// Conditional on the premises of the radius it was read from. It grants no
/// bound past the horizon, no poloidal or transverse bound, and no history
/// installation authority.
#[derive(Clone, Copy, Debug)]
pub struct DriftHeightRadius<'b> {
    history: SharpHistoryAssessment<'b>,
    words: RadiusWordsV1,
    statistics: RadiusStatistics,
}

impl<'b> DriftHeightRadius<'b> {
    pub const fn words(&self) -> RadiusWordsV1 {
        self.words
    }

    pub const fn history(&self) -> &SharpHistoryAssessment<'b> {
        &self.history
    }

    pub const fn statistics(&self) -> RadiusStatistics {
        self.statistics
    }
}

pub(super) fn statistics(ctx: &Context) -> RadiusStatistics {
    RadiusStatistics {
        maximum_intermediate_bits: ctx.stats.maximum_intermediate_bits,
        arithmetic_operations: ctx.stats.arithmetic_operations,
        limb_work: ctx.stats.limb_work,
    }
}

/// `word >= value`, a zero `value` admitting only the zero word.
pub(super) fn covers(ctx: &mut Context, value: &Ratio, word: RadiusWordsV1) -> Checked<bool> {
    if zero(value) && word.significand != 0 {
        return Err(RadiusRefusal::NonzeroForZero);
    }
    let upper = represented(ctx, word)?;
    at_least(ctx, &upper, value)
}

/// Checks `R_0 >= e` on actual words, with `e` the premise's discrepancy.
/// Lean `entry` follows from the premise.
///
/// The radius starts at `s(0) = 0`, the history's `t0(0) = +0`, in its first
/// sharp cell, and records the premise's source; the first step refuses
/// another. It reads a history on any route (`SharpHistoryRoute`). Success
/// grants no step and no history installation authority.
pub fn evaluate_drift_entry<'b>(
    history: &SharpHistoryAssessment<'b>,
    premise: &DriftEntryPremise,
    radius: RadiusWordsV1,
) -> Result<DriftRadius<'b>, DriftRadiusRefusal> {
    validate(radius)?;
    let mut ctx = Context::new();
    ctx.stage = ChargeStage::Combine;
    let discrepancy = represented(&mut ctx, premise.discrepancy)?;
    let sufficient = covers(&mut ctx, &discrepancy, radius)?;
    if !sufficient {
        return Err(DriftRadiusRefusal::InsufficientEntry);
    }
    Ok(DriftRadius {
        history: *history,
        words: radius,
        stepped: 0,
        cell: 0,
        clock: [0, 0],
        state: premise.source,
        statistics: statistics(&ctx),
    })
}

/// The time words of one step: the prior clock, the packet's start and
/// duration, and the bounds of its sharp cell.
const TIME_WORDS: usize = 6;

/// The finest dyadic scale of the time words, in fractional bits.
fn time_scale(words: &[u64; TIME_WORDS]) -> Checked<u32> {
    let mut fractional = 0;
    let mut integer = 0;
    let mut i = 0;
    while i < TIME_WORDS {
        visit(words[i], &mut fractional, &mut integer)?;
        i += 1;
    }
    Ok(fractional)
}

/// The start row of step `step` on exact rationals: `a = s` (`Time`), with
/// `s = clock[0] + clock[1]`, at the finest dyadic scale of the three words.
pub(super) fn started(
    ctx: &mut Context,
    clock: [u64; 2],
    packet: &PiecewiseCellWordsV1,
    step: usize,
) -> Drift<()> {
    let words = [clock[0], clock[1], packet.start, 0, 0, 0];
    let fractional = time_scale(&words)?;
    let previous = decoded(ctx, clock[0], fractional)?;
    let last = decoded(ctx, clock[1], fractional)?;
    let time = ctx.add(&previous, &last)?;
    let start = decoded(ctx, packet.start, fractional)?;
    let gap = ctx.subtract(&start, &time)?;
    if !gap.magnitude.is_zero() {
        return Err(DriftRadiusRefusal::Time { step });
    }
    Ok(())
}

/// The time rows of step `step` on exact rationals, at the finest dyadic
/// scale of their words, in refusal order: `a = s` (`started`), `a + D <= t1`
/// (`Crossing`) and `DRIFT_STEPS_PER_CELL D >= t1 - t0` (`Capacity`). Returns
/// whether `a + D = t1`.
fn timed(
    ctx: &mut Context,
    clock: [u64; 2],
    packet: &PiecewiseCellWordsV1,
    cell: &SharpCellWordsV1,
    step: usize,
) -> Drift<bool> {
    started(ctx, clock, packet, step)?;
    let words = [
        clock[0],
        clock[1],
        packet.start,
        packet.duration,
        cell.start,
        cell.end,
    ];
    let fractional = time_scale(&words)?;
    let start = decoded(ctx, packet.start, fractional)?;
    let elapsed = decoded(ctx, packet.duration, fractional)?;
    let end = ctx.add(&start, &elapsed)?;
    let stop = decoded(ctx, cell.end, fractional)?;
    if !signed_at_least(&stop, &end) {
        return Err(DriftRadiusRefusal::Crossing { step });
    }
    let begin = decoded(ctx, cell.start, fractional)?;
    let width = ctx.subtract(&stop, &begin)?;
    let share = ctx.scale(&elapsed, DRIFT_STEPS_PER_CELL)?;
    if !signed_at_least(&share, &width) {
        return Err(DriftRadiusRefusal::Capacity { step });
    }
    Ok(signed_at_least(&end, &stop))
}

/// The six lane words, word for word.
pub(super) fn same_parameters(left: &[u64; 6], right: &[u64; 6]) -> bool {
    let mut same = true;
    let mut i = 0;
    while i < 6 {
        if left[i] != right[i] {
            same = false;
        }
        i += 1;
    }
    same
}

/// One mode's state words, word for word.
fn same_mode(left: &PiecewiseModeWords, right: &PiecewiseModeWords) -> bool {
    let mut same = left.height[0] == right.height[0] && left.height[1] == right.height[1];
    let mut i = 0;
    while i < T9_DOF {
        let mut phase = 0;
        while phase < 2 {
            if left.poloidal[i][phase] != right.poloidal[i][phase]
                || left.transverse[i][phase] != right.transverse[i][phase]
            {
                same = false;
            }
            phase += 1;
        }
        i += 1;
    }
    same
}

/// Every mode's state words, word for word.
pub(super) fn same_state(
    left: &[PiecewiseModeWords; MODES],
    right: &[PiecewiseModeWords; MODES],
) -> bool {
    let mut same = true;
    let mut mode = 0;
    while mode < MODES {
        if !same_mode(&left[mode], &right[mode]) {
            same = false;
        }
        mode += 1;
    }
    same
}

/// `R_n^2 + I / 2` and `D K / 2`. Not `targets`, whose `I / 4` is the wind
/// lane's.
fn drift_targets(
    ctx: &mut Context,
    prior: RadiusWordsV1,
    elapsed: &Ratio,
    charge: &ExactCellCharge,
) -> Checked<Targets> {
    let x = represented(ctx, prior)?;
    let x2 = square(ctx, &x)?;
    let i = original_ratio(ctx, charge.momentum())?;
    let half_i = divided(ctx, i, 2)?;
    let combined = add(ctx, &x2, &half_i)?;
    let k = original_ratio(ctx, charge.kinematic())?;
    let dk = product(ctx, elapsed, &k)?;
    let kinematic = divided(ctx, dk, 2)?;
    Ok(Targets {
        combined,
        kinematic,
    })
}

/// `word^2 >= target` (`root_check`), refused as `short`.
pub(super) fn root_row<E: From<RadiusRefusal>>(
    ctx: &mut Context,
    target: &Ratio,
    word: RadiusWordsV1,
    short: E,
) -> Result<Ratio, E> {
    root_check(ctx, target, word).map_err(|refusal| match refusal {
        RadiusRefusal::InsufficientRoot => short,
        other => other.into(),
    })
}

/// The allowance word of step `step` with `packet` at the sharp cell
/// `position` with the words `cell`, refused as `Allowance` if it names
/// another step and as `Packet` if it was checked on another packet.
fn allowed(
    allowance: DriftStepAllowance<'_>,
    basis: &SharpBasisV1,
    position: usize,
    cell: &SharpCellWordsV1,
    packet: &PiecewiseCellWordsV1,
    step: usize,
) -> Drift<RadiusWordsV1> {
    match allowance {
        DriftStepAllowance::Assumed(premise) => {
            if premise.cell != position || premise.start != packet.start {
                return Err(DriftRadiusRefusal::Allowance { step });
            }
            Ok(premise.words)
        }
        DriftStepAllowance::Checked(checked) => {
            if !checked.names(basis, position, cell, packet.start) {
                return Err(DriftRadiusRefusal::Allowance { step });
            }
            if !checked.reads(packet) {
                return Err(DriftRadiusRefusal::Packet { step });
            }
            Ok(checked.words())
        }
    }
}

/// Steps the radius over radius cell `n = prior.stepped()`, inside the sharp
/// cell `prior.cell()`, with packet `n` of the reference, its dual and the
/// allowance of the step. Refusal order: every sharp cell left, the
/// candidate words, the parameters, the join, the duration word, the start,
/// end and capacity rows, the allowance's step and packet, the charge, then
/// the combined, kinematic and next rows.
///
/// The next radius is at `s(n + 1) = a(n) + D(n)`, in the next sharp cell if
/// that is the end of this one. Success is conditional on the premises
/// `DriftRadius` names. It grants no height bound and no history
/// installation authority.
pub fn evaluate_drift_step<'b>(
    prior: &DriftRadius<'b>,
    packet: &PiecewiseCellWordsV1,
    dual: &DualNodeWords,
    allowance: DriftStepAllowance<'_>,
    candidates: &DriftStepCandidatesV1,
) -> Result<DriftRadius<'b>, DriftRadiusRefusal> {
    let step = prior.stepped;
    let Some(assessed) = prior.history.words(prior.cell) else {
        return Err(DriftRadiusRefusal::Complete);
    };
    validate(candidates.combined_root)?;
    validate(candidates.kinematic_root)?;
    validate(candidates.next)?;
    let own = same_parameters(
        &packet.parameters,
        &prior.history.basis().premises.parameters,
    );
    if !own {
        return Err(DriftRadiusRefusal::Foreign { step });
    }
    let joined = same_state(&packet.source, &prior.state);
    if !joined {
        return Err(DriftRadiusRefusal::Join { step });
    }
    let mut ctx = Context::new();
    ctx.stage = ChargeStage::Combine;
    let elapsed = duration(&mut ctx, packet.duration)?;
    let boundary = timed(&mut ctx, prior.clock, packet, assessed, step)?;
    let basis = prior.history.basis();
    let words = allowed(allowance, basis, prior.cell, assessed, packet, step)?;
    let charge = evaluate_cell(packet, dual)
        .map_err(|refusal| DriftRadiusRefusal::Charge { step, refusal })?;
    let target = drift_targets(&mut ctx, prior.words, &elapsed, &charge)?;
    let short = DriftRadiusRefusal::InsufficientCombinedRoot { step };
    let first = root_row(&mut ctx, &target.combined, candidates.combined_root, short)?;
    let short = DriftRadiusRefusal::InsufficientKinematicRoot { step };
    let second = root_row(
        &mut ctx,
        &target.kinematic,
        candidates.kinematic_root,
        short,
    )?;
    let roots = add(&mut ctx, &first, &second)?;
    let extra = represented(&mut ctx, words)?;
    sum_check(&mut ctx, &roots, &extra, candidates.next).map_err(|refusal| match refusal {
        RadiusRefusal::InsufficientSum => DriftRadiusRefusal::InsufficientNext { step },
        other => other.into(),
    })?;
    let cell = if boundary { prior.cell + 1 } else { prior.cell };
    Ok(DriftRadius {
        history: prior.history,
        words: candidates.next,
        stepped: step + 1,
        cell,
        clock: [packet.start, packet.duration],
        state: packet.stages[1],
        statistics: statistics(&ctx),
    })
}

/// Checks `H >= G R_N` on actual words once the radius has left every sharp
/// cell, so its time is the horizon `T` and its `N` radius cells partition
/// `[0, T]`, with `G` the history's growth word: `X <= 1` and
/// `1 + X + X^2 <= G` with `X` above the joint exponent, Lean `range`,
/// `growth` and `exponent`. On radius cell `n` the port family of the route
/// bounds the joint height error root by `G R_{n+1}`, and the steps are
/// growth free, so `R_{n+1} <= R_N` (`drift_radii_monotone`), as in
/// `family_radius_height_bound`. The join of cell `N - 1` to a cell `N`
/// that Lean `joined` also names is the contact's to define.
///
/// Success is conditional on the premises `DriftRadius` names.
pub fn evaluate_drift_readout<'b>(
    last: &DriftRadius<'b>,
    height: RadiusWordsV1,
) -> Result<DriftHeightRadius<'b>, DriftRadiusRefusal> {
    let history = &last.history;
    if last.cell != history.cells() {
        return Err(DriftRadiusRefusal::Incomplete { cell: last.cell });
    }
    validate(height)?;
    let mut ctx = Context::new();
    ctx.stage = ChargeStage::Combine;
    // Positive and finite by the history's growth row.
    let growth = parameter(&mut ctx, history.growth())
        .map_err(|_| ChargeRefusal::ArithmeticInvariant(ChargeStage::Combine))?;
    let radius = represented(&mut ctx, last.words)?;
    let target = product(&mut ctx, &growth, &radius)?;
    let sufficient = covers(&mut ctx, &target, height)?;
    if !sufficient {
        return Err(DriftRadiusRefusal::InsufficientHeight);
    }
    Ok(DriftHeightRadius {
        history: *history,
        words: height,
        statistics: statistics(&ctx),
    })
}
