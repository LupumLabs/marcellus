//! Exact amount replay on a periodic pair of unit squares after refining the east square.
//!
//! The installed RT₀ field is an amount-flux density held constant over each unit
//! slab. Refinement splits the east amount `E` into the quarter `E / 4` on the guarded
//! lower-left child and gives the `E % 4` remaining words, one each, to the lower-right,
//! upper-right and upper-left children in that order. The guard compares the lower-left
//! child's amount before the stock release with the exact window threshold. A fired cut
//! coarsens back to the two parents and may reopen under a new window.

use super::rt0_repair::{
    CertifiedRt0Repair, RT0_WORD_SCALE, Rt0Faces, Rt0Patch, Rt0PatchData, Rt0RepairBudget,
    Rt0RepairRefusal, Rt0RepairRequest, verify_rt0_repair,
};

/// Denominator for cell amounts, stock, and guard thresholds.
pub const RT0_AMOUNT_WORD_SCALE: u32 = 4 * RT0_WORD_SCALE as u32;

/// Cellwise divergence data for the refined east square.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Rt0FineSources {
    pub lower_left: i32,
    pub lower_right: i32,
    pub upper_right: i32,
    pub upper_left: i32,
}

/// Inclusive bounds in amount words that enclose the window threshold.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Rt0Guard {
    pub lower: u32,
    pub upper: u32,
}

/// An exact release threshold given as a ratio in amount words.
///
/// Admission requires a positive denominator.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Rt0Threshold {
    pub numerator: u32,
    pub denominator: u32,
}

/// A proposed band and the exact threshold it is claimed to enclose.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Rt0GuardEvidence {
    pub band: Rt0Guard,
    pub threshold: Rt0Threshold,
}

/// Why a proposed threshold band cannot replace the live band's bounds.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Rt0GuardRefusal {
    ReversedBand,
    OutsideCurrentBand,
    UnchangedBand,
    InvalidEvidence,
    ThresholdMismatch,
    ThresholdOutsideBand,
}

/// Two unit-square parents, a proposed refined flux, and bounded replay work.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Rt0EpisodeInput {
    pub west: Rt0Faces,
    pub east: Rt0Faces,
    pub west_amount: u32,
    pub east_amount: u32,
    pub stock: u32,
    pub candidate: Rt0Patch,
    pub fine_sources: Rt0FineSources,
    pub budget: Rt0RepairBudget,
    pub guard: Rt0Guard,
    pub threshold: Rt0Threshold,
    pub work_limit: u16,
}

/// A later window for reopening: the stock to release, a proposed refined flux
/// with its divergence data and budget, and the guard with its exact threshold.
/// The fields are those of [`Rt0EpisodeInput`] that a closed cut does not fix.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Rt0Window {
    pub stock: u32,
    pub candidate: Rt0Patch,
    pub fine_sources: Rt0FineSources,
    pub budget: Rt0RepairBudget,
    pub guard: Rt0Guard,
    pub threshold: Rt0Threshold,
}

/// The five installed amount words in the repair patch's cell order.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Rt0Amounts {
    pub coarse: u32,
    pub lower_left: u32,
    pub lower_right: u32,
    pub upper_right: u32,
    pub upper_left: u32,
}

/// A committed cut. Each tick is one unit of elapsed time.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Rt0EpisodeCut {
    amounts: Rt0Amounts,
    tick: u32,
    stock: u32,
}

impl Rt0EpisodeCut {
    pub const fn amounts(&self) -> Rt0Amounts {
        self.amounts
    }

    pub const fn tick(&self) -> u32 {
        self.tick
    }

    pub const fn stock(&self) -> u32 {
        self.stock
    }
}

/// One credit buys one remesh or slab attempt, including a paid refusal.
/// Start, close, and reopen are each one remesh.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Rt0Work {
    limit: u16,
    remaining: u16,
}

impl Rt0Work {
    pub const fn limit(&self) -> u16 {
        self.limit
    }

    pub const fn remaining(&self) -> u16 {
        self.remaining
    }

    pub const fn spent(&self) -> u16 {
        self.limit - self.remaining
    }
}

/// Immutable evidence for the installed cut and the actual repaired field.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Rt0EpisodeState {
    repair: CertifiedRt0Repair,
    cut: Rt0EpisodeCut,
    guard: Rt0Guard,
    threshold: Rt0Threshold,
    work: Rt0Work,
}

impl Rt0EpisodeState {
    pub const fn cut(&self) -> &Rt0EpisodeCut {
        &self.cut
    }

    pub const fn repair(&self) -> &CertifiedRt0Repair {
        &self.repair
    }

    pub const fn guard(&self) -> Rt0Guard {
        self.guard
    }

    pub const fn threshold(&self) -> Rt0Threshold {
        self.threshold
    }

    pub const fn work(&self) -> Rt0Work {
        self.work
    }
}

/// A live cut with positive stock and a lower-left amount strictly below the exact threshold.
#[derive(Debug, Eq, PartialEq)]
pub struct Rt0Episode {
    state: Rt0EpisodeState,
}

impl Rt0Episode {
    pub const fn state(&self) -> &Rt0EpisodeState {
        &self.state
    }
}

/// Fired cut after all stock was moved into the guarded cell. Closing it
/// coarsens the east square.
#[derive(Debug, Eq, PartialEq)]
pub struct Rt0Event {
    state: Rt0EpisodeState,
    guarded_amount: u32,
}

impl Rt0Event {
    pub const fn state(&self) -> &Rt0EpisodeState {
        &self.state
    }

    /// The certified amount at the observation tick before the stock reset.
    pub const fn guarded_amount(&self) -> u32 {
        self.guarded_amount
    }
}

/// The coarse cut between windows. Only closing a fired event produces it, so
/// its parents are those admitted by a certified window. It carries the clock
/// and the work ledger to the next window.
#[derive(Debug, Eq, PartialEq)]
pub struct Rt0Closed {
    west: Rt0Faces,
    east: Rt0Faces,
    west_amount: u32,
    east_amount: u32,
    tick: u32,
    work: Rt0Work,
}

impl Rt0Closed {
    pub const fn west(&self) -> Rt0Faces {
        self.west
    }

    pub const fn east(&self) -> Rt0Faces {
        self.east
    }

    pub const fn west_amount(&self) -> u32 {
        self.west_amount
    }

    pub const fn east_amount(&self) -> u32 {
        self.east_amount
    }

    pub const fn tick(&self) -> u32 {
        self.tick
    }

    pub const fn work(&self) -> Rt0Work {
        self.work
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Rt0StartError {
    WorkExhausted,
    InvalidGuard,
    EmptyStock,
    GuardInitiallyOpen,
    InvalidThreshold,
    ThresholdOutsideGuard,
    NonperiodicParents,
    NonintegralMidpoint,
    CoarseSourceRange,
    NonconservativeSources,
    Repair(Rt0RepairRefusal),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Rt0StartRefusal {
    reason: Rt0StartError,
    work: Rt0Work,
}

impl Rt0StartRefusal {
    pub const fn reason(&self) -> Rt0StartError {
        self.reason
    }

    pub const fn work(&self) -> Rt0Work {
        self.work
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Rt0StepRefusal {
    WorkExhausted,
    AmountRange,
    DepositRange,
}

#[derive(Debug, Eq, PartialEq)]
pub enum Rt0EpisodeProgress {
    Advanced(Rt0Episode),
    Fired(Rt0Event),
    Refused {
        restart: Rt0Episode,
        reason: Rt0StepRefusal,
    },
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Rt0CloseError {
    WorkExhausted,
    /// The four child amounts do not sum to a `u32` word.
    AmountRange,
}

/// A refused close returns the event, debited when the attempt was reached.
#[derive(Debug, Eq, PartialEq)]
pub struct Rt0CloseRefusal {
    pub event: Rt0Event,
    pub reason: Rt0CloseError,
}

/// A refused reopen returns the closed cut, debited when the attempt was reached.
#[derive(Debug, Eq, PartialEq)]
pub struct Rt0ReopenRefusal {
    pub closed: Rt0Closed,
    pub reason: Rt0StartError,
}

const fn net(faces: Rt0Faces) -> i64 {
    faces.east as i64 - faces.west as i64 + faces.north as i64 - faces.south as i64
}

const fn midpoint(first: i32, last: i32) -> Option<i32> {
    let sum = first as i64 + last as i64;
    if sum % 2 == 0 {
        Some((sum / 2) as i32)
    } else {
        None
    }
}

const fn prolong_flux(west: Rt0Faces, east: Rt0Faces) -> Option<Rt0Patch> {
    let Some(x) = midpoint(east.west, east.east) else {
        return None;
    };
    let Some(y) = midpoint(east.south, east.north) else {
        return None;
    };
    Some(Rt0Patch {
        coarse: west,
        lower_left: Rt0Faces {
            west: east.west,
            east: x,
            south: east.south,
            north: y,
        },
        lower_right: Rt0Faces {
            west: x,
            east: east.east,
            south: east.south,
            north: y,
        },
        upper_right: Rt0Faces {
            west: x,
            east: east.east,
            south: y,
            north: east.north,
        },
        upper_left: Rt0Faces {
            west: east.west,
            east: x,
            south: y,
            north: east.north,
        },
    })
}

const fn repair_request(input: Rt0EpisodeInput) -> Result<Rt0RepairRequest, Rt0StartError> {
    let west = input.west;
    let east = input.east;
    if west.east != east.west
        || west.west != east.east
        || west.south != west.north
        || east.south != east.north
    {
        return Err(Rt0StartError::NonperiodicParents);
    }
    let Some(target) = prolong_flux(west, east) else {
        return Err(Rt0StartError::NonintegralMidpoint);
    };
    let coarse_source = net(west);
    if coarse_source < -2_147_483_648 || coarse_source > 2_147_483_647 {
        return Err(Rt0StartError::CoarseSourceRange);
    }
    let fine = input.fine_sources;
    let fine_total = fine.lower_left as i64
        + fine.lower_right as i64
        + fine.upper_right as i64
        + fine.upper_left as i64;
    if fine_total != 4 * net(east) {
        return Err(Rt0StartError::NonconservativeSources);
    }
    let data = Rt0PatchData {
        coarse_source: coarse_source as i32,
        lower_left_source: fine.lower_left,
        lower_right_source: fine.lower_right,
        upper_right_source: fine.upper_right,
        upper_left_source: fine.upper_left,
        coarse_west: west.west,
        coarse_south: west.south,
        coarse_north: west.north,
        lower_right_east: east.east,
        upper_right_east: east.east,
        lower_left_south: east.south,
        lower_right_south: east.south,
        upper_left_north: east.north,
        upper_right_north: east.north,
    };
    Ok(Rt0RepairRequest {
        data,
        target,
        candidate: input.candidate,
        budget: input.budget,
    })
}

const fn threshold_product(value: u32, factor: u32) -> u64 {
    (value as u64) * (factor as u64)
}

const fn threshold_fits(threshold: Rt0Threshold, guard: Rt0Guard) -> bool {
    let numerator = threshold.numerator as u64;
    threshold_product(guard.lower, threshold.denominator) <= numerator
        && numerator <= threshold_product(guard.upper, threshold.denominator)
}

const fn start_cut(input: Rt0EpisodeInput, tick: u32) -> Result<Rt0EpisodeCut, Rt0StartError> {
    if input.guard.lower > input.guard.upper {
        return Err(Rt0StartError::InvalidGuard);
    }
    if input.stock == 0 {
        return Err(Rt0StartError::EmptyStock);
    }
    let quarter = input.east_amount / 4;
    if quarter >= input.guard.lower {
        return Err(Rt0StartError::GuardInitiallyOpen);
    }
    if input.threshold.denominator == 0 {
        return Err(Rt0StartError::InvalidThreshold);
    }
    if !threshold_fits(input.threshold, input.guard) {
        return Err(Rt0StartError::ThresholdOutsideGuard);
    }
    // The quarter is at most 2^30 - 1, so each child word below fits in u32.
    let remainder = input.east_amount % 4;
    let lower_right = if remainder >= 1 { quarter + 1 } else { quarter };
    let upper_right = if remainder >= 2 { quarter + 1 } else { quarter };
    let upper_left = if remainder >= 3 { quarter + 1 } else { quarter };
    Ok(Rt0EpisodeCut {
        amounts: Rt0Amounts {
            coarse: input.west_amount,
            lower_left: quarter,
            lower_right,
            upper_right,
            upper_left,
        },
        tick,
        stock: input.stock,
    })
}

/// Refines the east cell and installs the exact candidate accepted by the RT₀ verifier.
/// The lower-left child receives `east_amount / 4` and the lower-right, upper-right and
/// upper-left children each receive one more word while `east_amount % 4` is at least one,
/// two and three. The four children sum to the east amount. Parent masses, exterior normal
/// traces, and integrated parent divergences are preserved. The supplied exact threshold
/// defines the release point and must lie in the initial guard. Admission requires
/// `east_amount / 4 < guard.lower`, a test on the band; slab decisions use the exact threshold.
pub const fn start_rt0_episode(input: Rt0EpisodeInput) -> Result<Rt0Episode, Rt0StartRefusal> {
    let work = Rt0Work {
        limit: input.work_limit,
        remaining: input.work_limit,
    };
    open_window(input, 0, work)
}

/// The paid remesh shared by start and reopen. The cut continues the given clock.
const fn open_window(
    input: Rt0EpisodeInput,
    tick: u32,
    mut work: Rt0Work,
) -> Result<Rt0Episode, Rt0StartRefusal> {
    if work.remaining == 0 {
        return Err(Rt0StartRefusal {
            reason: Rt0StartError::WorkExhausted,
            work,
        });
    }
    work.remaining -= 1;
    let cut = match start_cut(input, tick) {
        Ok(cut) => cut,
        Err(reason) => return Err(Rt0StartRefusal { reason, work }),
    };
    let request = match repair_request(input) {
        Ok(request) => request,
        Err(reason) => return Err(Rt0StartRefusal { reason, work }),
    };
    let repair = match verify_rt0_repair(request) {
        Ok(repair) => repair,
        Err(error) => {
            return Err(Rt0StartRefusal {
                reason: Rt0StartError::Repair(error),
                work,
            });
        }
    };
    Ok(Rt0Episode {
        state: Rt0EpisodeState {
            repair,
            cut,
            guard: input.guard,
            threshold: input.threshold,
            work,
        },
    })
}

/// Checks evidence for a proper closed subinterval of the live guard.
///
/// The evidence must denote the exact threshold admitted when the window
/// opened. Ratios with different representations may agree. The proposed band
/// must enclose that threshold. Success changes only the guard. Refusal
/// preserves the live owner. The check spends no work credit.
pub const fn narrow_rt0_guard(
    live: &mut Rt0Episode,
    evidence: Rt0GuardEvidence,
) -> Result<(), Rt0GuardRefusal> {
    let narrower = evidence.band;
    if narrower.lower > narrower.upper {
        return Err(Rt0GuardRefusal::ReversedBand);
    }
    let current = live.state.guard;
    if narrower.lower < current.lower || narrower.upper > current.upper {
        return Err(Rt0GuardRefusal::OutsideCurrentBand);
    }
    if narrower.lower == current.lower && narrower.upper == current.upper {
        return Err(Rt0GuardRefusal::UnchangedBand);
    }
    let claimed = evidence.threshold;
    if claimed.denominator == 0 {
        return Err(Rt0GuardRefusal::InvalidEvidence);
    }
    let threshold = live.state.threshold;
    if threshold_product(threshold.numerator, claimed.denominator)
        != threshold_product(claimed.numerator, threshold.denominator)
    {
        return Err(Rt0GuardRefusal::ThresholdMismatch);
    }
    if !threshold_fits(threshold, narrower) {
        return Err(Rt0GuardRefusal::ThresholdOutsideBand);
    }
    live.state.guard = narrower;
    Ok(())
}

const fn next_amount(amount: u32, outflow: i64) -> Option<u32> {
    let next = amount as i64 - outflow;
    if next < 0 || next > 4_294_967_295 {
        None
    } else {
        Some(next as u32)
    }
}

const fn transport(amounts: Rt0Amounts, flux: Rt0Patch) -> Option<Rt0Amounts> {
    // The fine subfaces have length 1/2. Amount words use four times the face scale.
    let Some(coarse) = next_amount(amounts.coarse, 4 * net(flux.coarse)) else {
        return None;
    };
    let Some(lower_left) = next_amount(amounts.lower_left, 2 * net(flux.lower_left)) else {
        return None;
    };
    let Some(lower_right) = next_amount(amounts.lower_right, 2 * net(flux.lower_right)) else {
        return None;
    };
    let Some(upper_right) = next_amount(amounts.upper_right, 2 * net(flux.upper_right)) else {
        return None;
    };
    let Some(upper_left) = next_amount(amounts.upper_left, 2 * net(flux.upper_left)) else {
        return None;
    };
    Some(Rt0Amounts {
        coarse,
        lower_left,
        lower_right,
        upper_right,
        upper_left,
    })
}

/// Checks one affine slab using the installed flux. All five transported
/// amounts must fit in `u32`. With threshold `n / d`, the slab advances when
/// the guarded amount `e` satisfies `e * d < n`, compared exactly in `u64`.
/// Otherwise a release fires at the next observation tick when the stock
/// deposit fits in `u32`. The guard band does not enter the decision.
/// Refusal returns the installed cut and retains the work spent.
pub const fn step_rt0_episode(mut live: Rt0Episode) -> Rt0EpisodeProgress {
    if live.state.work.remaining == 0 {
        return Rt0EpisodeProgress::Refused {
            restart: live,
            reason: Rt0StepRefusal::WorkExhausted,
        };
    }
    live.state.work.remaining -= 1;
    let flux = live.state.repair.request().candidate;
    let Some(mut amounts) = transport(live.state.cut.amounts, flux) else {
        return Rt0EpisodeProgress::Refused {
            restart: live,
            reason: Rt0StepRefusal::AmountRange,
        };
    };
    let guarded_amount = amounts.lower_left;
    let threshold = live.state.threshold;
    if threshold_product(guarded_amount, threshold.denominator) < threshold.numerator as u64 {
        live.state.cut.amounts = amounts;
        // Every tick costs a credit, and the remesh has already spent one.
        live.state.cut.tick += 1;
        return Rt0EpisodeProgress::Advanced(live);
    }
    let Some(deposited) = guarded_amount.checked_add(live.state.cut.stock) else {
        return Rt0EpisodeProgress::Refused {
            restart: live,
            reason: Rt0StepRefusal::DepositRange,
        };
    };
    amounts.lower_left = deposited;
    let mut state = live.state;
    state.cut = Rt0EpisodeCut {
        amounts,
        tick: state.cut.tick + 1,
        stock: 0,
    };
    Rt0EpisodeProgress::Fired(Rt0Event {
        state,
        guarded_amount,
    })
}

const fn parent_amount(amounts: Rt0Amounts) -> Option<u32> {
    let sum = amounts.lower_left as u64
        + amounts.lower_right as u64
        + amounts.upper_right as u64
        + amounts.upper_left as u64;
    if sum > 4_294_967_295 {
        None
    } else {
        Some(sum as u32)
    }
}

/// Whole-side traces of the east parent. Admission equates both half-traces
/// on each exterior side, so the lower or left child represents that side.
const fn coarsen_east(flux: Rt0Patch) -> Rt0Faces {
    Rt0Faces {
        west: flux.lower_left.west,
        east: flux.lower_right.east,
        south: flux.lower_left.south,
        north: flux.upper_left.north,
    }
}

/// Coarsens the four east children of a fired cut back to their parent.
///
/// The east amount is the exact sum of the child amounts and the west amount
/// is unchanged. The parent faces coarsen the installed flux, which recovers
/// the parents admitted when the window opened. The clock is unchanged. The
/// credit check comes first: without credit the event is returned unchanged.
/// A reached attempt spends one credit and retains it on refusal.
#[allow(clippy::result_large_err)] // A refusal returns the owned event without allocation.
pub const fn close_rt0_event(mut event: Rt0Event) -> Result<Rt0Closed, Rt0CloseRefusal> {
    if event.state.work.remaining == 0 {
        return Err(Rt0CloseRefusal {
            event,
            reason: Rt0CloseError::WorkExhausted,
        });
    }
    event.state.work.remaining -= 1;
    let amounts = event.state.cut.amounts;
    let Some(east_amount) = parent_amount(amounts) else {
        return Err(Rt0CloseRefusal {
            event,
            reason: Rt0CloseError::AmountRange,
        });
    };
    let flux = event.state.repair.request().candidate;
    Ok(Rt0Closed {
        west: flux.coarse,
        east: coarsen_east(flux),
        west_amount: amounts.coarse,
        east_amount,
        tick: event.state.cut.tick,
        work: event.state.work,
    })
}

/// Refines the closed east parent again under a new window.
///
/// Admission is that of [`start_rt0_episode`] on the closed parents and
/// amounts. The clock continues and the work ledger is carried. A reached
/// attempt spends one credit and retains it on refusal.
///
/// The first failing check names the reason, in the order credit, guard order,
/// stock, initial contact, threshold denominator, threshold band, periodic
/// parents, midpoints, coarse source, fine sources, and the verifier.
/// `WorkExhausted` precedes every other reason and returns the closed cut
/// unchanged. Every east amount splits as at start.
pub const fn reopen_rt0_episode(
    closed: Rt0Closed,
    window: Rt0Window,
) -> Result<Rt0Episode, Rt0ReopenRefusal> {
    let input = Rt0EpisodeInput {
        west: closed.west,
        east: closed.east,
        west_amount: closed.west_amount,
        east_amount: closed.east_amount,
        stock: window.stock,
        candidate: window.candidate,
        fine_sources: window.fine_sources,
        budget: window.budget,
        guard: window.guard,
        threshold: window.threshold,
        work_limit: closed.work.limit,
    };
    match open_window(input, closed.tick, closed.work) {
        Ok(live) => Ok(live),
        Err(refusal) => Err(Rt0ReopenRefusal {
            closed: Rt0Closed {
                work: refusal.work,
                ..closed
            },
            reason: refusal.reason,
        }),
    }
}

/// The forecast of a live window along the affine path of its installed flux.
///
/// The installed flux is fixed, so every cell moves by the same signed word count on every slab,
/// and slab `j` ends at the current amounts plus `j` increments. The first firing slab is the
/// least `j >= 1` whose guarded endpoint is not below the threshold.
///
/// `NonprogressingGuard` says that there is no firing slab, and it takes precedence over every
/// range check: steps on such an owner never fire, but a paid step refuses with `AmountRange`
/// when an endpoint of its slab leaves `u32`. Otherwise the forecast follows the checks of the
/// paid steps and close through the first firing slab: `PredictedAmountRange` when an endpoint
/// through that slab leaves `u32`, `PredictedDepositRange` when the deposit does not fit,
/// `PredictedCloseRange` when the four children with the deposit do not fit, and `Completes`
/// with that slab as `ticks` when all fit. With enough credits the paid steps and close refuse
/// for the reason named or, for `Completes`, close after `ticks` steps.
///
/// The forecast does not read the work ledger. Carrying out `Completes { ticks }` takes `ticks`
/// steps and one close, so `ticks + 1` remaining credits. The forecast reads the owner and
/// changes nothing.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Rt0Forecast {
    Completes { ticks: i128 },
    NonprogressingGuard,
    PredictedAmountRange,
    PredictedDepositRange,
    PredictedCloseRange,
}

const fn wide_net(faces: Rt0Faces) -> i128 {
    faces.east as i128 - faces.west as i128 + faces.north as i128 - faces.south as i128
}

const fn amount_word(value: i128) -> bool {
    0 <= value && value <= 4_294_967_295
}

/// The least `j >= 1` with `(guarded + j * gain) * d >= n` for threshold `n / d`, if any.
const fn first_firing_slab(guarded: i128, gain: i128, threshold: Rt0Threshold) -> Option<i128> {
    let numerator = threshold.numerator as i128;
    let denominator = threshold.denominator as i128;
    let first = (guarded + gain) * denominator;
    if first >= numerator {
        return Some(1);
    }
    let rise = gain * denominator;
    if rise <= 0 {
        return None;
    }
    Some(2 + (numerator - first - 1) / rise)
}

/// Forecasts the remaining slabs and the close of a live window, all in `i128`.
///
/// With threshold `n / d`, guarded amount `e` and guarded gain `v` per slab, the first firing
/// slab is the least `j >= 1` with `(e + j * v) * d >= n`. It is `1` when `(e + v) * d >= n`,
/// absent when `v * d <= 0`, and otherwise `2 + (n - (e + v) * d - 1) / (v * d)`. Each cell
/// moves monotonically, so every endpoint up to that slab fits in `u32` exactly when the last
/// one does. The checks then follow the step and the close: the five endpoints, the deposit,
/// and the sum of the four children. Without a firing slab the result is `NonprogressingGuard`
/// and no range is checked.
pub const fn forecast_rt0_window(live: &Rt0Episode) -> Rt0Forecast {
    let flux = live.state.repair.request().candidate;
    let amounts = live.state.cut.amounts;
    let guarded = amounts.lower_left as i128;
    let gain = -2 * wide_net(flux.lower_left);
    let Some(ticks) = first_firing_slab(guarded, gain, live.state.threshold) else {
        return Rt0Forecast::NonprogressingGuard;
    };
    let coarse = amounts.coarse as i128 - ticks * (4 * wide_net(flux.coarse));
    let lower_left = guarded + ticks * gain;
    let lower_right = amounts.lower_right as i128 - ticks * (2 * wide_net(flux.lower_right));
    let upper_right = amounts.upper_right as i128 - ticks * (2 * wide_net(flux.upper_right));
    let upper_left = amounts.upper_left as i128 - ticks * (2 * wide_net(flux.upper_left));
    if !(amount_word(coarse)
        && amount_word(lower_left)
        && amount_word(lower_right)
        && amount_word(upper_right)
        && amount_word(upper_left))
    {
        return Rt0Forecast::PredictedAmountRange;
    }
    let stock = live.state.cut.stock as i128;
    if !amount_word(lower_left + stock) {
        return Rt0Forecast::PredictedDepositRange;
    }
    if !amount_word(lower_left + stock + lower_right + upper_right + upper_left) {
        return Rt0Forecast::PredictedCloseRange;
    }
    Rt0Forecast::Completes { ticks }
}
