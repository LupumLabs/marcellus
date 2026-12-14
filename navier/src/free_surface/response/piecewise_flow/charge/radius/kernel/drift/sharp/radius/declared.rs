//! Radius rows of a sharp drift history against declared kinetic loads: the
//! root form of Lean `DeclaredRadiusRows`, entered once, stepped once per
//! radius cell with the declared charge and the declared allowance of the
//! cell, and read out once, with the Lean hypothesis each row gives.
//!
//! ```text
//! entry    R_0 >= e                                  entry, with the premise on e
//! step n   the sharp cell, parameter, join, start,   as evaluate_drift_step
//!          end and capacity rows
//!          the allowance names step n, reads packet n and declares Lambda(n)
//!          I_m(n) >= modeDeclaredI, every mode        charge of declaredCells_of_words
//!          S^2 >= sum_m I_m(n) / 2                    charge
//!          2 Ta^2 >= sum_m T_m(n)^2                   traction
//!          A^2 >= R_n^2 + (S + Ta)^2                  combined
//!          B^2 >= D(n) K(n) / 2                       kinematic
//!          2 Za^2 >= sum_m Z_m(n)^2                   mismatch
//!          R_{n+1} >= A + B + Za                      next
//! readout  H >= G R_N                                 readout
//! ```
//!
//! `modeDeclaredI` and `K(n)` are those `evaluate_declared_charge` returns
//! for packet `n`, its dual and the declared words `Lambda(n)` inside the
//! step, so they belong to them; `K(n)` is Lean `(h.cell n).K`. `T_m(n)` and
//! `Z_m(n)` are the words of the declared allowance for `SHARP_MODES`; for
//! the crosswind mode `T_1(n) = 0` and `Z_1(n)` is the allowance's crosswind
//! word. `I(n) = sum_m I_m(n)` is Lean `charges` of
//! `declared_radius_height_bound` and `sums` of `sharp_defect_height_bound`. The times, the join and the readout are
//! those of radius.rs, with the same Lean readings.
//!
//! Lean. `declared_radius_height_bound` (`DriftDeclaredHistory`) reads the
//! rows as `heightErrorRoot <= H` on every radius cell: `DeclaredRadiusRows`
//! are these rows, `DeclaredRadiusRows.step` gives each cell the root form
//! of `DeclaredStep`, `declaredCells_of_words` gives `DeclaredCells` from the
//! charge rows and the declared allowances, and the ports, exponent, range
//! and growth are those of `sharp_radius_ports` and the history, at one
//! certificate cell per radius cell. With every allowance checked on a
//! remainder of the route `WithoutSurrogate`, `sharp_defect_height_bound`
//! (`DeclaredDefect`) reads the same rows with no remainder assumed; with
//! every allowance on the route `Split`, `sharp_split_height_bound`
//! (`DeclaredSplit`) reads them with the charge on the summed words, the
//! price on the defect words and the remainder of the drift part assumed.
//! Over the port family of any growth route (`DriftFamilyHeight`,
//! `DriftFamilyRoutes`) `family_declared_height_bound` and
//! `family_defect_height_bound` read the same rows, refined radius cells
//! included; on the step profile `route_step_defect_height_bound` and its
//! instances `atlas_step_defect_height_bound` and
//! `kinetic_step_defect_height_bound`. The entry reads a history on any
//! route.
//!
//! A declared history is declared throughout. Lean `DeclaredStep` lets each
//! cell take either form, and an undeclared step is the outside form at zero
//! declared words (`DriftRadiusRows.declaredStep`, `modeDeclaredI_zero`,
//! `declaredCellAllowance_zero`); but the landed row theorems,
//! `declared_radius_height_bound` and `sharp_radius_height_bound`, each read
//! one form on every cell, so the two radii are distinct types. A cell
//! without a load takes zero declared words here.
use super::super::{
    DeclaredAllowance, DeclaredCellCharge, DeclaredLoadWordsV1, SharpHistoryAssessment,
    evaluate_declared_charge, evaluate_drift_entry, evaluate_drift_readout,
};
use super::{
    DriftEntryPremise, DriftHeightRadius, DriftRadius, DriftRadiusRefusal, covers, root_row,
    same_parameters, same_state, statistics, timed,
};
use crate::free_surface::response::MODES;
use crate::free_surface::response::piecewise_flow::PiecewiseCellWordsV1;
use crate::free_surface::response::piecewise_flow::charge::arithmetic::Context;
use crate::free_surface::response::piecewise_flow::charge::radius::kernel::{
    Checked, Ratio, add, divided, duration, original_ratio, product, represented, square, sum_check,
};
use crate::free_surface::response::piecewise_flow::charge::radius::{
    RadiusRefusal, RadiusStatistics, RadiusWordsV1, validate,
};
use crate::free_surface::response::piecewise_flow::charge::{
    ChargeRefusal, ChargeStage, DualNodeWords,
};

/// The value `R_n` of the declared recursion at the radius time `s(n)`, in
/// sqrt(J/m^2): as `DriftRadius`, with the declared rows in place of the
/// growth-free recursion, Lean `declared_poloidal_history` bounding the
/// joint poloidal error root at `s(n)` by `exp(sum_{j < n} rho_j D_j) R_n`.
/// Only the declared entry and the declared step construct it; it has no
/// conversion to or from `DriftRadius`, so a history does not mix the two:
///
/// ```compile_fail,E0308
/// use navier::free_surface::response::piecewise_flow::PiecewiseCellWordsV1;
/// use navier::free_surface::response::piecewise_flow::charge::DualNodeWords;
/// use navier::free_surface::response::piecewise_flow::charge::radius::kernel::drift::sharp::*;
/// fn mixed<'b>(
///     prior: &DeclaredRadius<'b>,
///     packet: &PiecewiseCellWordsV1,
///     dual: &DualNodeWords,
///     allowance: DriftStepAllowance<'_>,
///     candidates: &DriftStepCandidatesV1,
/// ) -> Result<DriftRadius<'b>, DriftRadiusRefusal> {
///     evaluate_drift_step(prior, packet, dual, allowance, candidates)
/// }
/// ```
///
/// ```compile_fail,E0308
/// use navier::free_surface::response::piecewise_flow::PiecewiseCellWordsV1;
/// use navier::free_surface::response::piecewise_flow::charge::DualNodeWords;
/// use navier::free_surface::response::piecewise_flow::charge::radius::kernel::drift::sharp::*;
/// fn mixed<'b>(
///     prior: &DriftRadius<'b>,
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
/// ```compile_fail,E0277
/// use navier::free_surface::response::piecewise_flow::charge::radius::kernel::drift::sharp::*;
/// fn mixed(radius: DriftRadius<'_>) -> DeclaredRadius<'_> {
///     radius.into()
/// }
/// ```
///
/// For Lean `declared_radius_height_bound` at one certificate cell per radius
/// cell, with the ports of `sharp_radius_ports`, it gives what `DriftRadius`
/// gives for `sharp_refined_height_history` (`entry` under the entry premise,
/// per radius cell `parameters`, `inside` its sharp cell and the inherited
/// rate, `joined`) and, per radius cell, the rows of `DeclaredRadiusRows` and
/// the declared data of `DeclaredCells` under the premises of the declared
/// allowance it was stepped with. The premises `pi`, `StepProfilePremise`,
/// `slices` and the actual solution stay the caller's. It grants no height
/// bound before the readout and no history installation authority.
#[derive(Clone, Debug)]
pub struct DeclaredRadius<'b> {
    radius: DriftRadius<'b>,
}

impl<'b> DeclaredRadius<'b> {
    pub const fn words(&self) -> RadiusWordsV1 {
        self.radius.words
    }

    /// Number of steps taken, `n`: the index of the next step.
    pub const fn stepped(&self) -> usize {
        self.radius.stepped
    }

    /// Position of the sharp cell the next step lies in.
    pub const fn cell(&self) -> usize {
        self.radius.cell
    }

    pub const fn history(&self) -> &SharpHistoryAssessment<'b> {
        &self.radius.history
    }

    /// Statistics of the rows that checked these words; the declared charge
    /// keeps its own.
    pub const fn statistics(&self) -> RadiusStatistics {
        self.radius.statistics
    }
}

/// Upper bound `H` of Lean `heightErrorRoot` at every time of every cell of
/// its declared history, in sqrt(J/m^2): Lean `declared_radius_height_bound`.
/// Only the declared readout constructs it. Conditional on the premises of
/// the radius it was read from; no bound past the horizon, no poloidal or
/// transverse bound, no history installation authority.
#[derive(Clone, Copy, Debug)]
pub struct DeclaredHeightRadius<'b> {
    height: DriftHeightRadius<'b>,
}

impl<'b> DeclaredHeightRadius<'b> {
    pub const fn words(&self) -> RadiusWordsV1 {
        self.height.words()
    }

    pub const fn history(&self) -> &SharpHistoryAssessment<'b> {
        self.height.history()
    }

    pub const fn statistics(&self) -> RadiusStatistics {
        self.height.statistics()
    }
}

/// Untrusted words of one declared step: the charge words `I_m` of every
/// mode (J/m^2) and the uppers `S`, `Ta`, `A`, `B`, `Za` and `R_{n+1}` of the
/// module documentation (sqrt(J/m^2)).
#[derive(Clone, Copy, Debug)]
pub struct DeclaredStepCandidatesV1 {
    pub charges: [RadiusWordsV1; MODES],
    pub charge_root: RadiusWordsV1,
    pub traction_root: RadiusWordsV1,
    pub combined_root: RadiusWordsV1,
    pub kinematic_root: RadiusWordsV1,
    pub mismatch_root: RadiusWordsV1,
    pub next: RadiusWordsV1,
}

/// One refusal per failing check. `step` is the running index `n` of the
/// step, `mode` a catalogue index.
#[derive(Clone, Copy, Debug)]
pub enum DeclaredStepRefusal {
    /// A check of the entry, the readout or `evaluate_drift_step` that the
    /// declared route shares, refused as there: `InsufficientEntry`,
    /// `Complete`, `Foreign`, `Join`, `Time`, `Crossing`, `Capacity`,
    /// `Allowance` and `Packet` (of the declared allowance), `Incomplete`,
    /// `InsufficientHeight` and `Radius`.
    Drift(DriftRadiusRefusal),
    /// The declared allowance was checked for other declared words.
    Declaration {
        step: usize,
    },
    /// `evaluate_declared_charge` refused the packet, its dual or the
    /// declared words.
    Charge {
        step: usize,
        refusal: ChargeRefusal,
    },
    /// `I_m < modeDeclaredI`.
    InsufficientCharge {
        step: usize,
        mode: usize,
    },
    InsufficientChargeRoot {
        step: usize,
    },
    InsufficientTractionRoot {
        step: usize,
    },
    InsufficientCombinedRoot {
        step: usize,
    },
    InsufficientKinematicRoot {
        step: usize,
    },
    InsufficientMismatchRoot {
        step: usize,
    },
    InsufficientNext {
        step: usize,
    },
}

impl From<DriftRadiusRefusal> for DeclaredStepRefusal {
    fn from(value: DriftRadiusRefusal) -> Self {
        Self::Drift(value)
    }
}

impl From<RadiusRefusal> for DeclaredStepRefusal {
    fn from(value: RadiusRefusal) -> Self {
        Self::Drift(value.into())
    }
}

impl From<ChargeRefusal> for DeclaredStepRefusal {
    fn from(value: ChargeRefusal) -> Self {
        Self::Drift(value.into())
    }
}

impl std::fmt::Display for DeclaredStepRefusal {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "declared radius refusal: {self:?}")
    }
}

impl std::error::Error for DeclaredStepRefusal {}

type Declared<T> = Result<T, DeclaredStepRefusal>;

/// Checks `R_0 >= e` as `evaluate_drift_entry` does and starts a declared
/// history. Success grants no step and no history installation authority.
pub fn evaluate_declared_entry<'b>(
    history: &SharpHistoryAssessment<'b>,
    premise: &DriftEntryPremise,
    radius: RadiusWordsV1,
) -> Result<DeclaredRadius<'b>, DeclaredStepRefusal> {
    let radius = evaluate_drift_entry(history, premise, radius)?;
    Ok(DeclaredRadius { radius })
}

/// Checks `H >= G R_N` as `evaluate_drift_readout` does, once the declared
/// radius has left every sharp cell: Lean `readout` of
/// `DeclaredRadiusRows`. Success is conditional on the premises
/// `DeclaredRadius` names.
pub fn evaluate_declared_readout<'b>(
    last: &DeclaredRadius<'b>,
    height: RadiusWordsV1,
) -> Result<DeclaredHeightRadius<'b>, DeclaredStepRefusal> {
    let height = evaluate_drift_readout(&last.radius, height)?;
    Ok(DeclaredHeightRadius { height })
}

fn validate_charges(words: &[RadiusWordsV1; MODES]) -> Checked<()> {
    let mut m = 0;
    while m < MODES {
        validate(words[m])?;
        m += 1;
    }
    Ok(())
}

fn validate_candidates(candidates: &DeclaredStepCandidatesV1) -> Checked<()> {
    validate_charges(&candidates.charges)?;
    validate(candidates.charge_root)?;
    validate(candidates.traction_root)?;
    validate(candidates.combined_root)?;
    validate(candidates.kinematic_root)?;
    validate(candidates.mismatch_root)?;
    validate(candidates.next)
}

/// `I_m >= modeDeclaredI` of `mode`, refused as `InsufficientCharge`;
/// returns the word's value.
fn charge_row(
    ctx: &mut Context,
    charge: &DeclaredCellCharge,
    words: &[RadiusWordsV1; MODES],
    mode: usize,
    step: usize,
) -> Declared<Ratio> {
    let exact = original_ratio(ctx, &charge.modes()[mode])?;
    if !covers(ctx, &exact, words[mode])? {
        return Err(DeclaredStepRefusal::InsufficientCharge { step, mode });
    }
    Ok(represented(ctx, words[mode])?)
}

/// `sum_m I_m` over the charge rows of every mode.
fn charged(
    ctx: &mut Context,
    charge: &DeclaredCellCharge,
    words: &[RadiusWordsV1; MODES],
    step: usize,
) -> Declared<Ratio> {
    let first = charge_row(ctx, charge, words, 0, step)?;
    let second = charge_row(ctx, charge, words, 1, step)?;
    let third = charge_row(ctx, charge, words, 2, step)?;
    let sum = add(ctx, &first, &second)?;
    Ok(add(ctx, &sum, &third)?)
}

/// `sum_m w_m^2 / 2` over the along-wind words and the crosswind word.
fn quadrature(
    ctx: &mut Context,
    words: [RadiusWordsV1; 2],
    crosswind: RadiusWordsV1,
) -> Checked<Ratio> {
    let first = represented(ctx, words[0])?;
    let second = represented(ctx, words[1])?;
    let third = represented(ctx, crosswind)?;
    let first = square(ctx, &first)?;
    let second = square(ctx, &second)?;
    let third = square(ctx, &third)?;
    let sum = add(ctx, &first, &second)?;
    let sum = add(ctx, &sum, &third)?;
    divided(ctx, sum, 2)
}

/// Steps the declared radius over radius cell `n = prior.stepped()`, inside
/// the sharp cell `prior.cell()`, with packet `n`, its dual, its declared
/// words and its declared allowance. Refusal order: every sharp cell left,
/// the candidate words, the parameters, the join, the duration word, the
/// start, end and capacity rows, the allowance's step, packet and declared
/// words, the declared charge, then the charge rows of the modes in order
/// and the charge, traction, combined, kinematic, mismatch and next rows.
///
/// The next radius is at `s(n + 1) = a(n) + D(n)`, in the next sharp cell if
/// that is the end of this one. Success is conditional on the premises
/// `DeclaredRadius` names. It grants no height bound and no history
/// installation authority.
pub fn evaluate_declared_step<'b>(
    prior: &DeclaredRadius<'b>,
    packet: &PiecewiseCellWordsV1,
    dual: &DualNodeWords,
    declared: &DeclaredLoadWordsV1,
    allowance: &DeclaredAllowance,
    candidates: &DeclaredStepCandidatesV1,
) -> Result<DeclaredRadius<'b>, DeclaredStepRefusal> {
    use DeclaredStepRefusal as R;
    let radius = &prior.radius;
    let step = radius.stepped;
    let Some(assessed) = radius.history.words(radius.cell) else {
        return Err(DriftRadiusRefusal::Complete.into());
    };
    validate_candidates(candidates)?;
    let own = same_parameters(
        &packet.parameters,
        &radius.history.basis().premises.parameters,
    );
    if !own {
        return Err(DriftRadiusRefusal::Foreign { step }.into());
    }
    if !same_state(&packet.source, &radius.state) {
        return Err(DriftRadiusRefusal::Join { step }.into());
    }
    let mut ctx = Context::new();
    ctx.stage = ChargeStage::Combine;
    let elapsed = duration(&mut ctx, packet.duration)?;
    let boundary = timed(&mut ctx, radius.clock, packet, assessed, step)?;
    if !allowance.names(radius.history.basis(), radius.cell, assessed, packet.start) {
        return Err(DriftRadiusRefusal::Allowance { step }.into());
    }
    if !allowance.reads(packet) {
        return Err(DriftRadiusRefusal::Packet { step }.into());
    }
    if !allowance.declares(declared) {
        return Err(R::Declaration { step });
    }
    let charge = evaluate_declared_charge(packet, dual, declared)
        .map_err(|refusal| R::Charge { step, refusal })?;
    let total = charged(&mut ctx, &charge, &candidates.charges, step)?;
    let half = divided(&mut ctx, total, 2)?;
    let short = R::InsufficientChargeRoot { step };
    let s = root_row(&mut ctx, &half, candidates.charge_root, short)?;
    let tractions = quadrature(&mut ctx, allowance.traction(), RadiusWordsV1::ZERO)?;
    let short = R::InsufficientTractionRoot { step };
    let ta = root_row(&mut ctx, &tractions, candidates.traction_root, short)?;
    let x = represented(&mut ctx, radius.words)?;
    let x2 = square(&mut ctx, &x)?;
    let lifted = add(&mut ctx, &s, &ta)?;
    let lifted = square(&mut ctx, &lifted)?;
    let combined = add(&mut ctx, &x2, &lifted)?;
    let short = R::InsufficientCombinedRoot { step };
    let a = root_row(&mut ctx, &combined, candidates.combined_root, short)?;
    let k = original_ratio(&mut ctx, charge.kinematic())?;
    let dk = product(&mut ctx, &elapsed, &k)?;
    let kinematic = divided(&mut ctx, dk, 2)?;
    let short = R::InsufficientKinematicRoot { step };
    let b = root_row(&mut ctx, &kinematic, candidates.kinematic_root, short)?;
    let mismatches = quadrature(&mut ctx, allowance.mismatch(), allowance.crosswind())?;
    let short = R::InsufficientMismatchRoot { step };
    let za = root_row(&mut ctx, &mismatches, candidates.mismatch_root, short)?;
    let roots = add(&mut ctx, &a, &b)?;
    sum_check(&mut ctx, &roots, &za, candidates.next).map_err(|refusal| match refusal {
        RadiusRefusal::InsufficientSum => R::InsufficientNext { step },
        other => other.into(),
    })?;
    let cell = if boundary {
        radius.cell + 1
    } else {
        radius.cell
    };
    Ok(DeclaredRadius {
        radius: DriftRadius {
            history: radius.history,
            words: candidates.next,
            stepped: step + 1,
            cell,
            clock: [packet.start, packet.duration],
            state: packet.stages[1],
            statistics: statistics(&ctx),
        },
    })
}
