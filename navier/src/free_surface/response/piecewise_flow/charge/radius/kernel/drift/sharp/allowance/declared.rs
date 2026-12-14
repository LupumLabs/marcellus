//! The declared allowance of one radius step: the traction words `T_m` and
//! the mismatch words `Z_m` of Lean `DeclaredCells`, on the exact reader
//! moments of the packet's decoded reference (readers.rs), the exact price
//! of the declared words (declared/price.rs), the caller's premise words and
//! untrusted candidates.
//!
//! Per mode `m` of `SHARP_MODES` at the model point of the packet
//! (allowance.rs), then for the crosswind mode, in refusal order, with the
//! Lean hypothesis each gives:
//!
//! ```text
//! difference  the rows of allowance.rs on the layer words w     rows of cellMismatch_le_of_rows
//!             of c - c~, at the allowance a                      (AllowanceRows)
//! speed       k0^2 s1^2 <= s^2,  s1^2 = 4 S^2 psi^2 nu t1        speedRow (step layers only)
//! traction    r_T s r_eta <= T,  s = k0 U_s                      row of cellTraction_le_of_rows
//! mismatch    a + rho_d + rho <= Z                               cellMismatch <= a + rho_d + rho <= Z
//! crosswind   Z_1^2 >= D int ||lambda_1||^2                      price of cellMismatch_crosswind_le
//! ```
//!
//! `rho_d` and `rho` are the remainder words of `ProjectionRemainderPremise`;
//! `rho_d = 0` except on the route `Split`. On the route `WithoutSurrogate`
//! `rho` was checked, `rho^2 >= D int ||lambda||^2` on the exact price (Lean
//! `price` of `cellMismatch_le_of_rows_without_surrogate`), and the
//! difference is the true profile (`c~ = 0`); on `Assumed` it is the
//! caller's premise. On `Split` the declared words are the sum `Lambda` of a
//! drift part and a time defect `Lambda_e`: `rho` was checked on the exact
//! price of `Lambda_e` (Lean `price` of `cellMismatch_le_of_rows_split`) and
//! `rho_d` bounds the remainder of the drift part `Lambda - Lambda_e`, the
//! caller's premise (Lean `projection`). The crosswind mode has no kinetic
//! channel and no traction (`cellMismatch_crosswind_le`,
//! `cellTraction_crosswind`): its mismatch word is checked on the price of
//! the declared words alone, on every route, and its traction word is zero.
//!
//! `r_T` and `r_eta` are the traction and height roots the difference rows
//! check, Lean `tractionRow` and `heightRow` of both lemmas; `M_eta` is the
//! exact height moment (`height`, `ReadersBelow.height` at equality);
//! `|windWave| = n_x = 1`. A zero target admits only the zero word.
//!
//! Premises, unchecked, the caller's: on the routes `Assumed` and `Split`
//! the projection remainder of the declared words, or of their drift part,
//! is at most its word (`ProjectionRemainderPremise`); both coefficient
//! families are measurable and bounded on the cell; and, for an assumed
//! difference layer, on every time of the radius step (the words of the
//! whole sharp cell serve for each of its steps) the physical difference of
//! the true drift coefficients and the stepper's surrogate meets Lean
//! `layerAt_model` at its words (so `LayerAt (cf - cs) (modelWords k0 w)`:
//! `modelCoefficients` is linear) and the true surface speed is at most the
//! surface word (`surfaceWord` at the model speed `k0 U_s`). On the route
//! `WithoutSurrogate` the surrogate is zero and the difference is the true
//! profile; there, and only there, the difference may be a `StepLayer`,
//! checked against the closed forms of the step profile on the allowance's
//! cell and mode, and then the speed row checks the surface word (Lean
//! `speedRow`; `speedWord_le_of_row` and `surfaceWord_of_step` bound the
//! step's `U_s` by it), so that of these premises only the modelling
//! premise `profile` of the step remains.
//!
//! Lean. On radius cell `n` these give the `traction` and `mismatch`
//! hypotheses of `declaredCells_of_words` for every mode; on the route
//! `WithoutSurrogate` they are the traction, price and mismatch rows of
//! `sharp_defect_height_bound` and `family_defect_height_bound`, with no
//! remainder assumed, and with step layers the `closed`, traction, mismatch
//! and `speedRow` rows of `route_step_defect_height_bound` on any route. On
//! the route `Split` they are those of `sharp_split_height_bound`
//! (`DeclaredSplit`), with the remainder of the drift part assumed.
use super::super::history::same_words;
use super::super::radius::{covers, root_row, same_parameters, same_state, statistics};
use super::super::setting::{self, copied, nonnegative, positive};
use super::super::{
    CROSSWIND, DeclaredLoadWordsV1, DeclaredPrice, DriftLayer, LayerRoute, SHARP_MODES,
    SharpBasisV1, SharpCellWordsV1, SharpHistoryAssessment, SharpRefusal, SharpWord,
    evaluate_declared_price, ports,
};
use super::readers::{self, refused};
use super::rows::{layer, mode_rows, point};
use super::{DriftAllowanceRefusal, DriftModeAllowanceV1, DriftReaderMoments, validate_mode};
use crate::free_surface::response::MODES;
use crate::free_surface::response::piecewise_flow::charge::arithmetic::Context;
use crate::free_surface::response::piecewise_flow::charge::radius::kernel::port::allowance::catalogue_waves;
use crate::free_surface::response::piecewise_flow::charge::radius::kernel::port::{
    PortRefusal, parameter,
};
use crate::free_surface::response::piecewise_flow::charge::radius::kernel::{
    Ratio, add, at_least, original_ratio, product, represented, square,
};
use crate::free_surface::response::piecewise_flow::charge::radius::{
    RadiusRefusal, RadiusStatistics, RadiusWordsV1, validate,
};
use crate::free_surface::response::piecewise_flow::charge::{ChargeRefusal, ChargeStage};
use crate::free_surface::response::piecewise_flow::{PiecewiseCellWordsV1, PiecewiseModeWords};

/// The layers of one along-wind mode the declared allowance reads.
#[derive(Clone, Copy, Debug)]
pub struct DeclaredLayer<'a> {
    /// The layer of the difference `c - c~` of the true drift coefficients
    /// and the stepper's surrogate. Assumed: PREMISE, unchecked, the words
    /// of `DriftLayerWordsV1` for the physical difference on every time of
    /// the radius step (Lean `layer`), for instance of the sharp cell. Step:
    /// admitted on the route `WithoutSurrogate` only, where the difference
    /// is the true profile.
    pub difference: DriftLayer<'a>,
    /// `>= |U_s|` of the true profile, in m/s, `+0` or positive and finite.
    /// PREMISE, unchecked, on every time of the radius step, for an assumed
    /// difference; for a step difference checked by the speed row.
    pub surface: u64,
}

/// Untrusted words of one along-wind mode.
#[derive(Clone, Copy, Debug)]
pub struct DeclaredModeCandidatesV1 {
    /// The roots of Lean `AllowanceRoots` and the allowance `a` of the
    /// difference.
    pub difference: DriftModeAllowanceV1,
    /// `T >= r_T s r_eta`, in sqrt(J/m^2).
    pub traction: RadiusWordsV1,
    /// `Z >= a + rho_d + rho`, in sqrt(J/m^2).
    pub mismatch: RadiusWordsV1,
}

/// Untrusted words of one step: the modes of `SHARP_MODES`, in order, and
/// the crosswind mismatch word `Z_1 >= sqrt(D int ||lambda_1||^2)`, in
/// sqrt(J/m^2).
#[derive(Clone, Copy, Debug)]
pub struct DeclaredAllowanceCandidatesV1 {
    pub modes: [DeclaredModeCandidatesV1; 2],
    pub crosswind: RadiusWordsV1,
}

/// How the remainder words of a `ProjectionRemainderPremise` hold.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RemainderRoute {
    /// A drift surrogate `c~` declared the load: the words are the caller's
    /// premise, unchecked.
    Assumed,
    /// No surrogate, `c~ = 0`: the remainder is `int ||lambda||`, and the
    /// words were checked against the exact price of the declared words.
    WithoutSurrogate,
    /// A drift surrogate `c~` declared the drift part and a time defect
    /// `Lambda_e` was declared on top; the declared words are the sum
    /// `Lambda`. The drift words bound the remainder of the drift part
    /// `Lambda - Lambda_e`, the caller's premise; the defect words were
    /// checked against the exact price of `Lambda_e`.
    Split,
}

/// The projection remainder of the radius step that starts at the time word
/// `start()` in the sharp cell at `position()`, for the declared words
/// `declared()`: for mode `SHARP_MODES[i]`, `int ||driftChannel (c~ t) (form
/// c hc m start t) - lambda t|| dt <= words()[i]` over the radius cell, in
/// sqrt(J/m^2), with `c~` the surrogate's model coefficients and `lambda`
/// the declared load of those words: Lean `projection` of
/// `cellMismatch_le_of_rows`.
///
/// Two constructors. `assumed` takes the words as the caller's premise: with
/// a surrogate no Lean theorem reduces them to polynomial rows. With no
/// surrogate the remainder is `int ||lambda||` (Lean
/// `cellMismatch_le_without_surrogate`), and `checked_without_surrogate`
/// checks `rho_i^2 >= D int ||lambda_i||^2` on the exact price of the words
/// at the packet's parameters and duration (Lean
/// `declaredLoad_integral_le`). The allowance admits a remainder only for
/// its step and its declared words, and a checked one only for the
/// parameter and duration words it was checked at.
///
/// A third, `split`, serves a drift-aware reference that also declares its
/// time defect: the declared words are the sum `Lambda` and the defect
/// words `Lambda_e` are given apart, so that the drift part is the exact
/// rational difference `Lambda - Lambda_e`, word by word, and no binary64
/// sum is formed. The charge stays on `Lambda`; the defect price is checked
/// on `Lambda_e` as `checked_without_surrogate` checks it, and the remainder
/// of the drift part is the caller's premise (Lean `projection` of
/// `cellMismatch_le_of_rows_split`).
#[derive(Clone, Debug)]
pub struct ProjectionRemainderPremise {
    position: usize,
    start: u64,
    declared: DeclaredLoadWordsV1,
    words: [RadiusWordsV1; 2],
    drift: [RadiusWordsV1; 2],
    defect: DeclaredLoadWordsV1,
    route: RemainderRoute,
    parameters: [u64; 6],
    duration: u64,
}

impl ProjectionRemainderPremise {
    /// Assumes the premise. Only the canonical form of `words` is checked.
    pub fn assumed(
        position: usize,
        start: u64,
        declared: &DeclaredLoadWordsV1,
        words: [RadiusWordsV1; 2],
    ) -> Result<Self, DeclaredAllowanceRefusal> {
        validate(words[0])?;
        validate(words[1])?;
        Ok(Self {
            position,
            start,
            declared: declared.clone(),
            words,
            drift: [RadiusWordsV1::ZERO; 2],
            defect: DeclaredLoadWordsV1::ZERO,
            route: RemainderRoute::Assumed,
            parameters: [0; 6],
            duration: 0,
        })
    }

    /// Checks the remainder of a reference with no drift surrogate at the
    /// step that starts at `packet.start` in the sharp cell at `position`:
    /// per mode `SHARP_MODES[i]` the row `words[i]^2 >= D int ||lambda||^2`
    /// on the exact price of `declared` at the parameters and duration of
    /// `packet` (Lean `price` of `cellMismatch_le_of_rows_without_surrogate`).
    /// Refusals: a noncanonical word (`Radius`), the price (`Price`), and a
    /// row (`RemainderPrice`).
    ///
    /// Success grants the rows, so that the remainder of the zero surrogate
    /// is at most the words. It does NOT grant that the reference has no
    /// surrogate: the allowance's difference words must be those of the true
    /// profile, a premise of the caller.
    pub fn checked_without_surrogate(
        position: usize,
        packet: &PiecewiseCellWordsV1,
        declared: &DeclaredLoadWordsV1,
        words: [RadiusWordsV1; 2],
    ) -> Result<Self, DeclaredAllowanceRefusal> {
        validate(words[0])?;
        validate(words[1])?;
        let price =
            evaluate_declared_price(packet, declared).map_err(DeclaredAllowanceRefusal::Price)?;
        let mut ctx = Context::new();
        ctx.stage = ChargeStage::Combine;
        price_row(&mut ctx, &price, SHARP_MODES[0], words[0])?;
        price_row(&mut ctx, &price, SHARP_MODES[1], words[1])?;
        Ok(Self {
            position,
            start: packet.start,
            declared: declared.clone(),
            words,
            drift: [RadiusWordsV1::ZERO; 2],
            defect: declared.clone(),
            route: RemainderRoute::WithoutSurrogate,
            parameters: packet.parameters,
            duration: packet.duration,
        })
    }

    /// The remainder of a drift-aware reference that declares its time
    /// defect, at the step that starts at `packet.start` in the sharp cell
    /// at `position`: `declared` the summed words `Lambda`, `defect` the
    /// defect words `Lambda_e`. Per mode `SHARP_MODES[i]` it checks the row
    /// `defect_words[i]^2 >= D int ||lambda_e||^2` on the exact price of
    /// `defect` at the parameters and duration of `packet` (Lean `price` of
    /// `cellMismatch_le_of_rows_split`, `declaredLoad_integral_le`), and
    /// takes `drift_words[i] >= int ||driftChannel (c~ t) (form t) -
    /// lambda (Lambda - Lambda_e) t|| dt` as the caller's premise (Lean
    /// `projection`), `c~` the stepper's surrogate. Refusals: a noncanonical
    /// word (`Radius`), the price (`Price`) and a row (`RemainderPrice`).
    ///
    /// Success grants the price rows of `defect`. It does NOT grant the drift
    /// premise, that `defect` is the reference's time defect or that
    /// `Lambda - Lambda_e` is the drift the stepper declared, nor anything
    /// about the difference words: they are premises of the caller.
    pub fn split(
        position: usize,
        packet: &PiecewiseCellWordsV1,
        declared: &DeclaredLoadWordsV1,
        defect: &DeclaredLoadWordsV1,
        drift_words: [RadiusWordsV1; 2],
        defect_words: [RadiusWordsV1; 2],
    ) -> Result<Self, DeclaredAllowanceRefusal> {
        validate(drift_words[0])?;
        validate(drift_words[1])?;
        validate(defect_words[0])?;
        validate(defect_words[1])?;
        let price =
            evaluate_declared_price(packet, defect).map_err(DeclaredAllowanceRefusal::Price)?;
        let mut ctx = Context::new();
        ctx.stage = ChargeStage::Combine;
        price_row(&mut ctx, &price, SHARP_MODES[0], defect_words[0])?;
        price_row(&mut ctx, &price, SHARP_MODES[1], defect_words[1])?;
        Ok(Self {
            position,
            start: packet.start,
            declared: declared.clone(),
            words: defect_words,
            drift: drift_words,
            defect: defect.clone(),
            route: RemainderRoute::Split,
            parameters: packet.parameters,
            duration: packet.duration,
        })
    }

    pub const fn route(&self) -> RemainderRoute {
        self.route
    }

    pub const fn position(&self) -> usize {
        self.position
    }

    pub const fn start(&self) -> u64 {
        self.start
    }

    pub const fn declared(&self) -> &DeclaredLoadWordsV1 {
        &self.declared
    }

    /// The remainder words `rho`: on `Split` those of the defect price.
    pub const fn words(&self) -> [RadiusWordsV1; 2] {
        self.words
    }

    /// The words `rho_d` of the drift part's remainder on `Split`, zero on
    /// the other routes.
    pub const fn drift(&self) -> [RadiusWordsV1; 2] {
        self.drift
    }

    /// The defect words `Lambda_e` the price was checked on: on `Split` the
    /// caller's, on `WithoutSurrogate` the declared words, zero on
    /// `Assumed`.
    pub const fn defect(&self) -> &DeclaredLoadWordsV1 {
        &self.defect
    }
}

/// The traction and mismatch words of the radius step that starts at the
/// time word `start()` in the sharp cell at `position()`, for the declared
/// words `declared()` and the packet it was computed from: `T_m >=` Lean
/// `cellTraction` and `Z_m >=` Lean `cellMismatch` of mode `SHARP_MODES[i]`,
/// and the crosswind's `Z_1 >=` Lean `cellMismatch` with `T_1 = 0`.
/// Only `evaluate_declared_allowance` constructs it; the declared step
/// admits it only for that packet, those declared words and that cell, word
/// for word:
///
/// ```compile_fail,E0451
/// use navier::free_surface::response::piecewise_flow::charge::radius::RadiusWordsV1;
/// use navier::free_surface::response::piecewise_flow::charge::radius::kernel::drift::sharp::DeclaredAllowance;
/// fn forged(other: &DeclaredAllowance) -> DeclaredAllowance {
///     DeclaredAllowance { traction: [RadiusWordsV1::ZERO; 2], ..other.clone() }
/// }
/// ```
///
/// Conditional on the premises of the module documentation and on the
/// packet's interval lying in the sharp cell, which the step checks. It
/// grants no premise, no denotation of the drift or surrogate coefficients,
/// no radius step on its own, and nothing for another packet, cell or load.
#[derive(Clone, Debug)]
pub struct DeclaredAllowance {
    position: usize,
    /// The basis the layers and rows were checked under.
    basis: SharpBasisV1,
    cell: SharpCellWordsV1,
    start: u64,
    duration: u64,
    parameters: [u64; 6],
    source: [PiecewiseModeWords; MODES],
    stages: [[PiecewiseModeWords; MODES]; 2],
    declared: DeclaredLoadWordsV1,
    traction: [RadiusWordsV1; 2],
    mismatch: [RadiusWordsV1; 2],
    crosswind: RadiusWordsV1,
    route: RemainderRoute,
    layers: [LayerRoute; 2],
    readers: [DriftReaderMoments; 2],
    statistics: RadiusStatistics,
}

impl DeclaredAllowance {
    /// The checked traction words `T` of the modes of `SHARP_MODES`.
    pub const fn traction(&self) -> [RadiusWordsV1; 2] {
        self.traction
    }

    /// The checked mismatch words `Z` of the modes of `SHARP_MODES`.
    pub const fn mismatch(&self) -> [RadiusWordsV1; 2] {
        self.mismatch
    }

    /// The checked mismatch word `Z_1` of the crosswind mode.
    pub const fn crosswind(&self) -> RadiusWordsV1 {
        self.crosswind
    }

    /// The route of the remainder the mismatch words were checked with.
    pub const fn route(&self) -> RemainderRoute {
        self.route
    }

    /// How the difference words of each mode of `SHARP_MODES` hold: checked
    /// against the step profile, with the speed row on the surface word, or
    /// the caller's premise.
    pub const fn layers(&self) -> [LayerRoute; 2] {
        self.layers
    }

    /// Position of the sharp cell in its history.
    pub const fn position(&self) -> usize {
        self.position
    }

    /// The packet's start word.
    pub const fn start(&self) -> u64 {
        self.start
    }

    /// The declared words the mismatch was checked for.
    pub const fn declared(&self) -> &DeclaredLoadWordsV1 {
        &self.declared
    }

    /// The exact reader moments the rows read, per mode of `SHARP_MODES`.
    pub const fn readers(&self) -> &[DriftReaderMoments; 2] {
        &self.readers
    }

    pub const fn statistics(&self) -> RadiusStatistics {
        self.statistics
    }

    /// Whether it names the step that starts at `start` in the sharp cell at
    /// `position` with the words `cell` under `basis`: position and start,
    /// the cell words and the basis words, word for word, so that a checked
    /// difference serves only the basis and cell it was checked on.
    pub(in super::super) fn names(
        &self,
        basis: &SharpBasisV1,
        position: usize,
        cell: &SharpCellWordsV1,
        start: u64,
    ) -> bool {
        self.position == position
            && self.cell == *cell
            && self.start == start
            && same_words(&self.basis, basis)
    }

    /// Whether `packet` carries the duration, parameter and state words it
    /// was computed from, word for word.
    pub(in super::super) fn reads(&self, packet: &PiecewiseCellWordsV1) -> bool {
        self.duration == packet.duration
            && same_parameters(&self.parameters, &packet.parameters)
            && same_state(&self.source, &packet.source)
            && same_state(&self.stages[0], &packet.stages[0])
            && same_state(&self.stages[1], &packet.stages[1])
    }

    /// Whether it was checked for `declared`, word for word.
    pub(in super::super) fn declares(&self, declared: &DeclaredLoadWordsV1) -> bool {
        self.declared.same(declared)
    }
}

/// One refusal per failing check. `mode` is a catalogue index of
/// `SHARP_MODES`.
#[derive(Clone, Copy, Debug)]
pub enum DeclaredAllowanceRefusal {
    /// A check `evaluate_drift_allowance` also makes, refused as it refuses
    /// it: the cell, the packet's parameters and waves, a candidate word,
    /// the duration, a split level or layer word of the difference, the
    /// reference words, and the rows of the difference (`Duration` to
    /// `Total`).
    Allowance(DriftAllowanceRefusal),
    /// The remainder premise names another step: another sharp cell or
    /// another start word.
    Remainder,
    /// The remainder premise was stated for other declared words.
    Declaration,
    /// A checked remainder (`WithoutSurrogate` or `Split`) was checked at
    /// other parameter or duration words than the packet's.
    RemainderPacket,
    /// A step layer for the difference on the route `Assumed` or `Split`:
    /// its closed forms bound the step profile, not its difference from a
    /// surrogate.
    SurrogateLayer { mode: usize },
    /// The exact price refused the packet's parameters, its duration or the
    /// declared words.
    Price(ChargeRefusal),
    /// `rho^2 < D int ||lambda||^2` for a checked remainder, `lambda` the
    /// load of the defect words on `Split`.
    RemainderPrice { mode: usize },
    /// `Z_1^2 < D int ||lambda_1||^2` for the crosswind mode.
    CrosswindMismatch,
    /// A surface word is nonfinite or negative (`-0` included).
    Surface { mode: usize },
    /// Lean `speedRow`, for a step difference: `k0^2 s1^2 > s^2`,
    /// `s1^2 = 4 S^2 psi^2 nu t1`, `s = k0` times the surface word.
    Speed { mode: usize },
    /// `r_T s r_eta > T`.
    Traction { mode: usize },
    /// `a + rho_d + rho > Z`.
    Mismatch { mode: usize },
}

impl From<DriftAllowanceRefusal> for DeclaredAllowanceRefusal {
    fn from(value: DriftAllowanceRefusal) -> Self {
        Self::Allowance(value)
    }
}

impl From<RadiusRefusal> for DeclaredAllowanceRefusal {
    fn from(value: RadiusRefusal) -> Self {
        Self::Allowance(value.into())
    }
}

impl From<ChargeRefusal> for DeclaredAllowanceRefusal {
    fn from(value: ChargeRefusal) -> Self {
        Self::Allowance(value.into())
    }
}

impl From<PortRefusal> for DeclaredAllowanceRefusal {
    fn from(value: PortRefusal) -> Self {
        Self::Allowance(value.into())
    }
}

impl std::fmt::Display for DeclaredAllowanceRefusal {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "declared allowance refusal: {self:?}")
    }
}

impl std::error::Error for DeclaredAllowanceRefusal {}

type Declared<T> = Result<T, DeclaredAllowanceRefusal>;

fn validate_candidates(candidates: &DeclaredAllowanceCandidatesV1) -> Declared<()> {
    let [first, second] = &candidates.modes;
    validate_mode(&first.difference)?;
    validate_mode(&second.difference)?;
    validate(first.traction)?;
    validate(first.mismatch)?;
    validate(second.traction)?;
    validate(second.mismatch)?;
    Ok(validate(candidates.crosswind)?)
}

/// `word^2 >= D int ||lambda_m||^2` on the exact price of mode `mode`,
/// refused as `RemainderPrice` for an along-wind mode and as
/// `CrosswindMismatch` for the crosswind mode.
fn price_row(
    ctx: &mut Context,
    price: &DeclaredPrice,
    mode: usize,
    word: RadiusWordsV1,
) -> Declared<()> {
    let target = original_ratio(ctx, &price.modes()[mode])?;
    let short = if mode == CROSSWIND {
        DeclaredAllowanceRefusal::CrosswindMismatch
    } else {
        DeclaredAllowanceRefusal::RemainderPrice { mode }
    };
    root_row(ctx, &target, word, short)?;
    Ok(())
}

/// The model surface speed `k0 U_s` of the surface word of `mode`.
fn speed(
    ctx: &mut Context,
    packet: &PiecewiseCellWordsV1,
    word: u64,
    mode: usize,
) -> Declared<Ratio> {
    let value = nonnegative(ctx, word, SharpRefusal::Design).map_err(|refusal| match refusal {
        SharpRefusal::Arithmetic(other) => DriftAllowanceRefusal::Radius(other).into(),
        _ => DeclaredAllowanceRefusal::Surface { mode },
    })?;
    let base = parameter(ctx, packet.parameters[5])?;
    Ok(product(ctx, &base, &value)?)
}

/// A refusal of the shared basis and cell decoders. The history's basis
/// and cell words passed them when its cells were checked, so only an
/// arithmetic refusal can occur.
fn sharp(refusal: SharpRefusal) -> DeclaredAllowanceRefusal {
    match refusal {
        SharpRefusal::Arithmetic(inner) => DriftAllowanceRefusal::Radius(inner).into(),
        _ => ChargeRefusal::ArithmeticInvariant(ChargeStage::Combine).into(),
    }
}

/// `k0^2 s1^2 <= speed^2`, `s1^2 = 4 S^2 psi^2 nu t1` at the end of the
/// sharp cell `cell` (Lean `speedRow`, `speedSquare`), for the modes in
/// order whose speed is given, refused as `Speed`.
fn speed_rows(
    ctx: &mut Context,
    history: &SharpHistoryAssessment<'_>,
    cell: &SharpCellWordsV1,
    speeds: [Option<&Ratio>; 2],
) -> Declared<()> {
    let setting = setting::setting(ctx, history.basis()).map_err(sharp)?;
    let end = SharpRefusal::Word {
        cell: cell.index,
        word: SharpWord::End,
    };
    let end = positive(ctx, cell.end, end).map_err(sharp)?;
    let floor = ports::speed_square(ctx, &setting, &end).map_err(sharp)?;
    let floor = product(ctx, &setting.alpha_square, &floor)?;
    let mut at = 0;
    while at < 2 {
        if let Some(speed) = speeds[at] {
            let supply = square(ctx, speed)?;
            if !at_least(ctx, &supply, &floor)? {
                return Err(DeclaredAllowanceRefusal::Speed {
                    mode: SHARP_MODES[at],
                });
            }
        }
        at += 1;
    }
    Ok(())
}

/// Whether the difference layer of mode `SHARP_MODES[at]` may be read: an
/// assumed layer on every route, a step layer on the route
/// `WithoutSurrogate` and only where it was checked.
fn admitted(
    history: &SharpHistoryAssessment<'_>,
    position: usize,
    cell: &SharpCellWordsV1,
    route: RemainderRoute,
    layer: &DriftLayer<'_>,
    at: usize,
) -> Declared<()> {
    let mode = SHARP_MODES[at];
    if layer.route() == LayerRoute::Step && route != RemainderRoute::WithoutSurrogate {
        return Err(DeclaredAllowanceRefusal::SurrogateLayer { mode });
    }
    if !layer.admits(history.basis(), position, cell, mode) {
        return Err(DriftAllowanceRefusal::ForeignLayer { mode }.into());
    }
    Ok(())
}

/// The traction and mismatch rows of the mode at `position`, after the
/// rows of the difference have accepted `allowance`; `remainder` holds
/// `[rho_d, rho]`.
fn declared_rows(
    ctx: &mut Context,
    position: usize,
    allowance: &Ratio,
    speed: &Ratio,
    remainder: [RadiusWordsV1; 2],
    words: &DeclaredModeCandidatesV1,
) -> Declared<()> {
    let mode = SHARP_MODES[position];
    let traction = represented(ctx, words.difference.traction)?;
    let height = represented(ctx, words.difference.height)?;
    let target = product(ctx, &traction, speed)?;
    let target = product(ctx, &target, &height)?;
    if !covers(ctx, &target, words.traction)? {
        return Err(DeclaredAllowanceRefusal::Traction { mode });
    }
    let drift = represented(ctx, remainder[0])?;
    let rho = represented(ctx, remainder[1])?;
    let target = add(ctx, allowance, &drift)?;
    let target = add(ctx, &target, &rho)?;
    if !covers(ctx, &target, words.mismatch)? {
        return Err(DeclaredAllowanceRefusal::Mismatch { mode });
    }
    Ok(())
}

/// Checks the declared allowance of the radius step with `packet` in the
/// sharp cell at `position` of `history`, for the declared words `declared`,
/// on the layers of the modes of `SHARP_MODES` and untrusted candidates.
/// Refusal order: the cell, the packet's parameters and waves, the
/// remainder premise's step and declared words, a checked remainder's
/// parameter and duration words, per mode the admission of a step layer
/// (`SurrogateLayer`, then `ForeignLayer`), the candidate words, the
/// duration, per mode the split level and layer words of the difference,
/// per mode the surface word, the speed rows of step layers, the reference
/// words, then per mode the rows of the difference and the traction and
/// mismatch rows, then the price and the crosswind row.
///
/// Success is conditional on the premises of the module documentation; see
/// `DeclaredAllowance` for what it grants. It does not check that the
/// packet lies in the sharp cell, joins a radius or is charged against
/// `declared`: the declared step does.
pub fn evaluate_declared_allowance(
    history: &SharpHistoryAssessment<'_>,
    position: usize,
    packet: &PiecewiseCellWordsV1,
    declared: &DeclaredLoadWordsV1,
    words: &[DeclaredLayer<'_>; 2],
    remainder: &ProjectionRemainderPremise,
    candidates: &DeclaredAllowanceCandidatesV1,
) -> Result<DeclaredAllowance, DeclaredAllowanceRefusal> {
    let Some(assessed) = history.words(position) else {
        return Err(DriftAllowanceRefusal::Cell { position }.into());
    };
    let own = same_parameters(&packet.parameters, &history.basis().premises.parameters);
    if !own {
        return Err(DriftAllowanceRefusal::Foreign.into());
    }
    if !catalogue_waves(packet) {
        return Err(DriftAllowanceRefusal::Waves.into());
    }
    if remainder.position != position || remainder.start != packet.start {
        return Err(DeclaredAllowanceRefusal::Remainder);
    }
    if !remainder.declared.same(declared) {
        return Err(DeclaredAllowanceRefusal::Declaration);
    }
    let checked = remainder.route != RemainderRoute::Assumed;
    let read = same_parameters(&remainder.parameters, &packet.parameters)
        && remainder.duration == packet.duration;
    if checked && !read {
        return Err(DeclaredAllowanceRefusal::RemainderPacket);
    }
    let route = remainder.route;
    admitted(history, position, assessed, route, &words[0].difference, 0)?;
    admitted(history, position, assessed, route, &words[1].difference, 1)?;
    validate_candidates(candidates)?;
    let mut ctx = Context::new();
    ctx.stage = ChargeStage::Combine;
    let model_point = point(&mut ctx, packet)?;
    let [one, two] = [words[0].difference.words(), words[1].difference.words()];
    let first = layer(&mut ctx, &model_point, one, SHARP_MODES[0])?;
    let second = layer(&mut ctx, &model_point, two, SHARP_MODES[1])?;
    let first_speed = speed(&mut ctx, packet, words[0].surface, SHARP_MODES[0])?;
    let second_speed = speed(&mut ctx, packet, words[1].surface, SHARP_MODES[1])?;
    let layers = [words[0].difference.route(), words[1].difference.route()];
    if layers[0] == LayerRoute::Step || layers[1] == LayerRoute::Step {
        let steps = [
            if layers[0] == LayerRoute::Step {
                Some(&first_speed)
            } else {
                None
            },
            if layers[1] == LayerRoute::Step {
                Some(&second_speed)
            } else {
                None
            },
        ];
        speed_rows(&mut ctx, history, assessed, steps)?;
    }
    let elapsed = copied(&model_point.duration);
    let split = [first.node, second.node];
    let moments = readers::moments(&mut ctx, packet, elapsed, split).map_err(refused)?;
    let [one, two] = &candidates.modes;
    let a = mode_rows(
        &mut ctx,
        &model_point,
        0,
        &first,
        &moments[0],
        &one.difference,
    )?;
    let first_remainder = [remainder.drift[0], remainder.words[0]];
    declared_rows(&mut ctx, 0, &a, &first_speed, first_remainder, one)?;
    let b = mode_rows(
        &mut ctx,
        &model_point,
        1,
        &second,
        &moments[1],
        &two.difference,
    )?;
    let second_remainder = [remainder.drift[1], remainder.words[1]];
    declared_rows(&mut ctx, 1, &b, &second_speed, second_remainder, two)?;
    let price =
        evaluate_declared_price(packet, declared).map_err(DeclaredAllowanceRefusal::Price)?;
    price_row(&mut ctx, &price, CROSSWIND, candidates.crosswind)?;
    let first_readers = readers::sealed(&mut ctx, &moments[0]).map_err(refused)?;
    let second_readers = readers::sealed(&mut ctx, &moments[1]).map_err(refused)?;
    Ok(DeclaredAllowance {
        position,
        basis: *history.basis(),
        cell: *assessed,
        start: packet.start,
        duration: packet.duration,
        parameters: packet.parameters,
        source: packet.source,
        stages: packet.stages,
        declared: declared.clone(),
        traction: [one.traction, two.traction],
        mismatch: [one.mismatch, two.mismatch],
        crosswind: candidates.crosswind,
        route: remainder.route,
        layers,
        readers: [first_readers, second_readers],
        statistics: statistics(&ctx),
    })
}
