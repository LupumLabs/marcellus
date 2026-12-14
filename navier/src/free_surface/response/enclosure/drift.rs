//! R2 readings of the drift lane: the height error root over a sharp
//! history, against the drift-free reference ([`DriftRun`]) or against a
//! declared-load reference ([`Reading::declared`]).
//!
//! Both read the history's checked horizon: the window is `[+0, T]`. The
//! closure is the laminar step at the caller's wind, in the regime the
//! ledger checks on the basis's shear and pi words at `T` (laminar.rs). The
//! kernels are not extracted, so the authority is certified computation
//! and the Lean theorem their rows instantiate is named as the meaning.
//!
//! The meaning is a route theorem of `DriftFamilyRoutes`, uniform in the
//! history's route (`SharpHistoryRoute`, Lean `RouteRows`): the radius rows
//! and their premises are the same on every route, so the ground never
//! branches on it. It is chosen by what the steps were ([`DriftSteps`]),
//! as the kernel's results record them, in one function (`grounded`).
//! Every hypothesis group of the named theorem is then a row the kernels
//! checked or a premise the reading carries. The pi words and the moment
//! words are basis rows every cell of every route checks (Lean
//! `PiSeparated`, `MomentTableRows`), so neither is a premise.

use super::{
    Closure, DriftModel, Ground, HeightErrorRoot, Medium, Premise, Premises, Reading, WindClosure,
    WindSpeed, Window, laminar,
};
use crate::free_surface::response::piecewise_flow::PiecewiseCellWordsV1;
use crate::free_surface::response::piecewise_flow::charge::DualNodeWords;
use crate::free_surface::response::piecewise_flow::charge::radius::RadiusWordsV1;
use crate::free_surface::response::piecewise_flow::charge::radius::kernel::drift::sharp::{
    DeclaredHeightRadius, DriftEntryPremise, DriftLayerWordsV1, DriftRadius, DriftRadiusRefusal,
    DriftStepAllowance, DriftStepCandidatesV1, LayerRoute, SharpHistoryAssessment,
    evaluate_drift_entry, evaluate_drift_readout, evaluate_drift_step,
};

/// The laminar step closure at `wind`, the basis's medium and the history
/// window `[+0, T]`.
fn keyed(wind: WindSpeed, history: &SharpHistoryAssessment<'_>) -> (WindClosure, Medium, Window) {
    let premises = &history.basis().premises;
    let end = history.horizon();
    let regime = laminar::regime(premises.shear, end, premises.pi.lower);
    let model = DriftModel::LaminarStep(regime);
    let window = Window::Span { start: 0, end };
    let medium = Medium::new(premises.parameters);
    (WindClosure(Closure::Drift { wind, model }), medium, window)
}

/// The closure's premises without its model's: the ground names the
/// analytic and modelling premises its theorem reads instead.
fn base(rung: WindClosure) -> Premises {
    let closure = rung.closure();
    match closure {
        Closure::Drift { model, .. } => closure.premises().without(model.premises()),
        _ => closure.premises(),
    }
}

/// What the accepted steps of a drift run were, as the kernel's results
/// record them, weakest last: the allowance of each step
/// (`DriftStepAllowance`) and, for a checked one, the layer route of the
/// words its rows read (`DriftAllowance::layers`, `layer_words`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DriftSteps {
    /// No step. Only a history of no sharp cell reads out with none.
    Empty,
    /// Every step checked its allowance on step layers of both modes, one
    /// word set per sharp cell and mode (Lean `pw (cell n)`).
    StepLayers,
    /// Every step checked its allowance, some on assumed layer words, or on
    /// step layers whose words change within a sharp cell.
    CheckedLayers,
    /// Some step assumed its allowance; `checked` when another checked one.
    Assumed { checked: bool },
}

impl DriftSteps {
    /// The run of these steps followed by a step that read `next`.
    pub const fn then(self, next: Self) -> Self {
        match (self, next) {
            (Self::Empty, next) => next,
            (prior, Self::Empty) => prior,
            (Self::Assumed { checked }, Self::Assumed { checked: also }) => Self::Assumed {
                checked: checked || also,
            },
            (Self::Assumed { .. }, _) | (_, Self::Assumed { .. }) => {
                Self::Assumed { checked: true }
            }
            (Self::StepLayers, Self::StepLayers) => Self::StepLayers,
            _ => Self::CheckedLayers,
        }
    }
}

/// The ground of a drift readout after `steps`, and the analytic and
/// modelling premises of its theorem that no row checks, on the laminar
/// step model (the only drift model with producers). The closure's other
/// premises (the denotation, the weak solution, the drag law, the
/// viscosity) and the entry premise are the readout's.
///
/// - Some step assumed its allowance: Lean `route_height_bound`, whose
///   allowance words are hypotheses ([`Premise::AssumedAllowance`]); a
///   checked step gives its words from its rows only at the layer premise
///   of its words ([`Premise::LayerWords`]): a step layer gives that
///   premise only from the step profile, which this theorem does not
///   assume.
/// - Every step checked, some on assumed layer words:
///   `family_checked_height_bound` over `portFamily_of_route`, with the
///   physical layer premise `PhysicalLayerAt` ([`Premise::LayerWords`]).
/// - Every step checked on step layers, one word set per sharp cell:
///   `route_step_checked_height_bound`. Its layer rows (`closed`), moment
///   and pi rows are checked; its only analytic or modelling premise is
///   `profile` ([`Premise::StepCoefficients`]), and neither the slices nor
///   `CellProfilePremise` is read.
/// - No step: every theorem's step and cell hypotheses are vacuous (`N = 0`,
///   and with the radius past every sharp cell `M = 0`); it reads as
///   `family_checked_height_bound` with no layer premise to state.
///
/// `CellProfilePremise` is [`Premise::StepProfile`] and the slices are
/// [`Premise::Slice`].
pub(super) const fn grounded(steps: DriftSteps) -> (Ground, Premises) {
    let family = [Premise::Slice, Premise::StepProfile];
    match steps {
        DriftSteps::Empty => (Ground::FamilyCheckedHeight, Premises::of(&family)),
        DriftSteps::StepLayers => (
            Ground::RouteStepCheckedHeight,
            Premises::of(&[Premise::StepCoefficients]),
        ),
        DriftSteps::CheckedLayers => (
            Ground::FamilyCheckedHeight,
            Premises::of(&family).with(Premise::LayerWords),
        ),
        DriftSteps::Assumed { checked } => {
            let premises = Premises::of(&family).with(Premise::AssumedAllowance);
            let premises = if checked {
                premises.with(Premise::LayerWords)
            } else {
                premises
            };
            (Ground::RouteHeight, premises)
        }
    }
}

/// The ground of a declared readout and the premises of its theorem that no
/// row checks, beside `grounded`: Lean `family_declared_height_bound`
/// over `portFamily_of_route`, with `DeclaredCells` from the declared
/// allowance rows (`declaredCells_of_words`). It reads the declared load
/// with an assumed projection remainder, the theorem whose rows every
/// remainder route of the declared allowance gives; a remainder checked on
/// the exact price is then a premise that holds. The declared time defect
/// (`family_defect_height_bound`, `route_step_defect_height_bound`) needs
/// every step on the route `WithoutSurrogate`, which the readout does not
/// record.
pub(super) const fn declared_grounds() -> (Ground, Premises) {
    (
        Ground::FamilyDeclaredHeight,
        Premises::of(&[
            Premise::Slice,
            Premise::StepProfile,
            Premise::DeclaredLayer,
            Premise::ProjectionRemainder,
        ]),
    )
}

/// A drift radius from its entry to its readout, recording what the
/// kernel's result does not: whether the start is exact, and what each
/// accepted step read ([`DriftSteps`]); the readout takes its ground from
/// that record alone (`grounded`).
#[derive(Clone, Debug)]
pub struct DriftRun<'b> {
    radius: DriftRadius<'b>,
    wind: WindSpeed,
    entry: Premise,
    steps: DriftSteps,
    /// The sharp cell and the step-layer words the last step read, when it
    /// read step layers on both modes.
    layers: Option<(usize, [DriftLayerWordsV1; 2])>,
}

impl<'b> DriftRun<'b> {
    /// `evaluate_drift_entry` under the drift layer at `wind`.
    pub fn enter(
        wind: WindSpeed,
        history: &SharpHistoryAssessment<'b>,
        premise: &DriftEntryPremise,
        radius: RadiusWordsV1,
    ) -> Result<Self, DriftRadiusRefusal> {
        let radius = evaluate_drift_entry(history, premise, radius)?;
        let entry = if premise.discrepancy().significand == 0 {
            Premise::ExactStart
        } else {
            Premise::HistoryEntry
        };
        Ok(Self {
            radius,
            wind,
            entry,
            steps: DriftSteps::Empty,
            layers: None,
        })
    }

    /// `evaluate_drift_step` from the run's radius; a refusal leaves the run
    /// unchanged.
    pub fn step(
        &mut self,
        packet: &PiecewiseCellWordsV1,
        dual: &DualNodeWords,
        allowance: DriftStepAllowance<'_>,
        candidates: &DriftStepCandidatesV1,
    ) -> Result<(), DriftRadiusRefusal> {
        self.radius = evaluate_drift_step(&self.radius, packet, dual, allowance, candidates)?;
        let seen = match allowance {
            DriftStepAllowance::Assumed(_) => {
                self.layers = None;
                DriftSteps::Assumed { checked: false }
            }
            DriftStepAllowance::Checked(checked) => {
                let read = (checked.position(), *checked.layer_words());
                let same = match self.layers {
                    Some((cell, words)) if cell == read.0 => words == read.1,
                    _ => true,
                };
                if checked.layers() == [LayerRoute::Step; 2] {
                    self.layers = Some(read);
                    if same {
                        DriftSteps::StepLayers
                    } else {
                        DriftSteps::CheckedLayers
                    }
                } else {
                    self.layers = None;
                    DriftSteps::CheckedLayers
                }
            }
        };
        self.steps = self.steps.then(seen);
        Ok(())
    }

    pub const fn radius(&self) -> &DriftRadius<'b> {
        &self.radius
    }

    /// What the accepted steps read.
    pub const fn steps(&self) -> DriftSteps {
        self.steps
    }

    /// `evaluate_drift_readout` of the run's radius: the height error root
    /// on `[+0, T]`, grounded by `grounded` on the run's steps.
    pub fn readout(
        &self,
        height: RadiusWordsV1,
    ) -> Result<Reading<HeightErrorRoot, WindClosure>, DriftRadiusRefusal> {
        let read = evaluate_drift_readout(&self.radius, height)?;
        let (rung, medium, window) = keyed(self.wind, read.history());
        let (ground, premises) = grounded(self.steps);
        let premises = base(rung).union(premises).with(self.entry);
        Ok(Reading::bounded(
            rung,
            medium,
            window,
            read.words(),
            ground,
            premises,
        ))
    }
}

impl Reading<HeightErrorRoot, WindClosure> {
    /// The declared readout `height` under the drift layer at `wind`,
    /// grounded by `declared_grounds`. Every declared step checked its
    /// allowance on the caller's declared layers (difference-layer and
    /// surface words) and a projection remainder.
    pub fn declared(wind: WindSpeed, height: &DeclaredHeightRadius<'_>) -> Self {
        let (rung, medium, window) = keyed(wind, height.history());
        let (ground, premises) = declared_grounds();
        let premises = base(rung).union(premises).with(Premise::HistoryEntry);
        Self::bounded(rung, medium, window, height.words(), ground, premises)
    }
}
