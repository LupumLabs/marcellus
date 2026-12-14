//! Drift allowance of one radius step on exact words: the rows of Lean
//! `AllowanceRows` (`DriftAllowanceRows`) per along-wind mode at the scaled
//! model point of the packet, on the exact reader moments of its decoded
//! reference (readers.rs) and the layer words of each mode, checked against
//! the step profile or assumed (`DriftLayer`), then the joint word the step
//! adds (Lean `hBa`).
//!
//! The model point of mode `n` (Lean `point c hc`, `frequency m`) has depth
//! `h_m = k0 h`, density `rho_m = rho / k0`, viscosity `mu_m = k0 mu`,
//! `waveSquare = |n|^2` and `|windWave| = n_x = 1` (sharp.rs asserts `n_x = 1`
//! for `SHARP_MODES`). The layer words are physical, the hypotheses of Lean
//! `layerAt_model`, and enter as Lean `modelWords k0`: `k0^2` on weight,
//! carry, cross, speed and far speed, `k0` on mass and surface, none on
//! shear, far shear and lift. With `omega = rho_m / (|n|^2 h_m)`,
//! `m = rho_m h_m`, the moments `M` of readers.rs, the model words and the
//! root words `r`, the rows are, per mode in refusal order, each with the
//! field of `AllowanceRows` it gives:
//!
//! ```text
//! duration  D <= r_D^2                                        durationRow
//! scale     |n|^2 h_m <= rho_m r_S^2                          scaleRow
//! traction  mu_m^2 |n|^2 <= 4 r_T^4                           tractionRow
//! slope     M_a <= r_a^2                                      slopeRow
//! value     M_z <= r_z^2                                      valueRow
//! slopes    M_S <= r_s^2                                      slopesRow
//! height    M_eta <= r_eta^2                                  heightRow
//! lead      omega^2 W M_a + 2 omega m X r_a r_z + m^2 V M_z <= r_L^2
//!                                                             leadRow
//! speed     g1 M_t + g1f M_N <= r_P^2                         speedRow
//! shear     g3 M_t + g3f M_N <= 2 r_R^2                       shearRow
//! total     r_T s r_eta + r_S r_D (r_L + omega (r_P + h_m r_R)
//!             + m (mass r_s) + (rho_m / |n|^2) (C r_eta)) <= a   total
//! ```
//!
//! and, over both modes, `a_0^2 + a_2^2 <= 2 B^2` with `B >= 0`, so
//! `sqrt(sum_m a_m^2) / sqrt 2 <= B` (Lean `quadrature_of_row`) with the
//! crosswind mode's allowance zero (Lean `driftAllowance_crosswind`); no
//! word is taken for it. The moments enter the rows as exact rationals; only
//! their roots are words. Every acceptance is a polynomial inequality on
//! exact words, and a zero target admits only the zero word.
//!
//! Lean. In `sharp_radius_height_bound` (`DriftRadiusMeaning`), on radius
//! cell `n` and along-wind mode `m`, the rows are `allowances` at `D n` and
//! `lw n m = modelWords k0 w`, `w` the physical layer words; the moments
//! satisfy `below` (`ReadersBelow` at equality, readers.rs); `layer` is,
//! through `layerAt_model`, the premise of `DriftLayerWordsV1` for an
//! assumed layer, and for a step layer `physicalLayerAt_step_full` on its
//! checked rows (layer.rs) under the modelling premise `profile` of
//! `sharp_checked_height_bound_step`; `crosswind` holds at `a n 1 = 0`; and
//! the joint row is `quadrature`.
use super::history::same_words;
use super::radius::{same_parameters, same_state, statistics};
use super::setting::copied;
use super::{
    DriftLayer, LayerRoute, SHARP_MODES, SharpBasisV1, SharpCellWordsV1, SharpHistoryAssessment,
};
use crate::free_surface::response::MODES;
use crate::free_surface::response::piecewise_flow::charge::arithmetic::Context;
use crate::free_surface::response::piecewise_flow::charge::radius::kernel::duration;
use crate::free_surface::response::piecewise_flow::charge::radius::kernel::port::PortRefusal;
use crate::free_surface::response::piecewise_flow::charge::radius::kernel::port::allowance::catalogue_waves;
use crate::free_surface::response::piecewise_flow::charge::radius::{
    RadiusRefusal, RadiusStatistics, RadiusWordsV1, validate,
};
use crate::free_surface::response::piecewise_flow::charge::{
    ChargeRefusal, ChargeStage, ExactChargeRatio,
};
use crate::free_surface::response::piecewise_flow::{PiecewiseCellWordsV1, PiecewiseModeWords};

mod declared;
mod readers;
mod rows;
mod words;

pub use declared::{
    DeclaredAllowance, DeclaredAllowanceCandidatesV1, DeclaredAllowanceRefusal, DeclaredLayer,
    DeclaredModeCandidatesV1, ProjectionRemainderPremise, RemainderRoute,
    evaluate_declared_allowance,
};
pub(super) use readers::level_node;
use readers::{Moments, refused};
use rows::{joint_row, layer, mode_rows, point};
pub use words::{
    DriftAllowanceCandidatesV1, DriftLayerWord, DriftLayerWordsV1, DriftModeAllowanceV1,
};

/// The exact reader moments of one along-wind mode over a packet's cell,
/// Lean `ReaderMoments` with `ReadersBelow` at equality: each is
/// `int_a^(a+D) ||reader (form c hc m a t)||^2 dt`, the integrals of
/// readers.rs.
#[derive(Clone, Debug)]
pub struct DriftReaderMoments {
    slope: ExactChargeRatio,
    value: ExactChargeRatio,
    upper: ExactChargeRatio,
    curvature: ExactChargeRatio,
    slopes: ExactChargeRatio,
    height: ExactChargeRatio,
}

impl DriftReaderMoments {
    /// `M_a`, of `topSlope`, in m^2/s.
    pub const fn slope(&self) -> &ExactChargeRatio {
        &self.slope
    }
    /// `M_z`, of `topValue`, in m^2/s.
    pub const fn value(&self) -> &ExactChargeRatio {
        &self.value
    }
    /// `M_t`, of `upperCurvature s0`, in m^2/s.
    pub const fn upper(&self) -> &ExactChargeRatio {
        &self.upper
    }
    /// `M_N`, of `curvature`, in m^2/s.
    pub const fn curvature(&self) -> &ExactChargeRatio {
        &self.curvature
    }
    /// `M_S`, of `formSlopes`, in m^2/s.
    pub const fn slopes(&self) -> &ExactChargeRatio {
        &self.slopes
    }
    /// `M_eta`, of `formPhysicalHeight`, in m^2 s.
    pub const fn height(&self) -> &ExactChargeRatio {
        &self.height
    }
}

/// Upper bound `B` of `sqrt(sum_m a_m^2) / sqrt 2` for the radius step that
/// starts at the time word `start()` in the sharp cell at `position()`, with
/// `a_m >=` Lean `driftAllowance` of mode `m` on the decoded reference of the
/// packet it was computed from. Only `evaluate_drift_allowance` constructs
/// it; the step admits it only for that packet, word for word, and that
/// cell of a history under that basis:
///
/// ```compile_fail,E0451
/// use navier::free_surface::response::piecewise_flow::charge::radius::kernel::drift::sharp::DriftAllowance;
/// fn forged(other: &DriftAllowance) -> DriftAllowance {
///     DriftAllowance { position: 0, ..other.clone() }
/// }
/// ```
///
/// Conditional, per mode, on the premise its layer leaves (`layers()`): for
/// `LayerRoute::Assumed` the layer premise of `DriftLayerWordsV1` on that
/// sharp cell; for `LayerRoute::Step` only the modelling premise that the
/// drift coefficients are those of the step profile, its words having been
/// checked on the closed-form rows of that cell and mode (`StepLayer`). And
/// on the packet's interval lying in the cell, which the step checks: then
/// Lean `allowed_of_rows` gives `allowed`, and the joint row through
/// `quadrature_of_row` the step's `hBa`. It grants no modelling premise, no
/// denotation of the drift coefficients, no radius step on its own, and
/// nothing for another packet or cell.
#[derive(Clone, Debug)]
pub struct DriftAllowance {
    position: usize,
    /// The basis the layers and rows were checked under.
    basis: SharpBasisV1,
    cell: SharpCellWordsV1,
    start: u64,
    duration: u64,
    parameters: [u64; 6],
    source: [PiecewiseModeWords; MODES],
    stages: [[PiecewiseModeWords; MODES]; 2],
    modes: [RadiusWordsV1; 2],
    joint: RadiusWordsV1,
    layers: [LayerRoute; 2],
    /// The layer words the rows read, per mode of `SHARP_MODES`.
    layer_words: [DriftLayerWordsV1; 2],
    readers: [DriftReaderMoments; 2],
    statistics: RadiusStatistics,
}

impl DriftAllowance {
    /// The checked joint word `B`.
    pub const fn words(&self) -> RadiusWordsV1 {
        self.joint
    }

    /// The checked allowance words `a` of the modes of `SHARP_MODES`.
    pub const fn modes(&self) -> [RadiusWordsV1; 2] {
        self.modes
    }

    /// Position of the sharp cell in its history.
    pub const fn position(&self) -> usize {
        self.position
    }

    /// The packet's start word.
    pub const fn start(&self) -> u64 {
        self.start
    }

    /// How the layer words of each mode of `SHARP_MODES` hold: checked
    /// against the step profile, or the caller's premise.
    pub const fn layers(&self) -> [LayerRoute; 2] {
        self.layers
    }

    /// The layer words the rows read, per mode of `SHARP_MODES`: the words
    /// of the layers `layers()` names, word for word.
    pub const fn layer_words(&self) -> &[DriftLayerWordsV1; 2] {
        &self.layer_words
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
    /// layer serves only the basis and cell it was checked on.
    pub(super) fn names(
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
    pub(super) fn reads(&self, packet: &PiecewiseCellWordsV1) -> bool {
        let mut same = self.duration == packet.duration
            && same_parameters(&self.parameters, &packet.parameters)
            && same_state(&self.source, &packet.source);
        let mut stage = 0;
        while stage < 2 {
            if !same_state(&self.stages[stage], &packet.stages[stage]) {
                same = false;
            }
            stage += 1;
        }
        same
    }
}

/// One refusal per failing check. `mode` is a catalogue index of
/// `SHARP_MODES`.
#[derive(Clone, Copy, Debug)]
pub enum DriftAllowanceRefusal {
    /// The history has no sharp cell at this position.
    Cell {
        position: usize,
    },
    /// The packet's parameters are not the basis parameters, word for word.
    Foreign,
    /// The packet's integer waves are not the catalogue waves, so its modes
    /// are not those of `SHARP_MODES` and the crosswind mode.
    Waves,
    /// A step layer was checked under another basis, for another sharp cell
    /// or for another mode.
    ForeignLayer {
        mode: usize,
    },
    /// The split level is not a node of the depth mesh.
    Level {
        mode: usize,
    },
    /// A layer word is nonfinite or negative (`-0` included).
    Layer {
        mode: usize,
        word: DriftLayerWord,
    },
    /// The reader moments refused: a reference word is nonfinite or beyond
    /// the admitted bits, or an intermediate exceeds its register.
    Reference(ChargeRefusal),
    Duration {
        mode: usize,
    },
    Scale {
        mode: usize,
    },
    Traction {
        mode: usize,
    },
    Slope {
        mode: usize,
    },
    Value {
        mode: usize,
    },
    Slopes {
        mode: usize,
    },
    Height {
        mode: usize,
    },
    Lead {
        mode: usize,
    },
    Speed {
        mode: usize,
    },
    Shear {
        mode: usize,
    },
    Total {
        mode: usize,
    },
    /// `a_0^2 + a_2^2 > 2 B^2`.
    Joint,
    /// A candidate word is noncanonical or out of range, a nonzero word
    /// bounds an exact zero, the duration word is not positive, or an exact
    /// intermediate exceeds its register.
    Radius(RadiusRefusal),
}

impl From<RadiusRefusal> for DriftAllowanceRefusal {
    fn from(value: RadiusRefusal) -> Self {
        Self::Radius(value)
    }
}

impl From<ChargeRefusal> for DriftAllowanceRefusal {
    fn from(value: ChargeRefusal) -> Self {
        Self::Radius(RadiusRefusal::Arithmetic(value))
    }
}

/// The port decoders refuse only nonfinite or nonpositive words, which the
/// parameters (equal to the basis's) and the layer words (decoded with their
/// own refusal) cannot be here.
impl From<PortRefusal> for DriftAllowanceRefusal {
    fn from(value: PortRefusal) -> Self {
        match value {
            PortRefusal::Radius(refusal) => Self::Radius(refusal),
            _ => ChargeRefusal::ArithmeticInvariant(ChargeStage::Combine).into(),
        }
    }
}

impl std::fmt::Display for DriftAllowanceRefusal {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "drift allowance refusal: {self:?}")
    }
}

impl std::error::Error for DriftAllowanceRefusal {}

type Allowed<T> = Result<T, DriftAllowanceRefusal>;

fn mode_words(words: &DriftModeAllowanceV1) -> [RadiusWordsV1; 11] {
    [
        words.duration,
        words.scale,
        words.traction,
        words.slope,
        words.value,
        words.slopes,
        words.height,
        words.lead,
        words.speed,
        words.shear,
        words.allowance,
    ]
}

fn validate_mode(words: &DriftModeAllowanceV1) -> Allowed<()> {
    let all = mode_words(words);
    let mut i = 0;
    while i < all.len() {
        validate(all[i])?;
        i += 1;
    }
    Ok(())
}

fn validate_candidates(candidates: &DriftAllowanceCandidatesV1) -> Allowed<()> {
    validate_mode(&candidates.modes[0])?;
    validate_mode(&candidates.modes[1])?;
    Ok(validate(candidates.joint)?)
}

/// The split nodes of both modes, refused as `Level`.
fn nodes(levels: [u64; 2]) -> Allowed<[usize; 2]> {
    let Some(first) = level_node(levels[0]) else {
        return Err(DriftAllowanceRefusal::Level {
            mode: SHARP_MODES[0],
        });
    };
    let Some(second) = level_node(levels[1]) else {
        return Err(DriftAllowanceRefusal::Level {
            mode: SHARP_MODES[1],
        });
    };
    Ok([first, second])
}

fn sealed(ctx: &mut Context, moments: &[Moments; 2]) -> Allowed<[DriftReaderMoments; 2]> {
    let first = readers::sealed(ctx, &moments[0]).map_err(refused)?;
    let second = readers::sealed(ctx, &moments[1]).map_err(refused)?;
    Ok([first, second])
}

/// The exact reader moments of the modes of `SHARP_MODES` over the packet's
/// cell, `M_t` above the split level `levels[i]` of mode `SHARP_MODES[i]`, as
/// `evaluate_drift_allowance` computes them. Refusal order: waves, levels,
/// duration, reference words. For proposers; it grants no allowance.
pub fn evaluate_drift_readers(
    packet: &PiecewiseCellWordsV1,
    levels: [u64; 2],
) -> Result<[DriftReaderMoments; 2], DriftAllowanceRefusal> {
    if !catalogue_waves(packet) {
        return Err(DriftAllowanceRefusal::Waves);
    }
    let split = nodes(levels)?;
    let mut ctx = Context::new();
    ctx.stage = ChargeStage::Combine;
    let elapsed = duration(&mut ctx, packet.duration)?;
    let moments = readers::moments(&mut ctx, packet, elapsed, split).map_err(refused)?;
    sealed(&mut ctx, &moments)
}

/// Checks the allowance of the radius step with `packet` in the sharp cell at
/// `position` of `history`, on the layers of the modes of `SHARP_MODES` and
/// untrusted candidates. Refusal order: the cell, the packet's parameters
/// and waves, per mode the binding of a step layer (`ForeignLayer`), the
/// candidate words, the duration, per mode the split level and the layer
/// words, the reference words, then per mode the rows of the module
/// documentation and the joint row.
///
/// Success is conditional, per mode, on the premise its layer leaves
/// (`LayerRoute`); see `DriftAllowance` for what it grants. It does not
/// check that the packet lies in the sharp cell or joins a radius: the step
/// does.
pub fn evaluate_drift_allowance(
    history: &SharpHistoryAssessment<'_>,
    position: usize,
    packet: &PiecewiseCellWordsV1,
    layers: &[DriftLayer<'_>; 2],
    candidates: &DriftAllowanceCandidatesV1,
) -> Result<DriftAllowance, DriftAllowanceRefusal> {
    let Some(assessed) = history.words(position) else {
        return Err(DriftAllowanceRefusal::Cell { position });
    };
    let own = same_parameters(&packet.parameters, &history.basis().premises.parameters);
    if !own {
        return Err(DriftAllowanceRefusal::Foreign);
    }
    if !catalogue_waves(packet) {
        return Err(DriftAllowanceRefusal::Waves);
    }
    let basis = history.basis();
    let mut at = 0;
    while at < 2 {
        let mode = SHARP_MODES[at];
        if !layers[at].admits(basis, position, assessed, mode) {
            return Err(DriftAllowanceRefusal::ForeignLayer { mode });
        }
        at += 1;
    }
    validate_candidates(candidates)?;
    let mut ctx = Context::new();
    ctx.stage = ChargeStage::Combine;
    let model_point = point(&mut ctx, packet)?;
    let first = layer(&mut ctx, &model_point, layers[0].words(), SHARP_MODES[0])?;
    let second = layer(&mut ctx, &model_point, layers[1].words(), SHARP_MODES[1])?;
    let elapsed = copied(&model_point.duration);
    let split = [first.node, second.node];
    let moments = readers::moments(&mut ctx, packet, elapsed, split).map_err(refused)?;
    let a = mode_rows(
        &mut ctx,
        &model_point,
        0,
        &first,
        &moments[0],
        &candidates.modes[0],
    )?;
    let b = mode_rows(
        &mut ctx,
        &model_point,
        1,
        &second,
        &moments[1],
        &candidates.modes[1],
    )?;
    joint_row(&mut ctx, [&a, &b], candidates.joint)?;
    let readers = sealed(&mut ctx, &moments)?;
    Ok(DriftAllowance {
        position,
        basis: *history.basis(),
        cell: *assessed,
        start: packet.start,
        duration: packet.duration,
        parameters: packet.parameters,
        source: packet.source,
        stages: packet.stages,
        modes: [candidates.modes[0].allowance, candidates.modes[1].allowance],
        joint: candidates.joint,
        layers: [layers[0].route(), layers[1].route()],
        layer_words: [*layers[0].words(), *layers[1].words()],
        readers,
        statistics: statistics(&ctx),
    })
}
