//! The physical layer words of the laminar step on the no-slip slab, checked
//! on the closed-form rows `LayerClosedRows`
//! (`DriftStepLayer`) of one along-wind mode `n` on one sharp cell of a
//! history. The rows read the basis words and the cell's `t1` and `sigma` at
//! the physical point, as Lean states them: depth `h`, `nu = mu / rho`,
//! `q^2 = k0^2 |n|^2` (Lean `waveSq`), `D = nu t1`, and the port majorants
//! `Jp`, `Cp` of ports.rs (Lean `jetMajorant`, `liftMajorant`); `k0` enters
//! only through `q^2` and `Cp`, and the allowance applies `modelWords k0`.
//! In refusal order, with `X = S^2 D^2 / h^2`, `Y = S^2 D^2 / h^4`,
//! `j = Jp ih / (q^2 h)` and the root words `r, s2, ih, rw`:
//!
//! ```text
//! half      1 <= 2 r^2                                   halfRow
//! two       2 <= s2^2                                    twoRow
//! inverse   1 <= ih^2 h                                  inverseRow
//! root      weight <= rw^2                               weightRootRow
//! weight    4 S^2 D sigma^2 psi r / h <= weight          weightRow
//! speed     4 X / pi_lo <= speed + X                     speedRow
//! shear     3 Y <= shear + 8 Y / pi_hi                   shearRow
//! speedFar  Empty: s0 = 0                                speedFarRow, first
//!           Whole: 4 X / pi_lo <= speedFar + X           second
//!           Far:   s0 < 1, S^2 D^2 c <= speedFar pi_lo x2^2 h^2   third
//! shearFar  Empty: s0 = 0                                shearFarRow, first
//!           Whole: 3 Y <= shearFar + 8 Y / pi_hi         second
//!           Far:   s0 < 1, 4 S^2 D^2 c <= shearFar pi_lo h^4      third
//! mass      16 s2 psi S D sigma ih / (15 h) <= mass      massRow
//! surface   2 S sigma^2 psi <= surface                   surfaceRow
//! carry     (2 S D / h + j)^2 <= carry                   carryRow
//! cross     (2 + 4 / pi_lo) X + rw j <= cross            crossRow
//! lift      Cp ih <= lift                                liftRow
//! ```
//!
//! with `x2 = (h (1 - s0))^2 / (4 D)` (Lean `farDepth`) and
//! `c = 1 / (1 + z + z^2 / 2 + z^3 / 6)` at `z = 2 x2` (Lean `cubicDecay`).
//! The speed, shear and whole far rows are Lean's with `4 / pi_lo - 1` and
//! `3 - 8 / pi_hi` moved across, equivalent on positive pi words. The
//! proposer claims one disjunct of each far row (`FarBranch`); only that one
//! is checked. The level is a node of the depth mesh, so `levelRow` holds;
//! the words and roots are `+0` or positive, so the signs of the root rows
//! hold, and `0 < r` follows from `1 <= 2 r^2`. Every acceptance is a
//! polynomial inequality on exact quotients of the words.
//!
//! Lean. With `SharpBasisRows` and `PiSeparated` (the basis rows of
//! setting.rs) and `StepTime` (the cell's window and root rows, `0 < t <=
//! t1`, the depth and viscosity alignment), `physicalLayerAt_step_full`
//! gives `PhysicalLayerAt` of the step profile at these words: a checked
//! layer is the hypothesis `closed` of `sharp_checked_height_bound_step` at
//! its cell and mode, and on any route of `RouteRows` of
//! `route_step_checked_height_bound` and `route_step_defect_height_bound`
//! (`DriftFamilyRoutes`). The slab excesses of the weight, shear and far shear
//! words are absorbed by the gap between the pi words and `pi`, which only
//! `PiSeparated` provides.
use super::history::same_words;
use super::setting::{self, positive};
use super::{
    DriftLayerWord, DriftLayerWordsV1, SHARP_MODES, SharpBasisV1, SharpCellWordsV1,
    SharpHistoryAssessment, SharpRefusal, SharpWord,
};
use crate::free_surface::response::piecewise_flow::charge::arithmetic::Context;
use crate::free_surface::response::piecewise_flow::charge::radius::kernel::port::PortRefusal;
use crate::free_surface::response::piecewise_flow::charge::radius::{
    RadiusRefusal, RadiusStatistics,
};
use crate::free_surface::response::piecewise_flow::charge::{ChargeRefusal, ChargeStage};

mod rows;
mod words;

pub use words::{FarBranch, StepLayerCandidatesV1, StepRoot};
pub(super) use words::{Fault, physical};

/// How the layer words an allowance read hold.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LayerRoute {
    /// The caller's premise, unchecked: the words bound the drift layer of
    /// whatever profile the caller asserts.
    Assumed,
    /// Checked against the closed forms of the laminar step profile on the
    /// allowance's sharp cell and mode (`StepLayer`); what remains is the
    /// modelling premise that the drift coefficients are the step's.
    Step,
}

/// Lean `LayerClosedRows b (w c) (frequency m) r pw` on the words `words()`
/// and the roots of `candidates()`, `b` the basis, `c` the sharp cell at
/// `position()` and `m` the catalogue mode `mode()`. Only
/// `evaluate_step_layer` constructs it; an allowance admits it only for
/// that basis, cell and mode, word for word:
///
/// ```compile_fail,E0451
/// use navier::free_surface::response::piecewise_flow::charge::radius::kernel::drift::sharp::StepLayer;
/// fn forged<'b>(other: &StepLayer<'b>) -> StepLayer<'b> {
///     StepLayer { mode: 2, ..*other }
/// }
/// ```
///
/// It grants the rows of the module documentation only. It does NOT grant
/// that the drift coefficients are those of the step profile (the modelling
/// premise `profile` of `sharp_checked_height_bound_step`), `StepTime`
/// (the cell's rows and the alignment of the history), the layer premise of
/// any other profile, the declared route's difference words, or anything
/// for another basis, cell, mode or level. The rows hold on a cell of any
/// route, and the Lean step theorems of every route read them.
#[derive(Clone, Copy, Debug)]
pub struct StepLayer<'b> {
    basis: &'b SharpBasisV1,
    position: usize,
    cell: SharpCellWordsV1,
    mode: usize,
    words: DriftLayerWordsV1,
    candidates: StepLayerCandidatesV1,
    statistics: RadiusStatistics,
}

impl<'b> StepLayer<'b> {
    /// The basis the rows read.
    pub const fn basis(&self) -> &'b SharpBasisV1 {
        self.basis
    }

    /// Position of the sharp cell in its history.
    pub const fn position(&self) -> usize {
        self.position
    }

    /// The words of the sharp cell the rows read.
    pub const fn cell(&self) -> &SharpCellWordsV1 {
        &self.cell
    }

    /// The catalogue index of the mode, one of `SHARP_MODES`.
    pub const fn mode(&self) -> usize {
        self.mode
    }

    /// The checked layer words.
    pub const fn words(&self) -> &DriftLayerWordsV1 {
        &self.words
    }

    /// The checked root words and the branches they were checked on.
    pub const fn candidates(&self) -> &StepLayerCandidatesV1 {
        &self.candidates
    }

    pub const fn statistics(&self) -> RadiusStatistics {
        self.statistics
    }

    /// Whether it was checked under `basis` (word for word) for the sharp
    /// cell at `position` with the words `cell` and the catalogue mode
    /// `mode`.
    fn binds(
        &self,
        basis: &SharpBasisV1,
        position: usize,
        cell: &SharpCellWordsV1,
        mode: usize,
    ) -> bool {
        self.position == position
            && self.mode == mode
            && self.cell == *cell
            && same_words(self.basis, basis)
    }
}

/// The layer words of one along-wind mode as an allowance reads them.
#[derive(Clone, Copy, Debug)]
pub enum DriftLayer<'a> {
    /// Checked against the step profile; admitted only on its cell and mode.
    Step(&'a StepLayer<'a>),
    /// The caller's premise (`DriftLayerWordsV1`), unchecked: the route of
    /// any profile other than the laminar step.
    Assumed(DriftLayerWordsV1),
}

impl DriftLayer<'_> {
    pub const fn words(&self) -> &DriftLayerWordsV1 {
        match self {
            Self::Step(step) => &step.words,
            Self::Assumed(words) => words,
        }
    }

    pub const fn route(&self) -> LayerRoute {
        match self {
            Self::Step(_) => LayerRoute::Step,
            Self::Assumed(_) => LayerRoute::Assumed,
        }
    }

    /// Whether an allowance on the sharp cell at `position` with the words
    /// `cell`, under `basis`, may read it for the catalogue mode `mode`: an
    /// assumed layer anywhere, a step layer only where it was checked.
    pub(super) fn admits(
        &self,
        basis: &SharpBasisV1,
        position: usize,
        cell: &SharpCellWordsV1,
        mode: usize,
    ) -> bool {
        match self {
            Self::Step(step) => step.binds(basis, position, cell, mode),
            Self::Assumed(_) => true,
        }
    }
}

/// One refusal per failing check. `mode` is a catalogue index, `word` the
/// layer word whose row fails.
#[derive(Clone, Copy, Debug)]
pub enum StepLayerRefusal {
    /// The history has no sharp cell at this position.
    Cell { position: usize },
    /// The mode is not one of `SHARP_MODES`: the crosswind mode has no
    /// layer words.
    Mode { mode: usize },
    /// The split level is not a node of the depth mesh.
    Level { mode: usize },
    /// A layer word is nonfinite or negative (`-0` included).
    Word { mode: usize, word: DriftLayerWord },
    /// A root word is nonfinite or negative (`-0` included).
    RootWord { mode: usize, root: StepRoot },
    /// Lean `halfRow`, `twoRow`, `inverseRow` or `weightRootRow`: the
    /// root's square is below its target.
    Root { mode: usize, root: StepRoot },
    /// The word is below its closed form: Lean `weightRow`, `speedRow`,
    /// `shearRow`, `massRow`, `surfaceRow`, `carryRow`, `crossRow`,
    /// `liftRow`, or the claimed branch of `speedFarRow`, `shearFarRow`.
    Closed { mode: usize, word: DriftLayerWord },
    /// The side condition of the far word's claimed branch fails: `Empty`
    /// at `s0 != 0`, `Far` at `s0 = 1`.
    Branch {
        mode: usize,
        word: DriftLayerWord,
        branch: FarBranch,
    },
    /// An exact intermediate exceeds its register.
    Arithmetic(RadiusRefusal),
}

impl From<RadiusRefusal> for StepLayerRefusal {
    fn from(value: RadiusRefusal) -> Self {
        Self::Arithmetic(value)
    }
}

impl From<ChargeRefusal> for StepLayerRefusal {
    fn from(value: ChargeRefusal) -> Self {
        Self::Arithmetic(RadiusRefusal::Arithmetic(value))
    }
}

/// The port decoders refuse only nonfinite or nonpositive words, which no
/// word decoded here through them can be.
impl From<PortRefusal> for StepLayerRefusal {
    fn from(value: PortRefusal) -> Self {
        match value {
            PortRefusal::Radius(refusal) => Self::Arithmetic(refusal),
            _ => invariant(),
        }
    }
}

impl std::fmt::Display for StepLayerRefusal {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "step layer refusal: {self:?}")
    }
}

impl std::error::Error for StepLayerRefusal {}

type Layered<T> = Result<T, StepLayerRefusal>;

fn invariant() -> StepLayerRefusal {
    ChargeRefusal::ArithmeticInvariant(ChargeStage::Combine).into()
}

/// A refusal of the shared basis and cell decoders. The history's basis
/// and cell words passed them when its cells were checked, so only an
/// arithmetic refusal can occur.
fn sharp(refusal: SharpRefusal) -> StepLayerRefusal {
    match refusal {
        SharpRefusal::Arithmetic(inner) => StepLayerRefusal::Arithmetic(inner),
        _ => invariant(),
    }
}

/// The position of `mode` in `SHARP_MODES`.
fn along(mode: usize) -> Option<usize> {
    if mode == SHARP_MODES[0] {
        return Some(0);
    }
    if mode == SHARP_MODES[1] {
        return Some(1);
    }
    None
}

/// Checks the layer words `words` of the catalogue mode `mode` on the sharp
/// cell at `position` of `history` against the closed forms of the step
/// profile, on the untrusted root words and branch claims `candidates`.
/// Refusal order: the cell, the mode, the split level, the layer words in
/// field order, the root words, then the rows of the module documentation.
///
/// Success grants the rows on exact words and rests on no premise; see
/// `StepLayer` for what it does not grant.
pub fn evaluate_step_layer<'b>(
    history: &SharpHistoryAssessment<'b>,
    position: usize,
    mode: usize,
    words: &DriftLayerWordsV1,
    candidates: &StepLayerCandidatesV1,
) -> Result<StepLayer<'b>, StepLayerRefusal> {
    let Some(cell) = history.words(position) else {
        return Err(StepLayerRefusal::Cell { position });
    };
    let Some(index) = along(mode) else {
        return Err(StepLayerRefusal::Mode { mode });
    };
    let mut ctx = Context::new();
    ctx.stage = ChargeStage::Combine;
    let physical = physical(&mut ctx, words).map_err(|fault| match fault {
        Fault::Level => StepLayerRefusal::Level { mode },
        Fault::Word(word) => StepLayerRefusal::Word { mode, word },
        Fault::Arithmetic(inner) => StepLayerRefusal::Arithmetic(inner),
    })?;
    let roots = words::roots(&mut ctx, candidates, mode)?;
    let setting = setting::setting(&mut ctx, history.basis()).map_err(sharp)?;
    let end = SharpRefusal::Word {
        cell: cell.index,
        word: SharpWord::End,
    };
    let root = SharpRefusal::Word {
        cell: cell.index,
        word: SharpWord::Root,
    };
    let rows_cell = rows::Cell {
        end: positive(&mut ctx, cell.end, end).map_err(sharp)?,
        root: positive(&mut ctx, cell.root, root).map_err(sharp)?,
        waves: &setting.modes[index],
        mode,
    };
    rows::root_rows(&mut ctx, &setting.depth, &physical.weight, &roots, mode)?;
    rows::closed_rows(
        &mut ctx, &setting, &rows_cell, &physical, &roots, candidates,
    )?;
    Ok(StepLayer {
        basis: history.basis(),
        position,
        cell: *cell,
        mode,
        words: *words,
        candidates: *candidates,
        statistics: RadiusStatistics {
            maximum_intermediate_bits: ctx.stats.maximum_intermediate_bits,
            arithmetic_operations: ctx.stats.arithmetic_operations,
            limb_work: ctx.stats.limb_work,
        },
    })
}
