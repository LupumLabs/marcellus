//! Outward checker for one time cell of the sharp growth certificate of the
//! poloidal-height block over the step drift layer, with the rows of
//! Lean `DriftSharpPort.SharpRows`: interpolation element constant
//! `Delta^2 / 6` and the paired shear bound `a sqrt(C) / 2` of `shear_form_le`.
//!
//! `nu = mu / rho`, `alpha = k0` (both along-wind
//! modes have `n_x = 1`), `q^2 = k0^2 |n|^2`, `R = rho g + gamma q^2`,
//! `delta = sqrt(nu t)`, scaled grid `x_k = k / 5` on `[0, 16]` with 81 hat
//! functions. One call checks, for the cell `(t0, t1]` and both modes `(1, 0)`
//! and `(1, 2)`, these rows, each with the field of `SharpRows` it gives:
//!
//! ```text
//! window   256 nu t1 <= h^2                           inside
//! scale    a1^2 >= X = alpha^2 S^2 nu t1              amplitude
//! enclose  the box holds lambda M + (d/t1) K + i a1 (H - H^T)/2   hbox
//! definite the box is positive semidefinite           hcheck (definite.rs)
//! norm     4 pi_hi a*^2 + 2 a1^2 >= pi_hi a1^2        norm
//! margin   150 d > a* t1                              tail.gap
//! tail     (k - lambda)(150 d - a* t1) >= t1 (k + a*)^2   tail.schur
//! remote   64 pi_lo r^2 >= 2^-128 X                   remote
//! root     sigma^4 >= nu t1                           (the port majorants)
//! jet      alpha^4 Jp^4 <= k_J^4 q^2                  supplied.jet (ports.rs)
//! lift     alpha^2 rho Cp^2 <= 4 k_C^2 q^2 R          supplied.lift
//! surface  mu^2 alpha^4 q^2 (4 S^2 psi^2 nu t1)^2 <= 64 e2^2 R^2 k_s^2
//!                                                     supplied.surface
//! rate     K >= k + r + d (1 + theta) nu q^4 h^2 / (2 theta) + k_J + k_C + k_s
//!                                                     curvature, main, small, rate
//! ```
//!
//! or, when the caller chooses `SharpRateForm::Kinetic`, in place of the rate
//! row the two rows of Lean `SharpModeRowsKinetic` (`tail.rs`), which give
//! Lean `SharpRowsKinetic` instead of `SharpRows`,
//!
//! ```text
//! rate     K >= k + r + k_J + k_C + k_s                          rate
//! kinetic  theta (2 + q^2 h^2) K >= 2 theta (k + r) + d (1 + theta) nu q^4 h^2
//!                                   + theta (2 + q^2 h^2)(k_J + k_C + k_s)   kinetic
//! ```
//!
//! together with the basis rows that every cell rechecks: the pi separation
//! `pi_lo <= 3.1415926535897932`, `3.1415926535897933 <= pi_hi` (Lean
//! `PiSeparated`, which gives `pi_lo <= pi <= pi_hi`), split
//! `d (1 + theta) + e2 <= eps <= 1/2` (`supplied.split`) and the constants.
//! Every acceptance is a polynomial inequality on exact rationals: no root,
//! exponential, `erfc` or `pi` is evaluated here.
//!
//! The layer words an allowance reads (allowance.rs, and the difference of
//! the declared allowance without a surrogate) are checked for the laminar
//! step profile by `evaluate_step_layer` (layer.rs, Lean `LayerClosedRows`)
//! on a cell of a history, or held as the caller's premise
//! (`DriftLayer::Assumed`).
//!
//! A cell may instead read its relaxation from a similarity atlas checked
//! once (`atlas.rs`): `evaluate_atlas_cell` replaces the enclosure,
//! definiteness, norm, margin and TAIL rows by one bracket and one
//! interpolation row, or by the norm fallback (`atlas/cell.rs`), and reads
//! no matrix.
//!
//! The rows are read at the model point `p_m` of mode `n` (depth `k0 h`,
//! density `rho / k0`, viscosity `k0 mu`, gravity `k0 g`, tension
//! `k0^2 gamma`, wavevector `n`) at `N = 80`, `L = 16`,
//! `delta1 = k0 sqrt(nu t1)`, `S1 = S`, `a = a1`, `b = d / t1`, `c2 = 1/150`
//! (`element` with equality), `C = 1 - 2 / pi_hi`, `T = 2^-128 / (64 pi_lo)`,
//! `kRelax = k`, `kCurve = d (1 + theta) nu q^4 h^2 / (2 theta)` (`curvature`
//! with equality), `K_lean = 2 (k + r + kCurve)` (`main` with equality),
//! `kSmall = k_J + k_C + k_s`, `kappa = K`, trace word `Tw = |n|`,
//! `J = Jp / sqrt(h)`, `Cw = Cp / sqrt(h)` and `s = k0 2 S psi sqrt(nu t1)`.
//! `range` and `growth` are the history's (history.rs).
//!
//! Registers: the enclosure row works at one dyadic scale `2^-F` with
//! `F <= 256` fractional and 64 integer bits, so every intermediate is below
//! `2^700` in the 1024-bit register; the scalar rows use exact quotients in
//! 10240-bit registers. A capacity overflow at any size is a refusal.
use super::definite::{
    DefiniteCandidatesV1, DefiniteRefusal, HermitianBoxV1, evaluate_definite_certificate,
};
use crate::free_surface::response::WAVES;
use crate::free_surface::response::piecewise_flow::charge::ChargeRefusal;
use crate::free_surface::response::piecewise_flow::charge::ChargeStage;
use crate::free_surface::response::piecewise_flow::charge::arithmetic::Context;
use crate::free_surface::response::piecewise_flow::charge::radius::kernel::port::PortRefusal;
use crate::free_surface::response::piecewise_flow::charge::radius::{
    RadiusRefusal, RadiusStatistics,
};

mod allowance;
mod assembly;
mod atlas;
mod declared;
mod erfc;
mod history;
mod layer;
mod ports;
mod radius;
mod setting;
mod shape;
mod shifted;
mod tail;
mod words;

pub use allowance::{
    DeclaredAllowance, DeclaredAllowanceCandidatesV1, DeclaredAllowanceRefusal, DeclaredLayer,
    DeclaredModeCandidatesV1, DriftAllowance, DriftAllowanceCandidatesV1, DriftAllowanceRefusal,
    DriftLayerWord, DriftLayerWordsV1, DriftModeAllowanceV1, DriftReaderMoments,
    ProjectionRemainderPremise, RemainderRoute, evaluate_declared_allowance,
    evaluate_drift_allowance, evaluate_drift_readers,
};
pub use atlas::{
    ATLAS_NODES, AtlasCellAssessment, AtlasNodeWordsV1, AtlasRefusal, AtlasRelaxationV1,
    RelaxationAtlas, atlas_parameter, evaluate_atlas, evaluate_atlas_cell,
};
pub use declared::{
    CROSSWIND, CellShift, DeclaredCellCharge, DeclaredLoadWordsV1, DeclaredModeWordsV1,
    DeclaredPrice, ModeShiftV1, ShiftChoiceV1, evaluate_cell_shift, evaluate_declared_charge,
    evaluate_declared_price, evaluate_shifted_price,
};
pub use erfc::ERFC_MOMENT_WORDS;
pub use history::{
    SharpHistoryAssessment, SharpHistoryCandidatesV1, SharpHistoryRoute, evaluate_atlas_history,
    evaluate_sharp_history,
};
pub use layer::{
    DriftLayer, FarBranch, LayerRoute, StepLayer, StepLayerCandidatesV1, StepLayerRefusal,
    StepRoot, evaluate_step_layer,
};
pub use radius::{
    DRIFT_STEPS_PER_CELL, DeclaredHeightRadius, DeclaredRadius, DeclaredStepCandidatesV1,
    DeclaredStepRefusal, DriftAllowancePremise, DriftEntryPremise, DriftHeightRadius, DriftRadius,
    DriftRadiusRefusal, DriftStepAllowance, DriftStepCandidatesV1, evaluate_declared_entry,
    evaluate_declared_readout, evaluate_declared_step, evaluate_drift_entry,
    evaluate_drift_readout, evaluate_drift_step,
};
pub use shifted::{
    ShiftedHeightRadius, ShiftedRadius, ShiftedStepCandidatesV1, ShiftedStepRefusal,
    evaluate_shifted_entry, evaluate_shifted_readout, evaluate_shifted_step,
};
pub use words::{
    SharpBasisV1, SharpCellWordsV1, SharpConstant, SharpConstantsV1, SharpPiWord, SharpPremise,
    SharpPremisesV1, SharpRateWordsV1, SharpSplitV1, SharpWord,
};

/// Hat functions of the scaled grid `x_k = k / 5`, `k = 0..=80`.
pub const NODES: usize = 81;

/// Catalogue indices of the along-wind modes `(1, 0)` and `(1, 2)`.
pub const SHARP_MODES: [usize; 2] = [0, 2];

// One relaxation serves both modes only because `alpha = k0 n_x` agrees.
const _: () = assert!(WAVES[0][0] == 1 && WAVES[2][0] == 1);

/// One refusal per failing check. `cell` is the cell's own index word, `mode`
/// a catalogue index of `SHARP_MODES`, `row` and `column` box entries.
#[derive(Clone, Copy, Debug)]
pub enum SharpRefusal {
    /// A lane parameter word, as refused by the port decoder.
    Parameter(PortRefusal),
    /// A premise word nonfinite, negative, or (pi) inverted.
    Premise(SharpPremise),
    /// Lean `PiSeparated`: the pi word is not separated from `pi` by its
    /// decimal.
    PiSeparated {
        word: SharpPiWord,
    },
    /// The moment interval of this node is nonfinite or inverted.
    Moment {
        node: usize,
        moment: usize,
    },
    /// Lean `MomentTableRows`: this interval does not contain the proved
    /// table's (`erfc.rs`).
    MomentTable {
        node: usize,
        moment: usize,
    },
    /// A split word is nonfinite or not positive.
    Design,
    /// `d (1 + theta) + e2 > eps` or `2 eps > 1`.
    Split,
    /// A constant word fails its power check.
    Constant(SharpConstant),
    /// A cell word is nonfinite or not positive (`start` may be `+0`).
    Word {
        cell: usize,
        word: SharpWord,
    },
    /// `t0 >= t1`.
    Interval {
        cell: usize,
    },
    Window {
        cell: usize,
    },
    Scale {
        cell: usize,
    },
    /// The enclosure words need more than the admitted bits.
    Capacity {
        cell: usize,
    },
    /// `floor_i` is nonfinite or above the diagonal of the pencil.
    Floor {
        cell: usize,
        row: usize,
    },
    /// The real interval of this entry is nonfinite or misses the pencil.
    Real {
        cell: usize,
        row: usize,
        column: usize,
    },
    /// The imaginary interval of this entry is nonfinite or misses `a1 B`.
    Imaginary {
        cell: usize,
        row: usize,
        column: usize,
    },
    Definite {
        cell: usize,
        refusal: DefiniteRefusal,
    },
    Norm {
        cell: usize,
    },
    Margin {
        cell: usize,
    },
    Tail {
        cell: usize,
    },
    Remote {
        cell: usize,
    },
    Root {
        cell: usize,
    },
    /// Lean `jet`: `alpha^4 Jp^4 > k_J^4 q^2`.
    Jet {
        cell: usize,
        mode: usize,
    },
    /// Lean `lift`: `alpha^2 rho Cp^2 > 4 k_C^2 q^2 R`.
    Coupling {
        cell: usize,
        mode: usize,
    },
    /// Lean `surface`: `mu^2 alpha^4 q^2 (s^2)^2 > 64 e2^2 R^2 k_s^2`.
    Surface {
        cell: usize,
        mode: usize,
    },
    Rate {
        cell: usize,
        mode: usize,
    },
    /// Lean `SharpModeRowsKinetic.rate`: `K < k + r + k_J + k_C + k_s`.
    KineticRate {
        cell: usize,
        mode: usize,
    },
    /// Lean `SharpModeRowsKinetic.kinetic`.
    Kinetic {
        cell: usize,
        mode: usize,
    },
    /// The basis presents moment or pi words other than the atlas's.
    Unbound {
        cell: usize,
    },
    /// Lean `AtlasLookup.candidate`: `node >= 64`.
    Candidate {
        cell: usize,
        node: usize,
    },
    /// Lean `AtlasLookup.lower`: `a1 t1 < z_node d`.
    Below {
        cell: usize,
        node: usize,
    },
    /// Lean `AtlasLookup.upper`: `a1 t1 > z_(node + 1) d`.
    Above {
        cell: usize,
        node: usize,
    },
    /// Lean `AtlasLookup.interp`.
    Interpolation {
        cell: usize,
        node: usize,
    },
    /// Lean `NormFallback.cover`: `a* > k`.
    Cover {
        cell: usize,
    },
    /// A history of no cells.
    Empty,
    /// The reserve word is nonfinite or negative.
    Reserve,
    /// The cell at this position was checked under other basis words.
    Foreign {
        position: usize,
    },
    /// The cell at this position read another atlas, word for word.
    ForeignAtlas {
        position: usize,
    },
    /// The cell at this position carries another index.
    Order {
        position: usize,
        index: usize,
    },
    /// The cell at this position does not start where its predecessor ends,
    /// or the first cell does not start at `+0`.
    Gap {
        position: usize,
    },
    /// The history words need more than the admitted bits.
    HistoryCapacity,
    /// The exponent word is invalid or below the integrated maximal rate.
    Exponent,
    /// The exponent word exceeds one; the quadratic bound is not used there.
    GrowthRange,
    /// The growth word is invalid or below `1 + X + X^2`.
    Growth,
    Arithmetic(RadiusRefusal),
}

impl From<PortRefusal> for SharpRefusal {
    fn from(value: PortRefusal) -> Self {
        match value {
            PortRefusal::Radius(refusal) => Self::Arithmetic(refusal),
            other => Self::Parameter(other),
        }
    }
}

impl From<RadiusRefusal> for SharpRefusal {
    fn from(value: RadiusRefusal) -> Self {
        Self::Arithmetic(value)
    }
}

impl From<ChargeRefusal> for SharpRefusal {
    fn from(value: ChargeRefusal) -> Self {
        Self::Arithmetic(RadiusRefusal::Arithmetic(value))
    }
}

impl std::fmt::Display for SharpRefusal {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "sharp drift certificate refusal: {self:?}")
    }
}

impl std::error::Error for SharpRefusal {}

/// The rate rows a cell is checked with, for both modes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SharpRateForm {
    /// The rate row of Lean `SharpModeRows`, curvature word included.
    Curvature,
    /// The two rows of Lean `SharpModeRowsKinetic`: no curvature word.
    Kinetic,
}

/// Only successful exact checking constructs this result; it is bound to the
/// basis and to the words it certifies, index, times and lambda included,
/// and records the rate form it was checked with.
///
/// For both modes, at the instantiation of the module documentation, it
/// grants every field of Lean `SharpRows` but `range` and `growth`:
/// `elements`, `length`, `ratio`, `normWord`, `norm`, `element`, `tail`,
/// `inside`, `amplitude`, `penalty`, `remoteWord`, `remote`, `curvature`,
/// `main`, and of `supplied` the fields `fraction`, `share`, `main`, the
/// signs `jetWord`, `liftWord`, `surfaceWord`, the rows `jet`, `lift`,
/// `surface`, `small`, `split` and `rate`, with `traceWord` and `trace`
/// holding at `Tw = |n|` without a row; Lean `MomentTableRows` on the
/// `moments` words (`erfc.rs`), hence the moment premise
/// (`momentPremise_of_rows`), `hbox` and `hcheck` of the pencil, Lean
/// `PiSeparated` on the pi words, hence the pi premise `pi_lo <= pi <= pi_hi`
/// (`PiSeparated.pi`) and `SharpProfile` (`sharpProfile_of_rows`). In the
/// kinetic form it grants the same fields of Lean `SharpRowsKinetic`
/// (`main` and `kinetic` in place of `curvature` and `main`), that is
/// `SharpKernelRowsKinetic`, and NOT `SharpRows`; a history of such cells
/// is on the route `Kinetic` (Lean `RouteRows.kinetic`), which the drift
/// radius reads as any other.
///
/// It does not grant `range` or `growth` (one growth word for the joint cell
/// comes from `SharpHistoryAssessment`), `slices`, the premises `jetWord`,
/// `liftWord`, `surfaceWord` of `sharp_cellPort_of_checks` (the power sums
/// and `U_s`), the drift radius step or allowance, or any continuum
/// reduction.
#[derive(Clone, Copy, Debug)]
pub struct SharpCellAssessment<'b> {
    basis: &'b SharpBasisV1,
    words: SharpCellWordsV1,
    form: SharpRateForm,
    statistics: RadiusStatistics,
}

impl<'b> SharpCellAssessment<'b> {
    /// The basis under which the cell was checked.
    pub const fn basis(&self) -> &'b SharpBasisV1 {
        self.basis
    }

    /// The certified words, index and times included.
    pub const fn words(&self) -> &SharpCellWordsV1 {
        &self.words
    }

    /// The rate rows the cell passed.
    pub const fn form(&self) -> SharpRateForm {
        self.form
    }

    pub const fn statistics(&self) -> RadiusStatistics {
        self.statistics
    }
}

pub(super) type Sharp<T> = Result<T, SharpRefusal>;

fn merged(parts: [RadiusStatistics; 3]) -> RadiusStatistics {
    let mut out = parts[0];
    let mut i = 1;
    while i < 3 {
        if parts[i].maximum_intermediate_bits > out.maximum_intermediate_bits {
            out.maximum_intermediate_bits = parts[i].maximum_intermediate_bits;
        }
        out.arithmetic_operations = out
            .arithmetic_operations
            .saturating_add(parts[i].arithmetic_operations);
        out.limb_work = out.limb_work.saturating_add(parts[i].limb_work);
        i += 1;
    }
    out
}

/// Checks one cell on actual words. Refusal order: the basis (parameters,
/// premise form, pi separation, split, constants), the cell words,
/// interval, window and scale, then the enclosure of the box, its
/// definiteness, the moment table (`MomentTable`), the norm, margin, TAIL,
/// remote and root rows, and per mode the jet, lift (`Coupling`), surface
/// and rate rows (`Rate`, or `KineticRate` and `Kinetic`).
///
/// The box and the factor are borrowed for the call only; the assessment
/// keeps the basis and a copy of `cell`. Success is conditional on the
/// premises of `basis`; see `SharpCellAssessment` for what it grants.
pub fn evaluate_sharp_cell<'b>(
    basis: &'b SharpBasisV1,
    cell: &SharpCellWordsV1,
    matrix: &HermitianBoxV1<NODES>,
    factor: &DefiniteCandidatesV1<NODES>,
    form: SharpRateForm,
) -> Result<SharpCellAssessment<'b>, SharpRefusal> {
    let mut ctx = Context::new();
    ctx.stage = ChargeStage::Combine;
    let setting = setting::setting(&mut ctx, basis)?;
    let now = setting::instant(&mut ctx, &setting, cell, setting::Carried::Pencil)?;
    let words = assembly::EnclosureWords {
        moments: &basis.premises.moments,
        lambda: cell.lambda,
        scale: cell.scale,
        budget: basis.split.budget,
        end: cell.end,
        cell: cell.index,
    };
    let enclosure = assembly::enclosure(&words, matrix)?;
    let definite = evaluate_definite_certificate(matrix, factor).map_err(|refusal| {
        SharpRefusal::Definite {
            cell: cell.index,
            refusal,
        }
    })?;
    // After the box rows, so that their refusals keep precedence.
    erfc::moment_table(&mut ctx, &basis.premises.moments)?;
    tail::relaxation_rows(&mut ctx, &setting, &now, cell.index)?;
    let index = cell.index;
    tail::mode_rows(&mut ctx, &setting, &now, 0, index, &cell.modes[0], form)?;
    tail::mode_rows(&mut ctx, &setting, &now, 1, index, &cell.modes[1], form)?;
    let rows = RadiusStatistics {
        maximum_intermediate_bits: ctx.stats.maximum_intermediate_bits,
        arithmetic_operations: ctx.stats.arithmetic_operations,
        limb_work: ctx.stats.limb_work,
    };
    Ok(SharpCellAssessment {
        basis,
        words: *cell,
        form,
        statistics: merged([rows, enclosure, definite.statistics()]),
    })
}
