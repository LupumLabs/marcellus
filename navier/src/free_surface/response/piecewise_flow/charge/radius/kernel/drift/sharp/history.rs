//! History row: one integrated exponent of a contiguous run of checked cells
//! from `t = 0` and its exponential by the port lane's quadratic rule, shared
//! by every mode as the growth word `g` of Lean `drift_outward_cell_bound` is.
//!
//! ```text
//! basis    every cell was checked under the history's basis, word for word
//! order    the cell at position c carries index c
//! contact  t0(0) = +0 and t0(c) = t1(c - 1), word for word
//! exponent X >= sum_c max_m K_{c,m} (t1(c) - t0(c)) + reserve,  m in SHARP_MODES
//! growth   X <= 1 and G >= 1 + X + X^2  (port::growth_check)
//! ```
//!
//! The crosswind mode `(0, 2)` carries rate zero (Lean `benchmark_cells`) and
//! does not enter the maximum. `reserve` is a caller word for the slab image
//! corrections over the horizon (the report's `1e-40`); no Lean hypothesis
//! consumes it, and it only raises `X`.
//!
//! The rows are those of Lean `SharpHistoryRows` whatever supplied the cells'
//! relaxation and whatever rate form they passed; those decide which Lean
//! history theorem the assessment instantiates (`SharpHistoryRoute`). Lean
//! has one history theorem per relaxation route, so a history holds matrix
//! cells (`evaluate_sharp_history`) or atlas cells of one atlas
//! (`evaluate_atlas_history`), never both.
//!
//! The sum runs at one dyadic scale `2^-2F`, `F <= 256` fractional and 64
//! integer bits: each product is below `2^641` and a sum of up to `2^16`
//! cells below `2^660`, inside the 1024-bit register; overflow refuses.
use super::setting::{nonnegative, positive};
use super::{
    AtlasCellAssessment, NODES, RelaxationAtlas, Sharp, SharpBasisV1, SharpCellAssessment,
    SharpCellWordsV1, SharpRateForm, SharpRefusal,
};
use crate::free_surface::response::piecewise_flow::charge::arithmetic::{
    Context, Small, decoded, visit,
};
use crate::free_surface::response::piecewise_flow::charge::radius::RadiusStatistics;
use crate::free_surface::response::piecewise_flow::charge::radius::kernel::Ratio;
use crate::free_surface::response::piecewise_flow::charge::radius::kernel::drift::definite::signed_at_least;
use crate::free_surface::response::piecewise_flow::charge::radius::kernel::port::{
    PortRefusal, growth_check, unit,
};
use crate::free_surface::response::piecewise_flow::charge::{
    CHARGE_INPUT_FRACTIONAL_BITS, CHARGE_INPUT_INTEGER_BITS, ChargeStage,
};

/// Untrusted uppers of the joint exponent and its exponential.
#[derive(Clone, Copy, Debug)]
pub struct SharpHistoryCandidatesV1 {
    pub exponent: u64,
    pub growth: u64,
}

/// Only successful exact checking constructs this result. Conditional on the
/// premises of its basis, with `D_c = t1(c) - t0(c)` and
/// `x_c = max_m K_{c,m} D_c` over the modes of `SHARP_MODES`, it grants
/// `sum_c x_c + reserve <= X <= 1` and `1 + X + X^2 <= G`, hence
/// `exp(sum_c x_c) <= G`: one growth word for every mode of every cell, the
/// crosswind mode at rate zero included. Per cell it gives Lean `range`,
/// `K_{c,m} D_c <= 1`, and `growth` at `g_c = 1 + x_c + x_c^2`; along the run
/// only the exponentials `exp(x_c)` chain, never the words `g_c`.
///
/// It keeps its cells, in position order, for the drift radius rows
/// (radius.rs), which step through them in that order, in radius cells that
/// partition each cell and inherit its rate words. The exponent row bounds
/// every such refinement: on a partition `sum_n max_m K_{c(n),m} D(n)` is the
/// sum above.
///
/// It does not grant the drift radius step, which radius.rs checks: there
/// Lean `hA` is `sqrt(X^2 + I / 2) <= A`, while the existing radius kernels
/// (`kernel.rs`, `port.rs`, `mixed.rs`) check `sqrt(X^2 + I / 4)`, so they
/// must not be chained with this history. Nor does it grant the drift
/// allowance (`allowed`, checked per step by allowance.rs under its layer
/// premise), the profile and moment premises, or a continuum reduction.
/// The drift radius reads it on every route: the route is the Lean
/// `RouteRows` its cells give, and `route_height_bound` reads the radius
/// rows with any of them.
#[derive(Clone, Copy, Debug)]
pub struct SharpHistoryAssessment<'b> {
    basis: &'b SharpBasisV1,
    cells: HistoryCells<'b>,
    route: SharpHistoryRoute,
    horizon: u64,
    reserve: u64,
    exponent: u64,
    growth: u64,
    statistics: RadiusStatistics,
}

/// The cell rows a history's cells give, the constructor of Lean
/// `RouteRows` (`DriftFamilyRoutes`). Each gives a port family
/// (`portFamily_of_route`) that the drift radius rows read alike
/// (`route_height_bound`, `route_step_checked_height_bound`,
/// `route_step_defect_height_bound`); the route decides only the growth word.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SharpHistoryRoute {
    /// Every cell in the curvature form: Lean `SharpKernelRows`,
    /// `RouteRows.curvature`.
    Curvature,
    /// Some cell in the kinetic form: Lean `SharpKernelRowsKinetic` for
    /// every cell (`RouteRows.of_forms`, the curvature rows giving the
    /// kinetic ones), `RouteRows.kinetic`.
    Kinetic,
    /// Atlas cells in either form: Lean `AtlasKernelRows` on one atlas with
    /// `AtlasRows`, `RouteRows.atlas`.
    Atlas,
}

/// The checked cells of one route.
#[derive(Clone, Copy, Debug)]
enum HistoryCells<'b> {
    Matrix(&'b [SharpCellAssessment<'b>]),
    Atlas(&'b RelaxationAtlas, &'b [AtlasCellAssessment<'b>]),
}

/// What the history rows read of a checked cell.
trait HistoryCell {
    fn basis(&self) -> &SharpBasisV1;
    fn words(&self) -> &SharpCellWordsV1;
}

impl HistoryCell for SharpCellAssessment<'_> {
    fn basis(&self) -> &SharpBasisV1 {
        self.basis
    }

    fn words(&self) -> &SharpCellWordsV1 {
        &self.words
    }
}

impl HistoryCell for AtlasCellAssessment<'_> {
    fn basis(&self) -> &SharpBasisV1 {
        AtlasCellAssessment::basis(self)
    }

    fn words(&self) -> &SharpCellWordsV1 {
        AtlasCellAssessment::words(self)
    }
}

impl<'b> SharpHistoryAssessment<'b> {
    pub const fn basis(&self) -> &'b SharpBasisV1 {
        self.basis
    }

    /// The Lean history theorem the cells meet.
    pub const fn route(&self) -> SharpHistoryRoute {
        self.route
    }

    /// Number of cells.
    pub const fn cells(&self) -> usize {
        match self.cells {
            HistoryCells::Matrix(cells) => cells.len(),
            HistoryCells::Atlas(_, cells) => cells.len(),
        }
    }

    /// The matrix cell at `position`, checked under the basis with that
    /// index; `None` on the `Atlas` route.
    pub fn cell(&self, position: usize) -> Option<&'b SharpCellAssessment<'b>> {
        match self.cells {
            HistoryCells::Matrix(cells) => cells.get(position),
            HistoryCells::Atlas(_, _) => None,
        }
    }

    /// The atlas cell at `position`, checked under the basis with that
    /// index; `None` on the matrix routes.
    pub fn atlas_cell(&self, position: usize) -> Option<&'b AtlasCellAssessment<'b>> {
        match self.cells {
            HistoryCells::Matrix(_) => None,
            HistoryCells::Atlas(_, cells) => cells.get(position),
        }
    }

    /// The certified words of the cell at `position` on either route,
    /// checked under the basis with that index.
    pub fn words(&self, position: usize) -> Option<&'b SharpCellWordsV1> {
        match self.cells {
            HistoryCells::Matrix(cells) => cells.get(position).map(SharpCellAssessment::words),
            HistoryCells::Atlas(_, cells) => cells.get(position).map(AtlasCellAssessment::words),
        }
    }

    /// The atlas every cell read, on the `Atlas` route.
    pub const fn atlas(&self) -> Option<&'b RelaxationAtlas> {
        match self.cells {
            HistoryCells::Matrix(_) => None,
            HistoryCells::Atlas(atlas, _) => Some(atlas),
        }
    }

    /// `T`, the end of the last cell, in s.
    pub const fn horizon(&self) -> u64 {
        self.horizon
    }

    /// The reserve word the exponent includes.
    pub const fn reserve(&self) -> u64 {
        self.reserve
    }

    /// The checked joint exponent `X`.
    pub const fn exponent(&self) -> u64 {
        self.exponent
    }

    /// The checked growth word `G >= exp(X)`.
    pub const fn growth(&self) -> u64 {
        self.growth
    }

    pub const fn statistics(&self) -> RadiusStatistics {
        self.statistics
    }
}

const ZERO: Small = Small::ZERO;

/// Words of a basis: parameters, shear, pi, moments, split, constants.
const BASIS_WORDS: usize = 6 + 3 + 6 * NODES + 4 + 8;

fn flattened_moments(basis: &SharpBasisV1, out: &mut [u64; BASIS_WORDS]) {
    let mut node = 0;
    while node < NODES {
        let mut moment = 0;
        while moment < 3 {
            let interval = &basis.premises.moments[node][moment];
            out[9 + 6 * node + 2 * moment] = interval.lower;
            out[10 + 6 * node + 2 * moment] = interval.upper;
            moment += 1;
        }
        node += 1;
    }
}

fn flattened(basis: &SharpBasisV1) -> [u64; BASIS_WORDS] {
    let p = &basis.premises;
    let c = &basis.constants;
    let s = &basis.split;
    let mut out = [0; BASIS_WORDS];
    let mut i = 0;
    while i < 6 {
        out[i] = p.parameters[i];
        i += 1;
    }
    out[6] = p.shear;
    out[7] = p.pi.lower;
    out[8] = p.pi.upper;
    flattened_moments(basis, &mut out);
    let tail = [
        s.budget,
        s.young,
        s.surface,
        s.spent,
        c.inverse_root_pi,
        c.g0,
        c.f0,
        c.aa,
        c.a2,
        c.root_three,
        c.root_fifteen,
        c.root_depth,
    ];
    let base = 9 + 6 * NODES;
    let mut k = 0;
    while k < tail.len() {
        out[base + k] = tail[k];
        k += 1;
    }
    out
}

fn same_basis(left: &SharpBasisV1, right: &[u64; BASIS_WORDS]) -> bool {
    let words = flattened(left);
    let mut same = true;
    let mut i = 0;
    while i < BASIS_WORDS {
        if words[i] != right[i] {
            same = false;
        }
        i += 1;
    }
    same
}

/// Whether `left` and `right` present the same basis words, word for word.
pub(super) fn same_words(left: &SharpBasisV1, right: &SharpBasisV1) -> bool {
    same_basis(left, &flattened(right))
}

/// Basis, index and contact of every cell, in position order.
fn chained<T: HistoryCell, const C: usize>(basis: &SharpBasisV1, cells: &[T; C]) -> Sharp<()> {
    let own = flattened(basis);
    let mut position = 0;
    while position < C {
        let cell = &cells[position];
        if !same_basis(cell.basis(), &own) {
            return Err(SharpRefusal::Foreign { position });
        }
        let index = cell.words().index;
        if index != position {
            return Err(SharpRefusal::Order { position, index });
        }
        let previous = if position == 0 {
            0
        } else {
            cells[position - 1].words().end
        };
        if cell.words().start != previous {
            return Err(SharpRefusal::Gap { position });
        }
        position += 1;
    }
    Ok(())
}

/// The atlas of every cell is `atlas`, word for word.
fn bound<const C: usize>(atlas: &RelaxationAtlas, cells: &[AtlasCellAssessment; C]) -> Sharp<()> {
    let mut position = 0;
    while position < C {
        if !cells[position].atlas().same(atlas) {
            return Err(SharpRefusal::ForeignAtlas { position });
        }
        position += 1;
    }
    Ok(())
}

/// `Kinetic` if any matrix cell passed the kinetic rate rows.
fn route<const C: usize>(cells: &[SharpCellAssessment; C]) -> SharpHistoryRoute {
    let mut out = SharpHistoryRoute::Curvature;
    let mut position = 0;
    while position < C {
        if cells[position].form == SharpRateForm::Kinetic {
            out = SharpHistoryRoute::Kinetic;
        }
        position += 1;
    }
    out
}

fn scan(word: u64, fractional: &mut u32, integer: &mut u32) -> Sharp<()> {
    visit(word, fractional, integer).map_err(|_| SharpRefusal::HistoryCapacity)
}

fn scan_cells<T: HistoryCell, const C: usize>(
    cells: &[T; C],
    fractional: &mut u32,
    integer: &mut u32,
) -> Sharp<()> {
    let mut position = 0;
    while position < C {
        let words = cells[position].words();
        scan(words.start, fractional, integer)?;
        scan(words.end, fractional, integer)?;
        scan(words.modes[0].rate, fractional, integer)?;
        scan(words.modes[1].rate, fractional, integer)?;
        position += 1;
    }
    Ok(())
}

/// `sum_c max_m K_{c,m} (t1 - t0)` at `2^-2F`.
fn integrated<T: HistoryCell, const C: usize>(
    ctx: &mut Context,
    cells: &[T; C],
    fractional: u32,
) -> Sharp<Small> {
    let mut sum = ZERO;
    let mut cell = 0;
    while cell < C {
        let words = cells[cell].words();
        let start = decoded(ctx, words.start, fractional)?;
        let end = decoded(ctx, words.end, fractional)?;
        let width = ctx.subtract(&end, &start)?;
        let first = decoded(ctx, words.modes[0].rate, fractional)?;
        let second = decoded(ctx, words.modes[1].rate, fractional)?;
        let rate = if signed_at_least(&first, &second) {
            first
        } else {
            second
        };
        let part: Small = ctx.mul(&rate, &width)?;
        sum = ctx.add(&sum, &part)?;
        cell += 1;
    }
    Ok(sum)
}

/// The positive exponent and growth words.
fn candidate(ctx: &mut Context, candidates: &SharpHistoryCandidatesV1) -> Sharp<[Ratio; 2]> {
    let exponent = positive(ctx, candidates.exponent, SharpRefusal::Exponent)?;
    let growth = positive(ctx, candidates.growth, SharpRefusal::Growth)?;
    Ok([exponent, growth])
}

/// The exponent and growth rows.
fn rows<T: HistoryCell, const C: usize>(
    ctx: &mut Context,
    reserve: u64,
    cells: &[T; C],
    candidates: &SharpHistoryCandidatesV1,
    fractional: u32,
) -> Sharp<()> {
    let [exponent, growth] = candidate(ctx, candidates)?;
    let sum = integrated(ctx, cells, fractional)?;
    let reserve = decoded(ctx, reserve, 2 * fractional)?;
    let total = ctx.add(&sum, &reserve)?;
    let bound = decoded(ctx, candidates.exponent, 2 * fractional)?;
    if !signed_at_least(&bound, &total) {
        return Err(SharpRefusal::Exponent);
    }
    let one = unit(ctx)?;
    match growth_check(ctx, &exponent, &one, &growth) {
        Ok(()) => Ok(()),
        Err(PortRefusal::GrowthRange) => Err(SharpRefusal::GrowthRange),
        Err(PortRefusal::InsufficientGrowth) => Err(SharpRefusal::Growth),
        Err(other) => Err(other.into()),
    }
}

/// The rows of the module documentation over `cells`; returns their
/// statistics.
fn checked<T: HistoryCell, const C: usize>(
    basis: &SharpBasisV1,
    cells: &[T; C],
    reserve: u64,
    candidates: &SharpHistoryCandidatesV1,
) -> Sharp<RadiusStatistics> {
    if C == 0 {
        return Err(SharpRefusal::Empty);
    }
    chained(basis, cells)?;
    let mut ctx = Context::new();
    ctx.stage = ChargeStage::Combine;
    nonnegative(&mut ctx, reserve, SharpRefusal::Reserve)?;
    candidate(&mut ctx, candidates)?;
    let mut fractional = 0;
    let mut integer = 0;
    scan_cells(cells, &mut fractional, &mut integer)?;
    scan(reserve, &mut fractional, &mut integer)?;
    scan(candidates.exponent, &mut fractional, &mut integer)?;
    if fractional > CHARGE_INPUT_FRACTIONAL_BITS || integer > CHARGE_INPUT_INTEGER_BITS {
        return Err(SharpRefusal::HistoryCapacity);
    }
    rows(&mut ctx, reserve, cells, candidates, fractional)?;
    Ok(RadiusStatistics {
        maximum_intermediate_bits: ctx.stats.maximum_intermediate_bits,
        arithmetic_operations: ctx.stats.arithmetic_operations,
        limb_work: ctx.stats.limb_work,
    })
}

/// Checks the history rows on matrix cells. Refusal order: empty, then per
/// position basis, index and contact, then the reserve, the candidate
/// words, capacity, the exponent and the growth rows.
///
/// Success is conditional on the premises of `basis`; see
/// `SharpHistoryAssessment` for what it grants.
pub fn evaluate_sharp_history<'b, const C: usize>(
    basis: &'b SharpBasisV1,
    cells: &'b [SharpCellAssessment<'b>; C],
    reserve: u64,
    candidates: &SharpHistoryCandidatesV1,
) -> Result<SharpHistoryAssessment<'b>, SharpRefusal> {
    let statistics = checked(basis, cells, reserve, candidates)?;
    Ok(SharpHistoryAssessment {
        basis,
        cells: HistoryCells::Matrix(cells),
        route: route(cells),
        horizon: cells[C - 1].words.end,
        reserve,
        exponent: candidates.exponent,
        growth: candidates.growth,
        statistics,
    })
}

/// Checks the history rows on cells of `atlas`. Refusal order: per position
/// the atlas (`ForeignAtlas`), then as `evaluate_sharp_history`.
///
/// Success is conditional on the premises of `atlas` and `basis`; see
/// `SharpHistoryAssessment` for what it grants, on the `Atlas` route.
pub fn evaluate_atlas_history<'b, const C: usize>(
    atlas: &'b RelaxationAtlas,
    basis: &'b SharpBasisV1,
    cells: &'b [AtlasCellAssessment<'b>; C],
    reserve: u64,
    candidates: &SharpHistoryCandidatesV1,
) -> Result<SharpHistoryAssessment<'b>, SharpRefusal> {
    bound(atlas, cells)?;
    let statistics = checked(basis, cells, reserve, candidates)?;
    Ok(SharpHistoryAssessment {
        basis,
        cells: HistoryCells::Atlas(atlas, cells),
        route: SharpHistoryRoute::Atlas,
        horizon: cells[C - 1].words().end,
        reserve,
        exponent: candidates.exponent,
        growth: candidates.growth,
        statistics,
    })
}
