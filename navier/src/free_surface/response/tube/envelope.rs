//! The state and rate envelopes over a chain of receipt defects.
//!
//! `X_c+ = up((X_c^2 + I_c/4)^(1/2)) + up((D_c K_c/2)^(1/2))` bounds the
//! error energy root on cell `c` (a supersolution of the energy inequality); `X_(c+1) = X_c+ + up(||J_(c+1)||_E)` across
//! the join. The same recursion runs on every energy block (mode, phase,
//! part), whose envelopes combine in `l^2` and never exceed the global one
//! in exact arithmetic; the channel keeps the smaller. Radii are keyed by
//! output (a type) and window; inputs are the owning tube's chain, so no
//! radius from another tube can reach a sum.

use super::TubeChannel;
use super::defect::{CellIdentity, Constants, DefectRefusal, ExactField, ResponseDefect, SLOTS};
use super::exact::{self, Capacity, Exact, Rational, is_negative, sqrt_upper, zero};
use crate::free_surface::response::{
    Budget, BudgetCoreFailure, MAX_VERTICAL, MODES, detail::same_loads,
};
use std::cmp::Ordering;
use std::marker::PhantomData;

/// Precharged work credits of one [`ResponseTube::extend`], in exact
/// rational operations; the unit tests check the largest join counts fewer.
pub const TUBE_EXTEND_WORK: u64 = 1 << 16;

/// The error energy root of the state, `(J/m^2)^(1/2)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StateEnergy {}
/// The error energy root of the rate, `(J/m^2)^(1/2)/s`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RateEnergy {}

/// An energy channel. Private, so exactly these two: the output type fixes
/// which defect charges a channel's radii propagate.
trait EnergyChannel {
    const CHANNEL: TubeChannel;
}

impl EnergyChannel for StateEnergy {
    const CHANNEL: TubeChannel = TubeChannel::State;
}

impl EnergyChannel for RateEnergy {
    const CHANNEL: TubeChannel = TubeChannel::Rate;
}

/// A phase coefficient of the pressure error, Pa, at one instant and depth.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PhasePressure {}
/// A phase coefficient of the normal-stress error, Pa, at one instant and depth.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PhaseNormalStress {}
/// A phase coefficient of the surface normal-stress error, Pa, at one
/// instant, from the state tube alone.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PhaseSurfaceNormalStress {}

/// Where a radius holds. `theta` and `depth` are the original binary64 words
/// of the normalised instant and depth in `[0, 1]`: words, not values, so
/// `-0` and `0` are different windows.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TubeWindow {
    /// Every instant of a cell.
    Cell(usize),
    /// The join before a cell.
    Join(usize),
    /// One instant of a cell.
    Instant { cell: usize, theta: u64 },
    /// One instant of a cell at one depth.
    Depth { cell: usize, theta: u64, depth: u64 },
    /// The join before a cell at one depth.
    JoinDepth { cell: usize, depth: u64 },
}

/// What a contribution measures: the fidelity axis it accounts for.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TubeAxis {
    /// The supplied or rest-computed starting error.
    Initial,
    /// The reference's jump at a join: a vertical transfer, a rate change.
    Join,
    /// The propagated envelope: start, join and the cell's exact defect.
    Envelope,
}

/// The part of an energy block.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TubePart {
    /// `W` with the height `eta`: kinetic and restoring energy, and the
    /// kinematic coupling.
    Poloidal,
    /// `B`: transverse kinetic energy, without coupling.
    Transverse,
}

/// One energy block. The error equations decouple across blocks and the
/// error energy is the sum of the blocks' energies.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TubeBlock {
    pub mode: usize,
    pub phase: usize,
    pub part: TubePart,
}

/// Blocks per channel: modes, phases, parts.
pub const TUBE_BLOCKS: usize = MODES * 2 * 2;

impl TubeBlock {
    /// Every block, in the order of [`ChannelCell::blocks`].
    pub fn all() -> impl Iterator<Item = Self> {
        (0..MODES).flat_map(|mode| {
            (0..2).flat_map(move |phase| {
                [TubePart::Poloidal, TubePart::Transverse].map(|part| Self { mode, phase, part })
            })
        })
    }

    fn index(self) -> Option<usize> {
        (self.mode < MODES && self.phase < 2)
            .then(|| (self.mode * 2 + self.phase) * 2 + self.part as usize)
    }
}

/// An exact upper bound for one output on one window. No public constructor
/// or sum: radii of different outputs differ in type, the tube adds only
/// radii of the same window, and every other combination is a named map.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Radius<O> {
    window: TubeWindow,
    axis: TubeAxis,
    upper: Rational,
    output: PhantomData<O>,
}

impl<O> Radius<O> {
    pub(super) fn new(window: TubeWindow, axis: TubeAxis, upper: Rational) -> Self {
        debug_assert!(!is_negative(&upper));
        Self {
            window,
            axis,
            upper,
            output: PhantomData,
        }
    }

    pub fn window(&self) -> TubeWindow {
        self.window
    }

    pub fn axis(&self) -> TubeAxis {
        self.axis
    }

    /// The exact upper bound.
    pub fn upper(&self) -> &Rational {
        &self.upper
    }

    /// A binary64 word at or above [`Self::upper`], for presentation.
    pub fn upper_f64(&self) -> f64 {
        exact::upper_f64(&self.upper)
    }

    /// The same bound at the end of its cell, which a cell bound covers.
    fn at_join(&self, next: usize) -> Self {
        debug_assert_eq!(self.window, TubeWindow::Cell(next - 1));
        Self::new(TubeWindow::Join(next), self.axis, self.upper.clone())
    }

    pub(super) fn sum(&self, other: &Self, exact: &mut Exact) -> Result<Self, TubeRefusal> {
        if self.window != other.window {
            return Err(TubeRefusal::Key);
        }
        Ok(Self::new(
            self.window,
            TubeAxis::Envelope,
            exact.add(&self.upper, &other.upper)?,
        ))
    }
}

/// `up((sum r_b^2)^(1/2))` over the block radii of one channel on one window.
///
/// Invariant: each radius bounds the energy root of one block of the same
/// channel and window, every block at most once. The blocks are orthogonal
/// in the energy norm, so their squares sum to the channel's energy and the
/// result bounds its root.
fn orthogonal_sum<'r, O: 'r>(
    exact: &mut Exact,
    window: TubeWindow,
    radii: impl IntoIterator<Item = &'r Radius<O>>,
) -> Result<Radius<O>, TubeRefusal> {
    let mut total = zero();
    for radius in radii {
        if radius.window != window {
            return Err(TubeRefusal::Key);
        }
        total = exact.fma(&total, &radius.upper, &radius.upper)?;
    }
    let root = exact.admitted(sqrt_upper(&total))?;
    Ok(Radius::new(window, TubeAxis::Envelope, root))
}

/// Why the rate channel is unbounded from some cell on.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RateLoss {
    /// A rest start under a nonzero load: the continuum rate is singular.
    InitialLoad,
    /// A supplied start without a rate premise.
    InitialRate,
    /// A changed load word at the join before this cell.
    LoadJump { cell: usize },
}

/// The start premise of the continuum solution.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TubeStart {
    /// The continuum starts at rest, which the first source must equal.
    Rest,
    /// Supplied energy-root distances of the continuum state, and optionally
    /// of its rate, from the first reference instant.
    Supplied {
        state: Rational,
        rate: Option<Rational>,
    },
}

/// Typed refusal; the tube is left unchanged.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TubeRefusal {
    Defect(DefectRefusal),
    /// A negative supplied radius.
    Premise,
    /// A rest start whose first source has a nonzero word.
    NotRest,
    /// A cell of other parameter words than the chain's.
    Parameters,
    /// A start word other than the predecessor's end word.
    Clock {
        cell: usize,
    },
    /// A cell or instant outside the chain.
    Cell,
    /// Radii whose windows do not fit the sum or map they are offered to.
    Key,
    /// A pressure query without a bounded rate channel.
    Rate(RateLoss),
    Depth,
    Budget,
    Cancelled,
    ArithmeticCapacity,
}

impl From<Capacity> for TubeRefusal {
    fn from(_: Capacity) -> Self {
        Self::ArithmeticCapacity
    }
}

impl From<DefectRefusal> for TubeRefusal {
    fn from(refusal: DefectRefusal) -> Self {
        Self::Defect(refusal)
    }
}

/// One energy block on one cell: its start radius (after the join), its
/// join contribution and its envelope over the whole cell.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BlockCell<O> {
    start: Radius<O>,
    join: Radius<O>,
    envelope: Radius<O>,
}

impl<O> BlockCell<O> {
    pub fn start(&self) -> &Radius<O> {
        &self.start
    }
    pub fn join(&self) -> &Radius<O> {
        &self.join
    }
    pub fn envelope(&self) -> &Radius<O> {
        &self.envelope
    }
}

/// One channel on one cell: the start radius (after the join), the join
/// contribution, the global recursion's envelope, the per-block radii, and
/// the envelope over the whole cell: the smaller of the global one and the
/// `l^2` combination of the block envelopes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ChannelCell<O> {
    start: Radius<O>,
    join: Radius<O>,
    global: Radius<O>,
    blocks: Vec<BlockCell<O>>,
    envelope: Radius<O>,
}

impl<O> ChannelCell<O> {
    pub fn start(&self) -> &Radius<O> {
        &self.start
    }
    pub fn join(&self) -> &Radius<O> {
        &self.join
    }
    /// The global recursion from [`Self::start`] on the whole cell defect.
    pub fn global(&self) -> &Radius<O> {
        &self.global
    }
    /// The blocks, in the order of [`TubeBlock::all`].
    pub fn blocks(&self) -> &[BlockCell<O>] {
        &self.blocks
    }
    pub fn block(&self, block: TubeBlock) -> Option<&BlockCell<O>> {
        self.blocks.get(block.index()?)
    }
    /// At most [`Self::global`].
    pub fn envelope(&self) -> &Radius<O> {
        &self.envelope
    }
}

/// A channel's start, join and per-block start and join at one join.
struct Entry<O> {
    start: Radius<O>,
    join: Radius<O>,
    blocks: Vec<(Radius<O>, Radius<O>)>,
}

impl<O> Entry<O> {
    /// The start premise `initial` (global, then per block) with zero joins.
    fn initial(
        exact: &mut Exact,
        window: TubeWindow,
        initial: Rational,
        blocks: Vec<Rational>,
    ) -> Result<Self, TubeRefusal> {
        let join = || Radius::new(window, TubeAxis::Join, zero());
        let start = Radius::new(window, TubeAxis::Initial, initial).sum(&join(), exact)?;
        let mut pairs = Vec::with_capacity(TUBE_BLOCKS);
        for upper in blocks {
            let start = Radius::new(window, TubeAxis::Initial, upper).sum(&join(), exact)?;
            pairs.push((start, join()));
        }
        Ok(Self {
            start,
            join: join(),
            blocks: pairs,
        })
    }

    /// The previous cell's envelopes carried across a join of block
    /// energies `squares`; the global join is the root of their sum.
    fn carried(
        exact: &mut Exact,
        next: usize,
        previous: &ChannelCell<O>,
        squares: &[Rational],
    ) -> Result<Self, TubeRefusal> {
        let window = TubeWindow::Join(next);
        let mut total = zero();
        let mut pairs = Vec::with_capacity(TUBE_BLOCKS);
        for (square, block) in squares.iter().zip(&previous.blocks) {
            total = exact.add(&total, square)?;
            let root = exact.admitted(sqrt_upper(square))?;
            let join = Radius::new(window, TubeAxis::Join, root);
            pairs.push((block.envelope.at_join(next).sum(&join, exact)?, join));
        }
        let root = exact.admitted(sqrt_upper(&total))?;
        let join = Radius::new(window, TubeAxis::Join, root);
        Ok(Self {
            start: previous.envelope.at_join(next).sum(&join, exact)?,
            join,
            blocks: pairs,
        })
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
#[allow(clippy::large_enum_variant)] // One per cell; never moved in a loop.
pub enum RateCell {
    Bounded(ChannelCell<RateEnergy>),
    Unbounded(RateLoss),
}

/// One certified cell: its exact defect and both channels.
#[derive(Clone, Debug)]
pub struct TubeCell {
    defect: ResponseDefect,
    state: ChannelCell<StateEnergy>,
    rate: RateCell,
}

impl TubeCell {
    pub fn defect(&self) -> &ResponseDefect {
        &self.defect
    }
    pub fn state(&self) -> &ChannelCell<StateEnergy> {
        &self.state
    }
    pub fn rate(&self) -> &RateCell {
        &self.rate
    }
}

/// The continuum error tube of one receipt chain.
#[derive(Clone, Debug)]
pub struct ResponseTube {
    start: TubeStart,
    cells: Vec<TubeCell>,
}

/// `up((X^2 + I/4)^(1/2)) + up((D K/2)^(1/2))`: with `b = d^2/4`,
/// `k = (sum R kappa^2/2)^(1/2)`, `Z = (X^2 + int b)^(1/2) + int k` is a
/// supersolution of `E' <= b + 2 k E^(1/2)`, and `int k <= (D K/2)^(1/2)`.
/// Monotone in each argument.
pub(super) fn advance(
    exact: &mut Exact,
    start: &Rational,
    momentum: &Rational,
    duration: &Rational,
    kinematic: &Rational,
) -> Result<Rational, Capacity> {
    let first = absorbed(exact, start, momentum)?;
    let coupling = exact.mul(duration, kinematic)?;
    let coupling = exact.div(&coupling, &exact::integer(2))?;
    let second = exact.admitted(sqrt_upper(&coupling))?;
    exact.add(&first, &second)
}

/// The former bound `up((X^2 + I/4)^(1/2)) + up((2 D K)^(1/2))`, from the
/// supremum of `E^(1/2)` on the cell; kept to compare against [`advance`].
#[cfg(test)]
pub(super) fn advance_cauchy(
    exact: &mut Exact,
    start: &Rational,
    momentum: &Rational,
    duration: &Rational,
    kinematic: &Rational,
) -> Result<Rational, Capacity> {
    let first = absorbed(exact, start, momentum)?;
    let coupling = exact.mul(&exact::integer(2), duration)?;
    let coupling = exact.mul(&coupling, kinematic)?;
    let second = exact.admitted(sqrt_upper(&coupling))?;
    exact.add(&first, &second)
}

/// `up((X^2 + I/4)^(1/2))`: the start and the absorbed momentum defect.
fn absorbed(
    exact: &mut Exact,
    start: &Rational,
    momentum: &Rational,
) -> Result<Rational, Capacity> {
    let square = exact.mul(start, start)?;
    let quarter = exact.div(momentum, &exact::integer(4))?;
    let energy = exact.add(&square, &quarter)?;
    exact.admitted(sqrt_upper(&energy))
}

/// `||J||_E^2 = sum (m(J_W)/2 + m_t(J_B)/2 + R J_eta^2/2)` for a coefficient
/// difference, in the full fixed slot space of both operators.
pub(super) fn energy(
    exact: &mut Exact,
    constants: &Constants,
    left: &ExactField,
    right: &ExactField,
) -> Result<Rational, Capacity> {
    let mut total = zero();
    for block in block_energies(exact, constants, left, right)? {
        total = exact.add(&total, &block)?;
    }
    Ok(total)
}

/// The block energies `m(J_W)/2 + R J_eta^2/2` (poloidal) and `m_t(J_B)/2`
/// (transverse), in the order of [`TubeBlock::all`]; [`energy`] is their sum.
pub(super) fn block_energies(
    exact: &mut Exact,
    constants: &Constants,
    left: &ExactField,
    right: &ExactField,
) -> Result<Vec<Rational>, Capacity> {
    let (h, rho) = (&constants.depth, &constants.density);
    let mass = exact.mul(rho, h)?;
    let two = exact::integer(2);
    let mut blocks = Vec::with_capacity(TUBE_BLOCKS);
    for (mode, constant) in constants.modes.iter().enumerate() {
        for phase in 0..2 {
            let mut jump = Vec::with_capacity(SLOTS);
            for slot in 0..SLOTS {
                jump.push(exact.sub(&left[mode][phase][slot], &right[mode][phase][slot])?);
            }
            let mut w = vec![zero(); MAX_VERTICAL + 2];
            let mut b = vec![zero(); MAX_VERTICAL + 1];
            for i in 0..MAX_VERTICAL {
                for (power, out) in w.iter_mut().enumerate() {
                    let shape = super::defect::basis_coefficient(i, power, false);
                    *out = exact.fma(out, &jump[i], &shape)?;
                }
                for (power, out) in b.iter_mut().enumerate() {
                    let shape = super::defect::basis_coefficient(i, power, true);
                    *out = exact.fma(out, &jump[MAX_VERTICAL + i], &shape)?;
                }
            }
            let slope = exact::derivative(exact, &w)?;
            let value = exact::square_integral(exact, &w)?;
            let gradient = exact::square_integral(exact, &slope)?;
            let gradient = exact.div(&gradient, &constant.relative)?;
            let kinetic = exact.add(&value, &gradient)?;
            let kinetic = exact.mul(&mass, &kinetic)?;
            let transverse = exact::square_integral(exact, &b)?;
            let transverse = exact.mul(&transverse, &constant.square)?;
            let transverse = exact.mul(&mass, &transverse)?;
            let height = &jump[2 * MAX_VERTICAL];
            let potential = exact.mul(height, height)?;
            let potential = exact.mul(&constant.restoring, &potential)?;
            let poloidal = exact.add(&kinetic, &potential)?;
            blocks.push(exact.div(&poloidal, &two)?);
            blocks.push(exact.div(&transverse, &two)?);
        }
    }
    debug_assert_eq!(blocks.len(), TUBE_BLOCKS);
    Ok(blocks)
}

fn charge(budget: &mut Budget) -> Result<(), TubeRefusal> {
    match budget.charge_core(TUBE_EXTEND_WORK) {
        Ok(()) => Ok(()),
        Err(BudgetCoreFailure::Work) => Err(TubeRefusal::Budget),
        Err(BudgetCoreFailure::Cancelled) => Err(TubeRefusal::Cancelled),
    }
}

fn zero_field() -> ExactField {
    vec![vec![vec![zero(); SLOTS]; 2]; MODES]
}

fn same_identity_parameters(left: &CellIdentity, right: &CellIdentity) -> bool {
    left.parameters == right.parameters
}

fn rest_loads(identity: &CellIdentity) -> bool {
    identity.start_load.iter().all(|load| {
        load.normal
            .iter()
            .chain(load.shear.iter().flatten())
            .all(|value| *value == 0.0)
    })
}

impl ResponseTube {
    pub fn new(start: TubeStart) -> Result<Self, TubeRefusal> {
        if let TubeStart::Supplied { state, rate } = &start
            && (is_negative(state) || rate.as_ref().is_some_and(is_negative))
        {
            return Err(TubeRefusal::Premise);
        }
        Ok(Self {
            start,
            cells: Vec::new(),
        })
    }

    pub fn start(&self) -> &TubeStart {
        &self.start
    }

    pub fn cells(&self) -> &[TubeCell] {
        &self.cells
    }

    /// Appends the next cell of the chain. Precharges [`TUBE_EXTEND_WORK`];
    /// every refusal leaves the tube unchanged.
    pub fn extend(
        &mut self,
        defect: ResponseDefect,
        budget: &mut Budget,
    ) -> Result<&TubeCell, TubeRefusal> {
        let index = self.cells.len();
        if let Some(first) = self.cells.first()
            && !same_identity_parameters(&first.defect.identity, &defect.identity)
        {
            return Err(TubeRefusal::Parameters);
        }
        if let Some(last) = self.cells.last()
            && last.defect.identity.end != defect.identity.start
        {
            return Err(TubeRefusal::Clock { cell: index });
        }
        charge(budget)?;
        let mut exact = Exact::new(exact::CAPACITY_BITS);
        let (state, rate) = self.entries(&mut exact, &defect)?;
        let state = channel(&mut exact, &defect, index, state)?;
        let rate = match rate {
            Err(loss) => RateCell::Unbounded(loss),
            Ok(entry) => RateCell::Bounded(channel(&mut exact, &defect, index, entry)?),
        };
        debug_assert!(exact.ops <= TUBE_EXTEND_WORK, "{}", exact.ops);
        self.cells.push(TubeCell {
            defect,
            state,
            rate,
        });
        Ok(&self.cells[index])
    }

    /// Both channels' entries at `Join(index)`; the rate's only while it
    /// stays bounded.
    #[allow(clippy::type_complexity)] // One private two-channel result.
    fn entries(
        &self,
        exact: &mut Exact,
        defect: &ResponseDefect,
    ) -> Result<(Entry<StateEnergy>, Result<Entry<RateEnergy>, RateLoss>), TubeRefusal> {
        let index = self.cells.len();
        let window = TubeWindow::Join(index);
        let constants = &defect.constants;
        let Some(last) = self.cells.last() else {
            if self.start == TubeStart::Rest
                && energy(exact, constants, &defect.traces[0][0], &zero_field())? != zero()
            {
                return Err(TubeRefusal::NotRest);
            }
            // A supplied radius bounds every block's root as well.
            let uniform = |value: &Rational| vec![value.clone(); TUBE_BLOCKS];
            let state = match &self.start {
                TubeStart::Rest => Entry::initial(exact, window, zero(), uniform(&zero()))?,
                TubeStart::Supplied { state, .. } => {
                    Entry::initial(exact, window, state.clone(), uniform(state))?
                }
            };
            let rate = match &self.start {
                TubeStart::Rest if !rest_loads(&defect.identity) => Err(RateLoss::InitialLoad),
                TubeStart::Rest => {
                    let squares =
                        block_energies(exact, constants, &defect.traces[1][0], &zero_field())?;
                    let mut total = zero();
                    let mut roots = Vec::with_capacity(TUBE_BLOCKS);
                    for square in &squares {
                        total = exact.add(&total, square)?;
                        roots.push(exact.admitted(sqrt_upper(square))?);
                    }
                    let initial = exact.admitted(sqrt_upper(&total))?;
                    Ok(Entry::initial(exact, window, initial, roots)?)
                }
                TubeStart::Supplied { rate: None, .. } => Err(RateLoss::InitialRate),
                TubeStart::Supplied {
                    rate: Some(rate), ..
                } => Ok(Entry::initial(exact, window, rate.clone(), uniform(rate))?),
            };
            return Ok((state, rate));
        };
        let previous = &last.defect;
        let squares = block_energies(
            exact,
            constants,
            &previous.traces[0][1],
            &defect.traces[0][0],
        )?;
        let state = Entry::carried(exact, index, &last.state, &squares)?;
        let rate = match &last.rate {
            RateCell::Unbounded(loss) => Err(*loss),
            RateCell::Bounded(_)
                if !same_loads(&previous.identity.end_load, &defect.identity.start_load) =>
            {
                Err(RateLoss::LoadJump { cell: index })
            }
            RateCell::Bounded(cell) => {
                let squares = block_energies(
                    exact,
                    constants,
                    &previous.traces[1][1],
                    &defect.traces[1][0],
                )?;
                Ok(Entry::carried(exact, index, cell, &squares)?)
            }
        };
        Ok((state, rate))
    }
}

/// The recursion on one channel of cell `index`: globally from the entry's
/// start, per block from the block starts with the block charges, and the
/// smaller of the global envelope and the blocks' `l^2` combination. The
/// choice compares two exact radii, never the error. The channel is `O`'s.
fn channel<O: EnergyChannel>(
    exact: &mut Exact,
    defect: &ResponseDefect,
    index: usize,
    entry: Entry<O>,
) -> Result<ChannelCell<O>, TubeRefusal> {
    let selected = O::CHANNEL;
    let window = TubeWindow::Cell(index);
    let upper = advance(
        exact,
        entry.start.upper(),
        defect.momentum(selected),
        defect.duration(),
        defect.kinematic(selected),
    )?;
    let global = Radius::new(window, TubeAxis::Envelope, upper);
    let mut blocks = Vec::with_capacity(TUBE_BLOCKS);
    for (block, (start, join)) in TubeBlock::all().zip(entry.blocks) {
        let (momentum, kinematic) = defect.block_charges(exact, selected, block)?;
        let upper = advance(
            exact,
            start.upper(),
            &momentum,
            defect.duration(),
            &kinematic,
        )?;
        blocks.push(BlockCell {
            start,
            join,
            envelope: Radius::new(window, TubeAxis::Envelope, upper),
        });
    }
    let combined = orthogonal_sum(exact, window, blocks.iter().map(|block| &block.envelope))?;
    let envelope = match combined.upper.cmp(&global.upper) {
        Ordering::Less => combined,
        _ => Radius::new(window, TubeAxis::Envelope, global.upper.clone()),
    };
    Ok(ChannelCell {
        start: entry.start,
        join: entry.join,
        global,
        blocks,
        envelope,
    })
}

/// The evidence tier of a presented quantity.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EvidenceTier {
    /// Holds in the finite model by construction or a stated theorem.
    FiniteModelTheorem,
    /// An exact computation of a derived bound under stated premises.
    CertifiedComputation,
    /// A numerical observation without a bound.
    Diagnostic,
}

/// A premise the tube's bounds rest on; none is checked by the tube itself.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TubePremise {
    /// The linear slab problem of the design note, with the receipts' affine traction.
    ContinuumProblem,
    /// Per-mode strong-form regularity of the continuum solution.
    Regularity,
    /// The continuum starts at rest.
    RestStart,
    /// The supplied initial state radius.
    SuppliedState,
    /// The supplied initial rate radius.
    SuppliedRate,
    /// The written derivation of the identity and bounds, not mechanised.
    Derivation,
}

/// Read-only certificate of a nonempty tube: final radii, premises, tier.
#[derive(Clone, Copy, Debug)]
pub struct ResponseTubeCertificate<'t> {
    tube: &'t ResponseTube,
}

impl<'t> ResponseTubeCertificate<'t> {
    pub fn tube(&self) -> &'t ResponseTube {
        self.tube
    }

    pub fn cells(&self) -> usize {
        self.tube.cells.len()
    }

    /// The state envelope on the last cell.
    pub fn state(&self) -> &'t Radius<StateEnergy> {
        &self.last().state.envelope
    }

    /// The rate envelope on the last cell, or why it is unbounded.
    pub fn rate(&self) -> Result<&'t Radius<RateEnergy>, RateLoss> {
        match &self.last().rate {
            RateCell::Bounded(cell) => Ok(&cell.envelope),
            RateCell::Unbounded(loss) => Err(*loss),
        }
    }

    fn last(&self) -> &'t TubeCell {
        match self.tube.cells.last() {
            Some(cell) => cell,
            None => unreachable!("a certificate exists only for a nonempty tube"),
        }
    }

    pub fn premises(&self) -> Vec<TubePremise> {
        let mut premises = vec![
            TubePremise::ContinuumProblem,
            TubePremise::Regularity,
            TubePremise::Derivation,
        ];
        match &self.tube.start {
            TubeStart::Rest => premises.push(TubePremise::RestStart),
            TubeStart::Supplied { rate, .. } => {
                premises.push(TubePremise::SuppliedState);
                if rate.is_some() {
                    premises.push(TubePremise::SuppliedRate);
                }
            }
        }
        premises
    }

    pub fn evidence(&self) -> EvidenceTier {
        EvidenceTier::CertifiedComputation
    }
}

impl ResponseTube {
    /// `None` for an empty tube, which bounds nothing.
    pub fn certificate(&self) -> Option<ResponseTubeCertificate<'_>> {
        (!self.cells.is_empty()).then_some(ResponseTubeCertificate { tube: self })
    }
}
