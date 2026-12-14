//! Source-bound accuracy of a finite, partially covered shutter.
//!
//! This profile retains the producer's primary normal mode. A readout denotes
//! the exact signed phase exposure followed by a fixed rectangular height or
//! unit-axis slope functional. It does not evaluate trigonometry or authenticate
//! physical preparation, source mismatch, calibration, or model discrepancy.

use super::{CellCharge, CellReceipt, CellReconstruction, InitialCore, Producer, UpdateBudget};
use crate::reference::free_surface as arithmetic;

const CELLS: usize = super::WINDOW_CELLS;
const Q32: u128 = 1_u128 << 32;

/// Unnormalized original and retained masses on one uniform 1/32-second cell.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CellMass {
    pub original: u32,
    pub covered: u32,
}

/// Refusal of the finite representation or of an absent interpretation premise.
/// This is not a physical lower bound or a claim that the tolerance is exceeded.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OutsideContract {
    EmptyShutter,
    WorkLimit,
    Coverage,
    ZeroOriginalMass,
    IncompleteHistory,
    Rectangle,
    MissingInitialBound,
    MissingLoadMismatch,
    MissingPhysicalDiscrepancy,
    RootWitness,
    Arithmetic,
}

/// A fixed finite cell-density shutter, retaining its original denominator.
#[derive(Debug)]
pub struct Shutter {
    cells: [CellMass; CELLS],
    length: usize,
    original: u64,
    covered: u64,
}

impl Shutter {
    pub fn new(cells: &[CellMass]) -> Result<Self, OutsideContract> {
        if cells.is_empty() {
            return Err(OutsideContract::EmptyShutter);
        }
        if cells.len() > CELLS {
            return Err(OutsideContract::WorkLimit);
        }
        let mut stored = [CellMass {
            original: 0,
            covered: 0,
        }; CELLS];
        let mut original = 0_u64;
        let mut covered = 0_u64;
        let mut index = 0;
        while index < cells.len() {
            let cell = cells[index];
            if cell.covered > cell.original {
                return Err(OutsideContract::Coverage);
            }
            original += u64::from(cell.original);
            covered += u64::from(cell.covered);
            stored[index] = cell;
            index += 1;
        }
        if original == 0 {
            return Err(OutsideContract::ZeroOriginalMass);
        }
        Ok(Self {
            cells: stored,
            length: cells.len(),
            original,
            covered,
        })
    }

    pub fn cells(&self) -> &[CellMass] {
        &self.cells[..self.length]
    }

    pub fn original_mass(&self) -> u64 {
        self.original
    }
    pub fn covered_mass(&self) -> u64 {
        self.covered
    }
    pub fn missing_mass(&self) -> u64 {
        self.original - self.covered
    }
}

/// Endpoints in exact Q16 radians. The footprint is fixed for the whole shutter.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Rectangle {
    lower: [i32; 2],
    upper: [i32; 2],
}

impl Rectangle {
    pub fn new(lower: [i32; 2], upper: [i32; 2]) -> Result<Self, OutsideContract> {
        if lower[0] >= upper[0] || lower[1] >= upper[1] {
            return Err(OutsideContract::Rectangle);
        }
        Ok(Self { lower, upper })
    }

    pub fn lower_q16(self) -> [i32; 2] {
        self.lower
    }
    pub fn upper_q16(self) -> [i32; 2] {
        self.upper
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Footprint {
    Rectangle(Rectangle),
    /// The exact normalized `[0,2*pi]^2` patch; no rounded width stands for 2*pi.
    WholePeriod,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Observable {
    Height,
    SlopeX,
    SlopeY,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum InitialBound {
    /// Full-X distance from the source before its first possible chart event.
    BeforeFirstEvent { radius_q32: u32 },
    /// Full-X distance from the source immediately after that first event.
    AfterFirstEvent { radius_q32: u32 },
}

/// Required state interpretation bounds for a primary-mode vector slope envelope.
/// Admission checks the arithmetic, not the truth of these external bounds.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StatePremises {
    pub initial: InitialBound,
    /// Upper bound for sqrt(1/2 * integral ||announced - external||_(V')^2).
    pub load_mismatch_q32: u32,
    /// Witness S/2^32 >= sqrt(I^2 + accumulated source residual / 2^81).
    pub residual_root_q32: u32,
}

/// Declared interpretation bounds. Admission checks their finite arithmetic only.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Premises {
    pub initial: Option<InitialBound>,
    /// Upper bound for sqrt(1/2 * integral ||announced - external||_(V')^2).
    pub load_mismatch_q32: Option<u32>,
    /// Independent scalar observation discrepancy beyond the prescribed model.
    pub physical_discrepancy_q32: Option<u32>,
    /// Witness S/2^32 >= sqrt(I^2 + accumulated source residual / 2^81).
    pub residual_root_q32: u32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Request {
    pub footprint: Footprint,
    pub observable: Observable,
    pub premises: Premises,
    /// Accuracy tolerance in the observation's height or unit-axis slope units.
    pub tolerance_q32: u64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AdvanceError {
    Producer(super::Error),
    OutsideContract(OutsideContract),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Accumulation {
    phase0: arithmetic::Signed,
    phase1: arithmetic::Signed,
    forcing_q80: u128,
    residual_q80: u128,
    kinematic_q64: u128,
    jump_q64: u128,
    first_jump_q64: u64,
    height_q32: u64,
}

fn add(left: u128, right: u128) -> Result<u128, OutsideContract> {
    match left.checked_add(right) {
        Some(sum) => Ok(sum),
        None => Err(OutsideContract::Arithmetic),
    }
}

fn multiply(left: u128, right: u128) -> Result<u128, OutsideContract> {
    match left.checked_mul(right) {
        Some(product) => Ok(product),
        None => Err(OutsideContract::Arithmetic),
    }
}

/// Upward division, avoiding an overflowing numerator+denominator-1.
#[allow(clippy::manual_is_multiple_of)] // Keep the extracted arithmetic in primitive operations.
fn ceil_div(numerator: u128, denominator: u128) -> Result<u128, OutsideContract> {
    if denominator == 0 {
        return Err(OutsideContract::Arithmetic);
    }
    let quotient = numerator / denominator;
    if numerator % denominator == 0 {
        Ok(quotient)
    } else {
        add(quotient, 1)
    }
}

fn narrow(value: u128) -> Result<u64, OutsideContract> {
    if value > u128::from(u64::MAX) {
        Err(OutsideContract::Arithmetic)
    } else {
        Ok(value as u64)
    }
}

fn add_word(
    sum: arithmetic::Signed,
    word: u64,
    weight: u32,
) -> Result<arithmetic::Signed, OutsideContract> {
    let decoded = arithmetic::decode(word);
    let magnitude = multiply(decoded.magnitude, u128::from(weight))?;
    match arithmetic::add(
        sum,
        arithmetic::Signed {
            negative: decoded.negative,
            magnitude,
        },
    ) {
        Ok(sum) => Ok(sum),
        Err(_) => Err(OutsideContract::Arithmetic),
    }
}

impl Accumulation {
    const ZERO: Self = Self {
        phase0: arithmetic::Signed {
            negative: false,
            magnitude: 0,
        },
        phase1: arithmetic::Signed {
            negative: false,
            magnitude: 0,
        },
        forcing_q80: 0,
        residual_q80: 0,
        kinematic_q64: 0,
        jump_q64: 0,
        first_jump_q64: 0,
        height_q32: 0,
    };

    fn record(
        mut self,
        r: &CellReconstruction,
        charge: CellCharge,
        weight: u32,
        first: bool,
    ) -> Result<Self, OutsideContract> {
        self.phase0 = add_word(self.phase0, r.eta_start.words[0], weight)?;
        self.phase0 = add_word(self.phase0, r.eta_end.words[0], weight)?;
        self.phase1 = add_word(self.phase1, r.eta_start.words[1], weight)?;
        self.phase1 = add_word(self.phase1, r.eta_end.words[1], weight)?;
        let before = add(
            arithmetic::decode(r.eta_start.words[0]).magnitude,
            arithmetic::decode(r.eta_start.words[1]).magnitude,
        )?;
        let after = add(
            arithmetic::decode(r.eta_end.words[0]).magnitude,
            arithmetic::decode(r.eta_end.words[1]).magnitude,
        )?;
        let maximum = if before > after { before } else { after };
        let height = narrow(ceil_div(maximum, 1 << 12)?)?;
        if height > self.height_q32 {
            self.height_q32 = height;
        }
        self.forcing_q80 = add(self.forcing_q80, charge.forcing_squared)?;
        self.residual_q80 = add(self.residual_q80, charge.residual_squared)?;
        self.kinematic_q64 = add(self.kinematic_q64, u128::from(charge.kinematic))?;
        self.jump_q64 = add(self.jump_q64, u128::from(charge.jump))?;
        if first {
            self.first_jump_q64 = charge.jump;
        }
        Ok(self)
    }
}

/// One privately owned producer and the exact successful prefix of a fixed shutter.
/// The bounded ordinal is independent of the producer's wrapping packet sequence.
#[derive(Debug)]
pub struct History {
    producer: Producer,
    start: InitialCore,
    shutter: Shutter,
    completed: usize,
    accumulation: Accumulation,
}

impl History {
    pub fn new(producer: Producer, shutter: Shutter) -> Self {
        let start = producer.current;
        Self {
            producer,
            start,
            shutter,
            completed: 0,
            accumulation: Accumulation::ZERO,
        }
    }

    pub fn producer(&self) -> &Producer {
        &self.producer
    }
    pub fn start(&self) -> InitialCore {
        self.start
    }
    pub fn shutter(&self) -> &Shutter {
        &self.shutter
    }
    pub fn completed(&self) -> usize {
        self.completed
    }

    /// Return continuation authority after abandoning or completing the shutter.
    pub fn into_producer(self) -> Producer {
        self.producer
    }

    /// Stage observation accounting before committing the actual prepared cell.
    /// Refusal preserves the successful prefix; the producer's attempt stays spent.
    pub fn advance(
        &mut self,
        bytes: &[u8],
        budget: &mut UpdateBudget,
    ) -> Result<CellReceipt, AdvanceError> {
        if self.completed >= self.shutter.length {
            return Err(AdvanceError::OutsideContract(OutsideContract::WorkLimit));
        }
        let prepared = match self.producer.prepare(bytes, budget) {
            Ok(prepared) => prepared,
            Err(error) => return Err(AdvanceError::Producer(error)),
        };
        let next = match self.accumulation.record(
            &prepared.reconstruction,
            prepared.charge,
            self.shutter.cells[self.completed].covered,
            self.completed == 0,
        ) {
            Ok(next) => next,
            Err(error) => return Err(AdvanceError::OutsideContract(error)),
        };
        let receipt = prepared.commit();
        self.accumulation = next;
        self.completed += 1;
        Ok(receipt)
    }

    /// Accuracy of the denoted rectangular source readout, conditionally on the
    /// declared full-state, load and physical interpretation premises.
    pub fn accuracy(&self, request: Request) -> Accuracy<'_> {
        match self.accuracy_data(request) {
            Ok(data) => {
                let reading = Reading {
                    history: self,
                    request,
                    data,
                };
                if data.total_q32 < request.tolerance_q32 {
                    Accuracy::Pass(reading)
                } else {
                    Accuracy::Inconclusive(reading)
                }
            }
            Err(error) => Accuracy::OutsideContract(error),
        }
    }

    /// Uniform vector slope bounds for the actual primary-mode history.
    /// Initial and load interpretations remain required even at zero coverage.
    pub fn slope_envelope(
        &self,
        premises: StatePremises,
    ) -> Result<PrimarySlopeEnvelope<'_>, OutsideContract> {
        if self.completed != self.shutter.length {
            return Err(OutsideContract::IncompleteHistory);
        }
        let (initial, jumps) = self.selected_initial(Some(premises.initial))?;
        let state = self.state_radius(
            initial,
            jumps,
            premises.load_mismatch_q32,
            premises.residual_root_q32,
        )?;
        let error = narrow(multiply(state, 2)?)?;
        let reference = narrow(multiply(
            add(u128::from(self.accumulation.height_q32), state)?,
            2,
        )?)?;
        Ok(PrimarySlopeEnvelope {
            history: self,
            premises,
            error: UniformVectorSlopeErrorQ32 { value: error },
            reference: UniformVectorSlopeReferenceQ32 { value: reference },
        })
    }

    fn selected_initial(
        &self,
        initial: Option<InitialBound>,
    ) -> Result<(u32, u128), OutsideContract> {
        match initial {
            Some(InitialBound::BeforeFirstEvent { radius_q32 }) => {
                Ok((radius_q32, self.accumulation.jump_q64))
            }
            Some(InitialBound::AfterFirstEvent { radius_q32 }) => {
                match self
                    .accumulation
                    .jump_q64
                    .checked_sub(u128::from(self.accumulation.first_jump_q64))
                {
                    Some(jumps) => Ok((radius_q32, jumps)),
                    None => Err(OutsideContract::Arithmetic),
                }
            }
            None => Err(OutsideContract::MissingInitialBound),
        }
    }

    fn state_radius(
        &self,
        initial: u32,
        jumps: u128,
        mismatch: u32,
        root: u32,
    ) -> Result<u128, OutsideContract> {
        let root = u128::from(root);
        let initial = u128::from(initial);
        let needed = add(
            multiply(multiply(initial, initial)?, 1 << 17)?,
            self.accumulation.residual_q80,
        )?;
        if multiply(multiply(root, root)?, 1 << 17)? < needed {
            return Err(OutsideContract::RootWitness);
        }
        let defects = ceil_div(add(self.accumulation.kinematic_q64, jumps)?, Q32)?;
        add(add(root, defects)?, u128::from(mismatch))
    }

    fn accuracy_data(&self, request: Request) -> Result<AccuracyData, OutsideContract> {
        if self.completed != self.shutter.length {
            return Err(OutsideContract::IncompleteHistory);
        }
        let physical = match request.premises.physical_discrepancy_q32 {
            Some(bound) => u64::from(bound),
            None => return Err(OutsideContract::MissingPhysicalDiscrepancy),
        };
        if matches!(request.footprint, Footprint::WholePeriod)
            || matches!(request.observable, Observable::SlopeY)
        {
            return Ok(AccuracyData {
                state_q32: None,
                covered_q32: 0,
                missing_q32: 0,
                physical_q32: physical,
                total_q32: physical,
            });
        }
        let (initial, jumps) = self.selected_initial(request.premises.initial)?;
        let mismatch = match request.premises.load_mismatch_q32 {
            Some(bound) => bound,
            None => return Err(OutsideContract::MissingLoadMismatch),
        };
        let state =
            self.state_radius(initial, jumps, mismatch, request.premises.residual_root_q32)?;
        // Each normalized rectangular primary-mode height/unit-axis-slope row
        // has norm at most 2. Physical model discrepancy is already scalar.
        let covered = multiply(
            ceil_div(
                multiply(state, u128::from(self.shutter.covered))?,
                u128::from(self.shutter.original),
            )?,
            2,
        )?;
        let missing = multiply(
            ceil_div(
                multiply(
                    add(u128::from(self.accumulation.height_q32), state)?,
                    u128::from(self.shutter.original - self.shutter.covered),
                )?,
                u128::from(self.shutter.original),
            )?,
            2,
        )?;
        let total = add(add(covered, missing)?, u128::from(physical))?;
        let state_q32 = narrow(state)?;
        Ok(AccuracyData {
            state_q32: Some(state_q32),
            covered_q32: narrow(covered)?,
            missing_q32: narrow(missing)?,
            physical_q32: physical,
            total_q32: narrow(total)?,
        })
    }
}

#[derive(Clone, Copy, Debug)]
struct AccuracyData {
    state_q32: Option<u64>,
    covered_q32: u64,
    missing_q32: u64,
    physical_q32: u64,
    total_q32: u64,
}

/// Q32 uniform Euclidean vector slope error against the admitted primary model.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct UniformVectorSlopeErrorQ32 {
    value: u64,
}

impl UniformVectorSlopeErrorQ32 {
    pub fn raw(self) -> u64 {
        self.value
    }
}

/// Q32 uniform Euclidean vector slope magnitude of the reference solution.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct UniformVectorSlopeReferenceQ32 {
    value: u64,
}

impl UniformVectorSlopeReferenceQ32 {
    pub fn raw(self) -> u64 {
        self.value
    }
}

/// Conditional vector slope evidence borrowing one exact completed history.
/// It does not authenticate a physical vector discrepancy or choose a target.
///
/// ```compile_fail
/// use navier::free_surface::observation::{History, StatePremises};
/// fn stale(history: History, premises: StatePremises) {
///     let envelope = history.slope_envelope(premises).unwrap();
///     let _producer = history.into_producer();
///     println!("{}", envelope.uniform_error_q32().raw());
/// }
/// ```
#[derive(Debug)]
pub struct PrimarySlopeEnvelope<'a> {
    history: &'a History,
    premises: StatePremises,
    error: UniformVectorSlopeErrorQ32,
    reference: UniformVectorSlopeReferenceQ32,
}

impl PrimarySlopeEnvelope<'_> {
    pub fn history(&self) -> &History {
        self.history
    }
    pub fn premises(&self) -> StatePremises {
        self.premises
    }
    pub fn uniform_error_q32(&self) -> UniformVectorSlopeErrorQ32 {
        self.error
    }
    pub fn uniform_reference_q32(&self) -> UniformVectorSlopeReferenceQ32 {
        self.reference
    }
    pub fn original_mass(&self) -> u64 {
        self.history.shutter.original
    }
    pub fn covered_mass(&self) -> u64 {
        self.history.shutter.covered
    }
    pub fn missing_mass(&self) -> u64 {
        self.history.shutter.original - self.history.shutter.covered
    }
}

/// Exact signed numerator; divide by original_mass*2^45 for the phase exposure.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PhaseNumerator {
    pub negative: bool,
    pub magnitude: u128,
}

/// A lifetime-bound accuracy result. No numeric trigonometric scalar is asserted.
///
/// ```compile_fail
/// use navier::free_surface::{UpdateBudget, observation::{History, Request, Accuracy}};
/// fn stale(mut history: History, request: Request, bytes: &[u8], budget: &mut UpdateBudget) {
///     let reading = history.accuracy(request);
///     let _ = history.advance(bytes, budget);
///     if let Accuracy::Pass(reading) = reading { println!("{}", reading.accuracy_radius_q32()); }
/// }
/// ```
pub struct Reading<'a> {
    history: &'a History,
    request: Request,
    data: AccuracyData,
}

impl Reading<'_> {
    pub fn history(&self) -> &History {
        self.history
    }
    pub fn request(&self) -> Request {
        self.request
    }
    pub fn phase_numerators(&self) -> [PhaseNumerator; 2] {
        [
            PhaseNumerator {
                negative: self.history.accumulation.phase0.negative,
                magnitude: self.history.accumulation.phase0.magnitude,
            },
            PhaseNumerator {
                negative: self.history.accumulation.phase1.negative,
                magnitude: self.history.accumulation.phase1.magnitude,
            },
        ]
    }
    pub fn source_forcing_squared_q80(&self) -> u128 {
        self.history.accumulation.forcing_q80
    }
    pub fn source_residual_squared_q80(&self) -> u128 {
        self.history.accumulation.residual_q80
    }
    /// Full-state error bound when needed by this observation. Exact model-null
    /// requests establish no state bound and return `None`.
    pub fn state_error_q32(&self) -> Option<u64> {
        self.data.state_q32
    }
    /// Scalar observation contribution from the covered mass, including row norm.
    pub fn covered_error_q32(&self) -> u64 {
        self.data.covered_q32
    }
    /// Scalar observation contribution from missing mass, with original normalization.
    pub fn missing_error_q32(&self) -> u64 {
        self.data.missing_q32
    }
    pub fn physical_error_q32(&self) -> u64 {
        self.data.physical_q32
    }
    pub fn accuracy_radius_q32(&self) -> u64 {
        self.data.total_q32
    }
}

pub enum Accuracy<'a> {
    Pass(Reading<'a>),
    Inconclusive(Reading<'a>),
    OutsideContract(OutsideContract),
}

#[cfg(test)]
mod tests;
