//! Cartesian curl of the finite reference-slab receipt polynomial.

use super::residual::arithmetic::{Capacity, Integer};
use super::{Budget, BudgetCoreFailure, CellLocalTime, Equation, MODES, Receipt, RowWords};
use crate::free_surface::phase::TurnCoordinate;
use crate::reference::Register;

mod kernel;

/// Number of least-significant-first limbs in a vorticity numerator.
pub const VORTICITY_NUMERATOR_LIMBS: usize = 292;
/// Number of least-significant-first limbs in a vorticity denominator.
pub const VORTICITY_DENOMINATOR_LIMBS: usize = 3;

/// Fixed work debit for the six original captures and exact modal curl.
///
/// It covers up to 96 time interpolants, 960 shape terms, 24 depth evaluations
/// and all physical scaling. A credit covers a scalar step or a scan of up to
/// 320 limbs. Point enclosure is a separate fixed-size readout of the result.
pub const VORTICITY_WORK_BOUND: u64 = 1 << 20;

type Numerator = Register<VORTICITY_NUMERATOR_LIMBS>;
type Denominator = Register<VORTICITY_DENOMINATOR_LIMBS>;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VorticityRefusal {
    Depth,
    Context,
    ArithmeticCapacity,
    Budget,
    Cancelled,
}

impl From<Capacity> for VorticityRefusal {
    fn from(_: Capacity) -> Self {
        Self::ArithmeticCapacity
    }
}

/// Original binary64 normalized depth `r` in `[0, 1]`, from bed to reference surface.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VorticityDepth {
    bits: u64,
}

impl VorticityDepth {
    /// Both signed zero words denote the bed and retain their original bits.
    pub fn from_bits(bits: u64) -> Result<Self, VorticityRefusal> {
        super::DetailDepth::from_bits(bits).map_err(|_| VorticityRefusal::Depth)?;
        Ok(Self { bits })
    }

    pub fn new(depth: f64) -> Result<Self, VorticityRefusal> {
        Self::from_bits(depth.to_bits())
    }

    pub const fn bits(self) -> u64 {
        self.bits
    }
}

/// Actual receipt rows in catalogue and cosine/sine order, with the admitted query words.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VorticityWords {
    pub rows: [[RowWords; 2]; MODES],
    pub depth: VorticityDepth,
    pub time: CellLocalTime,
}

/// Exact signed vorticity value in inverse seconds.
///
/// Its magnitude is `numerator * 2^binary_exponent / denominator`. The
/// denominator is positive, and the representation need not be reduced.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VorticityCoefficient {
    signed_numerator: Integer<VORTICITY_NUMERATOR_LIMBS>,
    denominator: Denominator,
    binary_exponent: i32,
}

impl VorticityCoefficient {
    pub const fn is_negative(&self) -> bool {
        self.signed_numerator.negative
    }

    pub const fn numerator(&self) -> &Numerator {
        &self.signed_numerator.magnitude
    }

    pub const fn denominator(&self) -> &Denominator {
        &self.denominator
    }

    pub const fn binary_exponent(&self) -> i32 {
        self.binary_exponent
    }
}

/// One catalogue wave's exact Cartesian vorticity coefficients in `(x, y, z)` order.
///
/// The coefficients multiply `sqrt(2) * cos(2 pi n·turns)` and
/// `sqrt(2) * sin(2 pi n·turns)` in the slab's orthonormal real phases.
#[derive(Debug, PartialEq, Eq)]
pub struct VorticityMode {
    wave: [i32; 2],
    cosine: [VorticityCoefficient; 3],
    sine: [VorticityCoefficient; 3],
}

impl VorticityMode {
    pub const fn wave(&self) -> [i32; 2] {
        self.wave
    }

    pub const fn cosine(&self) -> &[VorticityCoefficient; 3] {
        &self.cosine
    }

    pub const fn sine(&self) -> &[VorticityCoefficient; 3] {
        &self.sine
    }
}

/// Closed Cartesian component interval with exact rational endpoints in inverse seconds.
#[derive(Debug, PartialEq, Eq)]
pub struct VorticityInterval {
    lower: VorticityCoefficient,
    upper: VorticityCoefficient,
}

impl VorticityInterval {
    pub const fn lower(&self) -> &VorticityCoefficient {
        &self.lower
    }

    pub const fn upper(&self) -> &VorticityCoefficient {
        &self.upper
    }
}

/// Point enclosure of the reference-slab curl at the modal reading's depth and time.
#[derive(Debug, PartialEq, Eq)]
pub struct VorticityPoint {
    coordinates: [TurnCoordinate; 2],
    depth: VorticityDepth,
    time: CellLocalTime,
    components: [VorticityInterval; 3],
}

impl VorticityPoint {
    pub const fn coordinates(&self) -> [TurnCoordinate; 2] {
        self.coordinates
    }

    pub const fn depth(&self) -> VorticityDepth {
        self.depth
    }

    pub const fn time(&self) -> CellLocalTime {
        self.time
    }

    /// Point intervals in `(x, y, z)` order.
    pub const fn components(&self) -> &[VorticityInterval; 3] {
        &self.components
    }
}

/// Exact modal curl borrowing the receipt that supplied its original words.
#[derive(Debug)]
#[must_use = "the reading borrows the receipt that supplied its operands"]
pub struct Vorticity<'r, 'o> {
    receipt: &'r Receipt<'o>,
    words: VorticityWords,
    modes: Box<[VorticityMode; MODES]>,
}

impl<'r, 'o> Vorticity<'r, 'o> {
    pub const fn receipt(&self) -> &'r Receipt<'o> {
        self.receipt
    }

    pub const fn words(&self) -> &VorticityWords {
        &self.words
    }

    pub fn mode(&self, mode: usize) -> Option<&VorticityMode> {
        self.modes.get(mode)
    }

    /// Enclose all three components at exact fractions of the horizontal period
    /// `2 pi / k0`. The Q48 phase intervals are composed with the signed modal
    /// coefficients using exact rational arithmetic.
    pub fn point(
        &self,
        coordinates: [TurnCoordinate; 2],
    ) -> Result<VorticityPoint, VorticityRefusal> {
        let components = kernel::evaluate_point(&self.modes, coordinates)?;
        Ok(VorticityPoint {
            coordinates,
            depth: self.words.depth,
            time: self.words.time,
            components,
        })
    }
}

fn charge(budget: &mut Budget, work: u64) -> Result<(), VorticityRefusal> {
    match budget.charge_core(work) {
        Ok(()) => Ok(()),
        Err(BudgetCoreFailure::Work) => Err(VorticityRefusal::Budget),
        Err(BudgetCoreFailure::Cancelled) => Err(VorticityRefusal::Cancelled),
    }
}

fn capture(receipt: &Receipt<'_>, mode: usize, phase: usize) -> Result<RowWords, VorticityRefusal> {
    match receipt.capture(mode, phase, 0, Equation::Kinematic) {
        Some(row) => Ok(row),
        None => Err(VorticityRefusal::Context),
    }
}

fn capture_words(
    receipt: &Receipt<'_>,
    depth: VorticityDepth,
    time: CellLocalTime,
) -> Result<VorticityWords, VorticityRefusal> {
    Ok(VorticityWords {
        rows: [
            [capture(receipt, 0, 0)?, capture(receipt, 0, 1)?],
            [capture(receipt, 1, 0)?, capture(receipt, 1, 1)?],
            [capture(receipt, 2, 0)?, capture(receipt, 2, 1)?],
        ],
        depth,
        time,
    })
}

impl<'o> Receipt<'o> {
    /// Evaluate the Cartesian curl of this receipt's finite velocity polynomial.
    ///
    /// The curl uses physical spatial derivatives, including `∂z = ∂r / h`.
    /// Time is the exact local fraction of the cell and the Radau middle vertex
    /// is at `1/3`. The recorded clocks accompany the original words as provenance.
    /// Cancellation is checked after the fixed debit and before return.
    pub fn vorticity(
        &self,
        depth: VorticityDepth,
        time: CellLocalTime,
        budget: &mut Budget,
    ) -> Result<Vorticity<'_, 'o>, VorticityRefusal> {
        charge(budget, VORTICITY_WORK_BOUND)?;
        let words = capture_words(self, depth, time)?;
        let modes = Box::new(kernel::evaluate(&words)?);
        charge(budget, 0)?;
        Ok(Vorticity {
            receipt: self,
            words,
            modes,
        })
    }
}
