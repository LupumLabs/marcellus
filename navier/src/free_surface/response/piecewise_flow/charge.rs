//! Exact assessment of the actual stored T9 reference and proposed dual words.
//!
//! This namespace is independent of the floating solver. A successful native
//! return is exact arithmetic; source-derived and analytic qualification are
//! separate obligations until their new proof lanes are completed.

use super::{DepthDescriptorV1, MODES, PiecewiseCellWordsV1};
use crate::reference::{NonZeroRegister, Register};

mod arithmetic;
mod history;
pub mod kernel;
mod polynomial;
mod proposer;
pub mod radius;

pub use history::{
    AssessedPiecewisePrepared, CheckedPiecewiseReceipt, ConditionalHistory, ExactPhysicalTime,
    HistoryAcceptance, InitialDiscrepancyAssumption, TractionJoin,
};
pub use proposer::PiecewiseDualPlan;

/// Source storage allowance, including cached numerical plans and bounded
/// exact-check scratch. It does not bound allocator metadata or process RSS.
pub const PIECEWISE_CHARGE_WORKSPACE_BYTES: usize = 1 << 22;
pub const PIECEWISE_DUAL_SETUP_WORK: u64 = 1 << 27;
pub const PIECEWISE_DUAL_PROPOSAL_WORK: u64 = 1 << 26;
pub const PIECEWISE_CELL_CHARGE_WORK: u64 = 1 << 35;
pub const PIECEWISE_RADIUS_PROPOSAL_WORK: u64 = 1 << 27;
pub const PIECEWISE_RADIUS_CHECK_WORK: u64 = 1 << 25;

#[derive(Clone, Copy, Debug)]
pub struct PiecewiseChargeLimits {
    pub workspace_bytes: usize,
}
impl Default for PiecewiseChargeLimits {
    fn default() -> Self {
        Self {
            workspace_bytes: PIECEWISE_CHARGE_WORKSPACE_BYTES,
        }
    }
}

#[derive(Debug, thiserror::Error)]
pub enum PiecewiseChargeError {
    #[error(transparent)]
    Flow(#[from] super::PiecewiseFlowError),
    #[error(transparent)]
    Charge(#[from] ChargeRefusal),
    #[error(transparent)]
    Radius(#[from] radius::RadiusRefusal),
    #[error("piecewise charge workspace needs {required} bytes; limit is {limit}")]
    Storage { required: usize, limit: usize },
    #[error("initial discrepancy assumption does not match the native snapshot")]
    InitialAssumption,
    #[error("conditional history binding mismatch: {0}")]
    History(&'static str),
    #[error("continuous traction join differs; declare the finite jump explicitly")]
    LoadJoin,
    #[error("no endpoint energy witness is available")]
    NoWitness,
}

fn admit_limits(limits: PiecewiseChargeLimits) -> Result<(), PiecewiseChargeError> {
    if limits.workspace_bytes < PIECEWISE_CHARGE_WORKSPACE_BYTES {
        return Err(PiecewiseChargeError::Storage {
            required: PIECEWISE_CHARGE_WORKSPACE_BYTES,
            limit: limits.workspace_bytes,
        });
    }
    Ok(())
}

/// Correct binary64 rounding for a diagnostic dyadic, without an intermediate
/// floating power that can underflow before multiplication. Exact decisions
/// never call this conversion.
fn diagnostic_dyadic<const N: usize>(
    magnitude: &Register<N>,
    negative: bool,
    shift_to_product_units: usize,
) -> Option<f64> {
    use crate::reference::encoding::{BinaryFormat, Sign};
    if let Some(bit) = magnitude.highest_bit()
        && bit.limb() * 64 + bit.bit() as usize + shift_to_product_units >= 66 * 64
    {
        return None;
    }
    let limbs = std::array::from_fn(|i| magnitude.shifted_limb(shift_to_product_units, i));
    let sign = if negative {
        Sign::Negative
    } else {
        Sign::Positive
    };
    let bits = BinaryFormat::Binary64
        .round_product_units(sign, &Register::from_limbs(limbs))
        .to_bits();
    let value = f64::from_bits(bits);
    value.is_finite().then_some(value)
}

pub const DUAL_DOF: usize = 72;
pub const CHARGE_LIMBS: usize = 160;
/// Assessment capacity, not physical parameter admission. Some chart corners
/// still refuse checked intermediate overflow; no original word is changed.
pub const CHARGE_INPUT_FRACTIONAL_BITS: u32 = 256;
pub const CHARGE_INPUT_INTEGER_BITS: u32 = 64;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DualDepthDescriptorV1;

/// Degree-eight correction words: free nodes y0..y8 (top implicit +0), then
/// element-major bubbles integral_0^s P_j(2t-1)dt, j=1..7. Values are shared
/// across joins. Poloidal units are Pa; transverse units are Pa/m.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DualModeWords {
    pub poloidal: [[u64; 2]; DUAL_DOF],
    pub transverse: [[u64; 2]; DUAL_DOF],
}

impl DualModeWords {
    pub const ZERO: Self = Self {
        poloidal: [[0; 2]; DUAL_DOF],
        transverse: [[0; 2]; DUAL_DOF],
    };
}

/// Actual correction VALUES at rational theta=0,1/3,1, in that order. Recorded
/// floating stage clocks never define these nodes. These are proposals only.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DualNodeWords {
    pub descriptor: DualDepthDescriptorV1,
    pub values: [[DualModeWords; MODES]; 3],
}

impl DualNodeWords {
    pub const ZERO: Self = Self {
        descriptor: DualDepthDescriptorV1,
        values: [[DualModeWords::ZERO; MODES]; 3],
    };
}

#[derive(Clone, Copy, Debug)]
pub enum ChargeStage {
    Admission,
    Shapes,
    Factors,
    Flux,
    Moments,
    Combine,
    Energy,
}

#[derive(Clone, Copy, Debug)]
pub enum ChargeRefusal {
    Descriptor,
    Nonfinite,
    Nonpositive,
    InputCapacity,
    ArithmeticCapacity(ChargeStage),
    ArithmeticInvariant(ChargeStage),
    WorkCapacity,
}

impl std::fmt::Display for ChargeRefusal {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "piecewise charge refusal: {self:?}")
    }
}
impl std::error::Error for ChargeRefusal {}

#[derive(Clone, Copy, Debug, Default)]
pub struct ChargeStatistics {
    pub fractional_bits: u32,
    pub integer_bits: u32,
    pub maximum_intermediate_bits: u32,
    pub arithmetic_operations: u64,
    pub limb_work: u64,
}

/// Nonnegative exact quotient. Only successful assessment constructs one.
#[derive(Clone, Debug)]
pub struct ExactChargeRatio {
    numerator: Register<CHARGE_LIMBS>,
    denominator: NonZeroRegister<CHARGE_LIMBS>,
}

impl ExactChargeRatio {
    pub const fn numerator(&self) -> &Register<CHARGE_LIMBS> {
        &self.numerator
    }
    pub const fn denominator(&self) -> &NonZeroRegister<CHARGE_LIMBS> {
        &self.denominator
    }
    pub fn is_zero(&self) -> bool {
        self.numerator.is_zero()
    }
}

/// I has units J/m², K J/(m²*s), endpoint energy J/m². No public constructor
/// or history append from caller-supplied I/K is provided.
#[derive(Clone, Debug)]
pub struct ExactCellCharge {
    pub(crate) momentum: ExactChargeRatio,
    pub(crate) kinematic: ExactChargeRatio,
    pub(crate) endpoint_energy: ExactChargeRatio,
    pub(crate) statistics: ChargeStatistics,
}

impl ExactCellCharge {
    pub const fn momentum(&self) -> &ExactChargeRatio {
        &self.momentum
    }
    pub const fn kinematic(&self) -> &ExactChargeRatio {
        &self.kinematic
    }
    pub const fn endpoint_energy(&self) -> &ExactChargeRatio {
        &self.endpoint_energy
    }
    pub const fn statistics(&self) -> ChargeStatistics {
        self.statistics
    }
}

pub use kernel::mixed::ExactMixedCellCharge;

pub use history::mixed::{
    AssessedComparedPiecewisePrepared, CheckedComparedPiecewiseReceipt, ComparedAcceptance,
    ComparedHistory,
};
