//! Exact phasewise pressure effects of one captured vertical detail switch.
//!
//! The quantities concern the two stored receipt polynomials at their join on
//! the fixed reference slab. They neither estimate a continuum solution nor
//! include horizontal phase evaluation, external coordinate conversion or optics.

use super::*;
use crate::reference::{NonZeroRegister, Register};
use residual::arithmetic::Integer;

mod kernel;

pub const DETAIL_PRESSURE_INPUT_BITS: u32 = 256;

// At most 63 admission decodes, seven parameter/depth decodes and seven
// coefficient decodes per shape. Each canonical decode/bit-length walk uses
// fewer than 128 inspection batches. There are 16 derivative terms per shape,
// at most 16 arithmetic/inspection batches each. The remaining fixed loops,
// rate reconstruction, products and final assembly fit 4096 such batches.
const DECODE_WORK: u64 = (14 + 14 * MAX_VERTICAL) as u64 * 128;
const JET_WORK: u64 = (16 * MAX_VERTICAL) as u64 * 16;

/// Conservative fixed-capacity arithmetic/inspection batches for one atomic call.
/// One arithmetic batch is a checked operation on at most 160 limbs; internal
/// limb operations are not individual credits. Zeros never reduce the debit.
/// This is not a wall-time bound or a guarantee that every input fits capacity.
pub const DETAIL_PRESSURE_WORK_BOUND: u64 = DECODE_WORK + JET_WORK + 4096;

/// Typed assessment refusal, without a claim that physical data are excessive.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DetailPressureRefusal {
    Depth,
    Mode,
    Phase,
    Successor,
    Context,
    Nonfinite {
        word: usize,
    },
    Nonpositive {
        word: usize,
    },
    InputCapacity {
        fractional_bits: u32,
        integer_bits: u32,
    },
    ArithmeticCapacity,
    Budget,
    Cancelled,
}

/// An original finite binary64 word denoting an exact normalized depth in `[0,1]`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DetailDepth {
    bits: u64,
}

impl DetailDepth {
    /// Integer-only admission; signed zero is preserved and denotes zero.
    pub fn from_bits(bits: u64) -> Result<Self, DetailPressureRefusal> {
        let magnitude = bits & 0x7fff_ffff_ffff_ffff;
        if magnitude > 0x3ff0_0000_0000_0000 || (bits >> 63 != 0 && magnitude != 0) {
            return Err(DetailPressureRefusal::Depth);
        }
        Ok(Self { bits })
    }

    pub fn new(depth: f64) -> Result<Self, DetailPressureRefusal> {
        Self::from_bits(depth.to_bits())
    }

    pub const fn bits(self) -> u64 {
        self.bits
    }
}

/// Actual selected captures and the exact query. Loads and recorded clocks are
/// preserved as context; neither supplies the polynomial's physical-time rate.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DetailPressureWords {
    pub transfer: DetailTransferWords,
    pub successor: RowWords,
    pub mode: usize,
    pub phase: usize,
    pub depth: DetailDepth,
}

/// A borrowed nonnegative exact quotient, in Pa. No constructor is public.
#[derive(Clone, Copy, Debug)]
pub struct DetailPressureRatio<'a> {
    numerator: &'a Register<160>,
    denominator: &'a NonZeroRegister<160>,
}

impl DetailPressureRatio<'_> {
    pub const fn numerator(&self) -> &Register<160> {
        self.numerator
    }

    pub const fn denominator(&self) -> &NonZeroRegister<160> {
        self.denominator
    }
}

/// A signed exact quotient, in Pa. Zero has a nonnegative sign.
#[derive(Clone, Copy, Debug)]
pub struct DetailSignedPressureRatio<'a> {
    negative: bool,
    magnitude: DetailPressureRatio<'a>,
}

impl<'a> DetailSignedPressureRatio<'a> {
    pub const fn is_negative(self) -> bool {
        self.negative
    }

    pub const fn magnitude(self) -> DetailPressureRatio<'a> {
        self.magnitude
    }
}

#[derive(Debug)]
pub(super) struct Components {
    discarded_pressure: Integer<160>,
    discarded_normal_stress: Integer<160>,
    signed_rate_jump: Integer<160>,
    pressure_jump: Integer<160>,
    normal_stress_jump: Integer<160>,
    denominator: NonZeroRegister<160>,
    pressure_jump_radius: Register<160>,
    normal_stress_jump_radius: Register<160>,
}

/// Immutable original-owner evidence for one Fourier phase at one exact depth.
/// Its component radii are the exact absolute values, not floating diagnostics.
/// Source-derived successful-call qualification is required for bound authority.
#[derive(Debug)]
#[must_use = "the phasewise bounds borrow their actual transfer and successor"]
pub struct DetailPressureBounds<'b, 'receipt, 'origin, 'source, 'target> {
    transfer: &'b DetailTransfer<'receipt, 'origin, 'source, 'target>,
    successor: &'b Receipt<'target>,
    words: DetailPressureWords,
    components: Components,
    load_words_changed: bool,
}

/// Additional source live values, including 64 KiB for bounded kernel values.
/// This accounting is not a compiler/ABI stack-allocation or process RSS bound.
pub const DETAIL_PRESSURE_WORKSPACE_BYTES: usize = std::mem::size_of::<
    DetailPressureBounds<'static, 'static, 'static, 'static, 'static>,
>() + 64 * 1024;
const _: () = assert!(DETAIL_PRESSURE_WORKSPACE_BYTES <= 128 * 1024);

impl<'b, 'receipt, 'origin, 'source, 'target>
    DetailPressureBounds<'b, 'receipt, 'origin, 'source, 'target>
{
    pub const fn transfer(&self) -> &'b DetailTransfer<'receipt, 'origin, 'source, 'target> {
        self.transfer
    }

    pub const fn successor(&self) -> &'b Receipt<'target> {
        self.successor
    }

    pub const fn words(&self) -> &DetailPressureWords {
        &self.words
    }

    /// Bitwise change in any mode/phase between old-end and successor-start loads.
    /// The successor's rate contribution can contain this real forcing change.
    pub const fn load_words_changed(&self) -> bool {
        self.load_words_changed
    }

    fn signed<'a>(&'a self, value: &'a Integer<160>) -> DetailSignedPressureRatio<'a> {
        DetailSignedPressureRatio {
            negative: value.negative,
            magnitude: DetailPressureRatio {
                numerator: &value.magnitude,
                denominator: &self.components.denominator,
            },
        }
    }

    /// Pressure of the newly discarded state and its masked original old rate.
    pub fn discarded_pressure(&self) -> DetailSignedPressureRatio<'_> {
        self.signed(&self.components.discarded_pressure)
    }

    /// T_zz of that same discarded state/rate pair, on the reference plane.
    pub fn discarded_normal_stress(&self) -> DetailSignedPressureRatio<'_> {
        self.signed(&self.components.discarded_normal_stress)
    }

    /// rho/(|k|² h) times the slope of successor-rate minus retained-old-rate.
    /// It enters the pressure jump negatively and the stress jump positively.
    pub fn signed_rate_jump(&self) -> DetailSignedPressureRatio<'_> {
        self.signed(&self.components.signed_rate_jump)
    }

    pub fn pressure_jump(&self) -> DetailSignedPressureRatio<'_> {
        self.signed(&self.components.pressure_jump)
    }

    pub fn normal_stress_jump(&self) -> DetailSignedPressureRatio<'_> {
        self.signed(&self.components.normal_stress_jump)
    }

    pub fn discarded_pressure_radius(&self) -> DetailPressureRatio<'_> {
        self.discarded_pressure().magnitude()
    }

    pub fn discarded_normal_stress_radius(&self) -> DetailPressureRatio<'_> {
        self.discarded_normal_stress().magnitude()
    }

    pub fn rate_jump_radius(&self) -> DetailPressureRatio<'_> {
        self.signed_rate_jump().magnitude()
    }

    /// |discarded pressure| + |signed rate jump|, retaining their separate accounts.
    pub fn pressure_jump_radius(&self) -> DetailPressureRatio<'_> {
        DetailPressureRatio {
            numerator: &self.components.pressure_jump_radius,
            denominator: &self.components.denominator,
        }
    }

    /// |discarded normal stress| + |signed rate jump|.
    pub fn normal_stress_jump_radius(&self) -> DetailPressureRatio<'_> {
        DetailPressureRatio {
            numerator: &self.components.normal_stress_jump_radius,
            denominator: &self.components.denominator,
        }
    }
}

impl<'receipt, 'origin, 'source, 'target> DetailTransfer<'receipt, 'origin, 'source, 'target> {
    /// Constructs exact phasewise switch quantities from the actual captures.
    /// The successor may be prepared or committed; this grants no commit authority.
    ///
    /// Selection/lineage refusals spend no budget. Construction precharges one
    /// fixed atomic batch; insufficient work leaves the budget unchanged and
    /// cancellation is observed after debit. Every refusal leaves both owners
    /// intact. The capacity-limited dyadic chart does not change original words.
    pub fn pressure_bounds<'b>(
        &'b self,
        successor: &'b Receipt<'target>,
        mode: usize,
        phase: usize,
        depth: DetailDepth,
        budget: &mut Budget,
    ) -> Result<DetailPressureBounds<'b, 'receipt, 'origin, 'source, 'target>, DetailPressureRefusal>
    {
        if mode >= MODES {
            return Err(DetailPressureRefusal::Mode);
        }
        if phase >= 2 {
            return Err(DetailPressureRefusal::Phase);
        }
        if self.validate_successor(successor).is_err() {
            return Err(DetailPressureRefusal::Successor);
        }
        let transfer = self
            .capture(mode, phase)
            .ok_or(DetailPressureRefusal::Context)?;
        let successor_words = successor
            .capture(mode, phase, 0, Equation::Kinematic)
            .ok_or(DetailPressureRefusal::Context)?;
        match budget.charge_core(DETAIL_PRESSURE_WORK_BOUND) {
            Ok(()) => (),
            Err(BudgetCoreFailure::Work) => return Err(DetailPressureRefusal::Budget),
            Err(BudgetCoreFailure::Cancelled) => return Err(DetailPressureRefusal::Cancelled),
        }
        let words = DetailPressureWords {
            transfer,
            successor: successor_words,
            mode,
            phase,
            depth,
        };
        let components = kernel::evaluate(&words)?;
        Ok(DetailPressureBounds {
            transfer: self,
            successor,
            words,
            components,
            load_words_changed: !detail::same_loads(&self.previous.end_load, &successor.start_load),
        })
    }
}

#[cfg(test)]
mod tests;
