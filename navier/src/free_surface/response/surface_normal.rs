//! Exact endpoint coefficients of the weak surface-normal balance.
//!
//! These finite modal/phase terms do not provide a continuum height-error
//! envelope or a spatial point enclosure. Their original receipt remains borrowed.

use super::*;
use crate::reference::{NonZeroRegister, Register};
use residual::arithmetic::Integer;

mod kernel;

pub const SURFACE_NORMAL_INPUT_BITS: u32 = 256;

// Thirty-three admission words and at most forty-nine subsequent decodes, each
// bounded by 128 inspections; eight reconstruction iterations and fixed assembly.
/// Conservative precharged fixed-capacity arithmetic/inspection batches.
/// A batch operates on at most 160 limbs. This is not a wall-time guarantee.
pub const SURFACE_NORMAL_WORK_BOUND: u64 = (33 + 49) * 128 + 8 * 64 + 4096;

/// Only the two one-sided endpoints of the actual receipt polynomial are supported.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SurfaceNormalSide {
    StartRight,
    EndLeft,
}

impl SurfaceNormalSide {
    pub const fn probe_side(self) -> ProbeSide {
        match self {
            Self::StartRight => ProbeSide::StartRight,
            Self::EndLeft => ProbeSide::EndLeft,
        }
    }

    pub const fn theta_bits(self) -> u64 {
        match self {
            Self::StartRight => 0,
            Self::EndLeft => 0x3ff0_0000_0000_0000,
        }
    }
}

/// Assessment refusals constrain this query, without asserting a physical fault.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SurfaceNormalRefusal {
    Mode,
    Phase,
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

/// Owned original-word data, not authority to construct completed evidence.
/// The selected phase's full source/stages, original loads and clocks are retained.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SurfaceNormalWords {
    pub row: RowWords,
    pub mode: usize,
    pub phase: usize,
    pub side: SurfaceNormalSide,
}

/// One signed exact modal/phase coefficient in Pa. Zero has a nonnegative sign.
/// No constructor is public; all five terms use the same positive denominator.
#[derive(Clone, Copy, Debug)]
pub struct SurfaceNormalCoefficient<'a> {
    negative: bool,
    numerator: &'a Register<160>,
    denominator: &'a NonZeroRegister<160>,
}

impl<'a> SurfaceNormalCoefficient<'a> {
    pub const fn is_negative(self) -> bool {
        self.negative
    }

    pub const fn numerator(self) -> &'a Register<160> {
        self.numerator
    }

    pub const fn denominator(self) -> &'a NonZeroRegister<160> {
        self.denominator
    }
}

#[derive(Debug)]
pub(super) struct Components {
    applied_normal: Integer<160>,
    restoring_normal: Integer<160>,
    reference_stress: Integer<160>,
    balance_center: Integer<160>,
    normal_defect: Integer<160>,
    denominator: NonZeroRegister<160>,
}

/// Privately completed endpoint evidence borrowing the actual candidate/receipt.
/// A receipt query neither installs its candidate nor certifies a continuum field.
#[derive(Debug)]
#[must_use = "surface-normal coefficients borrow their actual original receipt"]
pub struct SurfaceNormalTerms<'r, 'o> {
    receipt: &'r Receipt<'o>,
    words: SurfaceNormalWords,
    components: Components,
}

/// Source live storage, including 64 KiB for bounded arithmetic/capture values.
/// This does not bound compiler/ABI stack allocation or process RSS.
pub const SURFACE_NORMAL_WORKSPACE_BYTES: usize =
    std::mem::size_of::<SurfaceNormalTerms<'static, 'static>>() + 64 * 1024;
const _: () = assert!(SURFACE_NORMAL_WORKSPACE_BYTES <= 128 * 1024);

impl<'r, 'o> SurfaceNormalTerms<'r, 'o> {
    pub const fn receipt(&self) -> &'r Receipt<'o> {
        self.receipt
    }

    pub const fn words(&self) -> &SurfaceNormalWords {
        &self.words
    }

    fn coefficient<'a>(&'a self, value: &'a Integer<160>) -> SurfaceNormalCoefficient<'a> {
        SurfaceNormalCoefficient {
            negative: value.negative,
            numerator: &value.magnitude,
            denominator: &self.components.denominator,
        }
    }

    /// Original exterior normal load N, with positive exterior pressure giving N<0.
    pub fn applied_normal_coefficient(&self) -> SurfaceNormalCoefficient<'_> {
        self.coefficient(&self.components.applied_normal)
    }

    /// R eta_ref, where R=rho*g+gamma*|k|² enters the balance exactly once.
    pub fn restoring_normal_coefficient(&self) -> SurfaceNormalCoefficient<'_> {
        self.coefficient(&self.components.restoring_normal)
    }

    /// Original-duration bulk reconstruction Tzz_ref=-P_ref+2mu*W_ref'/h at r=1.
    pub fn reference_stress_coefficient(&self) -> SurfaceNormalCoefficient<'_> {
        self.coefficient(&self.components.reference_stress)
    }

    /// The distinct center N-R eta_ref, not the diagnostic bulk stress center.
    pub fn balance_center_coefficient(&self) -> SurfaceNormalCoefficient<'_> {
        self.coefficient(&self.components.balance_center)
    }

    /// Gn=N-R eta_ref-Tzz_ref. The diagnostic traction residual has the opposite sign.
    pub fn normal_defect_coefficient(&self) -> SurfaceNormalCoefficient<'_> {
        self.coefficient(&self.components.normal_defect)
    }
}

impl<'o> Receipt<'o> {
    /// Exact finite endpoint coefficients; prepared and committed receipts are accepted.
    /// Selection refusals spend no work. The fixed debit precedes arithmetic and
    /// cancellation inspection; refusal publishes no partial terms and installs no state.
    /// No floating diagnostic is used as an exact operand.
    ///
    /// Completed terms keep a prepared candidate borrowed until their last use:
    ///
    /// ```compile_fail
    /// use navier::free_surface::response::*;
    /// fn commit_while_borrowed(prepared: Prepared<'_, '_>, budget: &mut Budget) {
    ///     let terms = prepared.receipt().surface_normal_terms(
    ///         0, 0, SurfaceNormalSide::StartRight, budget).unwrap();
    ///     let receipt = prepared.commit();
    ///     let _ = terms.normal_defect_coefficient();
    /// }
    /// ```
    pub fn surface_normal_terms<'r>(
        &'r self,
        mode: usize,
        phase: usize,
        side: SurfaceNormalSide,
        budget: &mut Budget,
    ) -> Result<SurfaceNormalTerms<'r, 'o>, SurfaceNormalRefusal> {
        if mode >= MODES {
            return Err(SurfaceNormalRefusal::Mode);
        }
        if phase >= 2 {
            return Err(SurfaceNormalRefusal::Phase);
        }
        let row = self
            .capture(mode, phase, 0, Equation::Kinematic)
            .ok_or(SurfaceNormalRefusal::Context)?;
        match budget.charge_core(SURFACE_NORMAL_WORK_BOUND) {
            Ok(()) => (),
            Err(BudgetCoreFailure::Work) => return Err(SurfaceNormalRefusal::Budget),
            Err(BudgetCoreFailure::Cancelled) => return Err(SurfaceNormalRefusal::Cancelled),
        }
        let words = SurfaceNormalWords {
            row,
            mode,
            phase,
            side,
        };
        let components = kernel::evaluate(&words)?;
        Ok(SurfaceNormalTerms {
            receipt: self,
            words,
            components,
        })
    }
}
