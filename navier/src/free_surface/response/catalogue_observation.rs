//! Exact geometry of the current finite horizontal catalogue at one local time.
//!
//! Acquisition is normalized full-torus area. A probe site is provenance, not
//! the point being evaluated. No arbitrary horizontal tail or optical output is supplied.

use super::*;
use crate::reference::{NonZeroRegister, Register};
use residual::arithmetic::Integer;

mod kernel;

pub const CATALOGUE_OBSERVATION_LIMBS: usize = 96;
pub const CATALOGUE_OBSERVATION_INPUT_BITS: u32 = 256;
pub const CATALOGUE_OBSERVATION_FRACTIONAL_BITS: u32 = 64;
pub const CATALOGUE_OBSERVATION_UNIT_Q64: u128 = 1_u128 << 64;

/// Fixed arithmetic/inspection batches; each checked operation uses at most 96 limbs.
/// The allowance includes 19 common-chart decodes, separate original-time decoding,
/// six reconstructions and three 65-step squared-comparison searches. Zeros do not
/// reduce the debit. This is source accounting, not a wall-time guarantee.
pub const CATALOGUE_OBSERVATION_WORK_BOUND: u64 = 131_072;

/// Query/resource refusals supply no observation and assert no physical fault.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CatalogueObservationRefusal {
    Time,
    Mask,
    History,
    Depth,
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

/// Original finite binary64 normalized cell time in `[0,1]`, including signed zero.
/// Tiny times use their own exact chart, independently of coefficient admission.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CellLocalTime {
    bits: u64,
}

impl CellLocalTime {
    pub fn from_bits(bits: u64) -> Result<Self, CatalogueObservationRefusal> {
        let magnitude = bits & 0x7fff_ffff_ffff_ffff;
        if magnitude > 0x3ff0_0000_0000_0000 || (bits >> 63 != 0 && magnitude != 0) {
            return Err(CatalogueObservationRefusal::Time);
        }
        Ok(Self { bits })
    }
    pub fn new(theta: f64) -> Result<Self, CatalogueObservationRefusal> {
        Self::from_bits(theta.to_bits())
    }
    pub const fn bits(self) -> u64 {
        self.bits
    }
    pub const fn side(self) -> ProbeSide {
        if self.bits & 0x7fff_ffff_ffff_ffff == 0 {
            ProbeSide::StartRight
        } else if self.bits == 0x3ff0_0000_0000_0000 {
            ProbeSide::EndLeft
        } else {
            ProbeSide::Interior
        }
    }
}

/// Selects both normalized real phases of each of the three existing modes.
/// This observation mask neither changes the state nor changes vertical detail.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct HorizontalObservationMask {
    retained: [bool; MODES],
}

impl HorizontalObservationMask {
    pub const fn new(retained: [bool; MODES]) -> Self {
        Self { retained }
    }
    pub fn from_bits(bits: u8) -> Result<Self, CatalogueObservationRefusal> {
        if bits >= 8 {
            return Err(CatalogueObservationRefusal::Mask);
        }
        Ok(Self::new([bits & 1 != 0, bits & 2 != 0, bits & 4 != 0]))
    }
    pub const fn retained(self) -> [bool; MODES] {
        self.retained
    }
}

/// The only acquisition supported by this finite geometric observation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CatalogueAcquisition {
    FullNormalizedTorus,
}

/// Actual six original row captures and the admitted observation query.
/// This data has no authority to construct completed observations.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CatalogueObservationWords {
    pub rows: [[RowWords; 2]; MODES],
    pub time: CellLocalTime,
    pub mask: HorizontalObservationMask,
}

/// Signed exact height coefficient, in metres, before normalized phase evaluation.
#[derive(Clone, Copy, Debug)]
pub struct CatalogueHeightCoefficient<'a> {
    negative: bool,
    numerator: &'a Register<96>,
    denominator: &'a NonZeroRegister<96>,
}
impl<'a> CatalogueHeightCoefficient<'a> {
    pub const fn is_negative(self) -> bool {
        self.negative
    }
    pub const fn numerator(self) -> &'a Register<96> {
        self.numerator
    }
    pub const fn denominator(self) -> &'a NonZeroRegister<96> {
        self.denominator
    }
}

/// Exact dimensionless normalized-torus squared slope integral.
#[derive(Clone, Copy, Debug)]
pub struct CatalogueSlopeEnergy<'a> {
    numerator: &'a Register<96>,
    denominator: &'a NonZeroRegister<96>,
}
impl<'a> CatalogueSlopeEnergy<'a> {
    pub const fn numerator(self) -> &'a Register<96> {
        self.numerator
    }
    pub const fn denominator(self) -> &'a NonZeroRegister<96> {
        self.denominator
    }
}

/// Closed dimensionless mean-n_z enclosure, with exact Q64 endpoints.
/// The u128 numerator represents the exact endpoint 1 as 2^64 without overflow.
#[derive(Clone, Copy, Debug)]
pub struct CatalogueNzInterval {
    lower_q64: u128,
}
impl CatalogueNzInterval {
    pub const fn lower_q64(self) -> u128 {
        self.lower_q64
    }
    pub const fn upper_q64(self) -> u128 {
        CATALOGUE_OBSERVATION_UNIT_Q64
    }
    pub const fn fractional_bits(self) -> u32 {
        CATALOGUE_OBSERVATION_FRACTIONAL_BITS
    }
}

#[derive(Debug)]
pub(super) struct Components {
    heights: [Integer<96>; 6],
    height_denominator: NonZeroRegister<96>,
    full: Register<96>,
    retained: Register<96>,
    omitted: Register<96>,
    energy_denominator: NonZeroRegister<96>,
    full_nz: CatalogueNzInterval,
    retained_nz: CatalogueNzInterval,
    difference_q64: u128,
}

impl Components {
    pub(super) fn height(
        &self,
        mode: usize,
        phase: usize,
    ) -> Option<CatalogueHeightCoefficient<'_>> {
        if mode >= MODES || phase >= 2 {
            return None;
        }
        let value = &self.heights[2 * mode + phase];
        Some(CatalogueHeightCoefficient {
            negative: value.negative,
            numerator: &value.magnitude,
            denominator: &self.height_denominator,
        })
    }
    fn energy<'a>(&'a self, value: &'a Register<96>) -> CatalogueSlopeEnergy<'a> {
        CatalogueSlopeEnergy {
            numerator: value,
            denominator: &self.energy_denominator,
        }
    }
    pub(super) fn full_energy(&self) -> CatalogueSlopeEnergy<'_> {
        self.energy(&self.full)
    }
    pub(super) fn retained_energy(&self) -> CatalogueSlopeEnergy<'_> {
        self.energy(&self.retained)
    }
    pub(super) fn omitted_energy(&self) -> CatalogueSlopeEnergy<'_> {
        self.energy(&self.omitted)
    }
    pub(super) const fn full_nz(&self) -> CatalogueNzInterval {
        self.full_nz
    }
    pub(super) const fn retained_nz(&self) -> CatalogueNzInterval {
        self.retained_nz
    }
    pub(super) const fn difference_q64(&self) -> u128 {
        self.difference_q64
    }
}

pub(super) fn evaluate(
    words: &CatalogueObservationWords,
) -> Result<Components, CatalogueObservationRefusal> {
    kernel::evaluate(words)
}
