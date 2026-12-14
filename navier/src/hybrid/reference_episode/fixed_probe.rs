//! One fixed physical tent against the episode's original population and release.

mod check;

use super::{AmountThreshold, ReferenceEpisode, ThresholdDecision};
use crate::reference::{
    Register,
    history::{AmountRadius, ElapsedTime},
};

#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum FixedProbeError {
    #[error("the physical comparison requires strictly positive diffusivity")]
    Diffusion,
    #[error("fixed-probe field has an invalid word at cell {cell}")]
    Field { cell: usize },
    #[error("fixed-probe arithmetic cannot enclose {quantity}")]
    Arithmetic { quantity: &'static str },
    #[error("fixed-probe release chronology is inconsistent")]
    Chronology,
    #[error("fixed-probe total radius exceeds its fixed register")]
    Radius,
}

/// Nonnegative binary64 upper bounds, all in moles of salt pairs.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct FixedProbeBudget {
    evaluation: u64,
    coefficients: u64,
    stored_operator: u64,
    initial_spatial: u64,
    release_spatial: u64,
}

impl FixedProbeBudget {
    pub fn evaluation_bits(self) -> u64 {
        self.evaluation
    }

    pub fn coefficients_bits(self) -> u64 {
        self.coefficients
    }

    pub fn stored_operator_bits(self) -> u64 {
        self.stored_operator
    }

    pub fn initial_spatial_bits(self) -> u64 {
        self.initial_spatial
    }

    pub fn release_spatial_bits(self) -> u64 {
        self.release_spatial
    }
}

/// A scalar and enclosure bound to the live episode and its exact accumulated cut.
///
/// The probe is `max(1 - 4 dist(x,0)/L, 0)`. The physical initial population is
/// the centered-box reconstruction of the retained origin. One executed release
/// adds the original packet at its constant-velocity reference position. Physical
/// parameters denote the exact decoded model words; parameter uncertainty and
/// physical time calibration are separate admissions. A cut is not an interval.
///
/// ```compile_fail
/// use navier::hybrid::{AmountThreshold, ReferenceEpisode};
/// fn retain(mut episode: ReferenceEpisode) {
///     let reading = episode.seam_tent(AmountThreshold::from_bits(0).unwrap()).unwrap();
///     let closed = episode.close();
///     println!("{:?}", reading.decision());
///     drop(closed);
/// }
/// ```
pub struct FixedProbeReading<'a> {
    episode: &'a ReferenceEpisode,
    coefficients: [u64; 64],
    value: u64,
    evaluation: Register<66>,
    budget: FixedProbeBudget,
    radius: Register<132>,
    threshold: AmountThreshold,
    decision: ThresholdDecision,
}

impl FixedProbeReading<'_> {
    pub fn episode(&self) -> &ReferenceEpisode {
        self.episode
    }

    pub fn coefficient_bits(&self) -> &[u64] {
        &self.coefficients[..self.episode.origin().cells()]
    }

    pub fn value_bits(&self) -> u64 {
        self.value
    }

    /// Exact scalar evaluation discrepancy in units of `2^-2148` mol.
    pub fn evaluation_numerator(&self) -> &Register<66> {
        &self.evaluation
    }

    pub fn numerical_radius(&self) -> &AmountRadius {
        self.episode.radius()
    }

    /// Exact sum of committed stored durations since the retained origin.
    pub fn elapsed(&self) -> &ElapsedTime {
        self.episode.elapsed()
    }

    pub fn budget(&self) -> FixedProbeBudget {
        self.budget
    }

    /// Total enclosure radius in units of `2^-4297` mol.
    pub fn radius_numerator(&self) -> &Register<132> {
        &self.radius
    }

    pub fn threshold(&self) -> AmountThreshold {
        self.threshold
    }

    pub fn decision(&self) -> ThresholdDecision {
        self.decision
    }

    pub fn diffusivity_bits(&self) -> u64 {
        self.episode.simulation.model.diffusivity().to_bits()
    }
}

#[derive(Clone, Copy)]
enum Quantity {
    Sum,
    Product,
    Quotient,
    SquareRoot,
    Integer,
    RateDiscrepancy,
    Velocity,
    RightRate,
    LeftRate,
    ElapsedTime,
    InitialAmount,
    Length,
    Diffusivity,
    FieldDimension,
    ReadoutOverflow,
    ReadoutAdmission,
    ReadoutDiscrepancy,
    ReleaseStock,
    ReturnedScalar,
}

#[derive(Clone, Copy)]
enum Fault {
    Diffusion,
    Field { cell: usize },
    Arithmetic { quantity: Quantity },
    Chronology,
    Radius,
}

fn public_error(error: Fault) -> FixedProbeError {
    match error {
        Fault::Diffusion => FixedProbeError::Diffusion,
        Fault::Field { cell } => FixedProbeError::Field { cell },
        Fault::Chronology => FixedProbeError::Chronology,
        Fault::Radius => FixedProbeError::Radius,
        Fault::Arithmetic { quantity } => match quantity {
            Quantity::Sum => FixedProbeError::Arithmetic { quantity: "sum" },
            Quantity::Product => FixedProbeError::Arithmetic {
                quantity: "product",
            },
            Quantity::Quotient => FixedProbeError::Arithmetic {
                quantity: "quotient",
            },
            Quantity::SquareRoot => FixedProbeError::Arithmetic {
                quantity: "square root",
            },
            Quantity::Integer => FixedProbeError::Arithmetic {
                quantity: "integer",
            },
            Quantity::RateDiscrepancy => FixedProbeError::Arithmetic {
                quantity: "rate discrepancy",
            },
            Quantity::Velocity => FixedProbeError::Arithmetic {
                quantity: "velocity",
            },
            Quantity::RightRate => FixedProbeError::Arithmetic {
                quantity: "right rate",
            },
            Quantity::LeftRate => FixedProbeError::Arithmetic {
                quantity: "left rate",
            },
            Quantity::ElapsedTime => FixedProbeError::Arithmetic {
                quantity: "elapsed time",
            },
            Quantity::InitialAmount => FixedProbeError::Arithmetic {
                quantity: "initial amount",
            },
            Quantity::Length => FixedProbeError::Arithmetic { quantity: "length" },
            Quantity::Diffusivity => FixedProbeError::Arithmetic {
                quantity: "diffusivity",
            },
            Quantity::FieldDimension => FixedProbeError::Arithmetic {
                quantity: "field dimension",
            },
            Quantity::ReadoutOverflow => FixedProbeError::Arithmetic {
                quantity: "readout overflow",
            },
            Quantity::ReadoutAdmission => FixedProbeError::Arithmetic {
                quantity: "readout admission",
            },
            Quantity::ReadoutDiscrepancy => FixedProbeError::Arithmetic {
                quantity: "readout discrepancy",
            },
            Quantity::ReleaseStock => FixedProbeError::Arithmetic {
                quantity: "release stock",
            },
            Quantity::ReturnedScalar => FixedProbeError::Arithmetic {
                quantity: "returned scalar",
            },
        },
    }
}

impl ReferenceEpisode {
    /// Certifies one fixed tent at the exact accumulated cut, with one optional release.
    ///
    /// Refusal leaves the owner and all budgets unchanged. The kernel allocates
    /// nothing; cells and all integer searches have fixed caps. This does not
    /// certify a calibrated wall clock, uncertain parameters or interval events.
    pub fn seam_tent(
        &self,
        threshold: AmountThreshold,
    ) -> Result<FixedProbeReading<'_>, FixedProbeError> {
        self.read_seam_tent(threshold).map_err(public_error)
    }
}
