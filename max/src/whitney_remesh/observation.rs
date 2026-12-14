use std::fmt;

use crate::{RationalValue, ellipsoid_curl::Rational};

use super::{
    PlanarApplyError, PlanarCoarseField, PlanarFineField, PlanarTimeEdgeError, PlanarVacuumStep,
    PlanarWhitneyRemap, PlanarWriteError, encode, vacuum, word,
};

mod basis;
mod kernel;
mod midpoint_word;

pub use midpoint_word::{
    CapturedPlanarLoopWord, PlanarLoopPrefixEstimate, PlanarLoopWord, PlanarLoopWordError,
    PlanarLoopWordEstimates, PlanarLoopWordRetention, VerifiedPlanarLoopWord,
};

use PlanarLoopObservationError::{Arithmetic, RedundantRead};
use basis::{Basis, Decomposition};

/// Operator evidence for capturing two signed loop readings on an annulus.
#[derive(Clone, Copy, Debug)]
pub struct PlanarLoopObservationWitness<'a> {
    /// Original-mass projected detail columns in registered coarse edge order.
    ///
    /// The columns use the unit median and the two unit subedge values,
    /// respectively, with every new edge directed toward the midpoint.
    /// For these detail columns `D` and the nested electric injection `I`,
    /// supply `Q` with `M_c Q = Iᵀ M_e D` and zero signed coarse curl.
    pub projected: &'a [[RationalValue; 2]],
    /// Normalized fine electric wave in the registered edge order.
    ///
    /// For the signed fine curl `C` and original masses `M_e` and `M_b`,
    /// take `p` to be `+1` on the first child, `-1` on the appended child,
    /// and zero elsewhere. The wave `w` satisfies `C w = p` and
    /// `M_e w = (wᵀ M_e w / (pᵀ M_b p)) Cᵀ M_b p`. On a curl-admitted
    /// split, solve `M_e v = Cᵀ M_b p` and divide `v` by its signed
    /// first-child curl to produce `w`.
    pub wave: &'a [RationalValue],
}

/// Additional field information retained alongside the physical coarse projection.
#[derive(Clone, Copy, Debug)]
pub enum PlanarLoopRetention {
    /// Retain just the coarse projection.
    CoarseOnly,
    /// Retain one signed linear combination, in current then future read order.
    /// Weights `[1, 0]` preserve the current loop exactly.
    One([RationalValue; 2]),
    /// Retain both oscillator coordinates for exact reads.
    Both,
}

impl PlanarWhitneyRemap {
    /// Prepare a capture for the counterclockwise inner loop now and after
    /// one vacuum midpoint step at the declared positive duration.
    ///
    /// The projection must preserve signed curl. Set `midpoint_gauss` to the
    /// prescribed pairing `dᵀ M_e e` with the fine gradient `d` of the
    /// inserted vertex's nodal hat. This and the coarse projection fix the
    /// fine nodal datum.
    pub fn verify_loop_observation(
        &self,
        duration: RationalValue,
        midpoint_gauss: RationalValue,
        retention: PlanarLoopRetention,
        witness: PlanarLoopObservationWitness<'_>,
    ) -> Result<VerifiedPlanarLoopObservation<'_>, PlanarLoopObservationError> {
        if duration.numerator <= 0 {
            return Err(PlanarLoopObservationError::NonPositiveDuration);
        }
        let basis = Basis::verify(self, witness.projected, witness.wave)?;
        let response = Response::new(&basis, word(duration), retention)?;
        Ok(VerifiedPlanarLoopObservation {
            basis,
            duration,
            midpoint_gauss,
            response,
        })
    }
}

/// A verified read schedule, bound to the original registered annulus and masses.
#[derive(Debug)]
pub struct VerifiedPlanarLoopObservation<'mesh> {
    basis: Basis<'mesh>,
    duration: RationalValue,
    midpoint_gauss: RationalValue,
    response: Response,
}

impl<'mesh> VerifiedPlanarLoopObservation<'mesh> {
    /// Capture the coarse field and enough signed observations for the tolerance.
    ///
    /// The budget bounds the input's original electric plus magnetic energy
    /// quadratic form. The tolerance bounds the sum of the two squared loop
    /// errors over the energy ball with this retained value and fine Gauss data.
    pub fn capture(
        &self,
        fine: PlanarFineField<'_>,
        energy_budget: RationalValue,
        squared_tolerance: RationalValue,
    ) -> Result<CapturedPlanarLoop<'_, 'mesh>, PlanarLoopObservationError> {
        let available = ChargedField::capture(
            &self.basis,
            fine,
            self.midpoint_gauss,
            energy_budget,
            squared_tolerance,
        )?;
        let (memory, charge) = self
            .response
            .capture(available.field.hidden, available.hidden_energy)
            .ok_or(Arithmetic)?;
        self.response
            .check_tolerance(available.remaining(charge)?, word(squared_tolerance))?;
        Ok(CapturedPlanarLoop {
            plan: self,
            coarse: available.field.coarse,
            memory,
            squared_tolerance,
        })
    }
}

/// The initial coarse projection and observations of one captured fine history.
#[derive(Debug)]
pub struct CapturedPlanarLoop<'plan, 'mesh> {
    plan: &'plan VerifiedPlanarLoopObservation<'mesh>,
    coarse: PlanarCoarseField,
    memory: Memory<'plan>,
    squared_tolerance: RationalValue,
}

impl CapturedPlanarLoop<'_, '_> {
    /// Read the exact original-mass coarse projection at capture.
    pub const fn coarse(&self) -> &PlanarCoarseField {
        &self.coarse
    }

    /// Count the additional captured field scalars.
    pub const fn retained_count(&self) -> usize {
        match self.memory {
            Memory::CoarseOnly => 0,
            Memory::One { .. } => 1,
            Memory::Both { .. } => 2,
        }
    }

    /// Read the original fine loop at capture and at the declared midpoint arrival.
    ///
    /// Supply the evolved physical coarse coefficients. Replay checks the
    /// lifted coarse midpoint equation against this capture's original masses
    /// and duration. The retained residual supplies the fine contribution.
    pub fn read(
        &self,
        coarse_after: &PlanarCoarseField,
    ) -> Result<PlanarLoopEstimates, PlanarLoopObservationError> {
        let basis = &self.plan.basis;
        let before = basis.inject(&self.coarse)?;
        let after = basis.inject(coarse_after)?;
        verify_lifted_step(basis, self.plan.duration, &before, &after)
            .map_err(PlanarLoopObservationError::CoarseStep)?;

        let offset = basis.loop_offset(&self.coarse, self.plan.midpoint_gauss)?;
        let [current, future] = self.memory.predict().ok_or(Arithmetic)?;
        Ok(PlanarLoopEstimates {
            current: predict_loop(basis, &self.coarse, offset, current)?,
            future: predict_loop(basis, coarse_after, offset, future)?,
            squared_error_bound: self.squared_tolerance,
        })
    }
}

fn predict_loop(
    basis: &Basis<'_>,
    coarse: &PlanarCoarseField,
    offset: Rational,
    hidden: Rational,
) -> Result<RationalValue, PlanarLoopObservationError> {
    basis
        .coarse_loop(&coarse.electric)?
        .add(offset)
        .and_then(|base| base.add(hidden))
        .and_then(encode)
        .ok_or(Arithmetic)
}

fn verify_lifted_step(
    basis: &Basis<'_>,
    duration: RationalValue,
    before: &(Vec<RationalValue>, Vec<RationalValue>),
    after: &(Vec<RationalValue>, Vec<RationalValue>),
) -> Result<(), PlanarTimeEdgeError> {
    vacuum::verify(
        basis.geometry(),
        PlanarVacuumStep {
            duration,
            before: PlanarFineField {
                electric: &before.0,
                magnetic: &before.1,
            },
            after: PlanarFineField {
                electric: &after.0,
                magnetic: &after.1,
            },
        },
    )
}

/// Signed loop estimates for two endpoints on the original fine history.
#[derive(Clone, Copy, Debug)]
pub struct PlanarLoopEstimates {
    current: RationalValue,
    future: RationalValue,
    squared_error_bound: RationalValue,
}

impl PlanarLoopEstimates {
    /// Estimate of the loop at capture.
    pub const fn current(self) -> RationalValue {
        self.current
    }

    /// Estimate of the loop after the declared fine midpoint step.
    pub const fn future(self) -> RationalValue {
        self.future
    }

    /// Bound on the sum of the two squared errors, in squared loop units.
    pub const fn squared_error_bound(self) -> RationalValue {
        self.squared_error_bound
    }
}

/// Failure to establish or use the declared two-read observation contract.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PlanarLoopObservationError {
    /// The registration has no unique inner boundary.
    NotAnnulus,
    /// The original-mass projection did not pass its checks.
    Projection(PlanarWriteError),
    /// The input field could not be projected.
    FineField(PlanarApplyError),
    /// The coarse endpoint has the wrong electric edge count.
    CoarseElectricShape,
    /// The coarse endpoint has the wrong magnetic face count.
    CoarseMagneticShape,
    /// The electric wave has the wrong fine edge count.
    WaveShape,
    /// The wave has the wrong signed circulation on a fine face.
    WaveCurl {
        /// Registered fine face index.
        cell: usize,
    },
    /// The wave's original mass image disagrees with the opposite-child flux load.
    WaveMass {
        /// Registered fine edge index.
        edge: usize,
    },
    /// The input field disagrees with the declared fine midpoint Gauss charge.
    FineMidpointGauss,
    /// The declared duration is zero or negative.
    NonPositiveDuration,
    /// The original energy budget is negative.
    NegativeEnergyBudget,
    /// The bound on squared loop error is negative.
    NegativeTolerance,
    /// The proposed retained combination has no component in the hidden space.
    RedundantRead,
    /// The input's original energy exceeds the supplied budget.
    EnergyBudget,
    /// This retained value and energy budget do not certify the requested tolerance.
    Tolerance,
    /// The lifted coarse endpoint failed the original midpoint replay.
    CoarseStep(PlanarTimeEdgeError),
    /// An exact intermediate or result exceeded the supported arithmetic width.
    Arithmetic,
    /// Allocation for bounded projection or replay scratch failed.
    Allocation,
}

impl fmt::Display for PlanarLoopObservationError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::Projection(error) => write!(f, "loop observation projection: {error}"),
            Self::FineField(error) => write!(f, "loop observation input: {error}"),
            Self::CoarseStep(error) => write!(f, "loop observation coarse step: {error}"),
            Self::WaveCurl { cell } => write!(f, "loop observation wave curl at face {cell}"),
            Self::WaveMass { edge } => write!(f, "loop observation wave mass at edge {edge}"),
            Self::NotAnnulus => f.write_str("loop observation requires an annulus"),
            Self::CoarseElectricShape => f.write_str("loop observation coarse edge count mismatch"),
            Self::CoarseMagneticShape => f.write_str("loop observation coarse face count mismatch"),
            Self::WaveShape => f.write_str("loop observation wave has the wrong edge count"),
            Self::FineMidpointGauss => {
                f.write_str("loop observation fine midpoint Gauss charge mismatch")
            }
            Self::NonPositiveDuration => f.write_str("loop observation duration must be positive"),
            Self::NegativeEnergyBudget => f.write_str("loop observation energy budget is negative"),
            Self::NegativeTolerance => {
                f.write_str("loop observation squared tolerance is negative")
            }
            Self::RedundantRead => {
                f.write_str("retained loop combination vanishes on the hidden space")
            }
            Self::EnergyBudget => {
                f.write_str("loop observation input exceeds its original energy budget")
            }
            Self::Tolerance => {
                f.write_str("loop observation certificate exceeds its squared tolerance")
            }
            Self::Arithmetic => f.write_str("loop observation exceeded its exact arithmetic width"),
            Self::Allocation => f.write_str("could not allocate loop observation scratch"),
        }
    }
}

impl std::error::Error for PlanarLoopObservationError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            Self::Projection(error) => Some(error),
            Self::FineField(error) => Some(error),
            Self::CoarseStep(error) => Some(error),
            _ => None,
        }
    }
}

struct ChargedField {
    field: Decomposition,
    hidden_energy: Rational,
    budget: Rational,
}

impl ChargedField {
    fn capture(
        basis: &Basis<'_>,
        fine: PlanarFineField<'_>,
        midpoint_gauss: RationalValue,
        energy_budget: RationalValue,
        squared_tolerance: RationalValue,
    ) -> Result<Self, PlanarLoopObservationError> {
        if energy_budget.numerator < 0 {
            return Err(PlanarLoopObservationError::NegativeEnergyBudget);
        }
        if squared_tolerance.numerator < 0 {
            return Err(PlanarLoopObservationError::NegativeTolerance);
        }
        let field = basis.decompose(fine, midpoint_gauss)?;
        let hidden_energy = pair(
            field.hidden,
            field.hidden,
            [basis.wave_energy, basis.flux_energy],
        )
        .ok_or(Arithmetic)?;
        let budget = word(energy_budget);
        let energy = field.base_charge.add(hidden_energy).ok_or(Arithmetic)?;
        if !energy.at_most(budget).ok_or(Arithmetic)? {
            return Err(PlanarLoopObservationError::EnergyBudget);
        }
        Ok(Self {
            field,
            hidden_energy,
            budget,
        })
    }

    fn remaining(&self, retained_charge: Rational) -> Result<Rational, PlanarLoopObservationError> {
        self.budget
            .sub(self.field.base_charge)
            .and_then(|rest| rest.sub(retained_charge))
            .ok_or(Arithmetic)
    }
}

#[derive(Debug)]
struct Response {
    reads: [[Rational; 2]; 2],
    retention: Retention,
    residual_gram: [Rational; 3],
}

#[derive(Debug)]
enum Retention {
    CoarseOnly,
    One(RetainedRow),
    Both,
}

#[derive(Debug)]
struct RetainedRow {
    direction: RetainedDirection,
    prediction: [Rational; 2],
}

#[derive(Debug)]
struct RetainedDirection {
    read: [Rational; 2],
    inverse_energy: Rational,
}

impl RetainedDirection {
    fn new(
        read: [Rational; 2],
        inverse_mass: [Rational; 2],
    ) -> Result<Self, PlanarLoopObservationError> {
        let energy = pair(read, read, inverse_mass).ok_or(Arithmetic)?;
        if energy.same(Rational::ZERO) {
            return Err(RedundantRead);
        }
        let inverse_energy = energy.positive_reciprocal().ok_or(Arithmetic)?;
        Ok(Self {
            read,
            inverse_energy,
        })
    }

    fn capture(&self, hidden: [Rational; 2]) -> Option<(Rational, Rational)> {
        let value = dot(self.read, hidden)?;
        let charge = value.mul(value)?.mul(self.inverse_energy)?;
        Some((value, charge))
    }
}

#[derive(Clone, Copy, Debug)]
enum Memory<'plan> {
    CoarseOnly,
    One {
        value: Rational,
        row: &'plan RetainedRow,
    },
    Both {
        hidden: [Rational; 2],
        reads: &'plan [[Rational; 2]; 2],
    },
}

impl Memory<'_> {
    fn predict(self) -> Option<[Rational; 2]> {
        match self {
            Self::CoarseOnly => Some([Rational::ZERO; 2]),
            Self::One { value, row } => {
                let [current, future] = row.prediction;
                Some([current.mul(value)?, future.mul(value)?])
            }
            Self::Both { hidden, reads } => Some([dot(reads[0], hidden)?, dot(reads[1], hidden)?]),
        }
    }
}

impl Response {
    fn new(
        basis: &Basis<'_>,
        duration: Rational,
        retention: PlanarLoopRetention,
    ) -> Result<Self, PlanarLoopObservationError> {
        let inverse_wave = basis.wave_energy.positive_reciprocal().ok_or(Arithmetic)?;
        let frequency_squared = basis.flux_energy.mul(inverse_wave).ok_or(Arithmetic)?;
        let reads = loop_rows(basis.wave_loop, frequency_squared, duration).ok_or(Arithmetic)?;
        if matches!(retention, PlanarLoopRetention::Both) {
            return Ok(Self {
                reads,
                retention: Retention::Both,
                residual_gram: [Rational::ZERO; 3],
            });
        }
        let inverse_flux = basis.flux_energy.positive_reciprocal().ok_or(Arithmetic)?;
        let inverse = [inverse_wave, inverse_flux];
        let [current, future] = reads;
        let gram = [
            pair(current, current, inverse).ok_or(Arithmetic)?,
            pair(current, future, inverse).ok_or(Arithmetic)?,
            pair(future, future, inverse).ok_or(Arithmetic)?,
        ];
        if let PlanarLoopRetention::One([a, b]) = retention {
            return Self::retain_one(reads, inverse, gram, [word(a), word(b)]);
        }
        Ok(Self {
            reads,
            retention: Retention::CoarseOnly,
            residual_gram: gram,
        })
    }

    fn retain_one(
        reads: [[Rational; 2]; 2],
        inverse: [Rational; 2],
        gram: [Rational; 3],
        weights: [Rational; 2],
    ) -> Result<Self, PlanarLoopObservationError> {
        let [current, future] = reads;
        let read = [
            dot(weights, [current[0], future[0]]).ok_or(Arithmetic)?,
            dot(weights, [current[1], future[1]]).ok_or(Arithmetic)?,
        ];
        let direction = RetainedDirection::new(read, inverse)?;
        let inverse_energy = direction.inverse_energy;
        let a = pair(current, read, inverse).ok_or(Arithmetic)?;
        let b = pair(future, read, inverse).ok_or(Arithmetic)?;
        let [aa, ab, bb] = gram;
        Ok(Self {
            reads,
            retention: Retention::One(RetainedRow {
                direction,
                prediction: [
                    a.mul(inverse_energy).ok_or(Arithmetic)?,
                    b.mul(inverse_energy).ok_or(Arithmetic)?,
                ],
            }),
            residual_gram: [
                kernel::residual_pair(aa, a, a, inverse_energy).ok_or(Arithmetic)?,
                kernel::residual_pair(ab, a, b, inverse_energy).ok_or(Arithmetic)?,
                kernel::residual_pair(bb, b, b, inverse_energy).ok_or(Arithmetic)?,
            ],
        })
    }

    fn capture(
        &self,
        hidden: [Rational; 2],
        hidden_energy: Rational,
    ) -> Option<(Memory<'_>, Rational)> {
        match &self.retention {
            Retention::CoarseOnly => Some((Memory::CoarseOnly, Rational::ZERO)),
            Retention::One(row) => {
                let (value, charge) = row.direction.capture(hidden)?;
                Some((Memory::One { value, row }, charge))
            }
            Retention::Both => Some((
                Memory::Both {
                    hidden,
                    reads: &self.reads,
                },
                hidden_energy,
            )),
        }
    }

    fn check_tolerance(
        &self,
        remaining: Rational,
        squared_tolerance: Rational,
    ) -> Result<(), PlanarLoopObservationError> {
        if remaining.same(Rational::ZERO)
            || self
                .residual_gram
                .iter()
                .all(|entry| entry.same(Rational::ZERO))
        {
            return Ok(());
        }
        let [current, cross, future] = self.residual_gram;
        let (left, off_diagonal, right) =
            kernel::budget_slack(remaining, squared_tolerance, current, cross, future)
                .ok_or(Arithmetic)?;
        if !super::kernel::slack_psd(left, off_diagonal, right).ok_or(Arithmetic)? {
            return Err(PlanarLoopObservationError::Tolerance);
        }
        Ok(())
    }
}

fn dot([a, b]: [Rational; 2], [x, y]: [Rational; 2]) -> Option<Rational> {
    a.mul(x)?.add(b.mul(y)?)
}

fn pair(left: [Rational; 2], right: [Rational; 2], weights: [Rational; 2]) -> Option<Rational> {
    dot(left, [right[0].mul(weights[0])?, right[1].mul(weights[1])?])
}

fn loop_rows(
    loop_wave: Rational,
    frequency_squared: Rational,
    duration: Rational,
) -> Option<[[Rational; 2]; 2]> {
    let (cosine, flux_to_wave, _) = midpoint_factors(frequency_squared, duration)?;
    Some([
        [loop_wave, Rational::ZERO],
        [loop_wave.mul(cosine)?, loop_wave.mul(flux_to_wave)?],
    ])
}

fn midpoint_factors(
    frequency_squared: Rational,
    duration: Rational,
) -> Option<(Rational, Rational, Rational)> {
    let half = duration.mul(Rational::from_word(1, 2))?;
    let stiffness = frequency_squared.mul(half)?.mul(half)?;
    let inverse = Rational::ONE.add(stiffness)?.positive_reciprocal()?;
    let cosine = Rational::ONE.sub(stiffness)?.mul(inverse)?;
    let flux_to_wave = duration.mul(frequency_squared)?.mul(inverse)?;
    Some((cosine, flux_to_wave, inverse))
}
