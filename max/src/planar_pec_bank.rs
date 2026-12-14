use std::fmt;

use crate::{RationalValue, ellipsoid_curl::Rational};

mod kernel;
mod reference;

use PlanarPecSquareBankError::{Arithmetic, Form};
use reference::Reference;

type Matrix<const R: usize, const C: usize> = [[Rational; C]; R];

/// Candidate for retaining two signed coordinates on the fixed PEC square.
#[derive(Clone, Copy, Debug)]
pub struct PlanarPecSquareBankWitness {
    /// Rows on the original constraint chart. Each chart half drops the first
    /// entry of its physical array and keeps the other seven in order.
    pub encoder: [[RationalValue; 14]; 2],
    /// Signed rate in the reduced generator `[[0, rate], [-rate, 0]]`.
    pub rate: RationalValue,
    /// Reconstruction rows for the coarse projection's oriented diagonal,
    /// lower-right flux, and upper-left flux.
    pub reconstruction: [[RationalValue; 2]; 3],
    /// Upper triangle `[first, cross, second]` of the defect covariance majorant.
    pub covariance: [RationalValue; 3],
    /// Nonnegative bound on the original-energy reconstruction residual.
    pub reconstruction_bound: RationalValue,
    /// Nonnegative bound on the observed defect rate.
    pub defect_bound: RationalValue,
}

/// Fine field on the fixed square with zero electric integrals on its boundary.
#[derive(Clone, Copy, Debug)]
pub struct PlanarPecSquareField<'a> {
    /// Integrals along [`VerifiedPlanarPecSquareBank::ELECTRIC_EDGES`].
    pub electric: &'a [RationalValue; 8],
    /// Signed integrals on [`VerifiedPlanarPecSquareBank::TRIANGLES`].
    pub magnetic: &'a [RationalValue; 8],
}

/// An exact signed result of the square-bank replay.
#[derive(Clone, Copy, Debug)]
pub struct PlanarPecSquareValue(Rational);

impl PlanarPecSquareValue {
    /// Signed numerator and positive denominator in lowest terms.
    pub const fn parts(self) -> (i128, u128) {
        self.0.parts()
    }
}

/// Observations of the original-mass coarse projection, in fixed units.
#[derive(Clone, Copy, Debug)]
pub struct PlanarPecSquareRead {
    /// Projected electric integral on the coarse diagonal from `(0, 0)` to `(1, 1)`.
    pub diagonal: PlanarPecSquareValue,
    /// Counterclockwise flux over the lower-right coarse triangle.
    pub lower_right_flux: PlanarPecSquareValue,
    /// Counterclockwise flux over the upper-left coarse triangle.
    pub upper_left_flux: PlanarPecSquareValue,
}

impl PlanarPecSquareRead {
    fn new([diagonal, lower, upper]: [Rational; 3]) -> Self {
        Self {
            diagonal: PlanarPecSquareValue(diagonal),
            lower_right_flux: PlanarPecSquareValue(lower),
            upper_left_flux: PlanarPecSquareValue(upper),
        }
    }
}

/// The estimate after one more step of the original word.
#[derive(Clone, Copy, Debug)]
pub struct PlanarPecSquarePrefix {
    /// Exact elapsed duration from the original capture.
    pub elapsed: PlanarPecSquareValue,
    /// Signed estimates at this prefix.
    pub read: PlanarPecSquareRead,
    /// Euclidean error bound for the three estimates at this prefix.
    pub error_bound: PlanarPecSquareValue,
}

/// A bank admitted against the original consistent masses of the fixed PEC square.
///
/// The electric tensor is the identity and the magnetic coefficient is one.
/// With consistent electric and magnetic masses `M_e` and `M_b` and signed curl
/// `C_f`, the original midpoint generator is `[[0, M_e⁻¹ C_fᵀ M_b], [-C_f, 0]]`.
/// The energy norm of `(e, b)` is `sqrt(eᵀ M_e e + bᵀ M_b b)`.
#[derive(Debug)]
pub struct VerifiedPlanarPecSquareBank {
    gauss_pivot: [Rational; 14],
    flux_pivot: [Rational; 14],
    mass: Matrix<14, 14>,
    output: Matrix<3, 14>,
    encoder: Matrix<2, 14>,
    reconstruction: Matrix<3, 2>,
    rate: Rational,
    reconstruction_bound: Rational,
    defect_bound: Rational,
}

impl VerifiedPlanarPecSquareBank {
    /// Increasing-endpoint electric edges in the fixed row-major `3 × 3` vertex grid.
    /// Vertices have spacing `1/2` and begin at `(0, 0)`.
    pub const ELECTRIC_EDGES: [[usize; 2]; 8] = reference::ELECTRIC_EDGES;
    /// Counterclockwise fine triangles, in the same vertex numbering.
    pub const TRIANGLES: [[usize; 3]; 8] = reference::TRIANGLES;
    /// Maximum number of positive durations per replay call.
    pub const MAX_STEPS: usize = 64;

    /// Verify original-mass identities and a commuting covariance certificate.
    ///
    /// Admission uses symmetric diagonal dominance as a sufficient positive-form
    /// check. An insufficient form or exact arithmetic width returns a refusal.
    pub fn verify(witness: &PlanarPecSquareBankWitness) -> Result<Self, PlanarPecSquareBankError> {
        if witness.reconstruction_bound.numerator < 0 {
            return Err(PlanarPecSquareBankError::NegativeReconstructionBound);
        }
        if witness.defect_bound.numerator < 0 {
            return Err(PlanarPecSquareBankError::NegativeDefectBound);
        }
        let reference = Reference::verify()?;
        let rate = word(witness.rate);
        let [first, cross, second] = witness.covariance.map(word);
        if !kernel::commutes(rate, first, cross, second) {
            return Err(PlanarPecSquareBankError::NoncommutingCovariance);
        }
        let covariance = [[first, cross], [cross, second]];
        require_form(
            PlanarPecSquareBankForm::Covariance,
            pair_margin(&covariance),
        )?;
        let encoder = decode(&witness.encoder);
        let reconstruction = decode(&witness.reconstruction);
        let reconstruction_bound = word(witness.reconstruction_bound);
        let defect_bound = word(witness.defect_bound);
        verify_residuals(
            &reference,
            &encoder,
            &reconstruction,
            rate,
            &covariance,
            reconstruction_bound,
            defect_bound,
        )?;
        Ok(Self {
            gauss_pivot: reference.chart[0],
            flux_pivot: reference.chart[8],
            mass: reference.mass,
            output: reference.output,
            encoder,
            reconstruction,
            rate,
            reconstruction_bound,
            defect_bound,
        })
    }

    /// Retain the exact initial coarse projection and two extra field scalars.
    /// The given radius bounds the original energy norm. Capture checks the
    /// zero-charge and total-flux constraints and may refuse exact width.
    pub fn capture(
        &self,
        fine: PlanarPecSquareField<'_>,
        energy_radius: RationalValue,
    ) -> Result<CapturedPlanarPecSquareBank<'_>, PlanarPecSquareBankError> {
        if energy_radius.numerator < 0 {
            return Err(PlanarPecSquareBankError::NegativeRadius);
        }
        let coordinates = std::array::from_fn(|i| {
            if i < 7 {
                word(fine.electric[i + 1])
            } else {
                word(fine.magnetic[i - 6])
            }
        });
        let pivot_e = dot(&self.gauss_pivot, &coordinates).ok_or(Arithmetic)?;
        if !pivot_e.same(word(fine.electric[0])) {
            return Err(PlanarPecSquareBankError::Gauss);
        }
        let pivot_b = dot(&self.flux_pivot, &coordinates).ok_or(Arithmetic)?;
        if !pivot_b.same(word(fine.magnetic[0])) {
            return Err(PlanarPecSquareBankError::TotalFlux);
        }
        let radius = word(energy_radius);
        let mass_coordinates = action(&self.mass, &coordinates).ok_or(Arithmetic)?;
        let energy = dot(&coordinates, &mass_coordinates).ok_or(Arithmetic)?;
        let limit = radius.mul(radius).ok_or(Arithmetic)?;
        if !energy.at_most(limit).ok_or(Arithmetic)? {
            return Err(PlanarPecSquareBankError::EnergyBudget);
        }
        let coarse = action(&self.output, &coordinates).ok_or(Arithmetic)?;
        let bank = action(&self.encoder, &coordinates).ok_or(Arithmetic)?;
        Ok(CapturedPlanarPecSquareBank {
            plan: self,
            coarse: PlanarPecSquareRead::new(coarse),
            bank,
            radius,
        })
    }
}

/// Initial coarse projection and two retained values on one original reference.
#[derive(Debug)]
pub struct CapturedPlanarPecSquareBank<'bank> {
    plan: &'bank VerifiedPlanarPecSquareBank,
    coarse: PlanarPecSquareRead,
    bank: [Rational; 2],
    radius: Rational,
}

impl CapturedPlanarPecSquareBank<'_> {
    /// Exact projection at prefix zero, including for an empty word.
    pub const fn coarse(&self) -> PlanarPecSquareRead {
        self.coarse
    }

    /// Replay a word from the original capture. Return one estimate per completed
    /// step. The tolerance applies to the three-component output at each prefix.
    /// Capacity, exact arithmetic width, or an insufficient error budget can refuse the word.
    pub fn replay(
        &self,
        durations: &[RationalValue],
        tolerance: RationalValue,
    ) -> Result<Vec<PlanarPecSquarePrefix>, PlanarPecSquareBankError> {
        if durations.len() > VerifiedPlanarPecSquareBank::MAX_STEPS {
            return Err(PlanarPecSquareBankError::WordLength {
                steps: durations.len(),
            });
        }
        if tolerance.numerator < 0 {
            return Err(PlanarPecSquareBankError::NegativeTolerance);
        }
        if durations.is_empty() {
            return Ok(Vec::new());
        }
        let mut total = Rational::ZERO;
        for (index, &duration) in durations.iter().enumerate() {
            if duration.numerator <= 0 {
                return Err(PlanarPecSquareBankError::NonPositiveDuration { step: index + 1 });
            }
            total = total.add(word(duration)).ok_or(Arithmetic)?;
        }
        if !self
            .bound(total)
            .ok_or(Arithmetic)?
            .at_most(word(tolerance))
            .ok_or(Arithmetic)?
        {
            return Err(PlanarPecSquareBankError::Tolerance);
        }

        let mut output = Vec::new();
        output
            .try_reserve_exact(durations.len())
            .map_err(|_| PlanarPecSquareBankError::Allocation)?;
        let mut elapsed = Rational::ZERO;
        let mut state = self.bank;
        for &duration in durations {
            let duration = word(duration);
            elapsed = elapsed.add(duration).ok_or(Arithmetic)?;
            state = advance(state, self.plan.rate, duration).ok_or(Arithmetic)?;
            let read = action(&self.plan.reconstruction, &state).ok_or(Arithmetic)?;
            output.push(PlanarPecSquarePrefix {
                elapsed: PlanarPecSquareValue(elapsed),
                read: PlanarPecSquareRead::new(read),
                error_bound: PlanarPecSquareValue(self.bound(elapsed).ok_or(Arithmetic)?),
            });
        }
        Ok(output)
    }

    fn bound(&self, elapsed: Rational) -> Option<Rational> {
        self.radius.mul(
            self.plan
                .reconstruction_bound
                .add(elapsed.mul(self.plan.defect_bound)?)?,
        )
    }
}

/// Positive form tested when admitting the residual bank.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PlanarPecSquareBankForm {
    /// Commuting covariance majorant.
    Covariance,
    /// Original-energy reconstruction residual, over all three signed rows.
    Reconstruction,
    /// Original-energy intertwining defect covered by the majorant.
    Intertwining,
    /// Covariance seen by all three reconstructed rows.
    ObservedDefect,
}

/// Failure to admit, capture or replay a square-bank certificate.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PlanarPecSquareBankError {
    /// A checked exact value exceeded the supported width.
    Arithmetic,
    /// The original reference failed its physical matrix identity checks.
    Reference,
    /// The proposed reconstruction bound is negative.
    NegativeReconstructionBound,
    /// The proposed observed defect bound is negative.
    NegativeDefectBound,
    /// The proposed covariance fails to commute with the bank generator.
    NoncommutingCovariance,
    /// A positive form failed the sufficient row margin test.
    Form(PlanarPecSquareBankForm),
    /// The midpoint Gauss charge is nonzero.
    Gauss,
    /// The total signed magnetic flux is nonzero.
    TotalFlux,
    /// The original energy radius is negative.
    NegativeRadius,
    /// The captured state exceeds the original energy radius.
    EnergyBudget,
    /// The requested tolerance is negative.
    NegativeTolerance,
    /// The replay exceeds the supported step count.
    WordLength {
        /// Number of requested steps.
        steps: usize,
    },
    /// A duration is zero or negative.
    NonPositiveDuration {
        /// One-based index of the failing step.
        step: usize,
    },
    /// The elapsed-time model bound exceeds the requested tolerance.
    Tolerance,
    /// Result allocation failed.
    Allocation,
}

impl fmt::Display for PlanarPecSquareBankError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::Arithmetic => f.write_str("PEC square bank exceeds exact arithmetic width"),
            Self::Reference => f.write_str("PEC square bank reference identities failed"),
            Self::NegativeReconstructionBound => f.write_str("negative reconstruction bound"),
            Self::NegativeDefectBound => f.write_str("negative observed defect bound"),
            Self::NoncommutingCovariance => {
                f.write_str("covariance does not commute with bank generator")
            }
            Self::Form(form) => write!(f, "PEC square bank lacks positive form for {form:?}"),
            Self::Gauss => f.write_str("PEC square bank needs zero midpoint Gauss charge"),
            Self::TotalFlux => f.write_str("PEC square bank needs zero total signed flux"),
            Self::NegativeRadius => f.write_str("negative original energy radius"),
            Self::EnergyBudget => f.write_str("PEC square field exceeds original energy radius"),
            Self::NegativeTolerance => f.write_str("negative output tolerance"),
            Self::WordLength { steps } => write!(
                f,
                "PEC square word has {steps} steps, maximum {}",
                VerifiedPlanarPecSquareBank::MAX_STEPS
            ),
            Self::NonPositiveDuration { step } => write!(
                f,
                "PEC square word needs a positive duration at step {step}"
            ),
            Self::Tolerance => f.write_str("PEC square word exceeds joint output tolerance"),
            Self::Allocation => f.write_str("PEC square bank could not allocate replay results"),
        }
    }
}

impl std::error::Error for PlanarPecSquareBankError {}

fn verify_residuals(
    reference: &Reference,
    encoder: &Matrix<2, 14>,
    reconstruction: &Matrix<3, 2>,
    rate: Rational,
    covariance: &Matrix<2, 2>,
    eta: Rational,
    delta: Rational,
) -> Result<(), PlanarPecSquareBankError> {
    let residual = difference(
        &reference.output,
        &product(reconstruction, encoder).ok_or(Arithmetic)?,
    )
    .ok_or(Arithmetic)?;
    let residual_gram = gram(&residual, &reference.inverse_mass).ok_or(Arithmetic)?;
    let residual_slack =
        difference(&diagonal(eta.mul(eta).ok_or(Arithmetic)?), &residual_gram).ok_or(Arithmetic)?;
    require_form(
        PlanarPecSquareBankForm::Reconstruction,
        triple_margin(&residual_slack),
    )?;

    let reduced = [
        [Rational::ZERO, rate],
        [Rational::ZERO.sub(rate).ok_or(Arithmetic)?, Rational::ZERO],
    ];
    let defect = difference(
        &product(encoder, &reference.generator).ok_or(Arithmetic)?,
        &product(&reduced, encoder).ok_or(Arithmetic)?,
    )
    .ok_or(Arithmetic)?;
    let defect_gram = gram(&defect, &reference.inverse_mass).ok_or(Arithmetic)?;
    let defect_slack = difference(covariance, &defect_gram).ok_or(Arithmetic)?;
    require_form(
        PlanarPecSquareBankForm::Intertwining,
        pair_margin(&defect_slack),
    )?;

    let observed_gram = gram(reconstruction, covariance).ok_or(Arithmetic)?;
    let observed_slack = difference(
        &diagonal(delta.mul(delta).ok_or(Arithmetic)?),
        &observed_gram,
    )
    .ok_or(Arithmetic)?;
    require_form(
        PlanarPecSquareBankForm::ObservedDefect,
        triple_margin(&observed_slack),
    )
}

fn require_form(
    form: PlanarPecSquareBankForm,
    passed: Option<bool>,
) -> Result<(), PlanarPecSquareBankError> {
    if passed.ok_or(Arithmetic)? {
        Ok(())
    } else {
        Err(Form(form))
    }
}

fn pair_margin(a: &Matrix<2, 2>) -> Option<bool> {
    Some(
        a[0][1].same(a[1][0])
            && kernel::row_has_margin(a[0][0], a[0][1], Rational::ZERO)?
            && kernel::row_has_margin(a[1][1], a[1][0], Rational::ZERO)?,
    )
}

fn triple_margin(a: &Matrix<3, 3>) -> Option<bool> {
    for (i, row) in a.iter().enumerate() {
        let j = (i + 1) % 3;
        let k = (i + 2) % 3;
        if !row[j].same(a[j][i]) || !kernel::row_has_margin(row[i], row[j], row[k])? {
            return Some(false);
        }
    }
    Some(true)
}

fn advance(state: [Rational; 2], rate: Rational, duration: Rational) -> Option<[Rational; 2]> {
    let half_step = duration.mul(rate)?.mul(q(1, 2))?;
    let square = half_step.mul(half_step)?;
    let inverse = Rational::ONE.add(square)?.positive_reciprocal()?;
    let diagonal = Rational::ONE.sub(square)?.mul(inverse)?;
    let off = q(2, 1).mul(half_step)?.mul(inverse)?;
    action(
        &[[diagonal, off], [Rational::ZERO.sub(off)?, diagonal]],
        &state,
    )
}

fn q(numerator: i64, denominator: u64) -> Rational {
    Rational::from_word(numerator, denominator)
}

fn word(value: RationalValue) -> Rational {
    q(value.numerator, value.denominator.get())
}

fn decode<const R: usize, const C: usize>(matrix: &[[RationalValue; C]; R]) -> Matrix<R, C> {
    matrix.map(|row| row.map(word))
}

fn dot<const N: usize>(left: &[Rational; N], right: &[Rational; N]) -> Option<Rational> {
    left.iter()
        .zip(right)
        .try_fold(Rational::ZERO, |sum, (&left, &right)| {
            kernel::dot_step(sum, left, right)
        })
}

fn action<const R: usize, const C: usize>(
    matrix: &Matrix<R, C>,
    x: &[Rational; C],
) -> Option<[Rational; R]> {
    let mut result = [Rational::ZERO; R];
    for (entry, row) in result.iter_mut().zip(matrix) {
        *entry = dot(row, x)?;
    }
    Some(result)
}

fn transpose<const R: usize, const C: usize>(matrix: &Matrix<R, C>) -> Matrix<C, R> {
    std::array::from_fn(|j| std::array::from_fn(|i| matrix[i][j]))
}

fn product<const R: usize, const K: usize, const C: usize>(
    left: &Matrix<R, K>,
    right: &Matrix<K, C>,
) -> Option<Matrix<R, C>> {
    let columns = transpose(right);
    let mut result = [[Rational::ZERO; C]; R];
    for (row, left_row) in result.iter_mut().zip(left) {
        for (entry, column) in row.iter_mut().zip(&columns) {
            *entry = dot(left_row, column)?;
        }
    }
    Some(result)
}

fn gram<const R: usize, const N: usize>(
    rows: &Matrix<R, N>,
    metric: &Matrix<N, N>,
) -> Option<Matrix<R, R>> {
    product(&product(rows, metric)?, &transpose(rows))
}

fn difference<const R: usize, const C: usize>(
    left: &Matrix<R, C>,
    right: &Matrix<R, C>,
) -> Option<Matrix<R, C>> {
    let mut result = *left;
    for (row, subtract) in result.iter_mut().zip(right) {
        for (entry, &value) in row.iter_mut().zip(subtract) {
            *entry = entry.sub(value)?;
        }
    }
    Some(result)
}

fn diagonal<const N: usize>(entry: Rational) -> Matrix<N, N> {
    let mut matrix = [[Rational::ZERO; N]; N];
    for (i, row) in matrix.iter_mut().enumerate() {
        row[i] = entry;
    }
    matrix
}
