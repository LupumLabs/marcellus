use std::{fmt, num::NonZeroU64};

use crate::replay::curl::{FrozenWorkReceipt, FrozenWorkSource, SquaredCurlBudget};

// Whitney remeshing uses the same rational arithmetic.
mod kernel;
pub(crate) use kernel::Rational;

const MAX_DIMENSION: usize = 64;
const MAX_FRAME_COLUMNS: usize = MAX_DIMENSION + 1;

/// Adjacent rational entries with the same denominator.
///
/// A table consists of a slice of nonempty chunks. Concatenate the chunks in
/// order, with each denominator applying to its own entries.
#[derive(Clone, Copy, Debug)]
pub struct RationalChunk<'a> {
    /// Signed numerators for the entries in this chunk.
    pub numerators: &'a [i64],
    /// Positive denominator for every entry in this chunk.
    pub denominator: NonZeroU64,
}

/// An exact signed rational scalar.
#[derive(Clone, Copy, Debug)]
pub struct RationalValue {
    /// Signed numerator.
    pub numerator: i64,
    /// Positive denominator.
    pub denominator: NonZeroU64,
}

/// A target curl map and a positive diagonal metric on its components.
///
/// For the component map C and diagonal weights W, the squared curl of a
/// field v is (Cv)ᵀ W (Cv).
#[derive(Clone, Copy, Debug)]
pub struct EllipsoidCurlMetric<'a> {
    /// Row-major component coefficients in the common target column order.
    pub coefficients: &'a [RationalChunk<'a>],
    /// Strictly positive weights, one per component row.
    pub weights: &'a [RationalChunk<'a>],
}

/// A positive definite parameter metric D = Uᵀ diag(weights) U.
#[derive(Clone, Copy, Debug)]
pub struct EllipsoidParameterMetric<'a> {
    /// Full row-major upper triangular U, with ones on the diagonal.
    pub upper: &'a [RationalChunk<'a>],
    /// Strictly positive weights, one per parameter.
    pub weights: &'a [RationalChunk<'a>],
}

/// Target tables and original-source containment evidence for one ellipsoid.
#[derive(Clone, Copy, Debug)]
pub struct EllipsoidCurlInput<'a> {
    /// Number of target field coordinates.
    pub columns: usize,
    /// Number of parameters.
    pub parameters: usize,
    /// Row-major target work map T in the original declared signed test order.
    pub work: &'a [RationalChunk<'a>],
    /// Row-major frame [L, b₀] in the same test order, with the center last.
    pub frame: &'a [RationalChunk<'a>],
    /// Parameter realizing the original frozen moments b₀ + Lz.
    pub actual_parameter: &'a [RationalChunk<'a>],
    /// Curl map and physical component weights.
    pub curl_metric: EllipsoidCurlMetric<'a>,
    /// Metric for the enclosure zᵀDz ≤ 1.
    pub parameter_metric: EllipsoidParameterMetric<'a>,
}

/// A nonnegative multiplier and a weighted-square factor of the upper pencil.
#[derive(Clone, Copy, Debug)]
pub struct EllipsoidCurlUpper<'a> {
    /// Multiplier of the ellipsoid constraint.
    pub multiplier: RationalValue,
    /// Row-major factor with one column per parameter and the center column last.
    pub coefficients: &'a [RationalChunk<'a>],
    /// Nonnegative weight per factor row. An empty factor represents zero.
    pub weights: &'a [RationalChunk<'a>],
}

/// A physical curl direction and signed work multipliers for a lower bound.
///
/// Replay checks CᵀWr = Tᵀy for the direction r and the multipliers y.
#[derive(Clone, Copy, Debug)]
pub struct EllipsoidCurlPair<'a> {
    /// Direction r in physical curl component order.
    pub curl_direction: &'a [RationalChunk<'a>],
    /// Multipliers y in the original declared signed test order.
    pub work_multipliers: &'a [RationalChunk<'a>],
}

/// An equilibrated lower-bound candidate with its parameter support solve.
#[derive(Clone, Copy, Debug)]
pub struct EllipsoidCurlSupport<'a> {
    /// Direction and multipliers for the physical pairing.
    pub pair: EllipsoidCurlPair<'a>,
    /// Parameter coordinates t solving Dt = Lᵀy.
    pub solve: &'a [RationalChunk<'a>],
}

/// The bounded dimension referred to by a registration or witness error.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EllipsoidCurlDimension {
    /// Target field coordinates.
    Fields,
    /// Declared signed work rows.
    WorkRows,
    /// Curl component rows.
    CurlComponents,
    /// Ellipsoid parameters.
    Parameters,
    /// Rows in the weighted-square upper factor.
    UpperRows,
}

/// The table or vector referred to by a validation or allocation error.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EllipsoidCurlTable {
    /// Target work coefficients.
    Work,
    /// Work frame [L, b₀].
    Frame,
    /// Parameter of the original frozen moments.
    ActualParameter,
    /// Curl component coefficients.
    CurlCoefficients,
    /// Curl component weights.
    CurlWeights,
    /// Parameter metric factor U.
    ParameterUpper,
    /// Parameter metric weights.
    ParameterWeights,
    /// Affine lift X.
    Lift,
    /// Replayed curl of the affine lift CX.
    CurlLift,
    /// Proposed left annihilator of the target work map.
    Annihilator,
    /// Upper pencil factor coefficients.
    UpperCoefficients,
    /// Upper pencil factor weights.
    UpperWeights,
    /// Curl direction in an equilibrium pair.
    PairCurlDirection,
    /// Work multipliers in an equilibrium pair.
    PairWorkMultipliers,
    /// Proposed solution of the parameter support equation.
    SupportSolve,
    /// Affordable parameter in a mixed candidate.
    AffordableParameter,
    /// Over-budget parameter in a mixed candidate.
    OverBudgetParameter,
}

/// The exact calculation referred to by an arithmetic refusal.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EllipsoidCurlCheck {
    /// Membership and moment evaluation for the original source.
    SourceContainment,
    /// Signed work action of the affine lift.
    Reachability,
    /// Work and frame action of a proposed annihilator.
    RangeObstruction,
    /// Weighted-square identity for the upper pencil.
    Admission,
    /// Equilibrium and squared norm of a physical curl direction.
    Equilibrium,
    /// Solve and inequality for the uniform lower bound.
    Support,
    /// Membership and energy of the affordable realization.
    MixedAffordable,
    /// Membership and lower bound of the over-budget datum.
    MixedOverBudget,
}

/// Refusal to register the system or certify the proposed witness.
///
/// A rejected witness leaves the conclusion open and the registered tables
/// available for a different witness. Arithmetic and allocation errors report
/// the replay's resource limits.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EllipsoidCurlError {
    /// The receipt belongs to a different original source registration.
    ForeignReceipt,
    /// A supplied dimension exceeds its permitted maximum.
    DimensionLimit {
        /// Affected dimension.
        dimension: EllipsoidCurlDimension,
        /// Maximum permitted size.
        limit: usize,
        /// Supplied size.
        actual: usize,
    },
    /// The table has more chunks than its entry bound permits.
    ChunkLimit {
        /// Affected table.
        table: EllipsoidCurlTable,
        /// Maximum number of chunks for the table.
        limit: usize,
        /// Supplied number of chunks.
        actual: usize,
    },
    /// A chunk has no entries.
    EmptyChunk {
        /// Affected table.
        table: EllipsoidCurlTable,
        /// Index of the empty chunk.
        chunk: usize,
    },
    /// The table has the wrong number of rational entries.
    TableShape {
        /// Affected table.
        table: EllipsoidCurlTable,
        /// Required number of entries.
        expected: usize,
        /// Supplied number of entries, capped at usize::MAX.
        actual: usize,
    },
    /// A metric weight is nonpositive or an upper factor weight is negative.
    InvalidWeight {
        /// Affected weight table.
        table: EllipsoidCurlTable,
        /// First invalid weight.
        row: usize,
    },
    /// The parameter metric factor fails the unit-upper-triangular condition.
    ParameterUpperMismatch {
        /// Row of the first invalid entry.
        row: usize,
        /// Column of the first invalid entry.
        column: usize,
    },
    /// The supplied original parameter lies outside the enclosure.
    ActualParameterOutside,
    /// The work frame at the original parameter differs from the receipt.
    ReceiptMomentMismatch {
        /// First mismatching signed work row.
        row: usize,
    },
    /// The work action of the lift differs from the frame.
    LiftMismatch {
        /// First mismatching signed work row.
        row: usize,
        /// Column of the first mismatching frame entry.
        column: usize,
    },
    /// The proposed range obstruction fails to annihilate the work map.
    RangeAnnihilatorMismatch {
        /// First target column with nonzero pairing.
        column: usize,
    },
    /// The proposed range obstruction also annihilates the full frame.
    TrivialRangeObstruction,
    /// The upper multiplier is negative.
    NegativeMultiplier,
    /// The proposed weighted-square factor differs from the upper pencil.
    PencilMismatch {
        /// Row of the first mismatching upper triangle entry.
        row: usize,
        /// Column of the first mismatching upper triangle entry.
        column: usize,
    },
    /// The pair fails equilibrium.
    UnbalancedColumn {
        /// First target column where the two actions differ.
        column: usize,
    },
    /// The equilibrated curl direction has zero squared norm.
    ZeroPairEnergy,
    /// The proposed parameter support solve is inexact.
    SupportSolveMismatch {
        /// First mismatching parameter row.
        row: usize,
    },
    /// The proposed support pair fails the strict uniform comparison.
    SupportDoesNotExclude,
    /// The supplied affordable parameter lies outside the enclosure.
    AffordableParameterOutside,
    /// The supplied over-budget parameter lies outside the enclosure.
    OverBudgetParameterOutside,
    /// The affine lift of the affordable parameter exceeds the budget.
    AffordableExceedsBudget,
    /// The lower bound for the proposed over-budget parameter is at or below budget.
    PairDoesNotExcludeAtParameter,
    /// A rational calculation exceeds the checked 128-bit range.
    ArithmeticOutOfRange {
        /// Calculation that exceeded the range.
        check: EllipsoidCurlCheck,
    },
    /// Bounded table storage could not be reserved.
    AllocationFailed {
        /// Table whose allocation failed.
        table: EllipsoidCurlTable,
    },
}

impl fmt::Display for EllipsoidCurlError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::ForeignReceipt => {
                f.write_str("receipt belongs to a different source registration")
            }
            Self::DimensionLimit {
                dimension,
                limit,
                actual,
            } => {
                write!(
                    f,
                    "{dimension:?} supports at most {limit}, received {actual}"
                )
            }
            Self::ChunkLimit {
                table,
                limit,
                actual,
            } => {
                write!(
                    f,
                    "{table:?} supports at most {limit} chunks, received {actual}"
                )
            }
            Self::EmptyChunk { table, chunk } => {
                write!(f, "{table:?} chunk {chunk} is empty")
            }
            Self::TableShape {
                table,
                expected,
                actual,
            } => {
                write!(
                    f,
                    "expected {expected} {table:?} entries, received {actual}"
                )
            }
            Self::InvalidWeight { table, row } => {
                write!(f, "{table:?} weight at row {row} has an invalid sign")
            }
            Self::ParameterUpperMismatch { row, column } => {
                write!(
                    f,
                    "parameter factor at ({row}, {column}) fails unit upper triangularity"
                )
            }
            Self::ActualParameterOutside => {
                f.write_str("original parameter lies outside the ellipsoid")
            }
            Self::ReceiptMomentMismatch { row } => {
                write!(
                    f,
                    "work frame differs from the original moment at row {row}"
                )
            }
            Self::LiftMismatch { row, column } => {
                write!(
                    f,
                    "lift work action differs from the frame at ({row}, {column})"
                )
            }
            Self::RangeAnnihilatorMismatch { column } => {
                write!(
                    f,
                    "range annihilator has nonzero work pairing at column {column}"
                )
            }
            Self::TrivialRangeObstruction => {
                f.write_str("range annihilator also annihilates the work frame")
            }
            Self::NegativeMultiplier => f.write_str("upper multiplier is negative"),
            Self::PencilMismatch { row, column } => {
                write!(
                    f,
                    "weighted-square factor differs from the pencil at ({row}, {column})"
                )
            }
            Self::UnbalancedColumn { column } => {
                write!(
                    f,
                    "curl direction and work multiplier differ at column {column}"
                )
            }
            Self::ZeroPairEnergy => {
                f.write_str("equilibrated curl direction has zero squared norm")
            }
            Self::SupportSolveMismatch { row } => {
                write!(f, "support solve fails the equation at parameter {row}")
            }
            Self::SupportDoesNotExclude => {
                f.write_str("support bound fails strict exclusion over the ellipsoid")
            }
            Self::AffordableParameterOutside => {
                f.write_str("affordable parameter lies outside the ellipsoid")
            }
            Self::OverBudgetParameterOutside => {
                f.write_str("over-budget parameter lies outside the ellipsoid")
            }
            Self::AffordableExceedsBudget => {
                f.write_str("affine lift of the affordable parameter exceeds the budget")
            }
            Self::PairDoesNotExcludeAtParameter => {
                f.write_str("lower bound at the over-budget parameter is at or below budget")
            }
            Self::ArithmeticOutOfRange { check } => {
                write!(f, "{check:?} rational replay exceeds 128-bit range")
            }
            Self::AllocationFailed { table } => write!(f, "could not reserve {table:?} storage"),
        }
    }
}

impl std::error::Error for EllipsoidCurlError {}

/// A target and work ellipsoid containing the original frozen signed moments.
///
/// The caller supplies the assembled target work and curl tables in the
/// registered test and field orders. Registration checks receipt identity and
/// source containment. The system owns the validated target and enclosure tables.
#[derive(Debug)]
pub struct ReceiptEllipsoidCurlSystem<'a> {
    work: Matrix,
    frame: Matrix,
    curl: WeightedRows,
    parameter_metric: WeightedRows,
    receipt: FrozenWorkReceipt<'a>,
}

impl<'a> ReceiptEllipsoidCurlSystem<'a> {
    /// Bind a target to the original receipt and check that its ellipsoid contains it.
    ///
    /// Each dimension may be at most 64. Empty dimensions are valid, with
    /// one center column in the frame even when there are zero parameters.
    pub fn new(
        source: &'a FrozenWorkSource<'a>,
        receipt: FrozenWorkReceipt<'a>,
        input: EllipsoidCurlInput<'_>,
    ) -> Result<Self, EllipsoidCurlError> {
        use EllipsoidCurlDimension as Dimension;
        use EllipsoidCurlTable as Table;

        if !receipt.belongs_to(source) {
            return Err(EllipsoidCurlError::ForeignReceipt);
        }
        let moments = receipt.moments();
        let rows = moments.numerators.len();
        let EllipsoidCurlInput {
            columns,
            parameters,
            work,
            frame,
            actual_parameter,
            curl_metric,
            parameter_metric,
        } = input;
        check_dimension(Dimension::Fields, columns, MAX_DIMENSION)?;
        check_dimension(Dimension::WorkRows, rows, MAX_DIMENSION)?;
        check_dimension(Dimension::Parameters, parameters, MAX_DIMENSION)?;
        let curl_weights = CheckedChunks::bounded(
            curl_metric.weights,
            Table::CurlWeights,
            Dimension::CurlComponents,
            MAX_DIMENSION,
        )?;
        let curl_coefficients = CheckedChunks::exact(
            curl_metric.coefficients,
            Table::CurlCoefficients,
            curl_weights.len * columns,
        )?;
        let work = CheckedChunks::exact(work, Table::Work, rows * columns)?;
        let frame = CheckedChunks::exact(frame, Table::Frame, rows * (parameters + 1))?;
        let actual = CheckedChunks::exact(actual_parameter, Table::ActualParameter, parameters)?;
        let upper = CheckedChunks::exact(
            parameter_metric.upper,
            Table::ParameterUpper,
            parameters * parameters,
        )?;
        let parameter_weights = CheckedChunks::exact(
            parameter_metric.weights,
            Table::ParameterWeights,
            parameters,
        )?;

        let parameter_metric = WeightedRows::decode(parameters, upper, parameter_weights, false)?;
        for row in 0..parameters {
            for (column, &entry) in parameter_metric.coefficients.row(row)[..=row]
                .iter()
                .enumerate()
            {
                let expected = if column == row {
                    Rational::ONE
                } else {
                    Rational::ZERO
                };
                if !entry.same(expected) {
                    return Err(EllipsoidCurlError::ParameterUpperMismatch { row, column });
                }
            }
        }

        let actual = actual.augmented_point();
        let check = EllipsoidCurlCheck::SourceContainment;
        if !parameter_metric.contains(&actual[..parameters], check)? {
            return Err(EllipsoidCurlError::ActualParameterOutside);
        }
        let frame = Matrix::decode(rows, parameters + 1, frame)?;
        let denominator = u64::from(moments.denominator.get());
        for (row, &numerator) in moments.numerators.iter().enumerate() {
            let moment = frame.row_dot(row, &actual[..=parameters], check)?;
            if !moment.same(Rational::from_word(numerator, denominator)) {
                return Err(EllipsoidCurlError::ReceiptMomentMismatch { row });
            }
        }

        Ok(Self {
            work: Matrix::decode(rows, columns, work)?,
            frame,
            curl: WeightedRows::decode(columns, curl_coefficients, curl_weights, false)?,
            parameter_metric,
            receipt,
        })
    }

    /// Return the receipt contained in this work ellipsoid.
    pub const fn receipt(&self) -> FrozenWorkReceipt<'a> {
        self.receipt
    }

    /// Check T X = [L, b₀] for a row-major affine lift with the center last.
    ///
    /// A successful lift supplies a target field at every point of the enclosure.
    pub fn check_reachability(
        &self,
        lift: &[RationalChunk<'_>],
    ) -> Result<ReachableEllipsoidCurl<'_, 'a>, EllipsoidCurlError> {
        let fields = self.work.columns;
        let frame_columns = self.frame.columns;
        let lift = CheckedChunks::exact(lift, EllipsoidCurlTable::Lift, fields * frame_columns)?;
        let lift = Matrix::decode_transpose(fields, frame_columns, lift)?;
        let check = EllipsoidCurlCheck::Reachability;
        for row in 0..self.work.rows {
            for (column, &expected) in self.frame.row(row).iter().enumerate() {
                let value = self.work.row_dot(row, lift.row(column), check)?;
                if !value.same(expected) {
                    return Err(EllipsoidCurlError::LiftMismatch { row, column });
                }
            }
        }
        Ok(ReachableEllipsoidCurl {
            system: self,
            lift_transpose: lift,
        })
    }

    /// Certify that some datum in the ellipsoid lies outside the range of T.
    ///
    /// The annihilator must vanish on T and have a nonzero pairing with a
    /// column of [L, b₀].
    pub fn check_range_obstruction(
        &self,
        annihilator: &[RationalChunk<'_>],
    ) -> Result<(), EllipsoidCurlError> {
        let annihilator =
            CheckedChunks::exact(annihilator, EllipsoidCurlTable::Annihilator, self.work.rows)?
                .decode()?;
        let check = EllipsoidCurlCheck::RangeObstruction;
        for column in 0..self.work.columns {
            if !self.work.column_dot(column, &annihilator, check)?.is_zero() {
                return Err(EllipsoidCurlError::RangeAnnihilatorMismatch { column });
            }
        }
        for column in 0..self.frame.columns {
            if !self
                .frame
                .column_dot(column, &annihilator, check)?
                .is_zero()
            {
                return Ok(());
            }
        }
        Err(EllipsoidCurlError::TrivialRangeObstruction)
    }
}

/// A receipt-bound work ellipsoid with a checked affine lift for the whole frame.
#[derive(Debug)]
pub struct ReachableEllipsoidCurl<'system, 'receipt> {
    system: &'system ReceiptEllipsoidCurlSystem<'receipt>,
    lift_transpose: Matrix,
}

impl ReachableEllipsoidCurl<'_, '_> {
    /// Certify a field of squared curl at most the budget for every datum.
    ///
    /// Replay requires `Fᵀ diag(w) F = blockdiag(λD, β − λ) − (CX)ᵀ W (CX)`.
    /// Here `X` is the checked lift, `β` is the squared budget, `λ ≥ 0` is the
    /// witness multiplier, and `F` and `w` are the factor and its weights.
    /// The factor may have up to one more row than the number of parameters.
    pub fn check_admission(
        &self,
        budget: SquaredCurlBudget,
        witness: EllipsoidCurlUpper<'_>,
    ) -> Result<(), EllipsoidCurlError> {
        let multiplier = Rational::from_word(
            witness.multiplier.numerator,
            witness.multiplier.denominator.get(),
        );
        if multiplier.is_negative() {
            return Err(EllipsoidCurlError::NegativeMultiplier);
        }
        let columns = self.system.frame.columns;
        let parameters = columns - 1;
        let weights = CheckedChunks::bounded(
            witness.weights,
            EllipsoidCurlTable::UpperWeights,
            EllipsoidCurlDimension::UpperRows,
            columns,
        )?;
        let coefficients = CheckedChunks::exact(
            witness.coefficients,
            EllipsoidCurlTable::UpperCoefficients,
            weights.len * columns,
        )?;

        let factor = WeightedRows::decode(columns, coefficients, weights, true)?;
        let check = EllipsoidCurlCheck::Admission;
        let beta = budget_value(budget);
        let center = check.exact(beta.sub(multiplier))?;
        let curl_lift = self.curl_lift_transpose()?;
        let parameter_metric = &self.system.parameter_metric;
        let curl_weights = &self.system.curl.weights;
        // Both Gram matrices and the augmented parameter form are symmetric.
        for row in 0..columns {
            for column in row..columns {
                let base = if row == parameters {
                    center
                } else if column == parameters || multiplier.is_zero() {
                    Rational::ZERO
                } else {
                    check.exact(multiplier.mul(parameter_metric.gram_entry(row, column, check)?))?
                };
                let energy = weighted_dot(
                    curl_lift.row(row).iter().copied(),
                    curl_lift.row(column).iter().copied(),
                    curl_weights,
                    check,
                )?;
                let claimed = factor.gram_entry(row, column, check)?;
                if !check.exact(base.upper_matches(energy, claimed))? {
                    return Err(EllipsoidCurlError::PencilMismatch { row, column });
                }
            }
        }
        Ok(())
    }

    /// Certify strictly over-budget squared curl for every realization of every datum.
    ///
    /// For an equilibrated pair `(r, y)` and a checked solve `Dt = Lᵀy`, let
    /// `e = rᵀWr > 0`, `a = tᵀDt`, and `d = (yᵀb₀)² − a − βe`, where
    /// `β` is the squared budget. Replay requires `d > 0` and `d² > 4aβe`.
    pub fn check_exclusion(
        &self,
        budget: SquaredCurlBudget,
        witness: EllipsoidCurlSupport<'_>,
    ) -> Result<(), EllipsoidCurlError> {
        let parameters = self.system.frame.columns - 1;
        let solve =
            CheckedChunks::exact(witness.solve, EllipsoidCurlTable::SupportSolve, parameters)?;
        let pair = self.check_pair(witness.pair)?;
        let solve = solve.decode()?;
        let check = EllipsoidCurlCheck::Support;
        let metric = &self.system.parameter_metric;
        let mut weighted = [Rational::ZERO; MAX_DIMENSION];
        let mut uncertainty = Rational::ZERO;
        // Keep diag(weights) U t for the transpose action in D t.
        for (row, &weight) in metric.weights.iter().enumerate() {
            let value = metric.coefficients.row_dot(row, &solve, check)?;
            weighted[row] = check.exact(weight.mul(value))?;
            let square = check.exact(value.mul(weighted[row]))?;
            uncertainty = check.exact(uncertainty.add(square))?;
        }
        for row in 0..parameters {
            let value = metric
                .coefficients
                .column_dot(row, &weighted[..parameters], check)?;
            let work = self
                .system
                .frame
                .column_dot(row, &pair.multipliers, check)?;
            if !value.same(work) {
                return Err(EllipsoidCurlError::SupportSolveMismatch { row });
            }
        }

        let center = self
            .system
            .frame
            .column_dot(parameters, &pair.multipliers, check)?;
        let threshold = check.exact(budget_value(budget).mul(pair.energy))?;
        if !check.exact(center.strict_support(uncertainty, threshold))? {
            return Err(EllipsoidCurlError::SupportDoesNotExclude);
        }
        Ok(())
    }

    /// Certify one affordable datum and one datum with strictly over-budget realizations.
    ///
    /// Both parameters must belong to the registered ellipsoid. The affordable
    /// datum uses the checked lift with squared curl at most `β`. At the other
    /// datum `b`, the equilibrated pair must have `e = rᵀWr > 0` and
    /// `(yᵀb)² > βe`.
    pub fn check_mixed(
        &self,
        budget: SquaredCurlBudget,
        affordable_parameter: &[RationalChunk<'_>],
        over_budget_parameter: &[RationalChunk<'_>],
        pair: EllipsoidCurlPair<'_>,
    ) -> Result<(), EllipsoidCurlError> {
        let parameters = self.system.frame.columns - 1;
        let affordable = CheckedChunks::exact(
            affordable_parameter,
            EllipsoidCurlTable::AffordableParameter,
            parameters,
        )?
        .augmented_point();
        let over_budget = CheckedChunks::exact(
            over_budget_parameter,
            EllipsoidCurlTable::OverBudgetParameter,
            parameters,
        )?
        .augmented_point();

        let affordable_check = EllipsoidCurlCheck::MixedAffordable;
        let over_budget_check = EllipsoidCurlCheck::MixedOverBudget;
        let beta = budget_value(budget);
        let metric = &self.system.parameter_metric;
        if !metric.contains(&affordable[..parameters], affordable_check)? {
            return Err(EllipsoidCurlError::AffordableParameterOutside);
        }
        if !metric.contains(&over_budget[..parameters], over_budget_check)? {
            return Err(EllipsoidCurlError::OverBudgetParameterOutside);
        }
        let pair = self.check_pair(pair)?;

        let mut field = [Rational::ZERO; MAX_DIMENSION];
        let field = &mut field[..self.system.work.columns];
        for (column, value) in field.iter_mut().enumerate() {
            *value = self.lift_transpose.column_dot(
                column,
                &affordable[..=parameters],
                affordable_check,
            )?;
        }
        let energy = self.system.curl.energy(field, affordable_check)?;
        if !affordable_check.exact(energy.at_most(beta))? {
            return Err(EllipsoidCurlError::AffordableExceedsBudget);
        }

        let mut pairing = Rational::ZERO;
        for (row, &multiplier) in pair.multipliers.iter().enumerate() {
            let moment =
                self.system
                    .frame
                    .row_dot(row, &over_budget[..=parameters], over_budget_check)?;
            let contribution = over_budget_check.exact(moment.mul(multiplier))?;
            pairing = over_budget_check.exact(pairing.add(contribution))?;
        }
        let threshold = over_budget_check.exact(beta.mul(pair.energy))?;
        if !over_budget_check.exact(pairing.strict_point(threshold))? {
            return Err(EllipsoidCurlError::PairDoesNotExcludeAtParameter);
        }
        Ok(())
    }

    fn curl_lift_transpose(&self) -> Result<Matrix, EllipsoidCurlError> {
        let curl = &self.system.curl.coefficients;
        let rows = self.lift_transpose.rows;
        let columns = curl.rows;
        let mut entries = reserve(rows * columns, EllipsoidCurlTable::CurlLift)?;
        for row in 0..rows {
            for curl_row in 0..columns {
                entries.push(curl.row_dot(
                    curl_row,
                    self.lift_transpose.row(row),
                    EllipsoidCurlCheck::Admission,
                )?);
            }
        }
        Ok(Matrix {
            rows,
            columns,
            entries,
        })
    }

    fn check_pair(&self, pair: EllipsoidCurlPair<'_>) -> Result<BalancedPair, EllipsoidCurlError> {
        let curl = &self.system.curl;
        let direction = CheckedChunks::exact(
            pair.curl_direction,
            EllipsoidCurlTable::PairCurlDirection,
            curl.coefficients.rows,
        )?;
        let multipliers = CheckedChunks::exact(
            pair.work_multipliers,
            EllipsoidCurlTable::PairWorkMultipliers,
            self.system.work.rows,
        )?;

        let direction = direction.decode()?;
        let multipliers = multipliers.decode()?;
        let check = EllipsoidCurlCheck::Equilibrium;
        let mut weighted = [Rational::ZERO; MAX_DIMENSION];
        let weighted = &mut weighted[..direction.len()];
        for ((entry, &value), &weight) in weighted.iter_mut().zip(&direction).zip(&curl.weights) {
            *entry = check.exact(weight.mul(value))?;
        }
        for column in 0..self.system.work.columns {
            let curl_action = curl.coefficients.column_dot(column, weighted, check)?;
            let work_action = self.system.work.column_dot(column, &multipliers, check)?;
            if !curl_action.same(work_action) {
                return Err(EllipsoidCurlError::UnbalancedColumn { column });
            }
        }
        let energy = dot(direction.iter().copied(), weighted.iter().copied(), check)?;
        // The registered component weights make this energy nonnegative.
        if energy.is_zero() {
            return Err(EllipsoidCurlError::ZeroPairEnergy);
        }
        Ok(BalancedPair {
            multipliers,
            energy,
        })
    }
}

struct BalancedPair {
    multipliers: Vec<Rational>,
    energy: Rational,
}

#[derive(Debug)]
struct Matrix {
    rows: usize,
    columns: usize,
    entries: Vec<Rational>,
}

impl Matrix {
    fn decode(
        rows: usize,
        columns: usize,
        chunks: CheckedChunks<'_>,
    ) -> Result<Self, EllipsoidCurlError> {
        debug_assert_eq!(chunks.len, rows * columns);
        let entries = chunks.decode()?;
        Ok(Self {
            rows,
            columns,
            entries,
        })
    }

    fn decode_transpose(
        rows: usize,
        columns: usize,
        chunks: CheckedChunks<'_>,
    ) -> Result<Self, EllipsoidCurlError> {
        debug_assert_eq!(chunks.len, rows * columns);
        let mut entries = reserve(chunks.len, chunks.table)?;
        entries.resize(chunks.len, Rational::ZERO);
        for (index, value) in chunks.values().enumerate() {
            entries[(index % columns) * rows + index / columns] = value;
        }
        Ok(Self {
            rows: columns,
            columns: rows,
            entries,
        })
    }

    fn row(&self, row: usize) -> &[Rational] {
        debug_assert!(row < self.rows);
        let start = row * self.columns;
        &self.entries[start..start + self.columns]
    }

    fn column(&self, column: usize) -> impl ExactSizeIterator<Item = Rational> + '_ {
        debug_assert!(column < self.columns);
        (0..self.rows).map(move |row| self.entries[row * self.columns + column])
    }

    fn row_dot(
        &self,
        row: usize,
        values: &[Rational],
        check: EllipsoidCurlCheck,
    ) -> Result<Rational, EllipsoidCurlError> {
        dot(self.row(row).iter().copied(), values.iter().copied(), check)
    }

    fn column_dot(
        &self,
        column: usize,
        values: &[Rational],
        check: EllipsoidCurlCheck,
    ) -> Result<Rational, EllipsoidCurlError> {
        dot(self.column(column), values.iter().copied(), check)
    }
}

#[derive(Debug)]
struct WeightedRows {
    coefficients: Matrix,
    weights: Vec<Rational>,
}

impl WeightedRows {
    fn decode(
        columns: usize,
        coefficients: CheckedChunks<'_>,
        weights: CheckedChunks<'_>,
        allow_zero: bool,
    ) -> Result<Self, EllipsoidCurlError> {
        let rows = weights.len;
        let table = weights.table;
        let weights = weights.decode()?;
        for (row, &weight) in weights.iter().enumerate() {
            if weight.is_negative() || (!allow_zero && weight.is_zero()) {
                return Err(EllipsoidCurlError::InvalidWeight { table, row });
            }
        }
        Ok(Self {
            coefficients: Matrix::decode(rows, columns, coefficients)?,
            weights,
        })
    }

    fn gram_entry(
        &self,
        row: usize,
        column: usize,
        check: EllipsoidCurlCheck,
    ) -> Result<Rational, EllipsoidCurlError> {
        weighted_dot(
            self.coefficients.column(row),
            self.coefficients.column(column),
            &self.weights,
            check,
        )
    }

    fn energy(
        &self,
        point: &[Rational],
        check: EllipsoidCurlCheck,
    ) -> Result<Rational, EllipsoidCurlError> {
        let mut energy = Rational::ZERO;
        for (row, &weight) in self.weights.iter().enumerate() {
            let value = self.coefficients.row_dot(row, point, check)?;
            let weighted = check.exact(weight.mul(value))?;
            energy = check.exact(energy.add(check.exact(weighted.mul(value))?))?;
        }
        Ok(energy)
    }

    fn contains(
        &self,
        point: &[Rational],
        check: EllipsoidCurlCheck,
    ) -> Result<bool, EllipsoidCurlError> {
        let energy = self.energy(point, check)?;
        check.exact(energy.at_most(Rational::ONE))
    }
}

struct CheckedChunks<'a> {
    chunks: &'a [RationalChunk<'a>],
    table: EllipsoidCurlTable,
    len: usize,
}

impl<'a> CheckedChunks<'a> {
    fn count(
        chunks: &'a [RationalChunk<'a>],
        table: EllipsoidCurlTable,
        limit: usize,
    ) -> Result<Self, EllipsoidCurlError> {
        if chunks.len() > limit {
            return Err(EllipsoidCurlError::ChunkLimit {
                table,
                limit,
                actual: chunks.len(),
            });
        }
        let mut len = 0_usize;
        for (chunk, entry) in chunks.iter().enumerate() {
            if entry.numerators.is_empty() {
                return Err(EllipsoidCurlError::EmptyChunk { table, chunk });
            }
            len = len.saturating_add(entry.numerators.len());
        }
        Ok(Self { chunks, table, len })
    }

    fn exact(
        chunks: &'a [RationalChunk<'a>],
        table: EllipsoidCurlTable,
        expected: usize,
    ) -> Result<Self, EllipsoidCurlError> {
        let checked = Self::count(chunks, table, expected)?;
        if checked.len != expected {
            return Err(EllipsoidCurlError::TableShape {
                table,
                expected,
                actual: checked.len,
            });
        }
        Ok(checked)
    }

    fn bounded(
        chunks: &'a [RationalChunk<'a>],
        table: EllipsoidCurlTable,
        dimension: EllipsoidCurlDimension,
        limit: usize,
    ) -> Result<Self, EllipsoidCurlError> {
        let checked = Self::count(chunks, table, limit)?;
        check_dimension(dimension, checked.len, limit)?;
        Ok(checked)
    }

    fn values(&self) -> impl Iterator<Item = Rational> + '_ {
        self.chunks.iter().flat_map(|chunk| {
            let denominator = chunk.denominator.get();
            chunk
                .numerators
                .iter()
                .map(move |&value| Rational::from_word(value, denominator))
        })
    }

    fn decode(&self) -> Result<Vec<Rational>, EllipsoidCurlError> {
        let mut values = reserve(self.len, self.table)?;
        for value in self.values() {
            values.push(value);
        }
        Ok(values)
    }

    fn augmented_point(&self) -> [Rational; MAX_FRAME_COLUMNS] {
        let mut point = [Rational::ZERO; MAX_FRAME_COLUMNS];
        for (slot, value) in point[..self.len].iter_mut().zip(self.values()) {
            *slot = value;
        }
        point[self.len] = Rational::ONE;
        point
    }
}

fn check_dimension(
    dimension: EllipsoidCurlDimension,
    actual: usize,
    limit: usize,
) -> Result<(), EllipsoidCurlError> {
    if actual > limit {
        Err(EllipsoidCurlError::DimensionLimit {
            dimension,
            limit,
            actual,
        })
    } else {
        Ok(())
    }
}

fn reserve(len: usize, table: EllipsoidCurlTable) -> Result<Vec<Rational>, EllipsoidCurlError> {
    let mut values = Vec::new();
    values
        .try_reserve_exact(len)
        .map_err(|_| EllipsoidCurlError::AllocationFailed { table })?;
    Ok(values)
}

fn budget_value(budget: SquaredCurlBudget) -> Rational {
    Rational::from_word(
        i64::from(budget.numerator),
        u64::from(budget.denominator.get()),
    )
}

fn dot(
    left: impl ExactSizeIterator<Item = Rational>,
    right: impl ExactSizeIterator<Item = Rational>,
    check: EllipsoidCurlCheck,
) -> Result<Rational, EllipsoidCurlError> {
    debug_assert_eq!(left.len(), right.len());
    left.zip(right).try_fold(Rational::ZERO, |sum, (x, y)| {
        check.exact(sum.add(check.exact(x.mul(y))?))
    })
}

fn weighted_dot(
    left: impl ExactSizeIterator<Item = Rational>,
    right: impl ExactSizeIterator<Item = Rational>,
    weights: &[Rational],
    check: EllipsoidCurlCheck,
) -> Result<Rational, EllipsoidCurlError> {
    debug_assert_eq!(left.len(), right.len());
    debug_assert_eq!(left.len(), weights.len());
    left.zip(right)
        .zip(weights)
        .try_fold(Rational::ZERO, |sum, ((x, y), &weight)| {
            let weighted = check.exact(weight.mul(x))?;
            check.exact(sum.add(check.exact(weighted.mul(y))?))
        })
}

impl EllipsoidCurlCheck {
    fn exact<T>(self, value: Option<T>) -> Result<T, EllipsoidCurlError> {
        value.ok_or(EllipsoidCurlError::ArithmeticOutOfRange { check: self })
    }
}
