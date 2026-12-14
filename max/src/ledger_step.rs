//! Exact admission of one remesh step certificate for a read ledger.
//!
//! A step in active coordinates has the Gram table `G` of the active fields,
//! the Gram table `D` of their target residuals, the read `h` of each
//! residual, a positive weight `a` and a nonnegative coefficient `c`. With
//! `W = 2c D - a h hᵀ - G/a`, [`verify`] admits a factor `L`, `d` when every
//! pivot is nonnegative and the residual `E = W - L diag(d) Lᵀ` is diagonally
//! dominant: `E[i][i] >= Σ_{j≠i} |E[i][j]|` for every row `i`.
//!
//! Symmetric `G` and `D` make `E` symmetric. A symmetric dominant `E` and
//! `L diag(d) Lᵀ` with `d >= 0` are positive semidefinite, and so is their
//! sum `W`. An exact factorization is the case `E = 0`. A large margin in `W`
//! lets rounded `L` and `d` keep `E` dominant; it is not necessary. In Lean,
//! `pairCertificate_of_coordinates` turns `W ⪰ 0` into the static pair
//! certificate with coefficient `c`, provided `G`, `D` and `h` are the tables
//! of a spanning family. That relation is an input, not a check.
//!
//! Replay clears denominators and compares integers in signed 512-bit words.
//! An intermediate of magnitude `2^512` or more is refused, never rounded.
//!
//! The Lean proofs state the checker as a hand-written reference model,
//! `Max.LedgerStepReplay.check` in `Max.LedgerStepModel`, over the same integer
//! encoding, and prove that its acceptance gives `W ⪰ 0` and the pair
//! certificate. Charon and Aeneas capture [`verify`] and the accessors of
//! [`Admitted`], with each `NonZeroU64` read as a nonzero `u64` value, and
//! `Max.LedgerStepCapture.verify_spec` proves that the extracted [`verify`]
//! returns the model's verdict on the decoded step, error for error. An
//! accepted result wraps the checked step, and its accessors return that
//! step, its coefficient and its dimension.

use std::{fmt, num::NonZeroU64};

mod kernel;
mod word;

use kernel::Tables;

/// The largest active dimension. Replay keeps one row of eight words.
pub const MAX_DIMENSION: usize = 8;

/// A nonnegative rational `numerator / denominator`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Ratio {
    /// Nonnegative numerator.
    pub numerator: u64,
    /// Positive denominator.
    pub denominator: NonZeroU64,
}

/// A positive rational `numerator / denominator`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PositiveRatio {
    /// Positive numerator.
    pub numerator: NonZeroU64,
    /// Positive denominator.
    pub denominator: NonZeroU64,
}

/// Row-major `n × n` numerators over one positive denominator.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Square<'a> {
    /// Entry `(i, j)` is at `i * n + j`.
    pub numerators: &'a [i128],
    /// Common denominator of every entry.
    pub denominator: NonZeroU64,
}

/// `n` numerators over one positive denominator.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Vector<'a> {
    /// Entries in coordinate order.
    pub numerators: &'a [i128],
    /// Common denominator of every entry.
    pub denominator: NonZeroU64,
}

/// A proposed factor `L diag(d) Lᵀ` of `W`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Factor<'a> {
    /// Unit lower-triangular `L`: diagonal numerators equal the denominator and
    /// numerators above the diagonal vanish.
    pub lower: Square<'a>,
    /// Pivots `d`. Each must be nonnegative.
    pub pivots: Vector<'a>,
}

/// One remesh step in active coordinates with its certificate.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Step<'a> {
    /// Active dimension `n`, from 1 to [`MAX_DIMENSION`].
    pub dimension: usize,
    /// Symmetric `G`: Gram table of the active fields.
    pub gram: Square<'a>,
    /// Symmetric `D`: Gram table of their target residuals.
    pub residual: Square<'a>,
    /// `h`: read of each target residual.
    pub read: Vector<'a>,
    /// `a`.
    pub weight: PositiveRatio,
    /// `c`, the coefficient that acceptance admits.
    pub coefficient: Ratio,
    /// The factor certificate for `W`.
    pub factor: Factor<'a>,
}

/// An admitted step. Only [`verify`] constructs one.
///
/// It keeps the step it checked, so the coefficient stays bound to its tables.
#[derive(Clone, Copy, Debug)]
pub struct Admitted<'a> {
    step: Step<'a>,
}

impl<'a> Admitted<'a> {
    /// The admitted coefficient `c`.
    pub const fn coefficient(&self) -> Ratio {
        self.step.coefficient
    }

    /// The active dimension `n`.
    pub const fn dimension(&self) -> usize {
        self.step.dimension
    }

    /// The checked step.
    pub const fn step(&self) -> &Step<'a> {
        &self.step
    }
}

/// A table of a [`Step`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Table {
    /// `G`.
    Gram,
    /// `D`.
    Residual,
    /// `h`.
    Read,
    /// `L`.
    Lower,
    /// `d`.
    Pivots,
}

/// Why a step was not admitted. Every rejection leaves the step open.
///
/// Malformed input: [`EmptyDimension`](Self::EmptyDimension),
/// [`Shape`](Self::Shape), [`Asymmetric`](Self::Asymmetric) and
/// [`NotUnitLower`](Self::NotUnitLower). Zero denominators, a nonpositive
/// weight and a negative coefficient are unrepresentable. Exact refutation of
/// the certificate: [`NegativePivot`](Self::NegativePivot) and
/// [`NotDominant`](Self::NotDominant). Resource refusal:
/// [`DimensionLimit`](Self::DimensionLimit) and [`Overflow`](Self::Overflow).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// The dimension is zero.
    EmptyDimension,
    /// The dimension exceeds [`MAX_DIMENSION`].
    DimensionLimit {
        /// Largest permitted dimension.
        limit: usize,
        /// Supplied dimension.
        actual: usize,
    },
    /// A table has the wrong number of entries.
    Shape {
        /// Affected table.
        table: Table,
        /// Required number of entries.
        expected: usize,
        /// Supplied number of entries.
        actual: usize,
    },
    /// `G` or `D` differs from its transpose at `(row, column)`, with `row < column`.
    Asymmetric {
        /// Affected table.
        table: Table,
        /// Row of the first upper-triangle mismatch.
        row: usize,
        /// Column of the first upper-triangle mismatch.
        column: usize,
    },
    /// `L` has a diagonal entry other than one or a nonzero entry above the diagonal.
    NotUnitLower {
        /// Row of the first defect.
        row: usize,
        /// Column of the first defect, at or above the diagonal.
        column: usize,
    },
    /// A pivot is negative.
    NegativePivot {
        /// First negative pivot.
        index: usize,
    },
    /// A row of the residual `E` fails diagonal dominance.
    NotDominant {
        /// First failing row.
        row: usize,
    },
    /// A cleared-denominator intermediate reached `2^512` in magnitude.
    Overflow,
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::EmptyDimension => f.write_str("step has no active coordinates"),
            Self::DimensionLimit { limit, actual } => {
                write!(f, "dimension supports at most {limit}, received {actual}")
            }
            Self::Shape {
                table,
                expected,
                actual,
            } => write!(
                f,
                "expected {expected} {table:?} entries, received {actual}"
            ),
            Self::Asymmetric { table, row, column } => {
                write!(
                    f,
                    "{table:?} differs from its transpose at ({row}, {column})"
                )
            }
            Self::NotUnitLower { row, column } => {
                write!(
                    f,
                    "factor at ({row}, {column}) fails unit lower triangularity"
                )
            }
            Self::NegativePivot { index } => write!(f, "pivot {index} is negative"),
            Self::NotDominant { row } => {
                write!(f, "residual row {row} fails diagonal dominance")
            }
            Self::Overflow => f.write_str("cleared-denominator replay exceeds 512 bits"),
        }
    }
}

impl std::error::Error for Error {}

/// Admit a step certificate by exact replay.
///
/// Acceptance means that every pivot is nonnegative and that every row `i`
/// of `E = W - L diag(d) Lᵀ`, with `W = 2c D - a h hᵀ - G/a`, satisfies
/// `E[i][i] >= Σ_{j≠i} |E[i][j]|`. Then `W` is positive semidefinite.
///
/// # Errors
///
/// Checks run in a fixed order and report the first failure: the dimension;
/// table lengths for `G`, `D`, `h`, `L`, `d`; symmetry of `G`, then `D`,
/// over the upper triangle row by row; the unit pattern of `L` row by row
/// from the diagonal; pivot signs in order; the rows of `E` in order. The
/// denominator multipliers take at most 448 bits, so overflow arises only in
/// rows. A row reports overflow before its dominance verdict, and a refuted
/// row ends replay before later rows are computed.
pub fn verify<'a>(step: &Step<'a>) -> Result<Admitted<'a>, Error> {
    let tables = Tables {
        dimension: step.dimension,
        gram: step.gram.numerators,
        gram_denominator: step.gram.denominator.get(),
        residual: step.residual.numerators,
        residual_denominator: step.residual.denominator.get(),
        read: step.read.numerators,
        read_denominator: step.read.denominator.get(),
        weight_numerator: step.weight.numerator.get(),
        weight_denominator: step.weight.denominator.get(),
        coefficient_numerator: step.coefficient.numerator,
        coefficient_denominator: step.coefficient.denominator.get(),
        lower: step.factor.lower.numerators,
        lower_denominator: step.factor.lower.denominator.get(),
        pivots: step.factor.pivots.numerators,
        pivot_denominator: step.factor.pivots.denominator.get(),
    };
    match kernel::check(tables) {
        Ok(()) => Ok(Admitted { step: *step }),
        Err(error) => Err(error),
    }
}
