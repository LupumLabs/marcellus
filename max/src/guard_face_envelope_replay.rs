//! Exact admission of active quadratic envelope rows for the fixed two-mode guard-face model.
//!
//! The model has the Euclidean energy, read `x[2]`, two generators, and the
//! anchor, plane, and extra pieces from `Max.RemeshingQuadraticEnvelope.GuardFaceControls`.
//! The fixed cap at budget one and the terminal comparison are proved there.
//! The six submitted rows certify that the active envelope descends under the
//! exact flows `exp(-t g)` for nonnegative durations.
//!
//! Each augmented coordinate vector is ordered `(x[0], x[1], x[2], λ)`.
//! Factor and multiplier entries are signed numerators over five. Weights and
//! rates are nonnegative integers, and replay compares numerators over 25.

#![allow(
    clippy::question_mark,
    reason = "Keep refusal branches explicit for extraction."
)]

use std::fmt;

pub(crate) const MATRIX_SCALE: i64 = 25;

/// The exact flows in the fixed model's generator order.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Mode {
    /// The diagonal generator with entries `0, 1, 1`.
    First,
    /// The planar block `[[16, -12], [-12, 9]] / 25` with read-axis entry `2`.
    Second,
}

/// The fixed pieces in the model's envelope order.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Piece {
    /// The Euclidean energy plus `2 λ x[2]`.
    Anchor,
    /// The squared norm on the first two state coordinates.
    Plane,
    /// The plane piece minus `(x[2] + λ)²`.
    Extra,
}

/// A weighted sum of four outer products of augmented covectors.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PsdFactor {
    /// One nonnegative integer weight per factor row.
    pub weights: [u16; 4],
    /// Four covectors with entries encoded as numerators over five.
    pub rows: [[i16; 4]; 4],
}

/// An active-set comparison using nonnegative rates to the fixed pieces.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RateRow {
    /// Integer rates to the anchor, plane, and extra pieces, in that order.
    pub rates: [u16; 3],
    /// The factor for the weighted piece differences minus the derivative.
    pub residual: PsdFactor,
}

/// An active-set comparison using a dominating piece's equality face.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct GuardFaceRow {
    /// The piece proposed to dominate the candidate piece globally.
    pub dominator: Piece,
    /// The factor for the dominator minus the candidate piece.
    pub face: PsdFactor,
    /// The multiplier of the weighted face rows, encoded as numerators over five.
    pub multiplier: [[i16; 4]; 4],
    /// The factor for the face correction minus the derivative.
    pub residual: PsdFactor,
}

/// Either form of evidence for the derivative on a closed active set.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Row {
    /// A nonnegative combination of active piece differences.
    Rate(RateRow),
    /// A comparison using equations forced by a dominating piece.
    GuardFace(GuardFaceRow),
}

/// One submitted row per piece for a mode.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ModeRows {
    /// The comparison for the anchor piece.
    pub anchor: Row,
    /// The comparison for the plane piece.
    pub plane: Row,
    /// The comparison for the extra piece.
    pub extra: Row,
}

/// The six submitted active-set comparisons for the fixed model.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Certificate {
    /// The comparisons for [`Mode::First`].
    pub first: ModeRows,
    /// The comparisons for [`Mode::Second`].
    pub second: ModeRows,
}

/// Evidence bound to the exact certificate checked by [`verify`].
#[derive(Clone, Copy, Debug)]
pub struct Admitted<'a> {
    certificate: &'a Certificate,
}

impl Admitted<'_> {
    /// The certificate checked against the fixed model.
    pub const fn certificate(&self) -> &Certificate {
        self.certificate
    }
}

/// A checked PSD factor identity.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Comparison {
    /// The residual for a rate row.
    RateResidual,
    /// The dominating difference for a guard-face row.
    DominatingDifference,
    /// The derivative residual for a guard-face row.
    FaceResidual,
}

/// The first false matrix equality, in replay order.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Error {
    /// The failed factor comparison.
    pub comparison: Comparison,
    /// The mode of the submitted row.
    pub mode: Mode,
    /// The candidate piece of the submitted row.
    pub piece: Piece,
    /// The zero-based matrix row and column.
    pub coordinate: (usize, usize),
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "false {:?} identity for {:?} mode, {:?} piece at ({}, {})",
            self.comparison, self.mode, self.piece, self.coordinate.0, self.coordinate.1,
        )
    }
}

impl std::error::Error for Error {}

/// Admit all six comparisons for the fixed two-mode guard-face model.
///
/// # Errors
///
/// Returns the first failed scalar identity in mode, piece, and row-major
/// order. A guard-face row's dominating difference is checked before its
/// derivative residual.
pub fn verify(certificate: &Certificate) -> Result<Admitted<'_>, Error> {
    if let Err(error) = check_mode(Mode::First, &certificate.first) {
        return Err(error);
    }
    if let Err(error) = check_mode(Mode::Second, &certificate.second) {
        return Err(error);
    }
    Ok(Admitted { certificate })
}

fn check_mode(mode: Mode, rows: &ModeRows) -> Result<(), Error> {
    if let Err(error) = check_row(mode, Piece::Anchor, &rows.anchor) {
        return Err(error);
    }
    if let Err(error) = check_row(mode, Piece::Plane, &rows.plane) {
        return Err(error);
    }
    check_row(mode, Piece::Extra, &rows.extra)
}

#[derive(Clone, Copy)]
enum Target<'a> {
    RateResidual(&'a RateRow),
    DominatingDifference(&'a GuardFaceRow),
    FaceResidual(&'a GuardFaceRow),
}

fn check_row(mode: Mode, piece: Piece, row: &Row) -> Result<(), Error> {
    match row {
        Row::Rate(rate) => check_comparison(mode, piece, Target::RateResidual(rate)),
        Row::GuardFace(face) => {
            if let Err(error) = check_comparison(mode, piece, Target::DominatingDifference(face)) {
                return Err(error);
            }
            check_comparison(mode, piece, Target::FaceResidual(face))
        }
    }
}

fn check_comparison(mode: Mode, piece: Piece, target: Target<'_>) -> Result<(), Error> {
    if let Err(error) = check_comparison_row(mode, piece, target, 0) {
        return Err(error);
    }
    if let Err(error) = check_comparison_row(mode, piece, target, 1) {
        return Err(error);
    }
    if let Err(error) = check_comparison_row(mode, piece, target, 2) {
        return Err(error);
    }
    check_comparison_row(mode, piece, target, 3)
}

fn check_comparison_row(
    mode: Mode,
    piece: Piece,
    target: Target<'_>,
    row: usize,
) -> Result<(), Error> {
    if let Err(error) = check_entry(mode, piece, target, row, 0) {
        return Err(error);
    }
    if let Err(error) = check_entry(mode, piece, target, row, 1) {
        return Err(error);
    }
    if let Err(error) = check_entry(mode, piece, target, row, 2) {
        return Err(error);
    }
    check_entry(mode, piece, target, row, 3)
}

fn check_entry(
    mode: Mode,
    piece: Piece,
    target: Target<'_>,
    row: usize,
    column: usize,
) -> Result<(), Error> {
    let (comparison, expected, submitted) = comparison_entries(mode, piece, target, row, column);
    if expected != submitted {
        return Err(Error {
            comparison,
            mode,
            piece,
            coordinate: (row, column),
        });
    }
    Ok(())
}

fn comparison_entries(
    mode: Mode,
    piece: Piece,
    target: Target<'_>,
    row: usize,
    column: usize,
) -> (Comparison, i64, i64) {
    match target {
        Target::RateResidual(rate) => (
            Comparison::RateResidual,
            rate_residual_numerator(mode, piece, rate, row, column),
            psd_numerator(&rate.residual, row, column),
        ),
        Target::DominatingDifference(face) => (
            Comparison::DominatingDifference,
            MATRIX_SCALE
                * (piece_entry(face.dominator, row, column) - piece_entry(piece, row, column)),
            psd_numerator(&face.face, row, column),
        ),
        Target::FaceResidual(face) => (
            Comparison::FaceResidual,
            correction_numerator(face, row, column)
                - derivative_numerator(mode, piece, row, column),
            psd_numerator(&face.residual, row, column),
        ),
    }
}

// All factor and multiplier numerators have magnitude at most 2^15, and
// weights and rates are below 2^16. Each weighted product is below 2^46 in
// magnitude. The PSD entry has four products and the correction has eight.
// A piece entry has magnitude at most 1 and a lifted generator numerator at
// most 50, so the derivative numerator has magnitude at most 400. A scaled
// rate sum is bounded by 25 * 3 * 2^16 * 2. Every intermediate is below 2^50.
fn weighted_product(factor: &PsdFactor, k: usize, row: usize, column: usize) -> i64 {
    (factor.weights[k] as i64) * (factor.rows[k][row] as i64) * (factor.rows[k][column] as i64)
}

fn psd_numerator(factor: &PsdFactor, row: usize, column: usize) -> i64 {
    weighted_product(factor, 0, row, column)
        + weighted_product(factor, 1, row, column)
        + weighted_product(factor, 2, row, column)
        + weighted_product(factor, 3, row, column)
}

fn correction_term(face: &GuardFaceRow, k: usize, row: usize, column: usize) -> i64 {
    let weight = face.face.weights[k] as i64;
    let c_row = weight * (face.face.rows[k][row] as i64);
    let c_column = weight * (face.face.rows[k][column] as i64);
    c_row * (face.multiplier[k][column] as i64) + (face.multiplier[k][row] as i64) * c_column
}

fn correction_numerator(face: &GuardFaceRow, row: usize, column: usize) -> i64 {
    correction_term(face, 0, row, column)
        + correction_term(face, 1, row, column)
        + correction_term(face, 2, row, column)
        + correction_term(face, 3, row, column)
}

fn rate_residual_numerator(
    mode: Mode,
    piece: Piece,
    rate: &RateRow,
    row: usize,
    column: usize,
) -> i64 {
    let candidate = piece_entry(piece, row, column);
    let weighted_differences = (rate.rates[0] as i64)
        * (piece_entry(Piece::Anchor, row, column) - candidate)
        + (rate.rates[1] as i64) * (piece_entry(Piece::Plane, row, column) - candidate)
        + (rate.rates[2] as i64) * (piece_entry(Piece::Extra, row, column) - candidate);
    MATRIX_SCALE * weighted_differences - derivative_numerator(mode, piece, row, column)
}

fn derivative_term(mode: Mode, piece: Piece, k: usize, row: usize, column: usize) -> i64 {
    lifted_generator_numerator(mode, k, row) * piece_entry(piece, k, column)
        + piece_entry(piece, row, k) * lifted_generator_numerator(mode, k, column)
}

fn derivative_numerator(mode: Mode, piece: Piece, row: usize, column: usize) -> i64 {
    derivative_term(mode, piece, 0, row, column)
        + derivative_term(mode, piece, 1, row, column)
        + derivative_term(mode, piece, 2, row, column)
        + derivative_term(mode, piece, 3, row, column)
}

pub(crate) fn lifted_generator_numerator(mode: Mode, row: usize, column: usize) -> i64 {
    // The upper-left block is -25 times the state generator. λ is fixed.
    let entries = match mode {
        Mode::First => [[0, 0, 0, 0], [0, -25, 0, 0], [0, 0, -25, 0], [0, 0, 0, 0]],
        Mode::Second => [
            [-16, 12, 0, 0],
            [12, -9, 0, 0],
            [0, 0, -50, 0],
            [0, 0, 0, 0],
        ],
    };
    entries[row][column]
}

fn piece_entry(piece: Piece, row: usize, column: usize) -> i64 {
    let entries = match piece {
        Piece::Anchor => [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 1], [0, 0, 1, 0]],
        Piece::Plane => [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]],
        Piece::Extra => [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, -1, -1], [0, 0, -1, -1]],
    };
    entries[row][column]
}
