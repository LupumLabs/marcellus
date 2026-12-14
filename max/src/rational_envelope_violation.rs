//! Bounded exact replay of a rational violation for a quadratic envelope.
//!
//! A model supplies one generator `G` for the flow `x' = -G x` and a list of
//! quadratic pieces. A witness gives an augmented point in three state
//! coordinates followed by a coordinate held fixed by the flow. Replay
//! checks that the cited piece attains the maximum over the supplied list
//! and has strictly positive directional derivative along the flow.

#![allow(
    clippy::question_mark,
    reason = "Keep refusal branches explicit for extraction."
)]

use std::fmt;

/// The maximum number of quadratic pieces in the supplied mode.
pub const MAX_PIECES: usize = 6;

/// The rational generator and quadratic pieces for one supplied mode.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Model<'a> {
    /// Row-major generator numerators in the three state coordinates.
    pub generator: [[i64; 3]; 3],
    /// The common denominator of the generator entries.
    pub generator_denominator: u32,
    /// Row-major piece numerators in the four augmented coordinates.
    pub pieces: &'a [[[i64; 4]; 4]],
    /// The common denominator of the entries in every piece matrix.
    pub piece_denominator: u32,
}

/// A cited piece and a rational augmented point at which to replay it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Witness {
    /// The zero-based index of the cited piece in the supplied list.
    pub piece: usize,
    /// The numerators of the three state coordinates and the fixed coordinate.
    pub numerators: [i64; 4],
    /// The common denominator of the augmented point.
    pub denominator: u32,
}

/// Evidence bound to the exact model and witness checked by [`verify`].
#[derive(Clone, Copy, Debug)]
pub struct Admitted<'a> {
    model: Model<'a>,
    witness: Witness,
}

impl<'a> Admitted<'a> {
    /// The supplied generator and piece list checked by [`verify`].
    pub const fn model(&self) -> Model<'a> {
        self.model
    }

    /// The cited piece and rational point checked by [`verify`].
    pub const fn witness(&self) -> Witness {
        self.witness
    }
}

/// A refusal to admit the supplied violation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// The model contains no pieces.
    EmptyPieces,
    /// The model exceeds [`MAX_PIECES`].
    TooManyPieces,
    /// The cited zero-based piece index is out of bounds.
    PieceIndex(usize),
    /// The generator denominator is zero.
    GeneratorDenominator,
    /// The common piece denominator is zero.
    PieceDenominator,
    /// The witness denominator is zero.
    WitnessDenominator,
    /// An intermediate in the indicated piece's score exceeds the arithmetic range.
    PieceScoreOverflow(usize),
    /// This zero-based competing piece has a strictly greater score.
    InactivePiece(usize),
    /// An intermediate in the generator action exceeds the arithmetic range.
    GeneratorActionOverflow,
    /// An intermediate in the directional derivative exceeds the arithmetic range.
    DerivativeOverflow,
    /// The cited piece's directional derivative along the flow is zero or negative.
    NonpositiveDerivative,
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::EmptyPieces => f.write_str("model contains no quadratic pieces"),
            Self::TooManyPieces => write!(f, "model exceeds the {MAX_PIECES}-piece limit"),
            Self::PieceIndex(piece) => write!(f, "cited piece index {piece} is out of bounds"),
            Self::GeneratorDenominator => f.write_str("generator denominator is zero"),
            Self::PieceDenominator => f.write_str("common piece denominator is zero"),
            Self::WitnessDenominator => f.write_str("witness denominator is zero"),
            Self::PieceScoreOverflow(piece) => {
                write!(f, "intermediate i128 overflow while scoring piece {piece}")
            }
            Self::InactivePiece(piece) => write!(f, "competing piece {piece} scores higher"),
            Self::GeneratorActionOverflow => {
                f.write_str("intermediate i128 overflow in generator action")
            }
            Self::DerivativeOverflow => {
                f.write_str("intermediate i128 overflow in directional derivative")
            }
            Self::NonpositiveDerivative => f.write_str("directional derivative is nonpositive"),
        }
    }
}

impl std::error::Error for Error {}

/// Admit a rational violation of the closed active derivative condition.
///
/// Equal piece scores are allowed. Rational entries may be unreduced, and
/// both matrix terms in the derivative are evaluated for general piece matrices.
/// Replay allocates no memory and uses signed 128-bit checked products and sums.
///
/// # Errors
/// Replay first checks the piece count and cited index, then the generator,
/// piece, and witness denominators in that order. It scores the cited piece
/// and inspects competitors in list order before checking the generator
/// action and derivative. The first failure is returned. Arithmetic overflow
/// can cause refusal even when the exact score or derivative fits.
pub fn verify<'a>(model: Model<'a>, witness: Witness) -> Result<Admitted<'a>, Error> {
    let count = model.pieces.len();
    if count == 0 {
        return Err(Error::EmptyPieces);
    }
    if count > MAX_PIECES {
        return Err(Error::TooManyPieces);
    }
    if witness.piece >= count {
        return Err(Error::PieceIndex(witness.piece));
    }
    if model.generator_denominator == 0 {
        return Err(Error::GeneratorDenominator);
    }
    if model.piece_denominator == 0 {
        return Err(Error::PieceDenominator);
    }
    if witness.denominator == 0 {
        return Err(Error::WitnessDenominator);
    }

    let n = widen4(witness.numerators);
    let piece = model.pieces[witness.piece];
    let Some((hn, score)) = piece_score(piece, n) else {
        return Err(Error::PieceScoreOverflow(witness.piece));
    };
    if let Err(error) = check_activity(model.pieces, witness.piece, n, score) {
        return Err(error);
    }
    let Some(v) = generator_action(model.generator, n) else {
        return Err(Error::GeneratorActionOverflow);
    };
    let Some(derivative) = derivative_numerator(piece, n, hn, v) else {
        return Err(Error::DerivativeOverflow);
    };
    // The actual flow uses -G, so its derivative has the opposite sign.
    if derivative >= 0 {
        return Err(Error::NonpositiveDerivative);
    }
    Ok(Admitted { model, witness })
}

fn widen4(values: [i64; 4]) -> [i128; 4] {
    [
        values[0] as i128,
        values[1] as i128,
        values[2] as i128,
        values[3] as i128,
    ]
}

fn dot4(left: [i128; 4], right: [i128; 4]) -> Option<i128> {
    let Some(first) = left[0].checked_mul(right[0]) else {
        return None;
    };
    let Some(second) = left[1].checked_mul(right[1]) else {
        return None;
    };
    let Some(partial) = first.checked_add(second) else {
        return None;
    };
    let Some(third) = left[2].checked_mul(right[2]) else {
        return None;
    };
    let Some(partial) = partial.checked_add(third) else {
        return None;
    };
    let Some(fourth) = left[3].checked_mul(right[3]) else {
        return None;
    };
    partial.checked_add(fourth)
}

fn matvec4(matrix: [[i64; 4]; 4], vector: [i128; 4]) -> Option<[i128; 4]> {
    let Some(first) = dot4(widen4(matrix[0]), vector) else {
        return None;
    };
    let Some(second) = dot4(widen4(matrix[1]), vector) else {
        return None;
    };
    let Some(third) = dot4(widen4(matrix[2]), vector) else {
        return None;
    };
    let Some(fourth) = dot4(widen4(matrix[3]), vector) else {
        return None;
    };
    Some([first, second, third, fourth])
}

fn piece_score(piece: [[i64; 4]; 4], n: [i128; 4]) -> Option<([i128; 4], i128)> {
    let Some(hn) = matvec4(piece, n) else {
        return None;
    };
    let Some(score) = dot4(n, hn) else {
        return None;
    };
    Some((hn, score))
}

fn check_activity(
    pieces: &[[[i64; 4]; 4]],
    selected: usize,
    n: [i128; 4],
    winning_score: i128,
) -> Result<(), Error> {
    // All scores have the same positive denominator.
    let mut index = 0;
    while index < pieces.len() {
        if index != selected {
            let Some((_, score)) = piece_score(pieces[index], n) else {
                return Err(Error::PieceScoreOverflow(index));
            };
            if score > winning_score {
                return Err(Error::InactivePiece(index));
            }
        }
        index += 1;
    }
    Ok(())
}

fn widen_generator_row(row: [i64; 3]) -> [i128; 4] {
    [row[0] as i128, row[1] as i128, row[2] as i128, 0]
}

fn generator_action(generator: [[i64; 3]; 3], n: [i128; 4]) -> Option<[i128; 4]> {
    let Some(first) = dot4(widen_generator_row(generator[0]), n) else {
        return None;
    };
    let Some(second) = dot4(widen_generator_row(generator[1]), n) else {
        return None;
    };
    let Some(third) = dot4(widen_generator_row(generator[2]), n) else {
        return None;
    };
    Some([first, second, third, 0])
}

fn derivative_numerator(
    piece: [[i64; 4]; 4],
    n: [i128; 4],
    hn: [i128; 4],
    v: [i128; 4],
) -> Option<i128> {
    let Some(left) = dot4(v, hn) else {
        return None;
    };
    let Some(hv) = matvec4(piece, v) else {
        return None;
    };
    let Some(right) = dot4(n, hv) else {
        return None;
    };
    left.checked_add(right)
}
