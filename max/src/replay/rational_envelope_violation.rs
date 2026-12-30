//! Regressions for the bounded rational envelope violation replayer.

use crate::replay::euler::rational_envelope_violation::{
    Error, MAX_PIECES, Model, Witness, verify,
};

const IDENTITY: [[i64; 3]; 3] = [[1, 0, 0], [0, 1, 0], [0, 0, 1]];
const ZERO: [[i64; 4]; 4] = [[0; 4]; 4];
const NEGATIVE: [[i64; 4]; 4] = [[-1, 0, 0, 0], [0; 4], [0; 4], [0; 4]];
const POSITIVE: [[i64; 4]; 4] = [[1, 0, 0, 0], [0; 4], [0; 4], [0; 4]];
const OVERFLOWING: [[i64; 4]; 4] = [[i64::MIN, i64::MIN, 0, 0], [0; 4], [0; 4], [0; 4]];

fn model(pieces: &[[[i64; 4]; 4]]) -> Model<'_> {
    Model {
        generator: IDENTITY,
        generator_denominator: 1,
        pieces,
        piece_denominator: 1,
    }
}

fn witness(piece: usize, numerators: [i64; 4]) -> Witness {
    Witness {
        piece,
        numerators,
        denominator: 1,
    }
}

#[test]
fn rational_companion_is_admitted() {
    // These are the five pieces from Max.RationalEnvelopeViolationControls,
    // encoded over denominator two in the order H, H - guard₀, …, H - guard₃.
    let pieces = [
        [[0; 4], [0, -1, 0, 0], [0, 0, 1, 0], [0; 4]],
        [[-2, 0, 0, 0], [0, 3, 0, 0], [0, 0, -1, 0], [0; 4]],
        [[2, 0, 0, 0], [0, -5, 0, 0], [0, 0, -1, 0], [0; 4]],
        [[0; 4], [0, -1, -1, 0], [0, -1, -1, 0], [0; 4]],
        [[0; 4], [0, -1, 1, 0], [0, 1, -1, 0], [0; 4]],
    ];
    let model = Model {
        generator: [[0; 3], [0, 1, 0], [0, 0, 1]],
        piece_denominator: 2,
        ..model(&pieces)
    };
    let companion = Witness {
        denominator: 2,
        ..witness(2, [3, 2, 0, 0])
    };
    let admitted = verify(model, companion).unwrap();
    assert_eq!(admitted.model(), model);
    assert!(std::ptr::eq(admitted.model().pieces, model.pieces));
    assert_eq!(admitted.witness(), companion);
    assert_eq!(
        verify(
            model,
            Witness {
                piece: 0,
                ..companion
            }
        )
        .unwrap_err(),
        Error::InactivePiece(2)
    );
}

#[test]
fn tied_maxima_are_admitted_at_the_piece_limit() {
    let pieces = [NEGATIVE; MAX_PIECES];
    let model = Model {
        generator_denominator: 2,
        piece_denominator: 4,
        ..model(&pieces)
    };
    let cited = Witness {
        denominator: 2,
        ..witness(MAX_PIECES - 1, [2, 0, 0, 4])
    };
    assert_eq!(verify(model, cited).unwrap().witness(), cited);
}

#[test]
fn a_nonpositive_derivative_refuses_an_active_piece() {
    let point = witness(0, [1, 0, 0, 0]);
    for piece in [ZERO, POSITIVE] {
        assert_eq!(
            verify(model(&[piece]), point).unwrap_err(),
            Error::NonpositiveDerivative
        );
    }
}

#[test]
fn both_derivative_terms_matter_for_a_nonsymmetric_piece() {
    let pieces = [
        [[0, -2, 0, 0], [1, 0, 0, 0], [0; 4], [0; 4]],
        [[0, 1, 0, 0], [-2, 0, 0, 0], [0; 4], [0; 4]],
    ];
    let model = Model {
        generator: [[1, 0, 0], [1, 1, 0], [0, 0, 1]],
        ..model(&pieces)
    };
    // Transposing the piece exchanges 1 and -2 in the derivative sum.
    assert!(verify(model, witness(0, [1, 0, 0, 0])).is_ok());
    assert!(verify(model, witness(1, [1, 0, 0, 0])).is_ok());
}

#[test]
fn each_generator_entry_can_supply_the_violating_direction() {
    for row in 0..3 {
        for column in 0..3 {
            let mut generator = IDENTITY;
            if row != column {
                generator[row][column] = 1;
            }
            let mut point = [0; 4];
            point[column] = 1;
            // Transposing the piece interchanges the derivative contractions.
            for (i, j) in [(row, column), (column, row)] {
                let mut piece = ZERO;
                piece[i][j] = -1;
                let pieces = [piece];
                let model = Model {
                    generator,
                    ..model(&pieces)
                };
                assert!(
                    verify(model, witness(0, point)).is_ok(),
                    "generator entry ({row}, {column}) with piece entry ({i}, {j})"
                );
            }
        }
    }
}

#[test]
fn every_augmented_piece_entry_has_the_expected_derivative_sign() {
    for i in 0..4 {
        for j in 0..4 {
            let mut piece = ZERO;
            piece[i][j] = -1;
            let pieces = [piece];
            let result = verify(model(&pieces), witness(0, [1; 4]));
            if i == 3 && j == 3 {
                assert_eq!(result.unwrap_err(), Error::NonpositiveDerivative);
            } else {
                assert!(result.is_ok(), "piece entry ({i}, {j})");
            }
        }
    }
}

#[test]
fn the_fixed_coordinate_participates_in_the_quadratic_piece() {
    let model = model(&[[[0, 0, 0, -1], [0; 4], [0; 4], [0; 4]]]);
    assert!(verify(model, witness(0, [1, 0, 0, 1])).is_ok());
    assert_eq!(
        verify(model, witness(0, [1, 0, 0, 0])).unwrap_err(),
        Error::NonpositiveDerivative
    );
}

#[test]
fn tied_pieces_have_distinct_derivatives_when_one_uses_only_the_fixed_coordinate() {
    let fixed = [[0; 4], [0; 4], [0; 4], [0, 0, 0, -1]];
    let pieces = [NEGATIVE, fixed];
    let model = model(&pieces);
    let point = [1, 0, 0, 1];
    assert!(verify(model, witness(0, point)).is_ok());
    assert_eq!(
        verify(model, witness(1, point)).unwrap_err(),
        Error::NonpositiveDerivative
    );
}

#[test]
fn shapes_and_denominators_are_validated_before_arithmetic() {
    let pieces = [OVERFLOWING];
    let invalid = Model {
        generator_denominator: 0,
        piece_denominator: 0,
        ..model(&pieces)
    };
    let invalid_point = Witness {
        denominator: 0,
        ..witness(0, [i64::MIN, i64::MIN, 0, 0])
    };
    let bad_index = Witness {
        piece: usize::MAX,
        ..invalid_point
    };

    assert_eq!(
        verify(
            Model {
                pieces: &[],
                ..invalid
            },
            bad_index
        )
        .unwrap_err(),
        Error::EmptyPieces
    );
    assert_eq!(
        verify(
            Model {
                pieces: &[OVERFLOWING; MAX_PIECES + 1],
                ..invalid
            },
            bad_index
        )
        .unwrap_err(),
        Error::TooManyPieces
    );
    assert_eq!(
        verify(invalid, bad_index).unwrap_err(),
        Error::PieceIndex(usize::MAX)
    );
    assert_eq!(
        verify(invalid, invalid_point).unwrap_err(),
        Error::GeneratorDenominator
    );
    assert_eq!(
        verify(
            Model {
                generator_denominator: 1,
                ..invalid
            },
            invalid_point
        )
        .unwrap_err(),
        Error::PieceDenominator
    );
    assert_eq!(
        verify(model(&pieces), invalid_point).unwrap_err(),
        Error::WitnessDenominator
    );
}

#[test]
fn piece_score_overflow_reports_the_piece_in_replay_order() {
    let cited = witness(1, [i64::MIN, i64::MIN, 0, 0]);
    assert_eq!(
        verify(model(&[OVERFLOWING, OVERFLOWING]), cited).unwrap_err(),
        Error::PieceScoreOverflow(1)
    );
    assert_eq!(
        verify(model(&[OVERFLOWING, ZERO]), cited).unwrap_err(),
        Error::PieceScoreOverflow(0)
    );
}

#[test]
fn piece_score_can_overflow_before_a_representable_result() {
    let piece = [[0, i64::MIN, i64::MIN, 0], [0; 4], [0; 4], [0; 4]];
    let point = witness(0, [0, i64::MIN, i64::MIN, 0]);
    // The first matrix-vector entry is 2^127. Its multiplier in the score is zero.
    let error = verify(model(&[piece]), point).unwrap_err();
    assert_eq!(error, Error::PieceScoreOverflow(0));
    assert_eq!(
        error.to_string(),
        "intermediate i128 overflow while scoring piece 0"
    );
}

#[test]
fn a_competing_score_product_cannot_wrap_below_the_cited_piece() {
    let doubled = [[2, 0, 0, 0], [0; 4], [0; 4], [0; 4]];
    let pieces = [NEGATIVE, doubled];
    let point = witness(0, [i64::MIN, 0, 0, 0]);
    // The competitor's matrix-vector product fits, but its score is +2^127.
    assert_eq!(
        verify(model(&pieces), point).unwrap_err(),
        Error::PieceScoreOverflow(1)
    );
}

#[test]
fn activity_is_checked_in_list_order_before_the_generator_action() {
    let generator = [[i64::MIN, i64::MIN, 0], [0; 3], [0; 3]];
    let point = witness(0, [i64::MIN, i64::MIN, 0, 0]);
    let pieces = [ZERO, POSITIVE, OVERFLOWING];
    assert_eq!(
        verify(
            Model {
                generator,
                ..model(&pieces)
            },
            point
        )
        .unwrap_err(),
        Error::InactivePiece(1)
    );
    let mut pieces = [ZERO; MAX_PIECES];
    pieces[MAX_PIECES - 1] = POSITIVE;
    assert_eq!(
        verify(
            Model {
                generator,
                ..model(&pieces)
            },
            point
        )
        .unwrap_err(),
        Error::InactivePiece(MAX_PIECES - 1)
    );
    assert_eq!(
        verify(
            Model {
                generator,
                ..model(&[ZERO])
            },
            point
        )
        .unwrap_err(),
        Error::GeneratorActionOverflow
    );
}

#[test]
fn either_derivative_contraction_can_overflow_in_a_product() {
    let point = witness(0, [0, i64::MIN, 0, 0]);
    let generator = [[0, 2, 0], [0; 3], [0; 3]];
    let pieces = [
        [[0, 1, 0, 0], [0; 4], [0; 4], [0; 4]],
        [[0; 4], [1, 0, 0, 0], [0; 4], [0; 4]],
    ];
    for piece in pieces {
        // The positive-generator derivative numerator is +2^127. Transposing
        // the matrix moves the out-of-range product to the other contraction.
        let pieces = [piece];
        assert_eq!(
            verify(
                Model {
                    generator,
                    ..model(&pieces)
                },
                point
            )
            .unwrap_err(),
            Error::DerivativeOverflow
        );
    }
}

#[test]
fn derivative_matrix_vector_product_can_overflow_before_contraction() {
    let point = witness(0, [0, i64::MIN, 0, 0]);
    let pieces = [[[2, 0, 0, 0], [0; 4], [0; 4], [0; 4]]];
    let model = Model {
        generator: [[0, i64::MIN, 0], [0; 3], [0; 3]],
        ..model(&pieces)
    };
    // The generator action has first coordinate +2^126, which the piece doubles.
    assert_eq!(verify(model, point).unwrap_err(), Error::DerivativeOverflow);
}

#[test]
fn derivative_addition_checks_the_signed_i128_boundary() {
    let point = witness(0, [i64::MIN, 0, 0, 0]);
    // The two terms are -2^126 each, so their sum is i128::MIN and certifies
    // a positive derivative along the flow.
    assert!(verify(model(&[NEGATIVE]), point).is_ok());
    // Reversing the sign yields +2^127 while every earlier product still fits.
    assert_eq!(
        verify(model(&[POSITIVE]), point).unwrap_err(),
        Error::DerivativeOverflow
    );
}
