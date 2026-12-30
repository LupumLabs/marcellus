//! Exact replay controls for the fixed two-mode guard-face model.

use crate::replay::euler::guard_face_envelope_replay::{
    Certificate, Comparison, Error, GuardFaceRow, Mode, ModeRows, Piece, PsdFactor, RateRow, Row,
    verify,
};

const FIRST_NORMAL: [i16; 4] = [0, 5, 0, 0];
const SECOND_NORMAL: [i16; 4] = [4, -3, 0, 0];

fn state_factor(normal: [i16; 4], read_weight: u16) -> PsdFactor {
    PsdFactor {
        weights: [2, 0, read_weight, 0],
        rows: [normal, [0; 4], [0, 0, 5, 0], [0; 4]],
    }
}

fn extra_guard(normal: [i16; 4], scaled_read_rate: i16) -> GuardFaceRow {
    GuardFaceRow {
        dominator: Piece::Plane,
        face: PsdFactor {
            weights: [0, 0, 0, 1],
            rows: [[0; 4], [0; 4], [0; 4], [0, 0, 5, 5]],
        },
        multiplier: [[0; 4], [0; 4], [0; 4], [0, 0, scaled_read_rate, 0]],
        residual: state_factor(normal, 0),
    }
}

fn mode_rows(normal: [i16; 4], read_rate: u16, scaled_read_rate: i16) -> ModeRows {
    ModeRows {
        anchor: Row::Rate(RateRow {
            rates: [0, read_rate, 0],
            residual: state_factor(normal, read_rate),
        }),
        plane: Row::Rate(RateRow {
            rates: [0; 3],
            residual: state_factor(normal, 0),
        }),
        extra: Row::GuardFace(extra_guard(normal, scaled_read_rate)),
    }
}

fn fixture() -> Certificate {
    Certificate {
        first: mode_rows(FIRST_NORMAL, 1, 5),
        second: mode_rows(SECOND_NORMAL, 2, 10),
    }
}

#[test]
fn the_six_original_rows_admit_the_submitted_certificate() {
    let certificate = fixture();
    let admitted = verify(&certificate).unwrap();
    assert!(std::ptr::eq(admitted.certificate(), &certificate));
}

#[test]
fn alternate_rows_and_factor_decompositions_are_admitted() {
    let mut certificate = fixture();
    let mut anchor_residual = state_factor(FIRST_NORMAL, 1);
    anchor_residual.rows[1] = [i16::MIN, i16::MAX, i16::MIN, i16::MAX];
    certificate.first.anchor = Row::Rate(RateRow {
        rates: [u16::MAX, 1, 0],
        residual: anchor_residual,
    });
    certificate.first.plane = Row::GuardFace(GuardFaceRow {
        dominator: Piece::Plane,
        face: PsdFactor {
            weights: [u16::MAX; 4],
            rows: [[0; 4]; 4],
        },
        multiplier: [[i16::MIN; 4]; 4],
        residual: state_factor(FIRST_NORMAL, 0),
    });
    // Splitting the face over signed fifths gives (9 + 16) / 25 = 1.
    // The correction must use the same weights on both multiplier rows.
    certificate.second.extra = Row::GuardFace(GuardFaceRow {
        face: PsdFactor {
            weights: [9, 16, 0, 0],
            rows: [[0, 0, 1, 1], [0, 0, -1, -1], [0; 4], [0; 4]],
        },
        multiplier: [[0, 0, 2, 0], [0, 0, -2, 0], [0; 4], [0; 4]],
        ..extra_guard(SECOND_NORMAL, 10)
    });
    assert!(verify(&certificate).is_ok());
}

#[test]
fn missing_guard_correction_fails_at_the_read_diagonal() {
    let mut certificate = fixture();
    certificate.first.extra = Row::GuardFace(GuardFaceRow {
        multiplier: [[0; 4]; 4],
        ..extra_guard(FIRST_NORMAL, 5)
    });
    assert_eq!(
        verify(&certificate).unwrap_err(),
        Error {
            comparison: Comparison::FaceResidual,
            mode: Mode::First,
            piece: Piece::Extra,
            coordinate: (2, 2),
        },
    );
}

#[test]
fn the_face_factor_must_match_the_claimed_dominating_difference() {
    let mut certificate = fixture();
    let mut face = extra_guard(FIRST_NORMAL, 5);
    face.face.rows[3][3] = 4;
    certificate.first.extra = Row::GuardFace(face);
    assert_eq!(
        verify(&certificate).unwrap_err(),
        Error {
            comparison: Comparison::DominatingDifference,
            mode: Mode::First,
            piece: Piece::Extra,
            coordinate: (2, 3),
        },
    );

    certificate.first.extra = Row::GuardFace(GuardFaceRow {
        dominator: Piece::Anchor,
        ..extra_guard(FIRST_NORMAL, 5)
    });
    assert_eq!(
        verify(&certificate).unwrap_err(),
        Error {
            comparison: Comparison::DominatingDifference,
            mode: Mode::First,
            piece: Piece::Extra,
            coordinate: (2, 2),
        },
    );
}

#[test]
fn the_shifted_rate_row_fails_the_exact_derivative_residual() {
    let mut certificate = fixture();
    // At ε = 1/5 the shifted square has read covector (4/5, 1) and weight
    // five. Its scaled read diagonal is 80 and the exact row requires 75.
    certificate.first.extra = Row::Rate(RateRow {
        rates: [0, 5, 0],
        residual: PsdFactor {
            weights: [0, 2, 0, 5],
            rows: [[0; 4], FIRST_NORMAL, [0; 4], [0, 0, 4, 5]],
        },
    });
    assert_eq!(
        verify(&certificate).unwrap_err(),
        Error {
            comparison: Comparison::RateResidual,
            mode: Mode::First,
            piece: Piece::Extra,
            coordinate: (2, 2),
        },
    );
}

#[test]
fn the_second_generator_checks_the_signed_planar_cross_term() {
    let mut certificate = fixture();
    certificate.second.plane = Row::Rate(RateRow {
        rates: [0; 3],
        residual: state_factor([4, 3, 0, 0], 0),
    });
    assert_eq!(
        verify(&certificate).unwrap_err(),
        Error {
            comparison: Comparison::RateResidual,
            mode: Mode::Second,
            piece: Piece::Plane,
            coordinate: (0, 1),
        },
    );
}

#[test]
fn the_last_entry_of_the_last_submitted_row_is_checked() {
    let mut certificate = fixture();
    // The proposed read block is (z + 3λ)². Only its λ² coefficient
    // differs from the required residual, which has coefficient five.
    certificate.second.extra = Row::Rate(RateRow {
        rates: [0, 5, 0],
        residual: PsdFactor {
            weights: [2, 0, 0, 1],
            rows: [SECOND_NORMAL, [0; 4], [0; 4], [0, 0, 5, 15]],
        },
    });
    assert_eq!(
        verify(&certificate).unwrap_err(),
        Error {
            comparison: Comparison::RateResidual,
            mode: Mode::Second,
            piece: Piece::Extra,
            coordinate: (3, 3),
        },
    );
}

#[test]
fn simultaneous_refusals_follow_mode_then_piece_order() {
    let original = fixture();
    let mut certificate = original;
    certificate.first.plane = Row::Rate(RateRow {
        rates: [0; 3],
        residual: state_factor(FIRST_NORMAL, 1),
    });
    certificate.first.extra = Row::GuardFace(GuardFaceRow {
        multiplier: [[0; 4]; 4],
        ..extra_guard(FIRST_NORMAL, 5)
    });
    certificate.second.anchor = Row::Rate(RateRow {
        rates: [0, 2, 0],
        residual: state_factor(SECOND_NORMAL, 1),
    });
    assert_eq!(
        verify(&certificate).unwrap_err(),
        Error {
            comparison: Comparison::RateResidual,
            mode: Mode::First,
            piece: Piece::Plane,
            coordinate: (2, 2),
        },
    );

    certificate.first.plane = original.first.plane;
    assert_eq!(
        verify(&certificate).unwrap_err(),
        Error {
            comparison: Comparison::FaceResidual,
            mode: Mode::First,
            piece: Piece::Extra,
            coordinate: (2, 2),
        },
    );

    certificate.first.extra = original.first.extra;
    assert_eq!(
        verify(&certificate).unwrap_err(),
        Error {
            comparison: Comparison::RateResidual,
            mode: Mode::Second,
            piece: Piece::Anchor,
            coordinate: (2, 2),
        },
    );
}

#[test]
fn maximum_weight_and_minimum_numerators_are_compared_without_overflow() {
    let mut certificate = fixture();
    certificate.first.anchor = Row::Rate(RateRow {
        rates: [0, 1, 0],
        residual: PsdFactor {
            weights: [u16::MAX; 4],
            rows: [[i16::MIN; 4]; 4],
        },
    });
    assert_eq!(
        verify(&certificate).unwrap_err(),
        Error {
            comparison: Comparison::RateResidual,
            mode: Mode::First,
            piece: Piece::Anchor,
            coordinate: (0, 0),
        },
    );
}
