//! Public replay controls for exact rotation and reset witnesses.

use max::{
    PolygonInteger, PolygonLimits, PolygonMatrix, PolygonRegistration, PolygonRegistrationError,
    PolygonReplayError, PolygonRotationRow, PolygonRowError, PolygonVertex, PolygonWeight,
    PolygonWitness, PolygonWord, RotationResetPolygon,
};

#[path = "rotation_polygon/compiler.rs"]
mod compiler;
#[path = "rotation_polygon/regular.rs"]
mod regular;

const LIMITS: PolygonLimits = PolygonLimits {
    max_precision: 32,
    max_vertices: 4096,
    coordinate_words: 4,
    weight_words: 10,
};

const ONE_LIMB_LIMITS: PolygonLimits = PolygonLimits {
    coordinate_words: 1,
    weight_words: 1,
    ..LIMITS
};

const fn registration(precision: u8) -> PolygonRegistration {
    let m = 1i64 << precision;
    let a = 3 * (m - 1);
    let b = 4 * (m - 1);
    PolygonRegistration {
        precision,
        rotation: PolygonMatrix {
            numerator: [a, -b, 0, b, a, 0, 0, 0, 5 * m],
            denominator: (5 * m) as u64,
        },
        reset: PolygonMatrix {
            numerator: [0, 0, 0, 0, 0, 0, 1, 0, 4],
            denominator: 4,
        },
        metric: PolygonMatrix {
            numerator: [1, 0, 0, 0, 1, 0, 0, 0, 1],
            denominator: 1,
        },
    }
}

const fn integer(numerator: i64) -> PolygonInteger {
    PolygonInteger {
        negative: numerator < 0,
        magnitude: PolygonWord::from_u64(numerator.unsigned_abs()),
    }
}

const fn vertex(x: i64, y: i64, denominator: u64) -> PolygonVertex {
    PolygonVertex {
        x: integer(x),
        y: integer(y),
        denominator: PolygonWord::from_u64(denominator),
    }
}

const fn weight(vertex: usize, numerator: i64) -> PolygonWeight {
    PolygonWeight {
        vertex,
        numerator: integer(numerator),
    }
}

const fn row(indices: [usize; 3], numerators: [i64; 3], denominator: u64) -> PolygonRotationRow {
    PolygonRotationRow {
        denominator: PolygonWord::from_u64(denominator),
        term_count: 3,
        terms: [
            weight(indices[0], numerators[0]),
            weight(indices[1], numerators[1]),
            weight(indices[2], numerators[2]),
        ],
    }
}

const TRIANGLE_VERTICES: [PolygonVertex; 3] =
    [vertex(1, 0, 4), vertex(-33, 56, 260), vertex(-33, -56, 260)];

const TRIANGLE_ROTATION: [PolygonRotationRow; 3] = [
    row([0, 1, 2], [15, 0, 13], 28),
    row([0, 1, 2], [13, 15, 0], 28),
    row([0, 1, 2], [1, 65, 74], 140),
];

const TRIANGLE: PolygonWitness<'static> = PolygonWitness {
    precision: 1,
    vertices: &TRIANGLE_VERTICES,
    rotation: &TRIANGLE_ROTATION,
};

const DIAMOND: PolygonWitness<'static> = PolygonWitness {
    precision: 1,
    vertices: &[
        vertex(1, 0, 4),
        vertex(0, 1, 4),
        vertex(-1, 0, 4),
        vertex(0, -1, 4),
    ],
    rotation: &[
        row([0, 2, 3], [9, 3, 8], 20),
        row([0, 1, 2], [11, 6, 3], 20),
        row([0, 1, 2], [3, 8, 9], 20),
        row([0, 2, 3], [3, 11, 6], 20),
    ],
};

fn verify_first_triangle_row(
    checker: &RotationResetPolygon,
    row: PolygonRotationRow,
) -> Result<(), PolygonReplayError> {
    let mut rotation = TRIANGLE_ROTATION;
    rotation[0] = row;
    checker.verify(&PolygonWitness {
        rotation: &rotation,
        ..TRIANGLE
    })
}

#[test]
fn replays_the_exact_triangle_and_diamond() {
    let checker = RotationResetPolygon::register(registration(1), ONE_LIMB_LIMITS).unwrap();
    assert_eq!(checker.verify(&TRIANGLE), Ok(()));
    assert_eq!(checker.verify(&DIAMOND), Ok(()));
}

#[test]
fn accepts_equivalent_matrix_and_high_limb_encodings() {
    let mut original = registration(1);
    for matrix in [
        &mut original.rotation,
        &mut original.reset,
        &mut original.metric,
    ] {
        matrix.numerator = matrix.numerator.map(|entry| entry * (1 << 59));
        matrix.denominator *= 1 << 59;
    }
    let checker = RotationResetPolygon::register(original, LIMITS).unwrap();
    assert_eq!(checker.registration(), &original);
    assert_eq!(checker.limits(), LIMITS);

    let mut vertices = TRIANGLE_VERTICES;
    let mut rotation = TRIANGLE_ROTATION;
    // The original magnitudes occupy one limb, so this multiplies every coordinate word by 2^96
    // and each row word by 2^288, including the corresponding denominators.
    for vertex in &mut vertices {
        vertex.x.magnitude.limbs.rotate_right(3);
        vertex.y.magnitude.limbs.rotate_right(3);
        vertex.denominator.limbs.rotate_right(3);
    }
    for row in &mut rotation {
        row.denominator.limbs.rotate_right(9);
        for term in &mut row.terms {
            term.numerator.magnitude.limbs.rotate_right(9);
        }
    }
    assert_eq!(
        checker.verify(&PolygonWitness {
            vertices: &vertices,
            rotation: &rotation,
            ..TRIANGLE
        }),
        Ok(())
    );
}

#[test]
fn registration_binds_the_complete_physical_matrices() {
    let valid = registration(1);
    let mut rotation_sign = valid;
    rotation_sign.rotation.numerator[1] *= -1;
    let mut rotation_couples_t = valid;
    rotation_couples_t.rotation.numerator[2] = 1;
    let mut reset_axis = valid;
    reset_axis.reset.numerator[6] = 0;
    reset_axis.reset.numerator[7] = 1;
    let mut other_metric = valid;
    other_metric.metric = PolygonMatrix {
        numerator: [2, 1, 0, 1, 2, 0, 0, 0, 2],
        denominator: 2,
    };
    let mut zero_denominator = valid;
    zero_denominator.reset.denominator = 0;

    for (original, error) in [
        (rotation_sign, PolygonRegistrationError::Rotation),
        (rotation_couples_t, PolygonRegistrationError::Rotation),
        (reset_axis, PolygonRegistrationError::Reset),
        (other_metric, PolygonRegistrationError::Metric),
        (zero_denominator, PolygonRegistrationError::Reset),
    ] {
        assert_eq!(
            RotationResetPolygon::register(original, LIMITS).unwrap_err(),
            error
        );
    }
}

#[test]
fn registration_rejects_limits_outside_the_profile() {
    for limits in [
        PolygonLimits {
            max_precision: 33,
            ..LIMITS
        },
        PolygonLimits {
            max_vertices: 4097,
            ..LIMITS
        },
        PolygonLimits {
            coordinate_words: 5,
            ..LIMITS
        },
        PolygonLimits {
            weight_words: 11,
            ..LIMITS
        },
    ] {
        assert_eq!(
            RotationResetPolygon::register(registration(1), limits).unwrap_err(),
            PolygonRegistrationError::Limits
        );
    }

    let limits = PolygonLimits {
        max_precision: 1,
        ..LIMITS
    };
    assert_eq!(
        RotationResetPolygon::register(registration(2), limits).unwrap_err(),
        PolygonRegistrationError::Precision
    );
}

#[test]
fn stale_damping_fails_even_with_a_matching_witness_tag() {
    let checker = RotationResetPolygon::register(registration(2), LIMITS).unwrap();
    assert_eq!(checker.verify(&DIAMOND), Err(PolygonReplayError::Precision));
    assert_eq!(
        checker.verify(&PolygonWitness {
            precision: 2,
            ..DIAMOND
        }),
        Err(PolygonReplayError::RotationRow(
            0,
            PolygonRowError::AffineMismatch
        ))
    );
}

#[test]
fn requires_a_bounded_vertex_directory_and_one_row_per_vertex() {
    let limits = PolygonLimits {
        max_vertices: 3,
        ..LIMITS
    };
    let checker = RotationResetPolygon::register(registration(1), limits).unwrap();
    assert_eq!(
        checker.verify(&DIAMOND),
        Err(PolygonReplayError::VertexCount)
    );
    assert_eq!(
        checker.verify(&PolygonWitness {
            vertices: &[],
            rotation: &[],
            ..TRIANGLE
        }),
        Err(PolygonReplayError::VertexCount)
    );
    for rotation in [&TRIANGLE.rotation[..2], DIAMOND.rotation] {
        assert_eq!(
            checker.verify(&PolygonWitness {
                rotation,
                ..TRIANGLE
            }),
            Err(PolygonReplayError::RowCount)
        );
    }
}

#[test]
fn validates_vertex_words_disk_and_exact_anchor() {
    let checker = RotationResetPolygon::register(registration(1), ONE_LIMB_LIMITS).unwrap();
    let mut wide = TRIANGLE_VERTICES[1];
    wide.x.magnitude.limbs[1] = 1;

    for (index, replacement, error) in [
        (1, wide, PolygonReplayError::VertexWords(1)),
        (1, vertex(-33, 56, 0), PolygonReplayError::VertexWords(1)),
        (2, vertex(0, -1, 3), PolygonReplayError::Disk(2)),
        (0, vertex(-1, 0, 4), PolygonReplayError::Anchor),
    ] {
        let mut vertices = TRIANGLE_VERTICES;
        vertices[index] = replacement;
        assert_eq!(
            checker.verify(&PolygonWitness {
                vertices: &vertices,
                ..TRIANGLE
            }),
            Err(error)
        );
    }
}

#[test]
fn validates_row_count_words_and_indices() {
    let checker = RotationResetPolygon::register(registration(1), ONE_LIMB_LIMITS).unwrap();
    let valid = TRIANGLE_ROTATION[0];
    let mut wide = valid;
    wide.terms[0].numerator.magnitude.limbs[1] = 1;
    let mut bad_index = valid;
    bad_index.terms[1].vertex = TRIANGLE_VERTICES.len();

    for (row, error) in [
        (
            PolygonRotationRow {
                term_count: 0,
                ..valid
            },
            PolygonRowError::TermCount,
        ),
        (
            PolygonRotationRow {
                term_count: 4,
                ..valid
            },
            PolygonRowError::TermCount,
        ),
        (
            PolygonRotationRow {
                denominator: PolygonWord::from_u64(0),
                ..valid
            },
            PolygonRowError::Words,
        ),
        (wide, PolygonRowError::Words),
        (
            bad_index,
            PolygonRowError::VertexId(TRIANGLE_VERTICES.len()),
        ),
    ] {
        assert_eq!(
            verify_first_triangle_row(&checker, row),
            Err(PolygonReplayError::RotationRow(0, error))
        );
    }
}

#[test]
fn rejects_negative_weights_even_when_repeated_indices_cancel() {
    let checker = RotationResetPolygon::register(registration(1), ONE_LIMB_LIMITS).unwrap();
    // The first two terms recover the original anchor weight but violate nonnegativity.
    let cancels = row([0, 0, 2], [16, -1, 13], 28);
    assert_eq!(
        verify_first_triangle_row(&checker, cancels),
        Err(PolygonReplayError::RotationRow(
            0,
            PolygonRowError::NegativeWeight(1)
        ))
    );
}

#[test]
fn checks_the_weight_sum_and_each_transport_coordinate() {
    let checker = RotationResetPolygon::register(registration(1), ONE_LIMB_LIMITS).unwrap();
    assert_eq!(
        verify_first_triangle_row(&checker, row([0, 1, 2], [15, 0, 12], 28)),
        Err(PolygonReplayError::RotationRow(
            0,
            PolygonRowError::WeightSum
        ))
    );
    // Equal weight added to vertices 1 and 2 cancels in y.
    assert_eq!(
        verify_first_triangle_row(&checker, row([0, 1, 2], [13, 1, 14], 28)),
        Err(PolygonReplayError::RotationRow(
            0,
            PolygonRowError::AffineMismatch
        ))
    );
    // The state rotation of the anchor gives (3/40, 1/10). The row needs the transpose.
    assert_eq!(
        verify_first_triangle_row(&checker, row([0, 1, 2], [15, 13, 0], 28)),
        Err(PolygonReplayError::RotationRow(
            0,
            PolygonRowError::AffineMismatch
        ))
    );
}

#[test]
fn rejects_an_affine_mismatch_in_the_final_row() {
    let checker = RotationResetPolygon::register(registration(1), ONE_LIMB_LIMITS).unwrap();
    let mut rotation = TRIANGLE_ROTATION;
    rotation[2] = row([0, 1, 2], [1, 66, 73], 140);
    assert_eq!(
        checker.verify(&PolygonWitness {
            rotation: &rotation,
            ..TRIANGLE
        }),
        Err(PolygonReplayError::RotationRow(
            2,
            PolygonRowError::AffineMismatch
        ))
    );
}

#[test]
fn accepts_signed_zero_and_ignores_the_unused_term_suffix() {
    let checker = RotationResetPolygon::register(registration(1), ONE_LIMB_LIMITS).unwrap();
    let mut vertices = TRIANGLE_VERTICES;
    vertices[0].y.negative = true;

    let mut rotation = TRIANGLE_ROTATION;
    rotation[0] = row([0, 0, 2], [15, 0, 13], 28);
    rotation[0].terms[1].numerator.negative = true;
    assert_eq!(
        checker.verify(&PolygonWitness {
            vertices: &vertices,
            rotation: &rotation,
            ..TRIANGLE
        }),
        Ok(())
    );

    rotation[0] = row([0, 2, usize::MAX], [15, 13, -1], 28);
    rotation[0].term_count = 2;
    rotation[0].terms[2].numerator.magnitude.limbs[1] = 1;
    assert_eq!(
        checker.verify(&PolygonWitness {
            vertices: &vertices,
            rotation: &rotation,
            ..TRIANGLE
        }),
        Ok(())
    );
}
