use crate::replay::whitney::{
    PolygonCompileError, PolygonLimits, PolygonReplayError, PolygonRotationRow, PolygonRowError,
    PolygonWord, RotationResetPolygon,
};

use super::{LIMITS, ONE_LIMB_LIMITS, registration, vertex};

fn expect_row(row: PolygonRotationRow, denominator: u64, expected: &[(usize, u64)]) {
    assert_eq!(row.denominator, PolygonWord::from_u64(denominator));
    assert_eq!(usize::from(row.term_count), expected.len());
    for &(index, numerator) in expected {
        let term = row.terms[..expected.len()]
            .iter()
            .find(|term| term.vertex == index)
            .unwrap();
        assert!(!term.numerator.negative);
        assert_eq!(term.numerator.magnitude, PolygonWord::from_u64(numerator));
    }
}

#[test]
fn compiles_edges_and_the_interior_with_exact_shared_denominators() {
    let checker = RotationResetPolygon::register(registration(1), ONE_LIMB_LIMITS).unwrap();
    let compiled = checker
        .compile_grid(260, &[(65, 0), (-33, 56), (-33, -56)])
        .unwrap();
    let witness = compiled.witness();
    expect_row(witness.rotation[0], 980, &[(0, 525), (2, 455)]);
    expect_row(witness.rotation[1], 980, &[(0, 455), (1, 525)]);
    expect_row(
        witness.rotation[2],
        109_760,
        &[(0, 784), (1, 50_960), (2, 58_016)],
    );
    assert_eq!(checker.verify(&witness), Ok(()));
}

#[test]
fn compiles_vertical_segment_on_its_nonzero_axis() {
    let checker = RotationResetPolygon::register(registration(1), ONE_LIMB_LIMITS).unwrap();
    let compiled = checker
        .compile_grid(1_600, &[(400, 0), (-196, 343), (-196, -343)])
        .unwrap();
    let witness = compiled.witness();
    expect_row(witness.rotation[2], 6_860, &[(1, 3_185), (2, 3_675)]);
    assert_eq!(checker.verify(&witness), Ok(()));
}

#[test]
fn compiles_exact_vertices_and_keeps_original_ids() {
    let grid = [
        (0, 0),
        (-700, -2_400),
        (10_000, 0),
        (-527, 336),
        (3_000, -4_000),
        (-1_170, -440),
        (3_000, -4_000),
    ];
    let checker = RotationResetPolygon::register(registration(1), ONE_LIMB_LIMITS).unwrap();
    let compiled = checker.compile_grid(40_000, &grid).unwrap();
    let witness = compiled.witness();
    let repeated = checker.compile_grid(40_000, &grid).unwrap();
    assert_eq!(checker.verify(&witness), Ok(()));
    assert_eq!(witness.vertices.len(), grid.len());
    for (actual, &(x, y)) in witness.vertices.iter().zip(&grid) {
        let expected = vertex(x, y, 40_000);
        assert_eq!(actual.x, expected.x);
        assert_eq!(actual.y, expected.y);
        assert_eq!(actual.denominator, expected.denominator);
    }
    expect_row(witness.rotation[2], 1, &[(4, 1)]);
    expect_row(witness.rotation[4], 1, &[(1, 1)]);
    expect_row(witness.rotation[6], 1, &[(1, 1)]);
    for (left, right) in witness.rotation.iter().zip(repeated.witness().rotation) {
        assert_eq!(left.term_count, right.term_count);
        assert_eq!(left.denominator, right.denominator);
        for (a, b) in left.terms.iter().zip(right.terms) {
            assert_eq!(a.vertex, b.vertex);
            assert_eq!(a.numerator, b.numerator);
        }
    }
}

#[test]
fn compiles_near_the_full_unsigned_grid_width() {
    let scale = u64::MAX / 260;
    let grid = [(65, 0), (-33, 56), (-33, -56)].map(|(x, y)| (x * scale as i64, y * scale as i64));
    let checker = RotationResetPolygon::register(registration(1), LIMITS).unwrap();
    let compiled = checker.compile_grid(260 * scale, &grid).unwrap();
    let witness = compiled.witness();
    assert_eq!(
        witness.rotation[2].denominator.limbs,
        [
            955_567_104,
            3_725_693_524,
            1_179_209_903,
            2_678_636_408,
            1,
            0,
            0,
            0,
            0,
            0
        ]
    );
    assert_eq!(checker.verify(&witness), Ok(()));
}

#[test]
fn refuses_invalid_grids_and_escaped_targets() {
    let checker = RotationResetPolygon::register(registration(1), ONE_LIMB_LIMITS).unwrap();
    assert!(matches!(
        checker.compile_grid(0, &[(0, 0)]),
        Err(PolygonCompileError::ZeroDenominator)
    ));
    assert!(matches!(
        checker.compile_grid(16, &[(0, 0), (0, 1), (1, 0)]),
        Err(PolygonCompileError::Replay(PolygonReplayError::Anchor))
    ));
    assert!(matches!(
        checker.compile_grid(17, &[(4, 0), (0, 1), (0, -1)]),
        Err(PolygonCompileError::Replay(PolygonReplayError::Anchor))
    ));
    assert!(matches!(
        checker.compile_grid(16, &[(4, 0), (0, 0), (-1, 0)]),
        Err(PolygonCompileError::LowerDimensional)
    ));
    assert!(matches!(
        checker.compile_grid(16, &[(4, 0), (-1, 1), (-1, -1)]),
        Err(PolygonCompileError::OutsideHull(0))
    ));
    assert!(matches!(
        checker.compile_grid(16, &[(-1, 1), (-1, -1), (4, 0)]),
        Err(PolygonCompileError::OutsideHull(2))
    ));
}

#[test]
fn rejects_out_of_disk_signed_extreme_before_hull_arithmetic() {
    let checker = RotationResetPolygon::register(registration(1), LIMITS).unwrap();
    assert!(matches!(
        checker.compile_grid(4, &[(1, 0), (i64::MIN, 0), (0, 1)]),
        Err(PolygonCompileError::Replay(PolygonReplayError::Disk(1)))
    ));
}

#[test]
fn compiles_and_replays_the_precision_32_cloud() {
    let denominator = 1 << 37;
    let stride = i128::from(super::regular::GRID / denominator);
    let vertices: Vec<_> =
        super::regular::regular_points(2690, [2_305_836_719_154_693_877, 5_385_883_175_569_921])
            .into_iter()
            .map(|[x, y]| ((x / stride) as i64, (y / stride) as i64))
            .collect();
    let limits = PolygonLimits {
        coordinate_words: 2,
        weight_words: 4,
        ..LIMITS
    };
    let checker = RotationResetPolygon::register(registration(32), limits).unwrap();
    let compiled = checker.compile_grid(denominator, &vertices).unwrap();
    assert_eq!(checker.verify(&compiled.witness()), Ok(()));

    let tight = RotationResetPolygon::register(
        registration(32),
        PolygonLimits {
            weight_words: 1,
            ..limits
        },
    )
    .unwrap();
    assert!(matches!(
        tight.compile_grid(denominator, &vertices),
        Err(PolygonCompileError::Replay(
            PolygonReplayError::RotationRow(_, PolygonRowError::Words)
        ))
    ));
}
