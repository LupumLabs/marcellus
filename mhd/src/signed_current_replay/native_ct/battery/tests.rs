use std::num::NonZeroU16;

use super::{
    super::Shape, BatteryError, BatteryReceipt, InputField, MAX_SITES, ThermodynamicState, verify,
    verify_subdivision,
};

const fn state(x: u16, entropy: u16) -> ThermodynamicState {
    ThermodynamicState {
        x: NonZeroU16::new(x).unwrap(),
        entropy: NonZeroU16::new(entropy).unwrap(),
    }
}

fn shape(extents: [usize; 3]) -> Shape {
    Shape::new(extents, MAX_SITES).unwrap()
}

fn receipt<'a>(edge_quarters: &'a [[i64; 3]], curl_quarters: &'a [[i64; 3]]) -> BatteryReceipt<'a> {
    BatteryReceipt {
        edge_quarters,
        curl_quarters,
    }
}

const RECTANGLE: [ThermodynamicState; 9] = [
    state(1, 1),
    state(4, 1),
    state(1, 1),
    state(1, 2),
    state(4, 2),
    state(1, 2),
    state(1, 1),
    state(4, 1),
    state(1, 1),
];
const RECTANGLE_EDGE: [[i64; 3]; 9] = [
    [30, 4, 0],
    [-30, 16, 0],
    [0, 4, 0],
    [60, -4, 0],
    [-60, -16, 0],
    [0, -4, 0],
    [30, 0, 0],
    [-30, 0, 0],
    [0, 0, 0],
];
const RECTANGLE_CURL: [[i64; 3]; 9] = [
    [0, 0, -18],
    [0, 0, 18],
    [0, 0, 0],
    [0, 0, 18],
    [0, 0, -18],
    [0, 0, 0],
    [0, 0, 0],
    [0, 0, 0],
    [0, 0, 0],
];

#[test]
fn isentropic_edges_give_zero_curl() {
    let states = [state(1, 1), state(4, 1), state(16, 1), state(9, 1)];
    let edge = [[30, 150, 0], [-30, 50, 0], [-70, -150, 0], [70, -50, 0]];
    assert_eq!(
        verify(shape([2, 2, 1]), &states, receipt(&edge, &[[0; 3]; 4])),
        Ok(())
    );
}

#[test]
fn signed_native_rectangle_and_reversal() {
    let cube = shape([3, 3, 3]);
    assert_eq!(
        verify(
            cube,
            &RECTANGLE.repeat(3),
            receipt(&RECTANGLE_EDGE.repeat(3), &RECTANGLE_CURL.repeat(3)),
        ),
        Ok(())
    );

    let reversed = [
        state(4, 1),
        state(1, 1),
        state(1, 1),
        state(4, 2),
        state(1, 2),
        state(1, 2),
        state(4, 1),
        state(1, 1),
        state(1, 1),
    ];
    let edge = [
        [-30, 16, 0],
        [0, 4, 0],
        [30, 4, 0],
        [-60, -16, 0],
        [0, -4, 0],
        [60, -4, 0],
        [-30, 0, 0],
        [0, 0, 0],
        [30, 0, 0],
    ];
    let curl = [
        [0, 0, 18],
        [0, 0, 0],
        [0, 0, -18],
        [0, 0, -18],
        [0, 0, 0],
        [0, 0, 18],
        [0, 0, 0],
        [0, 0, 0],
        [0, 0, 0],
    ];
    assert_eq!(
        verify(
            cube,
            &reversed.repeat(3),
            receipt(&edge.repeat(3), &curl.repeat(3)),
        ),
        Ok(())
    );
}

#[test]
fn short_axes_wrap_nonzero_edges_and_faces() {
    let states = [state(1, 1), state(4, 1), state(1, 2), state(4, 2)];
    let edge = [[0, 30, 4], [0, -30, 16], [0, 60, -4], [0, -60, -16]];
    let curl = [[-18, 0, 0], [18, 0, 0], [18, 0, 0], [-18, 0, 0]];
    assert_eq!(
        verify(shape([1, 2, 2]), &states, receipt(&edge, &curl)),
        Ok(())
    );

    let states = [state(1, 1), state(1, 2), state(4, 1), state(4, 2)];
    let edge = [[4, 0, 30], [-4, 0, 60], [16, 0, -30], [-16, 0, -60]];
    let curl = [[0, -18, 0], [0, 18, 0], [0, 18, 0], [0, -18, 0]];
    assert_eq!(
        verify(shape([2, 1, 2]), &states, receipt(&edge, &curl)),
        Ok(())
    );
}

#[test]
fn straight_subdivision_matches_the_directed_edge() {
    let from = state(1, 1);
    let mid = state(3, 2);
    let to = state(5, 3);
    assert_eq!(verify_subdivision(from, mid, to), Ok(()));
    assert_eq!(verify_subdivision(to, mid, from), Ok(()));

    let edge = [[38, 0, 0], [66, 0, 0], [-104, 0, 0]];
    assert_eq!(
        verify(
            shape([3, 1, 1]),
            &[from, mid, to],
            receipt(&edge, &[[0; 3]; 3]),
        ),
        Ok(())
    );
    assert_eq!(edge[0][0] + edge[1][0], -edge[2][0]);
}

#[test]
fn subdivision_checks_segment_bounds_and_collinearity() {
    let from = state(3, 2);
    let to = state(5, 3);
    for (from, through, to) in [(from, from, to), (from, to, to), (from, from, from)] {
        assert_eq!(verify_subdivision(from, through, to), Ok(()));
    }
    for (from, through, to) in [
        (from, state(1, 1), to),
        (from, state(7, 4), to),
        (from, state(4, 3), to),
        (from, to, from),
        (state(1, 1), state(1, 5), state(1, 3)),
        (state(1, 1), state(u16::MAX, u16::MAX), state(u16::MAX, 1)),
    ] {
        assert_eq!(
            verify_subdivision(from, through, to),
            Err(BatteryError::InvalidSubdivision)
        );
    }
    assert_eq!(
        verify_subdivision(
            state(1, u16::MAX),
            state(32_768, 32_768),
            state(u16::MAX, 1)
        ),
        Ok(())
    );
}

#[test]
fn forged_edge_field_with_the_same_curl_is_rejected() {
    let mut edge = RECTANGLE_EDGE;
    // A constant x-directed field has zero native curl.
    for row in &mut edge {
        row[0] += 1;
    }
    assert_eq!(
        verify(
            shape([3, 3, 1]),
            &RECTANGLE,
            receipt(&edge, &RECTANGLE_CURL)
        ),
        Err(BatteryError::EdgeMismatch {
            site: 0,
            expected: [30, 4, 0],
            actual: [31, 4, 0],
        })
    );
}

#[test]
fn rejects_unbounded_edge_before_any_curl_arithmetic() {
    let mut edge = RECTANGLE_EDGE;
    let mut curl = RECTANGLE_CURL;
    // The first face stencil would subtract a positive center from this operand.
    edge[3][0] = i64::MIN;
    curl[0][2] = i64::MAX;
    assert_eq!(
        verify(shape([3, 3, 1]), &RECTANGLE, receipt(&edge, &curl)),
        Err(BatteryError::EdgeMismatch {
            site: 3,
            expected: [60, -4, 0],
            actual: [i64::MIN, -4, 0],
        })
    );
}

#[test]
fn rejects_wrong_curl_sign_after_checking_edges() {
    let mut curl = RECTANGLE_CURL;
    curl[0][2] = 18;
    assert_eq!(
        verify(
            shape([3, 3, 1]),
            &RECTANGLE,
            receipt(&RECTANGLE_EDGE, &curl)
        ),
        Err(BatteryError::CurlMismatch {
            site: 0,
            expected: [0, 0, -18],
            actual: [0, 0, 18],
        })
    );
}

#[test]
fn maximum_coordinates_use_wide_signed_arithmetic() {
    let max = u16::MAX;
    let states = [state(1, 1), state(max, 1), state(1, max), state(max, max)];
    let edge = [
        [655_340, 262_136, 0],
        [-655_340, 17_179_082_760, 0],
        [42_947_706_900, -262_136, 0],
        [-42_947_706_900, -17_179_082_760, 0],
    ];
    let curl = [
        [0, 0, -25_768_230_936],
        [0, 0, 25_768_230_936],
        [0, 0, 25_768_230_936],
        [0, 0, -25_768_230_936],
    ];
    assert_eq!(
        verify(shape([2, 2, 1]), &states, receipt(&edge, &curl)),
        Ok(())
    );
}

#[test]
fn battery_admission_enforces_its_own_site_cap() {
    const CAP: usize = MAX_SITES as usize;
    let rows = [[0; 3]; CAP];
    assert_eq!(
        verify(
            shape([16, 16, 16]),
            &[state(1, 1); CAP],
            receipt(&rows, &rows)
        ),
        Ok(())
    );
    let oversized = Shape::new([CAP + 1, 1, 1], MAX_SITES + 1).unwrap();
    assert_eq!(
        verify(oversized, &[], receipt(&[], &[])),
        Err(BatteryError::SiteLimit {
            count: CAP + 1,
            limit: MAX_SITES,
        })
    );
}

#[test]
fn all_tables_need_exactly_one_row_per_site() {
    let states = [state(1, 1); 2];
    let rows = [[0; 3]; 2];
    for (state_count, edge_count, curl_count, field, actual) in [
        (0, 1, 1, InputField::State, 0),
        (2, 1, 1, InputField::State, 2),
        (1, 0, 1, InputField::Edge, 0),
        (1, 2, 1, InputField::Edge, 2),
        (1, 1, 0, InputField::Curl, 0),
        (1, 1, 2, InputField::Curl, 2),
    ] {
        assert_eq!(
            verify(
                shape([1, 1, 1]),
                &states[..state_count],
                receipt(&rows[..edge_count], &rows[..curl_count]),
            ),
            Err(BatteryError::CountMismatch {
                field,
                expected: 1,
                actual,
            })
        );
    }
}
