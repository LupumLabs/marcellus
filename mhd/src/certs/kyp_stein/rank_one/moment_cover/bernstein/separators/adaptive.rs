//! An independent positivity certificate for the same field on the three outer roots.

use super::*;

#[derive(Clone, Copy)]
enum Plan {
    Direct,
    Split(&'static [u32]),
    Elevate,
    FastLowerFace,
}

use Plan::*;

const FAST: [Plan; 7] = [
    Split(&[64_960]),
    Split(&[53_120]),
    Elevate,
    Elevate,
    Split(&[46_400]),
    Split(&[54_080]),
    Split(&[43_840, 60_160, 68_480]),
];
const LOW: [Plan; 7] = [
    Split(&[44_400]),
    Elevate,
    Direct,
    Direct,
    Direct,
    Direct,
    FastLowerFace,
];
const HIGH: [Plan; 7] = [
    Direct,
    Direct,
    Direct,
    Direct,
    Direct,
    Direct,
    FastLowerFace,
];

// In the homogeneous basis elevation is multiplication by u + v.
fn elevate([a, b, c, d]: Cubic) -> [Matrix; 5] {
    fn sum(x: &Matrix, y: &Matrix) -> Matrix {
        Matrix(array::from_fn(|i| &x.0[i] + &y.0[i]))
    }
    let [ab, bc, cd] = [sum(&a, &b), sum(&b, &c), sum(&c, &d)];
    [a, ab, bc, cd, d]
}

// The raw interior coefficients include the binomial factor three.
// If both adjacent interiors are positive definite, this identity certifies the join.
fn exact_join(left: &Cubic, h: u32, right: &Cubic, k: u32) -> bool {
    h > 0
        && k > 0
        && left[3].0 == right[0].0
        && left[3].0.iter().enumerate().all(|(i, shared)| {
            shared * 3 * (u64::from(h) + u64::from(k)) == &left[2].0[i] * k + &right[1].0[i] * h
        })
}

fn split(cell: Cell, i: usize, cuts: &[u32], controls: &[Form; 2]) -> Vec<Matrix> {
    // Derive both closed faces from the same tick. Only the two exterior
    // endpoints need elimination. Every interior endpoint needs a join identity.
    let mut lo = cell.t.lo;
    let mut previous = None;
    let mut selected = Vec::with_capacity(4 + 2 * cuts.len());
    for hi in cuts.iter().copied().chain([cell.t.hi]) {
        assert!(lo < hi && hi <= cell.t.hi);
        let part = Cell {
            t: Span { lo, hi },
            ..cell
        };
        let row = affine(part, controls).into_iter().nth(i).unwrap();
        if let Some((left, width)) = previous {
            assert!(
                exact_join(&left, width, &row, hi - lo),
                "join {lo}, row {i}"
            );
        } else {
            selected.push(row[0].clone());
        }
        selected.extend_from_slice(&row[1..3]);
        if hi == cell.t.hi {
            selected.push(row[3].clone());
        }
        previous = Some((row, hi - lo));
        lo = hi;
    }
    selected
}

fn matches_fast_face(cell: Cell, i: usize, row: &Cubic, controls: &[Form; 2]) -> bool {
    let fast = root(Region::Fast);
    if i != 6
        || cell.rho.hi != fast.rho.lo
        || !(fast.t.lo <= cell.t.lo && cell.t.lo < cell.t.hi && cell.t.hi <= fast.t.hi)
    {
        return false;
    }
    let restricted = affine(Cell { t: cell.t, ..fast }, controls);
    row.iter().zip(&restricted[0]).all(|(a, b)| a.0 == b.0)
}

#[test]
fn adaptive_outer_field_with_95_sign_tests() {
    let controls = endpoints(true);
    let mut count = 0;
    for (region, plans) in [
        (Region::Fast, FAST),
        (Region::Low, LOW),
        (Region::High, HIGH),
    ] {
        let cell = root(region);
        let rows = affine(cell, &controls);
        for (i, (row, plan)) in rows.into_iter().zip(plans).enumerate() {
            let selected = match plan {
                Direct => Vec::from(row),
                Elevate => Vec::from(elevate(row)),
                Split(cuts) => split(cell, i, cuts, &controls),
                FastLowerFace => {
                    assert!(matches_fast_face(cell, i, &row, &controls));
                    continue;
                }
            };
            for (j, matrix) in selected.into_iter().enumerate() {
                assert_eq!(positive(matrix), Ok(()), "{region:?} row {i}, test {j}");
                count += 1;
            }
        }
    }
    assert_eq!(count, 95);
}

#[test]
fn elevation_can_certify_a_row_with_a_failed_cubic_control() {
    let rows = affine(root(Region::Fast), &endpoints(true));
    let row = &rows[2];
    assert!(row.iter().any(|m| positive(m.clone()).is_err()));
    assert!(
        elevate(row.clone())
            .into_iter()
            .all(|m| positive(m).is_ok())
    );
}

#[test]
fn unequal_widths_and_exact_face_identity_matter() {
    let controls = endpoints(true);
    let cell = root(Region::Low);
    let cut = 44_400;
    let left = affine(
        Cell {
            t: Span { hi: cut, ..cell.t },
            ..cell
        },
        &controls,
    );
    let right = affine(
        Cell {
            t: Span { lo: cut, ..cell.t },
            ..cell
        },
        &controls,
    );
    let (h, k) = (cut - cell.t.lo, cell.t.hi - cut);
    assert!(exact_join(&left[0], h, &right[0], k));
    assert!(!exact_join(&left[0], k, &right[0], h));
    let mut rows = affine(cell, &controls);
    assert!(!matches_fast_face(cell, 6, &rows[5], &controls));
    rows[6][0][(0, 0)] += 1;
    assert!(!matches_fast_face(cell, 6, &rows[6], &controls));
}
