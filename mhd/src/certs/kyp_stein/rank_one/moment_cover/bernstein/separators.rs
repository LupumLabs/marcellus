//! Replay the two global controls and the independent constant pilot control.

mod adaptive;

use super::*;
use crate::certs::kyp_stein::rank_one::moment_cover::{Axis, Region, Span, bisect, root};

const FIXTURE: &str = include_str!(concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/tests/fixtures/rank_one_separators.txt"
));

fn blocks() -> [&'static str; 3] {
    let blocks: [&str; 3] = FIXTURE
        .trim_end()
        .split("\n\n")
        .collect::<Vec<_>>()
        .try_into()
        .unwrap();
    assert_eq!(blocks.map(|s| s.lines().count()), [16, 16, 13]);
    blocks
}

// The fixture starts each control with the two scalar tests. Its tensor
// directions need wider components than the original cover's public rows.
fn control(block: &str, budget: u128, scale: u128, margin: u128) -> Form {
    let mut lines = block.lines();
    let mut trace = BigInt::ZERO;
    let scalars = [("minus_g1", Test::MinusG1), ("g2", Test::G2)].map(|(tag, test)| {
        let (weight, name) = lines.next().unwrap().split_once(' ').unwrap();
        assert_eq!(tag, name);
        let weight: u128 = weight.parse().unwrap();
        assert!(weight > 0);
        trace += weight;
        Row {
            weight: weight.checked_mul(scale).unwrap(),
            test,
        }
    });
    let mut form = Form::shifted(&scalars, margin);
    for line in lines {
        let mut fields = line.split_ascii_whitespace();
        let weight: u128 = fields.next().unwrap().parse().unwrap();
        let tag = fields.next().unwrap();
        let v: Vec<i32> = fields.map(|x| x.parse().unwrap()).collect();
        let norm: u128 = v.iter().map(|x| u128::from(x.unsigned_abs()).pow(2)).sum();
        assert!(weight > 0 && norm > 0);
        trace += BigInt::from(weight) * norm;
        let w = -BigInt::from(weight) * scale;
        assert_eq!(v.len(), if tag.starts_with("Y_") { 3 } else { 9 });
        if tag == "mixed_01" {
            form.contract(&w, &v, &pencil(Pencil::Lower14), &pencil(Pencil::Lower23));
        } else {
            let (kind, index) = tag.split_once('_').unwrap();
            let a = pencil(match index {
                "0" => Pencil::Lower14,
                "1" => Pencil::Lower23,
                "2" => Pencil::Upper14,
                "3" => Pencil::Upper23,
                _ => panic!("unknown pencil {index}"),
            });
            match kind {
                "self" => form.contract(&w, &v, &a, &a),
                "Y" => form.contract(&w, &v, &[[single(5, Unit, Y)]], &a),
                _ => panic!("unknown direction {tag}"),
            }
        }
    }
    assert_eq!(trace, BigInt::from(budget));
    form
}

fn endpoints(shifted: bool) -> [Form; 2] {
    let [a, b, _] = blocks();
    let (u, v) = (999_990_417_094, 999_989_906_966);
    // Clear the common denominator 20000*u*v at both controls.
    let margin = if shifted { u * v } else { 0 };
    [
        control(a, u, 20_000 * v, margin),
        control(b, v, 20_000 * u, margin),
    ]
}

type Cubic = [Matrix; 4];

fn affine(cell: Cell, controls: &[Form; 2]) -> [Cubic; 7] {
    let [a, b] = controls.each_ref().map(|f| expand(cell, f));
    let mut out = array::from_fn(|_| Cubic::default());
    // Multiply in the homogeneous basis. The affine weights are global,
    // evaluated at the two endpoints of this strip in grid units.
    for (j, tick) in [cell.t.lo, cell.t.hi].into_iter().enumerate() {
        let (t, g) = (i64::from(tick), i64::from(GRID));
        for (n, (p, q)) in a.iter().zip(&b).enumerate() {
            let dst = &mut out[n / 3][n % 3 + j];
            for (z, (x, y)) in dst.0.iter_mut().zip(p.0.iter().zip(&q.0)) {
                *z += x * (7 * g - 15 * t) + y * (15 * t - 3 * g);
            }
        }
    }
    out
}

#[test]
fn common_affine_field_on_outer_regions() {
    let controls = endpoints(true);
    let mut count = 0;
    for (region, depth) in [(Region::Fast, 3), (Region::Low, 1), (Region::High, 0)] {
        let mut strips = vec![root(region)];
        for _ in 0..depth {
            strips = strips
                .into_iter()
                .flat_map(|cell| {
                    let (lo, hi) = bisect(cell, Axis::Transverse).unwrap();
                    [lo, hi]
                })
                .collect();
        }
        for cell in strips {
            for (n, matrix) in affine(cell, &controls).into_iter().flatten().enumerate() {
                assert_eq!(positive(matrix), Ok(()), "{cell:?}, coefficient {n}");
                count += 1;
            }
        }
    }
    assert_eq!(count, 308);
}

#[test]
fn constant_on_full_pilot() {
    let budget = 10_000_028_884;
    let form = control(blocks()[2], budget, 100_000_000, 1367 * budget);
    let matrices = expand(root(Region::Pilot), &form);
    assert_eq!(matrices.len(), 21);
    for (n, matrix) in matrices.into_iter().enumerate() {
        assert_eq!(positive(matrix), Ok(()), "pilot coefficient {n}");
    }
}

#[test]
fn unshifted_field_is_negative_at_omitted_point() {
    // At (1, 17/50) the lower corner coefficient evaluates the field up
    // to a positive common denominator.
    let point = Cell {
        rho: Span { lo: GRID, hi: GRID },
        t: root(Region::Slice).t,
    };
    let matrices = affine(point, &endpoints(false));
    let x = [7301i64, 2644, 3214, 4456, 1907, 2217, -939, -281];
    assert_eq!(quadratic(&matrices[0][0], x).sign(), Sign::Minus);
}
