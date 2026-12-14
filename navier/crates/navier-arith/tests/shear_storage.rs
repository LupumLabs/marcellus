//!. Replay the signed full-lattice supersolution of ShearJointFourier.
//! Only the profile knots come from numerical search. No spectrum is sampled.

use navier_arith::hom_poly::schur::{SchurUpdate, checked_schur_update};
use navier_arith::hom_poly::{HomStatus, check_u512_product_lt_shifted};
use num_rational::BigRational as Q;
use proptest::prelude::*;

const CELLS: usize = 64;
const RADIUS: i64 = 3;
const SCALE: i64 = 100_000_000_000;
// Backward time i/64, in units of 10⁻⁸. Linear between adjacent knots.
const KNOTS: [i64; CELLS + 1] = [
    0, 2312448, 4624896, 6921200, 9185021, 11402816, 13563486, 15658067, 17791735, 20035368,
    22408054, 24992819, 27815511, 30903995, 34288460, 38001738, 42079638, 46561304, 51489600,
    56911527, 62878679, 69447741, 76681029, 84647087, 93421341, 103086815, 113734918, 125466314,
    138391872, 152633718, 168326389, 185618107, 204672178, 225668537, 248805447, 274301373,
    302397044, 333357728, 367475737, 405073187, 446505039, 492162451, 542476471, 597922109,
    659022819, 726355442, 800555653, 882323962, 972432326, 1071731439, 1181158764, 1301747381,
    1434635742, 1581078419, 1742457948, 1920297881, 2116277169, 2332246016, 2570243342, 2832516035,
    3121540163, 3440044350, 3791035537, 4177827369, 4604071479,
];

type Vector = [i64; 3];

fn dot(x: Vector, y: Vector) -> i64 {
    x.into_iter().zip(y).map(|(u, v)| u * v).sum()
}

fn frame([a, m, n]: Vector) -> [Vector; 2] {
    let h = a * a + m * m;
    if h == 0 {
        [[1, 0, 0], [0, 1, 0]]
    } else {
        [[-m, a, 0], [-a * n, -m * n, h]]
    }
}

// Write the physical coefficient as i^m times the new one.
// Both real copies then have the same matrix. Each positive shift represents
// the two conjugate edges. A crossing pays the block norm at each endpoint.
struct Shift {
    wave: Vector,
    direction: Vector,
    coefficient: i64,
    charge: i64,
}

impl Shift {
    fn entry(&self, x: Vector, y: Vector) -> i64 {
        let numerator =
            dot(self.wave, x) * dot(self.direction, y) + dot(self.wave, y) * dot(self.direction, x);
        self.coefficient * numerator / 2
    }
}

fn shifts(i: usize, w: i64) -> [Shift; 4] {
    // For 0 ≤ t ≤ 1 the alternating sum underestimates exp(-t)
    // by at most 1/14!. Round each signed coefficient toward zero.
    assert!(i <= CELLS);
    let t = Q::new(i.into(), CELLS.into());
    let one = Q::from_integer(1.into());
    let y = (1..=13).rev().fold(one.clone(), |p, j| {
        &one - &t * p / Q::from_integer(j.into())
    });
    assert!(y >= Q::from_integer(0.into()) && y <= one);
    let quantize = |p: Q| {
        let ticks = (p * Q::from_integer(100_000_000.into())).to_integer();
        let ticks = i64::try_from(ticks).unwrap();
        assert!(ticks.unsigned_abs() <= 6 * 100_000_000);
        ticks * (SCALE / 100_000_000)
    };
    let c = quantize(y.pow(2));
    let b = quantize(Q::from_integer((-6).into()) * (&y - y.pow(2)));
    let z = quantize(Q::new((-2).into(), 5.into()) * (y.pow(2) - y.pow(5)));
    assert!(c >= 0 && b <= 0 && z <= 0);
    [
        Shift {
            wave: [0, 0, 1],
            direction: [1, 0, 0],
            coefficient: -12 * w,
            charge: 6 * w,
        },
        Shift {
            wave: [0, 1, 1],
            direction: [1, 0, 0],
            coefficient: c,
            charge: c * 708 / 1000,
        },
        Shift {
            wave: [0, 1, 0],
            direction: [0, 0, 1],
            coefficient: b,
            charge: -b / 2,
        },
        Shift {
            wave: [0, 1, 2],
            direction: [0, -2, 1],
            coefficient: z,
            charge: -5 * z / 2,
        },
    ]
}

// The Schur update uses an upper bound on vvᵀ/pivot in quadratic-form
// order. Each off-diagonal rounding error costs one tick on both diagonals.
// No condition-number or interval-pivot assumption is needed.
fn positive(mut matrix: Vec<Vec<i64>>) -> Result<(), usize> {
    for k in 0..matrix.len() {
        let pivot = matrix[k][k];
        if pivot <= 0 {
            return Err(k);
        }
        let (done, rows) = matrix.split_at_mut(k + 1);
        let v = &done[k][k + 1..];
        for (i, &x) in v.iter().enumerate().filter(|&(_, x)| *x != 0) {
            for (j, &y) in v.iter().enumerate().skip(i) {
                if y == 0 {
                    continue;
                }
                let col = k + 1 + j;
                let update = checked_schur_update(pivot, x, y, rows[i][col]).ok_or(k)?;
                rows[i][col] = update.entry;
                if update.inexact {
                    let mut charge = |r: usize| -> Result<(), usize> {
                        let d = &mut rows[r][k + 1 + r];
                        *d = d.checked_sub(1).ok_or(k)?;
                        Ok(())
                    };
                    charge(i)?;
                    if i != j {
                        charge(j)?;
                    }
                }
            }
        }
    }
    Ok(())
}

#[test]
fn signed_update_rejects_invalid_pivots_and_overflow() {
    for pivot in [i64::MIN, -1, 0] {
        assert_eq!(checked_schur_update(pivot, 0, 0, 0), None);
    }
    for (x, y, old) in [
        (i64::MIN, i64::MIN, 0),
        (i64::MIN, -1, i64::MAX),
        (1, 1, i64::MIN),
        (-1, 1, i64::MAX),
    ] {
        assert_eq!(checked_schur_update(1, x, y, old), None);
    }
    assert_eq!(
        checked_schur_update(i64::MAX, i64::MIN, i64::MAX, i64::MIN),
        Some(SchurUpdate {
            entry: 0,
            inexact: false
        })
    );
    assert_eq!(
        checked_schur_update(5, 2, -3, -1),
        Some(SchurUpdate {
            entry: 0,
            inexact: true
        })
    );
}

fn waves(a: i64) -> Vec<Vector> {
    (-RADIUS..=RADIUS)
        .flat_map(|m| (-RADIUS..=RADIUS).map(move |n| [a, m, n]))
        .filter(|k| *k != [0; 3])
        .collect()
}

// The fixed box gives |k|² ≤ 22 and squared frame lengths ≤ 286.
// Even a single 47-unit jump gives diagonals below 2·10¹⁷ ticks.
fn sector(a: i64, w: i64, slope: i64, shifts: &[Shift]) -> Vec<Vec<i64>> {
    let waves = waves(a);
    let size = 2 * waves.len();
    let mut matrix = vec![vec![0; size]; size];
    for (i, &k) in waves.iter().enumerate() {
        let mut diagonal = slope + 2 * w * dot(k, k);
        for shift in shifts {
            for sign in [-1, 1] {
                let l = std::array::from_fn(|j| k[j] + sign * shift.wave[j]);
                if l == [0; 3] {
                    continue;
                }
                if l[1].abs() > RADIUS || l[2].abs() > RADIUS {
                    diagonal -= shift.charge;
                } else if sign > 0 {
                    let j = waves.binary_search(&l).unwrap();
                    assert!(i < j);
                    for (r, x) in frame(k).into_iter().enumerate() {
                        for (s, y) in frame(l).into_iter().enumerate() {
                            matrix[2 * i + r][2 * j + s] -= shift.entry(x, y);
                        }
                    }
                }
            }
        }
        for (r, x) in frame(k).into_iter().enumerate() {
            matrix[2 * i + r][2 * i + r] = diagonal * dot(x, x);
        }
    }
    matrix
}

#[test]
fn signed_core_and_exterior_cover_both_ends_of_every_cell() {
    assert_eq!(KNOTS[0], 0);
    // Each coefficient is a multiple of 1000 ticks. The strain charges,
    // slopes and half-integer tangent entries have exact divisions.
    assert_eq!(SCALE % (100_000_000 * 1000), 0);
    for (cell, pair) in KNOTS.windows(2).enumerate() {
        assert!(0 <= pair[0] && pair[0] <= pair[1] && pair[1] < 47 * 100_000_000);
        let unit = SCALE / 100_000_000;
        let derivative = (pair[1] - pair[0]) * unit * CELLS as i64;
        for (side, &knot) in pair.iter().enumerate() {
            let w = knot * unit;
            // Pay both comparison strains and interpolation before diffusion.
            let slope = derivative - 17 * w / 100 - 6 * SCALE / 100;
            let edges = shifts(cell + side, w);
            for edge in &edges {
                // The charge combines the two orientations of a crossing.
                let Shift {
                    wave,
                    direction,
                    coefficient,
                    charge,
                } = *edge;
                assert_eq!(dot(wave, direction), 0);
                assert!(charge >= 0);
                let squared = i128::from(dot(wave, wave) * dot(direction, direction));
                assert!(
                    squared * i128::from(coefficient).pow(2) <= (2 * i128::from(charge)).pow(2)
                );
            }
            // Outside the box |a|≤2, |m|,|n|≤3 one has |k|²≥9.
            let tail = 2 * edges.iter().map(|s| s.charge).sum::<i64>();
            assert!(tail <= slope + 18 * w, "tail at {cell}/{side}");
            for a in -2..=2 {
                positive(sector(a, w, slope, &edges)).unwrap_or_else(|pivot| {
                    panic!("cell {cell}/{side}, streamwise {a}, pivot {pivot}")
                });
            }
        }
    }
}

#[test]
fn discarding_crossings_hides_a_negative_pivot() {
    // Without the 011 crossing charges a terminal slope just below
    // the transverse multiplication norm passes the finite section.
    let mut edges = shifts(0, 0);
    let slope = 14 * SCALE / 10;
    assert!(positive(sector(0, 0, slope, &edges)).is_err());
    edges[1].charge = 0;
    positive(sector(0, 0, slope, &edges)).unwrap();
}

#[test]
fn vertical_partial_means_and_nonzero_streamwise_modes_have_two_tangents() {
    for a in -2..=2 {
        for m in -RADIUS..=RADIUS {
            for n in -RADIUS..=RADIUS {
                let k = [a, m, n];
                if k == [0; 3] {
                    continue;
                }
                let [x, y] = frame(k);
                assert!(dot(x, x) > 0 && dot(y, y) > 0);
                assert_eq!([dot(x, k), dot(y, k), dot(x, y)], [0; 3]);
            }
        }
    }
}

#[test]
fn diagonal_only_and_truncating_schur_updates_can_accept_indefinite_forms() {
    assert_eq!(
        positive(vec![vec![2, 1, 1], vec![0, 1, -1], vec![0, 0, 2]]),
        Err(1)
    );
    assert_eq!(positive(vec![vec![1, 2], vec![0, 1]]), Err(1));

    // Charging only the earlier endpoint leaves pivots (5, 1, 1, 1),
    // yet the quadratic form takes value -2 at (-3, 2, 3, 3).
    assert_eq!(
        positive(vec![
            vec![5, 2, 2, 2],
            vec![0, 4, -1, 0],
            vec![0, 0, 4, -1],
            vec![0, 0, 0, 3],
        ]),
        Err(2)
    );

    // Each shortcut would leave pivots (5, 1, 1) despite a negative determinant.
    for (b, c, d, e, f) in [
        (2, 0, 1, 1, 2),  // skip diagonal remainders
        (2, -2, 2, 2, 7), // charge only the later endpoint
        (2, -2, 2, 1, 3), // ignore negative remainders
    ] {
        assert!(5 * d * f + 2 * b * c * e < 5 * e * e + d * c * c + f * b * b);
        assert!(positive(vec![vec![5, b, c], vec![0, d, e], vec![0, 0, f]]).is_err());
    }
}

proptest! {
    #[test]
    fn rounded_schur_acceptance_implies_exact_sylvester(
        a in 1i64..100, b in -100i64..100, c in -100i64..100,
        d in 1i64..100, e in -100i64..100, f in 1i64..100
    ) {
        if positive(vec![vec![a,b,c],vec![0,d,e],vec![0,0,f]]).is_ok() {
            prop_assert!(a*d > b*b);
            prop_assert!(a*d*f+2*b*c*e > a*e*e + d*c*c + f*b*b);
        }
    }
}

// Independent heat enclosures. Bound exp(-nt/8) by consecutive odd and
// even partial sums, then undo range reduction without using exp(-t).
fn heat_interval(i: usize, n: usize) -> (Q, Q) {
    let x = Q::new((i * n).into(), (8 * CELLS).into());
    let mut term = Q::from_integer(1.into());
    let mut sum = term.clone();
    for k in 1..=15 {
        term = -term * &x / Q::from_integer(k.into());
        sum += &term;
    }
    (sum.pow(8), (sum - term).pow(8))
}

#[test]
fn signed_entries_enclose_all_three_projected_adjoint_shifts() {
    let sector_waves = waves(0);
    let row = |m, n, tangent: usize| 2 * sector_waves.binary_search(&[0, m, n]).unwrap() + tangent;
    for (i, ticks) in KNOTS.into_iter().enumerate() {
        let w = ticks * (SCALE / 100_000_000);
        let matrix = sector(0, w, 0, &shifts(i, w));
        // The second tangent at (0,0,1) is e₂. Pair it with the roll
        // (0,-1,1), the streak -e₁ and the roll (0,-3,1), respectively.
        // The symmetrized numerators are 1, -1 and 7 + 2 = 9.
        let entries = &matrix[row(0, 1, 1)];
        let b = -2 * entries[row(1, 1, 1)];
        let c = 2 * entries[row(1, 2, 0)];
        let nine_z = -2 * entries[row(1, 3, 1)];
        assert_eq!(nine_z % 9, 0);
        let z = nine_z / 9;
        assert_eq!(matrix[row(1, 0, 1)][row(1, 1, 0)], -6 * w);

        let (l1, u1) = heat_interval(i, 1);
        let (l2, u2) = heat_interval(i, 2);
        let (l5, u5) = heat_interval(i, 5);
        let six = Q::from_integer(6.into());
        let two_fifths = Q::new(2.into(), 5.into());
        let intervals = [
            (b, &six * (&l2 - u1), &six * (&u2 - l1)),
            (z, &two_fifths * (l5 - &u2), &two_fifths * (u5 - &l2)),
            (c, l2, u2),
        ];
        // (√2 + 1 + 5)·10⁻⁷ < 10⁻⁶ in the strain norm.
        for (entry, lo, hi) in intervals {
            let value = Q::new(entry.into(), SCALE.into());
            let tolerance = Q::new(1.into(), 10_000_000.into());
            assert!(
                lo <= hi && &value - &tolerance <= lo && hi <= value + tolerance,
                "knot {i}, signed coefficient {entry}"
            );
        }

        // At either corner exactly one orientation of each shift crosses.
        let debit = 6 * w + 708 * c / 1000 - b / 2 - 5 * z / 2;
        for m in [-3, 3] {
            let j = row(m, m, 0);
            assert_eq!(matrix[j][j], 9 * (36 * w - debit));
        }
    }
}

// The same real field as SignedBound.mixed, in the i^(m-1) gauge.
// Flipping the vertical partial mean cancels every diagonal debit and
// isolates the signed stress. Both rolls must reach the receiving wave.
#[test]
fn mixed_stress_matches_the_projected_convolution() {
    let edges = shifts(32, SCALE);
    let matrix = sector(0, SCALE, 0, &edges);
    let form = |streak: i64| {
        let trial: Vec<_> = waves(0)
            .into_iter()
            .flat_map(|[_, m, n]| match (m.abs(), n.abs()) {
                (1, 0) => [0, 100 * m],
                (1, 1) => [65, 0],
                (1, 2) => [0, 5 * m],
                (1, 3) => [1, 0],
                (0, 1) => [-streak * n, 0],
                _ => [0, 0],
            })
            .map(i128::from)
            .collect();
        let mut sum = 0;
        for (i, row) in matrix.iter().enumerate() {
            for j in i..row.len() {
                let copies = if i == j { 1 } else { 2 };
                sum += copies * i128::from(row[j]) * trial[i] * trial[j];
            }
        }
        sum
    };
    assert_eq!(
        form(1) - form(-1),
        -4 * 105 * i128::from(edges[1].coefficient)
    );
}

fn ceiling_status(ticks: u64) -> HomStatus {
    let word = |x| [x, 0, 0, 0];
    check_u512_product_lt_shifted(
        word(ticks),
        word(1),
        0,
        word(47),
        word(100_000_000),
        0,
        true,
    )
}

#[test]
fn captured_price_ceiling_is_strict() {
    assert_eq!(
        ceiling_status(KNOTS[CELLS].try_into().unwrap()),
        HomStatus::Ok
    );
    assert_eq!(ceiling_status(47 * 100_000_000), HomStatus::BracketFailed);
}

#[test]
#[ignore = "run under lake env after building the ShearStorage bridge"]
fn lean_uses_the_checked_knots_and_ceiling() {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"));
    let out = std::process::Command::new("lean")
        .current_dir(root.join("../../proofs"))
        .arg("--run")
        .arg(root.join("tests/fixtures/shear_storage.lean"))
        .output()
        .expect("run Lean knot exporter");
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let expected = KNOTS
        .map(|v| v.to_string())
        .into_iter()
        .chain([format!("{} 100000000 47 1", KNOTS[CELLS])]);
    assert!(
        std::str::from_utf8(&out.stdout)
            .unwrap()
            .lines()
            .eq(expected)
    );
}

#[test]
#[ignore = "run under lake env after building Navier.ShearSchurCapture.Replay"]
fn lean_accepts_the_same_640_signed_matrices() {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"));
    let out = std::process::Command::new("lean")
        .current_dir(root.join("../../proofs"))
        .arg("--run")
        .arg(root.join("tests/fixtures/shear_schur.lean"))
        .output()
        .expect("run Lean signed matrix replay");
    assert!(
        out.status.success(),
        "{}\n{}",
        String::from_utf8_lossy(&out.stderr),
        String::from_utf8_lossy(&out.stdout)
            .chars()
            .take(2048)
            .collect::<String>()
    );
    let mut lines = std::str::from_utf8(&out.stdout).unwrap().lines();
    let unit = SCALE / 100_000_000;
    for (cell, pair) in KNOTS.windows(2).enumerate() {
        let derivative = (pair[1] - pair[0]) * unit * CELLS as i64;
        for (side, &knot) in pair.iter().enumerate() {
            let k = cell + side;
            let w = knot * unit;
            let slope = derivative - 17 * w / 100 - 6 * SCALE / 100;
            let edges = shifts(k, w);
            let [_, c, b, z] = edges.each_ref().map(|edge| edge.coefficient);
            let header = format!("{cell} {k} {w} {slope} {c} {b} {z}");
            assert_eq!(lines.next(), Some(header.as_str()));
            for a in -2..=2 {
                let matrix = sector(a, w, slope, &edges);
                for (r, row) in matrix.iter().enumerate() {
                    let entries = lines.next().expect("missing Lean matrix row");
                    let entries = entries
                        .split_ascii_whitespace()
                        .map(|v| v.parse::<i64>().unwrap());
                    assert!(
                        entries.eq(row[r..].iter().copied()),
                        "cell {cell}/{side}, streamwise {a}, row {r}"
                    );
                }
            }
        }
    }
    assert_eq!(lines.next(), None);
}
