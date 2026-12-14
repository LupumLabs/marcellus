//! T5 experiment for the amplitude-six cyclic field outside cube two.
//!
//! Let B = Sym(H₂) - I. Combine all signed paths k ← l ← m in (B²)ₖₘ
//! *before* taking a norm. For positive w, a row cap Σₘ ‖(B²)ₖₘ‖ wₘ ≤ δ wₖ
//! bounds the quadratic form by δ via symmetry and weighted Young. Thus
//! δ = (9/25)² would give ‖B‖ ≤ 9/25 and a floor of 16/25.
//! These tests check finite arithmetic, including constants for the exterior.
//! The infinite-lattice argument is still a separate proof obligation.

use std::array::from_fn;
use std::collections::BTreeMap;

type Wave = [i128; 3];
type Matrix = [[i128; 3]; 3];

const GRID: i128 = 1_000_000;
const TARGET: i128 = 129_600;

fn radius(k: Wave) -> i128 {
    k.map(i128::abs).into_iter().max().unwrap()
}

fn tail_cube(n: i128) -> impl Iterator<Item = Wave> {
    (-n..=n)
        .flat_map(move |x| (-n..=n).flat_map(move |y| (-n..=n).map(move |z| [x, y, z])))
        .filter(|&k| radius(k) > 2)
}

fn transpose(a: Matrix) -> Matrix {
    from_fn(|i| from_fn(|j| a[j][i]))
}

fn mul(a: Matrix, b: Matrix) -> Matrix {
    from_fn(|i| from_fn(|j| (0..3).map(|r| a[i][r] * b[r][j]).sum()))
}

fn projector(k: Wave) -> (Matrix, i128) {
    let a = k.iter().map(|x| x * x).sum::<i128>();
    (
        from_fn(|i| from_fn(|j| a * i128::from(i == j) - k[i] * k[j])),
        a,
    )
}

// The shift is k-l = s e_j, with i u_{k-l} = 3s e_{j+1}. The transport
// difference has a sign. The other two terms each contain s twice.
fn block(k: Wave, l: Wave, j: usize, s: i128) -> (Matrix, i128) {
    let (left, a) = projector(k);
    let (right, b) = projector(l);
    let h = (j + 1) % 3;
    let transport = 3 * s * l[h] * (a - b);
    let center = from_fn(|r| {
        from_fn(|c| {
            transport * i128::from(r == c)
                + 3 * a * i128::from(r == h && c == j)
                + 3 * b * i128::from(r == j && c == h)
        })
    });
    (mul(mul(left, center), right), 2 * a * a * b * b)
}

fn edges(k: Wave) -> impl Iterator<Item = (Wave, Matrix, i128)> {
    (0..3).flat_map(move |j| {
        [-1, 1].into_iter().filter_map(move |s| {
            let mut l = k;
            l[j] -= s;
            if radius(l) <= 2 {
                return None;
            }
            let (n, d) = block(k, l, j, s);
            assert_eq!(block(l, k, j, -s), (transpose(n), d));
            Some((l, n, d))
        })
    })
}

// Coordinates through the second halo have magnitude ≤ 9. Squared lengths
// are < 2^8, center entries < 2^13 and block numerators < 2^33. Even after
// composing two blocks and scaling by 2*GRID, entries are below 2^90.
fn paths(k: Wave, mut visit: impl FnMut(Wave, Matrix)) {
    for (l, x, a) in edges(k) {
        for (m, y, b) in edges(l) {
            assert!(radius(m) <= 9);
            let d = a * b;
            let rounded = mul(x, y).map(|row| {
                row.map(|n| {
                    let p = n.signum() * ((2 * GRID * n.abs() + d) / (2 * d));
                    assert!(2 * (GRID * n - p * d).abs() <= d);
                    p
                })
            });
            visit(m, rounded);
        }
    }
}

// Test all seven nonempty principal minors of p² I - MᵀM. Rounding can
// destroy the transverse kernel, so a rank-two test would be unsound.
fn fits(gram: Matrix, p: i128) -> bool {
    let h: Matrix = from_fn(|i| from_fn(|j| p * p * i128::from(i == j) - gram[i][j]));
    let [[a, x, y], [_, b, z], [_, _, c]] = h;
    a >= 0
        && b >= 0
        && c >= 0
        && a * b >= x * x
        && a * c >= y * y
        && b * c >= z * z
        && a * b * c + 2 * x * y * z >= a * z * z + b * y * y + c * x * x
}

fn norm_ceiling(m: Matrix) -> i128 {
    // |h_ij| ≤ 4·10^10 throughout the search. Six triple products fit i128.
    let mut hi = 100_000;
    assert!(m.iter().flatten().all(|x| x.abs() <= hi));
    let gram = mul(transpose(m), m);
    assert!(fits(gram, hi));
    let mut lo = 0;
    while lo < hi {
        let mid = (lo + hi) / 2;
        if fits(gram, mid) {
            hi = mid;
        } else {
            lo = mid + 1;
        }
    }
    assert!(fits(gram, lo) && (lo == 0 || !fits(gram, lo - 1)));
    lo
}

#[derive(Default)]
struct Group {
    sum: Matrix,
    count: i128,
}

impl Group {
    fn add(&mut self, path: Matrix) {
        self.sum = from_fn(|i| from_fn(|j| self.sum[i][j] + path[i][j]));
        self.count += 1;
    }

    fn cap(&self) -> i128 {
        // Each of nine entries incurs at most count/2 grid units of error.
        // Frobenius bounds the spectral error by 3*count/2.
        norm_ceiling(self.sum) + (3 * self.count + 1) / 2
    }
}

type Weights = BTreeMap<Wave, i128>;

struct Row {
    k: Wave,
    caps: Vec<(Wave, i128)>,
}

impl Row {
    fn cost(&self, weights: &Weights) -> i128 {
        self.caps
            .iter()
            .map(|(m, cap)| cap * weights.get(m).unwrap_or(&1))
            .sum()
    }
}

// Jacobi updates only propose a witness. Freeze every weight outside cube
// five at one, including both layers of halo. Admission checks all rows.
fn propose(rows: &[Row]) -> Weights {
    let mut weights = Weights::new();
    for _ in 0..45 {
        weights = rows
            .iter()
            .filter(|r| radius(r.k) <= 5)
            .filter_map(|r| {
                let w = (r.cost(&weights) + TARGET - 1) / TARGET;
                assert!(w <= 31);
                (w > 1).then_some((r.k, w))
            })
            .collect();
    }
    weights
}

#[test]
fn combined_signed_paths_meet_the_squared_budget() {
    let mut histogram = [0; 7];
    let mut rows = Vec::new();
    for k in tail_cube(7) {
        let mut groups = BTreeMap::<Wave, Group>::new();
        paths(k, |m, path| groups.entry(m).or_default().add(path));
        assert!(groups.contains_key(&k));
        let mut caps = Vec::new();
        for (m, g) in groups {
            histogram[g.count as usize] += 1;
            caps.push((m, g.cap()));
        }
        rows.push(Row { k, caps });
    }
    // 60,910 endpoint groups, 115,350 oriented paths. Include the diagonal.
    assert_eq!(rows.len(), 3_250);
    assert_eq!(histogram, [0, 19_320, 38_340, 0, 0, 150, 3_100]);
    let weights = propose(&rows);
    assert_eq!(weights.len(), 500);
    assert!(weights.keys().all(|&k| radius(k) <= 5));
    assert_eq!(weights.values().max(), Some(&31));

    let mut orbits = BTreeMap::new();
    let mut unweighted = 0;
    for row in &rows {
        let w = *weights.get(&row.k).unwrap_or(&1);
        assert!(w > 0);
        // Measure witness compressibility without removing any signed rows.
        let [x, y, z] = row.k.map(i128::abs);
        let key = [x, y, z].max([y, z, x]).max([z, x, y]);
        assert_eq!(*orbits.entry(key).or_insert(w), w);
        let cost = row.cost(&weights);
        assert!(cost <= TARGET * w, "row {:?}", row.k);
        assert!(20 * cost <= 2_587_357 * w);
        if row.k == [3, 1, 1] {
            assert_eq!((cost, w), (2_587_357, 20));
        }
        unweighted = unweighted.max(row.caps.iter().map(|(_, c)| c).sum::<i128>());
    }
    assert_eq!(orbits.values().filter(|&&w| w > 1).count(), 29);
    assert_eq!(unweighted, 183_944);
    assert!(unweighted > TARGET);
}

#[test]
fn the_two_exterior_factors_fit() {
    // As in CyclicTail/Far.lean, the trace estimate bounds each edge by
    // (3/2) sqrt(1/a² + 1/b² + 1/(ab) + 1/(ab)²), with a,b squared lengths.
    // Keep the two lower bounds distinct. For |k|∞ ≥ 8, |l|∞ ≥ 7 and
    // |m|∞ ≥ 6. These weights all equal one. At most six edges per step.
    let mut product = 1;
    for (a, b, d) in [(64_i128, 49_i128, 31_i128), (49, 36, 23)] {
        assert!((a * a + b * b + a * b + 1) * d * d < (a * b).pow(2));
        product *= d;
    }
    assert_eq!(TARGET * 25 * 25, GRID * 9 * 9);
    assert!(81 * GRID < product * TARGET);
}

#[test]
fn splitting_paths_fails_for_every_positive_scalar_weight() {
    // S_km = Σ_l ‖B_kl B_lm‖ is symmetric. If S w ≤ δ w for any w > 0,
    // weighted Young implies qᵀ S q ≤ δ qᵀ q for this finite q as well.
    let q = |k: Wave| {
        if radius(k) == 3 {
            10 - k.map(i128::abs).iter().sum::<i128>()
        } else {
            0
        }
    };
    let mut mass = 0;
    let mut lower = 0;
    for k in tail_cube(3) {
        mass += q(k).pow(2);
        paths(k, |m, path| {
            if q(m) > 0 {
                // p-1 is below the rounded norm for p>0. Subtract another
                // 3/2 for rounding one path. Keep units of 1/(2*GRID).
                let p = norm_ceiling(path);
                lower += q(k) * q(m) * (2 * p - 5).max(0);
            }
        });
    }
    assert_eq!((lower, mass), (1_111_933_536, 3_854));
    assert!(lower > 2 * TARGET * mass);
}
