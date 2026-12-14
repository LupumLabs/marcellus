//! RT₀ dual gaps on quadtrees against an exact rational oracle that reads only the cells: the
//! edge adjacency, `energy`, `gap`, `Strong` and `SameData` of `Quadtree.DualGap`, and a
//! dense solve for the strong optimum.

use Rt0SideClaim::{Coarser, Equal, Exterior, Finer};
use navier::cartesian::{
    RT0_MESH_CAPACITY, RT0_WORD_SCALE, Rt0Faces, Rt0GapBudget, Rt0GapRefusal, Rt0GapRequest,
    Rt0LeafDual, Rt0LeafProblem, Rt0MeshCell, Rt0MeshInput, Rt0MeshLeaf, Rt0MeshRefusal, Rt0Side,
    Rt0SideClaim, Rt0SideClaims, Rt0Traces, certify_rt0_quadtree, verify_rt0_gap,
};
use num_bigint::BigInt;
use num_rational::BigRational;
use proptest::prelude::*;

type Q = BigRational;
type Cell = (u8, u16, u16);
type Slots = [i64; 4];
const S: i64 = RT0_WORD_SCALE as i64;
const OPP: [usize; 4] = [1, 0, 3, 2];
const SGN: [i64; 4] = [-1, 1, -1, 1];
const SIDES: [Rt0Side; 4] = [Rt0Side::West, Rt0Side::East, Rt0Side::South, Rt0Side::North];
const M: i64 = (1 << 32) - 1;

fn int(n: i128) -> Q {
    Q::from_integer(BigInt::from(n))
}

fn frac(n: i128, d: i128) -> Q {
    Q::new(BigInt::from(n), BigInt::from(d))
}

fn kids(c: Cell) -> [Cell; 4] {
    let (l, i, j) = c;
    [
        (l + 1, 2 * i, 2 * j),
        (l + 1, 2 * i + 1, 2 * j),
        (l + 1, 2 * i + 1, 2 * j + 1),
        (l + 1, 2 * i, 2 * j + 1),
    ]
}

// ------------------------------------------------------------------ geometry of `Mesh.lean`

fn x0(d: u8, c: Cell) -> i64 {
    (c.1 as i64) << (d - c.0)
}

fn y0(d: u8, c: Cell) -> i64 {
    (c.2 as i64) << (d - c.0)
}

fn w(d: u8, c: Cell) -> i64 {
    1 << (d - c.0)
}

fn side_adj(d: u8, k: Cell, s: usize, m: Cell) -> bool {
    let (kx, ky, kw, mx, my, mw) = (x0(d, k), y0(d, k), w(d, k), x0(d, m), y0(d, m), w(d, m));
    let across_y = ky < my + mw && my < ky + kw;
    let across_x = kx < mx + mw && mx < kx + kw;
    match s {
        0 => mx + mw == kx && across_y,
        1 => kx + kw == mx && across_y,
        2 => my + mw == ky && across_x,
        _ => ky + kw == my && across_x,
    }
}

fn overlap(d: u8, k: Cell, s: usize, m: Cell) -> i64 {
    let (a, b, c, e) = if s < 2 {
        (y0(d, k), w(d, k), y0(d, m), w(d, m))
    } else {
        (x0(d, k), w(d, k), x0(d, m), w(d, m))
    };
    (a + b).min(c + e) - a.max(c)
}

type Nbrs = Vec<[Vec<usize>; 4]>;

fn neighbours(d: u8, cells: &[Cell]) -> Nbrs {
    cells
        .iter()
        .map(|&k| {
            std::array::from_fn(|s| {
                (0..cells.len())
                    .filter(|&m| side_adj(d, k, s, cells[m]))
                    .collect()
            })
        })
        .collect()
}

fn tiles(d: u8, cells: &[Cell]) -> bool {
    let n = 1usize << d;
    let mut count = vec![0u8; n * n];
    for &c in cells {
        if c.0 > d || c.1 >= 1 << c.0 || c.2 >= 1 << c.0 {
            return false;
        }
        for x in x0(d, c)..x0(d, c) + w(d, c) {
            for y in y0(d, c)..y0(d, c) + w(d, c) {
                count[x as usize * n + y as usize] += 1;
            }
        }
    }
    count.iter().all(|&k| k == 1)
}

fn balanced(cells: &[Cell], nbrs: &Nbrs) -> bool {
    (0..cells.len()).all(|k| {
        nbrs[k]
            .iter()
            .flatten()
            .all(|&m| cells[k].0 <= cells[m].0 + 1)
    })
}

/// The claims of the geometry; a side whose neighbours fit no claim kind gets a stand-in.
fn claims_of(cells: &[Cell], nbrs: &Nbrs) -> Vec<[Rt0SideClaim; 4]> {
    (0..cells.len())
        .map(|k| {
            std::array::from_fn(|s| {
                let l = cells[k].0;
                let lv = |m: usize| cells[m].0;
                match nbrs[k][s].as_slice() {
                    [] => Exterior,
                    &[m] if lv(m) == l => Equal { leaf: m as u16 },
                    &[m] if lv(m) + 1 == l => Coarser { leaf: m as u16 },
                    &[a, b] if lv(a) == l + 1 && lv(b) == l + 1 => {
                        let key = |m: usize| if s < 2 { cells[m].2 } else { cells[m].1 };
                        let (a, b) = if key(a) < key(b) { (a, b) } else { (b, a) };
                        Finer {
                            first: a as u16,
                            second: b as u16,
                        }
                    }
                    other => Equal {
                        leaf: other[0] as u16,
                    },
                }
            })
        })
        .collect()
}

const PAD: Rt0MeshLeaf = Rt0MeshLeaf {
    cell: Rt0MeshCell {
        level: 13,
        i: 9999,
        j: 7,
    },
    sides: Rt0SideClaims {
        west: Finer {
            first: 99,
            second: 98,
        },
        east: Exterior,
        south: Coarser { leaf: 70 },
        north: Equal { leaf: 64 },
    },
};

fn input(d: u8, cells: &[Cell], claims: &[[Rt0SideClaim; 4]]) -> Rt0MeshInput {
    let mut leaves = [PAD; RT0_MESH_CAPACITY];
    for (k, (&(level, i, j), c)) in cells.iter().zip(claims).enumerate() {
        leaves[k] = Rt0MeshLeaf {
            cell: Rt0MeshCell { level, i, j },
            sides: Rt0SideClaims {
                west: c[0],
                east: c[1],
                south: c[2],
                north: c[3],
            },
        };
    }
    Rt0MeshInput {
        depth: d,
        len: cells.len() as u16,
        leaves,
    }
}

fn certify(d: u8, cells: &[Cell]) -> Result<navier::cartesian::Rt0Quadtree, Rt0MeshRefusal> {
    certify_rt0_quadtree(input(d, cells, &claims_of(cells, &neighbours(d, cells))))
}

// ------------------------------------------------------------------ requests

/// Candidate, target and dual words of one request; data are read off the candidate.
#[derive(Clone)]
struct Words {
    u: Vec<Slots>,
    q: Vec<Slots>,
    p: Vec<i64>,
    t: Vec<Slots>,
}

fn faces(f: Slots) -> Rt0Faces {
    let c = |x: i64| i32::try_from(x).unwrap();
    Rt0Faces {
        west: c(f[0]),
        east: c(f[1]),
        south: c(f[2]),
        north: c(f[3]),
    }
}

fn request(claims: &[[Rt0SideClaim; 4]], w: &Words, budget: Rt0GapBudget) -> Rt0GapRequest {
    let junk = Rt0Faces {
        west: 7,
        east: -3,
        south: i32::MAX,
        north: 1,
    };
    let mut r = Rt0GapRequest {
        problem: [Rt0LeafProblem {
            net: 5,
            exterior: junk,
            target: junk,
        }; RT0_MESH_CAPACITY],
        candidate: [junk; RT0_MESH_CAPACITY],
        dual: [Rt0LeafDual {
            potential: i64::MIN,
            trace: Rt0Traces {
                west: 1,
                east: i64::MAX,
                south: 0,
                north: -9,
            },
        }; RT0_MESH_CAPACITY],
        budget,
    };
    for (k, claim) in claims.iter().enumerate() {
        let u = w.u[k];
        let ext = std::array::from_fn(|s| if claim[s] == Exterior { u[s] } else { 0 });
        r.problem[k] = Rt0LeafProblem {
            net: i32::try_from(u[1] - u[0] + u[3] - u[2]).unwrap(),
            exterior: faces(ext),
            target: faces(w.q[k]),
        };
        r.candidate[k] = faces(u);
        let t = w.t[k];
        r.dual[k] = Rt0LeafDual {
            potential: w.p[k],
            trace: Rt0Traces {
                west: t[0],
                east: t[1],
                south: t[2],
                north: t[3],
            },
        };
    }
    r
}

const NO_CAP: Rt0GapBudget = Rt0GapBudget::Excess {
    max_gap_numerator: u128::MAX,
};

/// Energy and gap numerators of an accepted request.
fn run(
    d: u8,
    cells: &[Cell],
    w: &Words,
    budget: Rt0GapBudget,
) -> Result<(u128, u128), Rt0GapRefusal> {
    let claims = claims_of(cells, &neighbours(d, cells));
    let mesh = certify_rt0_quadtree(input(d, cells, &claims)).unwrap();
    verify_rt0_gap(mesh, request(&claims, w, budget)).map(|c| {
        assert_eq!(c.denominator(), denominator(d));
        assert_eq!(
            c.lower_numerator(),
            c.energy_numerator().saturating_sub(c.gap_numerator())
        );
        (c.energy_numerator(), c.gap_numerator())
    })
}

fn denominator(d: u8) -> u128 {
    144 * (1u128 << (2 * d)) * (S * S) as u128
}

fn over(n: u128, d: u8) -> Q {
    Q::new(BigInt::from(n), BigInt::from(denominator(d)))
}

// ------------------------------------------------------------------ exact oracle

fn side(c: Cell) -> Q {
    frac(1, 1 << c.0)
}

type Decoded = (Vec<[Q; 4]>, Vec<[Q; 4]>, Vec<Q>, Vec<[Q; 4]>);

fn decode(d: u8, w: &Words) -> Decoded {
    let sigma = 12 * (1i128 << d) * S as i128;
    let f = |v: &Vec<Slots>, den: i128| v.iter().map(|x| x.map(|y| frac(y as i128, den))).collect();
    (
        f(&w.u, S as i128),
        f(&w.q, S as i128),
        w.p.iter().map(|&p| frac(p as i128, sigma)).collect(),
        f(&w.t, sigma),
    )
}

/// `energy` and `gap` of `Quadtree.DualGap`, each cell counted as often as it occurs; the
/// integrated trace sums over distinct cells, as `traceFlux` does over `L.toFinset`.
fn exact(d: u8, cells: &[Cell], nbrs: &Nbrs, w: &Words) -> (Q, Q) {
    let (u, q, p, t) = decode(d, w);
    let (mut energy, mut gap) = (int(0), int(0));
    for (k, &c) in cells.iter().enumerate() {
        let h = side(c);
        let e: [Q; 4] = std::array::from_fn(|s| &u[k][s] - &q[k][s]);
        let r: [Q; 4] = std::array::from_fn(|s| {
            let mut flux = int(0);
            let mut seen = vec![];
            for &m in &nbrs[k][s] {
                if !seen.contains(&cells[m]) {
                    seen.push(cells[m]);
                    let carried = if cells[m].0 <= c.0 {
                        &t[k][s]
                    } else {
                        &t[m][OPP[s]]
                    };
                    flux += frac(overlap(d, c, s, cells[m]) as i128, 1 << d) * carried;
                }
            }
            if nbrs[k][s].is_empty() {
                flux = &h * &t[k][s];
            }
            &h * &h * (int(2) * &e[s] + &e[OPP[s]]) / int(6)
                + int(SGN[s] as i128) * (&h * &p[k] - flux)
        });
        let form = |a: &Q, b: &Q, sg: i128| a * a + int(sg) * a * b + b * b;
        energy += &h * &h * (form(&e[0], &e[1], 1) + form(&e[2], &e[3], 1)) / int(3);
        gap += int(4) * (form(&r[0], &r[1], -1) + form(&r[2], &r[3], -1)) / (&h * &h);
    }
    (energy, gap)
}

/// `Strong`, the strong dual tie and `L.Nodup` on the geometry.
fn lean_hypotheses(cells: &[Cell], nbrs: &Nbrs, w: &Words) -> bool {
    let strong = (0..cells.len())
        .all(|k| (0..4).all(|s| nbrs[k][s].iter().all(|&m| w.u[k][s] == w.u[m][OPP[s]])));
    let dual = (0..cells.len()).all(|k| {
        (0..4).all(|s| {
            nbrs[k][s]
                .iter()
                .all(|&m| cells[m].0 != cells[k].0 || w.t[k][s] == w.t[m][OPP[s]])
        })
    });
    let nodup = (0..cells.len()).all(|k| !cells[..k].contains(&cells[k]));
    strong && dual && nodup
}

/// Particular solution and null basis of the augmented rows, or `None` when inconsistent.
fn solve(mut a: Vec<Vec<Q>>, n: usize) -> Option<(Vec<Q>, Vec<Vec<Q>>)> {
    let zero = int(0);
    let mut pivots = vec![];
    let mut r = 0;
    for c in 0..n {
        let Some(p) = (r..a.len()).find(|&i| a[i][c] != zero) else {
            continue;
        };
        a.swap(r, p);
        let inv = a[r][c].recip();
        a[r] = a[r].iter().map(|x| x * &inv).collect();
        for i in 0..a.len() {
            if i != r && a[i][c] != zero {
                let f = a[i][c].clone();
                a[i] = a[i].iter().zip(&a[r]).map(|(x, y)| x - &f * y).collect();
            }
        }
        pivots.push(c);
        r += 1;
    }
    if a[r..].iter().any(|row| row[n] != zero) {
        return None;
    }
    let mut x = vec![int(0); n];
    for (i, &c) in pivots.iter().enumerate() {
        x[c] = a[i][n].clone();
    }
    let basis = (0..n)
        .filter(|c| !pivots.contains(c))
        .map(|f| {
            let mut v = vec![int(0); n];
            v[f] = int(1);
            for (i, &c) in pivots.iter().enumerate() {
                v[c] = -a[i][f].clone();
            }
            v
        })
        .collect();
    Some((x, basis))
}

fn mass(cells: &[Cell], x: &[Q]) -> Vec<Q> {
    (0..x.len())
        .map(|i| {
            let (k, s) = (i / 4, i % 4);
            let h = side(cells[k]);
            &h * &h * (int(2) * &x[i] + &x[4 * k + OPP[s]]) / int(6)
        })
        .collect()
}

fn dot(a: &[Q], b: &[Q]) -> Q {
    a.iter().zip(b).fold(int(0), |acc, (x, y)| acc + x * y)
}

/// Augmented rows of `Strong` and the nets and exterior normals of `w.u`.
fn constraints(nbrs: &Nbrs, w: &Words) -> Vec<Vec<Q>> {
    let n = 4 * nbrs.len();
    let unit = |pairs: &[(usize, i128)], rhs: Q| {
        let mut row = vec![int(0); n + 1];
        for &(i, a) in pairs {
            row[i] += int(a);
        }
        row[n] = rhs;
        row
    };
    let mut rows = vec![];
    for (k, near) in nbrs.iter().enumerate() {
        let u = w.u[k];
        rows.push(unit(
            &[(4 * k + 1, 1), (4 * k, -1), (4 * k + 3, 1), (4 * k + 2, -1)],
            frac((u[1] - u[0] + u[3] - u[2]) as i128, S as i128),
        ));
        for s in 0..4 {
            if near[s].is_empty() {
                rows.push(unit(&[(4 * k + s, 1)], frac(u[s] as i128, S as i128)));
            }
            for &m in &near[s] {
                rows.push(unit(&[(4 * k + s, 1), (4 * m + OPP[s], -1)], int(0)));
            }
        }
    }
    rows
}

/// The least mismatch over `Strong` fields with the data of `w.u`, and its minimiser.
fn optimum(cells: &[Cell], nbrs: &Nbrs, w: &Words) -> (Vec<Q>, Q) {
    let n = 4 * cells.len();
    let (x0v, z) = solve(constraints(nbrs, w), n).expect("the candidate's data are feasible");
    let q: Vec<Q> =
        w.q.iter()
            .flatten()
            .map(|&v| frac(v as i128, S as i128))
            .collect();
    let v = if z.is_empty() {
        x0v
    } else {
        let mz: Vec<Vec<Q>> = z.iter().map(|zi| mass(cells, zi)).collect();
        let diff: Vec<Q> = q.iter().zip(&x0v).map(|(a, b)| a - b).collect();
        let md = mass(cells, &diff);
        let g = (0..z.len())
            .map(|i| {
                (0..z.len())
                    .map(|j| dot(&z[i], &mz[j]))
                    .chain([dot(&z[i], &md)])
                    .collect()
            })
            .collect();
        let (y, _) = solve(g, z.len()).unwrap();
        (0..n)
            .map(|i| (0..z.len()).fold(x0v[i].clone(), |acc, j| acc + &y[j] * &z[j][i]))
            .collect()
    };
    let e: Vec<Q> = v.iter().zip(&q).map(|(a, b)| a - b).collect();
    let energy = dot(&e, &mass(cells, &e));
    (v, energy)
}

/// Every strong dual with gap zero at mismatch words `e`, over `3 · 2^(D + extra) · S` with
/// `extra = 2` the kernel's scale: potential `5k`, traces `5k + 1 + s`.
fn zero_gap_duals(
    extra: u8,
    d: u8,
    cells: &[Cell],
    nbrs: &Nbrs,
    e: &[[Q; 4]],
) -> Option<(Vec<Q>, Vec<Vec<Q>>)> {
    let n = 5 * cells.len();
    let claims = claims_of(cells, nbrs);
    let mut rows = vec![];
    for (k, &c) in cells.iter().enumerate() {
        for s in 0..4 {
            let mut row = vec![int(0); n + 1];
            let sg = int(SGN[s] as i128);
            row[5 * k] += int(2) * &sg;
            match claims[k][s] {
                Finer { first, second } => {
                    row[5 * first as usize + 1 + OPP[s]] -= &sg;
                    row[5 * second as usize + 1 + OPP[s]] -= &sg;
                    let mut zero = vec![int(0); n + 1];
                    zero[5 * k + 1 + s] = int(1);
                    rows.push(zero);
                }
                claim => {
                    row[5 * k + 1 + s] -= int(2) * &sg;
                    if let Equal { leaf } = claim {
                        let mut tie = vec![int(0); n + 1];
                        tie[5 * k + 1 + s] = int(1);
                        tie[5 * leaf as usize + 1 + OPP[s]] = int(-1);
                        rows.push(tie);
                    }
                }
            }
            row[n] = -int(1 << (d - c.0 + extra)) * (int(2) * &e[k][s] + &e[k][OPP[s]]);
            rows.push(row);
        }
    }
    solve(rows, n)
}

fn round_dual(x: &[Q], len: usize) -> (Vec<i64>, Vec<Slots>) {
    let r = |q: &Q| i64::try_from(&q.round().to_integer()).unwrap();
    (
        (0..len).map(|k| r(&x[5 * k])).collect(),
        (0..len)
            .map(|k| std::array::from_fn(|s| r(&x[5 * k + 1 + s])))
            .collect(),
    )
}

/// The exact gap-zero dual at the strong optimum, rounded to words.
fn near_optimal_dual(d: u8, cells: &[Cell], nbrs: &Nbrs, w: &Words) -> (Vec<i64>, Vec<Slots>, Q) {
    let (v, best) = optimum(cells, nbrs, w);
    let e: Vec<[Q; 4]> = (0..cells.len())
        .map(|k| {
            std::array::from_fn(|s| {
                (&v[4 * k + s] - frac(w.q[k][s] as i128, S as i128)) * int(S as i128)
            })
        })
        .collect();
    let (x, _) = zero_gap_duals(2, d, cells, nbrs, &e).expect("an optimum has a rational dual");
    let (p, t) = round_dual(&x, cells.len());
    (p, t, best)
}

fn gcd(a: BigInt, b: BigInt) -> BigInt {
    if b == BigInt::from(0) {
        a
    } else {
        gcd(b.clone(), a % b)
    }
}

/// Integer mismatch words `E` with `M E` orthogonal to every strongly tied field with zero data,
/// so that `u = 0` is the strong optimum for `q = -E`.
fn optimum_in_words(rng: &mut Rng, cells: &[Cell], nbrs: &Nbrs) -> Vec<Slots> {
    let (len, n) = (cells.len(), 4 * cells.len());
    let zero = Words {
        u: zeros(len),
        q: zeros(len),
        p: vec![],
        t: vec![],
    };
    let (_, z) = solve(constraints(nbrs, &zero), n).unwrap();
    let rows = z
        .iter()
        .map(|zi| mass(cells, zi).into_iter().chain([int(0)]).collect())
        .collect();
    let (_, basis) = solve(rows, n).unwrap();
    let mut e = vec![int(0); n];
    for v in &basis {
        let m = v.iter().fold(BigInt::from(1), |m, x| {
            let d = x.denom().clone();
            &m / gcd(m.clone(), d.clone()) * d
        });
        let c = Q::from_integer(m * BigInt::from(rng.range(2)));
        e = e.iter().zip(v).map(|(a, b)| a + &c * b).collect();
    }
    let word = |x: &Q| i64::try_from(&x.to_integer()).unwrap();
    assert!(e.iter().all(|x| x.is_integer()));
    (0..len)
        .map(|k| std::array::from_fn(|s| word(&e[4 * k + s])))
        .collect()
}

// ------------------------------------------------------------------ generators

struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }

    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }

    fn range(&mut self, a: i64) -> i64 {
        (self.next() % (2 * a as u64 + 1)) as i64 - a
    }
}

fn random_tree(rng: &mut Rng, top: u8, max_leaves: usize) -> Vec<Cell> {
    loop {
        let mut cells = vec![(0u8, 0u16, 0u16)];
        for _ in 0..rng.below(12) {
            let k = rng.below(cells.len());
            if cells[k].0 < top && cells.len() + 3 <= max_leaves {
                let c = cells.swap_remove(k);
                cells.extend(kids(c));
            }
        }
        if balanced(&cells, &neighbours(top, &cells)) {
            for k in (1..cells.len()).rev() {
                cells.swap(k, rng.below(k + 1));
            }
            return cells;
        }
    }
}

/// Strongly tied candidate words: one value per class of slots joined by edge adjacency.
fn tied(rng: &mut Rng, nbrs: &Nbrs, amp: i64) -> Vec<Slots> {
    let n = nbrs.len();
    let mut class: Vec<usize> = (0..4 * n).collect();
    fn root(c: &mut [usize], mut i: usize) -> usize {
        while c[i] != i {
            i = c[i];
        }
        i
    }
    for (k, near) in nbrs.iter().enumerate() {
        for s in 0..4 {
            for &m in &near[s] {
                let (a, b) = (
                    root(&mut class, 4 * k + s),
                    root(&mut class, 4 * m + OPP[s]),
                );
                class[a] = b;
            }
        }
    }
    let values: Vec<i64> = (0..4 * n).map(|_| rng.range(amp)).collect();
    (0..n)
        .map(|k| std::array::from_fn(|s| values[root(&mut class, 4 * k + s)]))
        .collect()
}

fn random_words(rng: &mut Rng, d: u8, cells: &[Cell], nbrs: &Nbrs, amp: i64) -> Words {
    let claims = claims_of(cells, nbrs);
    let u = tied(rng, nbrs, amp);
    let q = (0..cells.len())
        .map(|_| std::array::from_fn(|_| rng.range(amp)))
        .collect();
    let mut t: Vec<Slots> = (0..cells.len())
        .map(|_| std::array::from_fn(|_| rng.range(amp) << d))
        .collect();
    for k in 0..cells.len() {
        for s in 0..4 {
            match claims[k][s] {
                Finer { .. } => t[k][s] = 0,
                Equal { leaf } if leaf as usize > k => t[leaf as usize][OPP[s]] = t[k][s],
                _ => {}
            }
        }
    }
    let p = (0..cells.len()).map(|_| rng.range(amp) << d).collect();
    Words { u, q, p, t }
}

/// `rot ψ` in words for nodal values `ψ` over `S · 2^-scale` at the corners of each leaf.
fn stream(d: u8, cells: &[Cell], psi: impl Fn(i64, i64) -> i64, scale: u8) -> Vec<Slots> {
    cells
        .iter()
        .map(|&c| {
            let (x, y, h) = (x0(d, c), y0(d, c), w(d, c));
            let v = |a: i64, b: i64| (psi(a, b) * (S >> scale)) << c.0;
            [
                v(x, y + h) - v(x, y),
                v(x + h, y + h) - v(x + h, y),
                v(x, y) - v(x + h, y),
                v(x, y + h) - v(x + h, y + h),
            ]
        })
        .collect()
}

/// Twice the hat at `z`: two at `z`, one at the hanging midpoints of sides ending at `z`.
fn hat2(d: u8, cells: &[Cell], z: (i64, i64)) -> impl Fn(i64, i64) -> i64 {
    let mut mids = vec![];
    for &c in cells {
        let (x, y, h) = (x0(d, c), y0(d, c), w(d, c));
        for (a, b) in [
            ((x, y), (x + h, y)),
            ((x, y), (x, y + h)),
            ((x + h, y), (x + h, y + h)),
            ((x, y + h), (x + h, y + h)),
        ] {
            let mid = ((a.0 + b.0) / 2, (a.1 + b.1) / 2);
            let hanging = cells.iter().any(|&m| {
                (x0(d, m), y0(d, m)) == mid || (x0(d, m) + w(d, m), y0(d, m) + w(d, m)) == mid
            });
            if h > 1 && (a == z || b == z) && hanging {
                mids.push(mid);
            }
        }
    }
    move |a, b| {
        if (a, b) == z {
            2
        } else {
            mids.contains(&(a, b)) as i64
        }
    }
}

/// `θ = -(ex x + ey y)` at cell centres and side midpoints: gap zero for the mismatch words
/// `ex` on west and east, `ey` on south and north.
fn linear_dual(d: u8, cells: &[Cell], ex: i64, ey: i64) -> (Vec<i64>, Vec<Slots>) {
    let claims = claims_of(cells, &neighbours(d, cells));
    let p: Vec<i64> = cells
        .iter()
        .map(|&(l, i, j)| (6 * (ex * (2 * i as i64 + 1) + ey * (2 * j as i64 + 1))) << (d - l))
        .collect();
    let t = (0..cells.len())
        .map(|k| {
            std::array::from_fn(|s| {
                if let Finer { .. } = claims[k][s] {
                    0
                } else {
                    p[k] + SGN[s] * ((6 * [ex, ex, ey, ey][s]) << (d - cells[k].0))
                }
            })
        })
        .collect();
    (p, t)
}

fn seven() -> Vec<Cell> {
    let mut c = vec![(1, 0, 0), (1, 0, 1), (1, 1, 1)];
    c.extend(kids((1, 1, 0)));
    c
}

fn star() -> Vec<Cell> {
    let mut c = vec![(1, 0, 1)];
    c.extend(kids((1, 0, 0)));
    c.extend([(2, 2, 0), (2, 3, 0), (2, 3, 1)]);
    c.extend(kids((2, 2, 1)));
    c.extend(kids((1, 1, 1)));
    c
}

fn zeros(n: usize) -> Vec<Slots> {
    vec![[0; 4]; n]
}

fn words(u: Vec<Slots>, q: Vec<Slots>, dual: (Vec<i64>, Vec<Slots>)) -> Words {
    Words {
        u,
        q,
        p: dual.0,
        t: dual.1,
    }
}

// ------------------------------------------------------------------ mesh certification

#[test]
fn certification_coincides_with_balanced_tilings_on_every_depth_two_subset_of_area_one() {
    // Claims, tiling and balance of each subset from precomputed adjacency masks. A subset of
    // any other area fails the area sum.
    let cells: Vec<Cell> = (0..3u8)
        .flat_map(|l| (0..1u16 << l).flat_map(move |j| (0..1u16 << l).map(move |i| (l, i, j))))
        .collect();
    let adj: Vec<[u32; 4]> = cells
        .iter()
        .map(|&k| {
            std::array::from_fn(|s| {
                (0..21)
                    .filter(|&m| side_adj(2, k, s, cells[m]))
                    .fold(0, |a, m| a | 1 << m)
            })
        })
        .collect();
    let fine: Vec<u16> = cells
        .iter()
        .map(|&c| {
            (0..16)
                .filter(|&f| f / 4 / w(2, c) == c.1 as i64 && f % 4 / w(2, c) == c.2 as i64)
                .fold(0, |a, f| a | 1 << f)
        })
        .collect();
    let mut mesh = input(2, &[], &[]);
    let (mut accepted, mut checked) = (0, 0);
    for mask in 1u32..1 << 21 {
        if 16 * (mask & 1).count_ones() + 4 * (mask & 0x1e).count_ones() + (mask >> 5).count_ones()
            != 16
        {
            continue;
        }
        checked += 1;
        let mut pos = [0u16; 21];
        let (mut len, mut area, mut cover, mut balance) = (0, 0, 0u16, true);
        for m in (0..21).filter(|&m| mask >> m & 1 == 1) {
            pos[m] = len;
            len += 1;
            area += w(2, cells[m]) * w(2, cells[m]);
            cover |= fine[m];
        }
        for (k, m) in (0..21).filter(|&m| mask >> m & 1 == 1).enumerate() {
            let l = cells[m].0;
            let sides: [Rt0SideClaim; 4] = std::array::from_fn(|s| {
                let near = adj[m][s] & mask;
                let (a, b) = (
                    near.trailing_zeros() as usize % 32,
                    31usize.saturating_sub(near.leading_zeros() as usize),
                );
                balance &= (0..21)
                    .filter(|&x| near >> x & 1 == 1)
                    .all(|x| l <= cells[x].0 + 1 && cells[x].0 <= l + 1);
                match near.count_ones() {
                    0 => Exterior,
                    1 if cells[a].0 == l => Equal { leaf: pos[a] },
                    1 if cells[a].0 + 1 == l => Coarser { leaf: pos[a] },
                    2 if cells[a].0 == l + 1 && cells[b].0 == l + 1 => Finer {
                        first: pos[a],
                        second: pos[b],
                    },
                    _ => Equal { leaf: pos[a] },
                }
            });
            mesh.leaves[k] = Rt0MeshLeaf {
                cell: Rt0MeshCell {
                    level: l,
                    i: cells[m].1,
                    j: cells[m].2,
                },
                sides: Rt0SideClaims {
                    west: sides[0],
                    east: sides[1],
                    south: sides[2],
                    north: sides[3],
                },
            };
        }
        mesh.len = len;
        let good = area == 16 && cover == u16::MAX && balance;
        let ok = certify_rt0_quadtree(mesh).is_ok();
        assert_eq!(ok, good, "{mask:#x}");
        accepted += ok as u32;
    }
    assert_eq!((checked, accepted), (91_783, 17));
}

fn quadtrees(c: Cell, top: u8) -> Vec<Vec<Cell>> {
    let mut out = vec![vec![c]];
    if c.0 < top {
        let subs: Vec<_> = kids(c).iter().map(|&k| quadtrees(k, top)).collect();
        for a in &subs[0] {
            for b in &subs[1] {
                for e in &subs[2] {
                    for f in &subs[3] {
                        out.push([a.as_slice(), b, e, f].concat());
                    }
                }
            }
        }
    }
    out
}

/// Edge adjacency of a tiling from its owner raster.
fn tiling_neighbours(d: u8, cells: &[Cell]) -> Nbrs {
    let n = 1i64 << d;
    let mut owner = vec![usize::MAX; (n * n) as usize];
    for (k, &c) in cells.iter().enumerate() {
        for x in x0(d, c)..x0(d, c) + w(d, c) {
            for y in y0(d, c)..y0(d, c) + w(d, c) {
                owner[(x * n + y) as usize] = k;
            }
        }
    }
    cells
        .iter()
        .map(|&c| {
            let (x, y, h) = (x0(d, c), y0(d, c), w(d, c));
            let strips = [
                (x - 1, y, 0, 1),
                (x + h, y, 0, 1),
                (x, y - 1, 1, 0),
                (x, y + h, 1, 0),
            ];
            std::array::from_fn(|s| {
                let (a, b, da, db) = strips[s];
                let mut ms: Vec<usize> = (0..h)
                    .map(|t| (a + da * t, b + db * t))
                    .filter(|&(a, b)| (0..n).contains(&a) && (0..n).contains(&b))
                    .map(|(a, b)| owner[(a * n + b) as usize])
                    .collect();
                ms.dedup();
                ms
            })
        })
        .collect()
}

#[test]
fn certification_coincides_with_balance_on_every_depth_three_quadtree() {
    let trees = quadtrees((0, 0, 0), 3);
    assert_eq!(trees.len(), 83_522);
    let mut accepted = 0;
    for cells in &trees {
        let nbrs = tiling_neighbours(3, cells);
        let ok = certify_rt0_quadtree(input(3, cells, &claims_of(cells, &nbrs))).is_ok();
        assert_eq!(ok, balanced(cells, &nbrs), "{cells:?}");
        accepted += ok as u32;
    }
    assert_eq!(accepted, 66_642);
}

#[test]
fn every_other_claim_on_a_certified_mesh_is_refused_at_its_side() {
    let mut meshes: Vec<(u8, Vec<Cell>)> = quadtrees((0, 0, 0), 2)
        .into_iter()
        .map(|c| (2, c))
        .collect();
    meshes.push((3, star()));
    for (d, cells) in meshes {
        let claims = claims_of(&cells, &neighbours(d, &cells));
        let n = cells.len() as u16;
        let options: Vec<Rt0SideClaim> = [Exterior]
            .into_iter()
            .chain((0..=n).flat_map(|m| [Equal { leaf: m }, Coarser { leaf: m }]))
            .chain((0..=n).flat_map(|a| {
                (0..=n).map(move |b| Finer {
                    first: a,
                    second: b,
                })
            }))
            .collect();
        for k in 0..cells.len() {
            for s in 0..4 {
                for &option in options.iter().filter(|&&o| o != claims[k][s]) {
                    let mut c = claims.clone();
                    c[k][s] = option;
                    let refusal = certify_rt0_quadtree(input(d, &cells, &c)).unwrap_err();
                    assert_eq!(
                        refusal,
                        Rt0MeshRefusal::SideClaim {
                            leaf: k as u16,
                            side: SIDES[s]
                        }
                    );
                }
            }
        }
    }
}

#[test]
fn named_meshes_meet_the_predicted_mesh_check() {
    let quarters = kids((0, 0, 0)).to_vec();
    let refuse = |d: u8, cells: &[Cell]| certify(d, cells).unwrap_err();
    let raw =
        |d: u8, cells: &[Cell], c: &[[Rt0SideClaim; 4]]| certify_rt0_quadtree(input(d, cells, c));
    // A tiling with a level jump of two and the F4 overlap of 21 cells.
    let jump = [
        (1, 0, 0),
        (1, 0, 1),
        (1, 1, 1),
        (3, 4, 0),
        (3, 4, 1),
        (3, 4, 2),
        (3, 4, 3),
        (3, 5, 0),
        (3, 5, 1),
        (3, 5, 2),
        (3, 5, 3),
        (2, 3, 0),
        (2, 3, 1),
    ];
    assert!(tiles(3, &jump));
    assert_eq!(
        refuse(3, &jump),
        Rt0MeshRefusal::SideClaim {
            leaf: 0,
            side: Rt0Side::East
        }
    );
    let mut f4 = vec![(1, 0, 1)];
    f4.extend(kids((1, 1, 1)));
    for c in [(2, 1, 2), (2, 3, 2), (2, 2, 1), (2, 2, 3)] {
        f4.extend(kids(c));
    }
    assert!(f4.len() == 21 && !tiles(3, &f4));
    assert_eq!(
        refuse(3, &f4),
        Rt0MeshRefusal::SideClaim {
            leaf: 0,
            side: Rt0Side::East
        }
    );
    // Valid claims that fail only the area sum: a repeated leaf, a root over its quarter, none.
    assert_eq!(
        refuse(1, &[quarters.as_slice(), &[(1, 0, 0)]].concat()),
        Rt0MeshRefusal::AreaMismatch
    );
    let nested = [
        [Exterior; 4],
        [Exterior, Coarser { leaf: 0 }, Exterior, Coarser { leaf: 0 }],
    ];
    assert_eq!(
        raw(1, &[(0, 0, 0), (1, 0, 0)], &nested).unwrap_err(),
        Rt0MeshRefusal::AreaMismatch
    );
    assert_eq!(refuse(1, &[]), Rt0MeshRefusal::AreaMismatch);
    // Exterior claimed on an interior side, and a list of area one with the north-east quarter
    // missing, first refused at an `Exterior` claim with a square across.
    let mut c = claims_of(&quarters, &neighbours(1, &quarters));
    c[0][1] = Exterior;
    assert_eq!(
        raw(1, &quarters, &c).unwrap_err(),
        Rt0MeshRefusal::SideClaim {
            leaf: 0,
            side: Rt0Side::East
        }
    );
    let holed = [
        (1, 0, 0),
        (1, 1, 0),
        (1, 0, 1),
        (2, 0, 0),
        (2, 1, 0),
        (2, 2, 0),
        (2, 3, 0),
    ];
    assert_eq!(
        refuse(2, &holed),
        Rt0MeshRefusal::SideClaim {
            leaf: 1,
            side: Rt0Side::North
        }
    );
    // Claimed indices at `len` and above, range, level, depth and capacity.
    let mut c = claims_of(&quarters, &neighbours(1, &quarters));
    c[3][0] = Equal { leaf: 4 };
    assert_eq!(
        raw(1, &quarters, &c).unwrap_err(),
        Rt0MeshRefusal::SideClaim {
            leaf: 3,
            side: Rt0Side::West
        }
    );
    assert_eq!(
        raw(0, &[(0, 1, 0)], &[[Exterior; 4]]).unwrap_err(),
        Rt0MeshRefusal::CellRange { leaf: 0 }
    );
    let deep = [(1, 0, 0), (1, 1, 0), (1, 0, 1), (2, 2, 2)];
    assert_eq!(
        raw(1, &deep, &[[Exterior; 4]; 4]).unwrap_err(),
        Rt0MeshRefusal::CellRange { leaf: 3 }
    );
    let mut root = input(12, &[(0, 0, 0)], &[[Exterior; 4]]);
    assert_eq!(
        certify_rt0_quadtree(root).unwrap_err(),
        Rt0MeshRefusal::Depth
    );
    root.len = 65;
    assert_eq!(
        certify_rt0_quadtree(root).unwrap_err(),
        Rt0MeshRefusal::OverCapacity
    );
    root.depth = 11;
    root.len = 1;
    let mesh = certify_rt0_quadtree(root).unwrap();
    assert_eq!(
        (mesh.depth(), mesh.leaves().len(), mesh.input().leaves[1]),
        (11, 1, PAD)
    );
}

// ------------------------------------------------------------------ gaps on named meshes

/// Exterior traces with gap zero on a single leaf: each slot's residual vanishes.
fn single_leaf_dual(d: u8, e: Slots) -> (Vec<i64>, Vec<Slots>) {
    (
        vec![0],
        vec![std::array::from_fn(|s| {
            SGN[s] * ((2 * e[s] + e[OPP[s]]) << (d + 1))
        })],
    )
}

#[test]
fn a_single_leaf_and_zero_energy() {
    let root = [(0, 0, 0)];
    let u = vec![[3 * S, 5, -2, 7 * S]];
    let e = [3 * S, 5, -2, 7 * S - 1];
    let w = words(u.clone(), vec![[0, 0, 0, 1]], single_leaf_dual(0, e));
    let (energy, gap) = run(0, &root, &w, NO_CAP).unwrap();
    let phi = |e: Slots| {
        (e[0] * e[0] + e[0] * e[1] + e[1] * e[1] + e[2] * e[2] + e[2] * e[3] + e[3] * e[3]) as u128
    };
    assert_eq!((energy, gap), (48 * phi(e), 0));
    assert_eq!(
        exact(0, &root, &neighbours(0, &root), &w),
        (over(energy, 0), int(0))
    );
    let rel = |f| run(0, &root, &w, Rt0GapBudget::Relative { factor: f });
    assert!(rel(256).is_ok());
    assert_eq!(rel(255), Err(Rt0GapRefusal::InsufficientRelativeEvidence));
    // Zero energy: every budget passes, even a zero factor.
    let w = words(u.clone(), u, (vec![0], vec![[0; 4]]));
    assert_eq!(
        run(0, &root, &w, Rt0GapBudget::Relative { factor: 0 }),
        Ok((0, 0))
    );
    assert_eq!(
        run(
            0,
            &root,
            &w,
            Rt0GapBudget::Excess {
                max_gap_numerator: 0
            }
        ),
        Ok((0, 0))
    );
}

#[test]
fn budgets_are_inclusive() {
    // E = (2, 0, 0, 0) on one leaf, energy 192, residuals (12, 0, 0, 0), gap 144, lower 48:
    // the relative test is an equality at factor 512.
    let root = [(0, 0, 0)];
    let w = words(vec![[2, 0, 0, 0]], zeros(1), (vec![0], vec![[-2, 4, 0, 0]]));
    assert_eq!(run(0, &root, &w, NO_CAP), Ok((192, 144)));
    let budget = |b| run(0, &root, &w, b).map(|_| ());
    assert_eq!(
        budget(Rt0GapBudget::Excess {
            max_gap_numerator: 144
        }),
        Ok(())
    );
    assert_eq!(
        budget(Rt0GapBudget::Excess {
            max_gap_numerator: 143
        }),
        Err(Rt0GapRefusal::OverExcessBudget)
    );
    assert_eq!(budget(Rt0GapBudget::Relative { factor: 512 }), Ok(()));
    assert_eq!(
        budget(Rt0GapBudget::Relative { factor: 511 }),
        Err(Rt0GapRefusal::InsufficientRelativeEvidence)
    );
}

#[test]
fn the_nineteen_sixths_star() {
    // The hat at the centre of the 19/6 star mesh: incident levels 1, 2, 3, 2 and four
    // hanging midpoints. Its curl has squared norm 19/6; against zero the zero dual's gap is
    // the whole energy.
    let cells = star();
    let nbrs = neighbours(3, &cells);
    let b = stream(3, &cells, hat2(3, &cells, (4, 4)), 1);
    let w = words(b, zeros(16), (vec![0; 16], zeros(16)));
    assert!(lean_hypotheses(&cells, &nbrs, &w));
    let (energy, gap) = run(3, &cells, &w, NO_CAP).unwrap();
    assert_eq!((over(energy, 3), energy), (frac(19, 6), gap));
    assert_eq!(exact(3, &cells, &nbrs, &w), (frac(19, 6), frac(19, 6)));
    assert_eq!(optimum(&cells, &nbrs, &w).1, int(0));
}

#[test]
fn an_odd_denominator_optimum_keeps_a_gap_above_its_excess() {
    // Target one on the west face of (1, 0, 1) of the star mesh, zero data. The strong optimum
    // has the odd factor 97; its rounded potentials and traces still bound the excess of zero.
    let cells = star();
    let nbrs = neighbours(3, &cells);
    let mut q = zeros(16);
    q[0][0] = S;
    let mut w = words(zeros(16), q, (vec![0; 16], zeros(16)));
    let (p, t, best) = near_optimal_dual(3, &cells, &nbrs, &w);
    assert_eq!(best, frac(1499, 18624));
    (w.p, w.t) = (p, t);
    let (energy, gap) = run(3, &cells, &w, NO_CAP).unwrap();
    let excess = over(energy, 3) - &best;
    assert!(over(gap, 3) >= excess && gap > 0 && excess > int(0));
    assert_eq!(exact(3, &cells, &nbrs, &w), (over(energy, 3), over(gap, 3)));
}

#[test]
fn a_seven_leaf_optimum_in_words_needs_the_full_potential_scale() {
    // u = 0 is the strong optimum for q = -E at depth two. Gap-zero duals differ only by a
    // common shift of the potentials; at half the kernel's potential scale a coarse and a fine
    // potential are 1/2 apart, at the kernel's scale one gap-zero dual is integral.
    let cells = seven();
    let nbrs = neighbours(2, &cells);
    let e = [
        [0; 4],
        [0; 4],
        [0; 4],
        [-1, 1, 0, 0],
        [-1, 1, -1, 1],
        [0, 0, -1, 1],
        [0; 4],
    ];
    let q: Vec<Slots> = e.iter().map(|x| x.map(|y| -y)).collect();
    let eq: Vec<[Q; 4]> = e.iter().map(|x| x.map(|y| int(y as i128))).collect();
    let w = words(zeros(7), q.clone(), (vec![0; 7], zeros(7)));
    assert_eq!(optimum(&cells, &nbrs, &w).0, vec![int(0); 28]);
    for extra in [1, 2] {
        let (x, null) = zero_gap_duals(extra, 2, &cells, &nbrs, &eq).unwrap();
        assert!(null.iter().all(|v| (0..7).all(|k| v[5 * k] == v[0])));
        if extra == 1 {
            assert_eq!(&x[15] - &x[0], frac(-1, 2));
        } else {
            assert!(x.iter().all(|v| v.is_integer()));
            let w = words(zeros(7), q.clone(), round_dual(&x, 7));
            let (energy, gap) = run(2, &cells, &w, NO_CAP).unwrap();
            assert_eq!(
                (exact(2, &cells, &nbrs, &w), gap),
                ((over(energy, 2), int(0)), 0)
            );
        }
    }
}

#[test]
fn extreme_words_at_depth_eleven_stay_exact() {
    // Opposite extreme words on every slot give the largest energy 288 M² 4^11 on any tiling;
    // the linear dual has gap zero and the relative product reaches 2^126.2.
    let corner: Vec<Cell> = (1..=11u8)
        .flat_map(|l| [(l, 1, 0), (l, 1, 1), (l, 0, 1)])
        .chain([(11, 0, 0)])
        .collect();
    let top = (288 * (M as u128) * (M as u128)) << 22;
    for cells in [vec![(0, 0, 0)], corner] {
        let n = cells.len();
        let w = words(
            vec![[i32::MAX as i64; 4]; n],
            vec![[i32::MIN as i64; 4]; n],
            linear_dual(11, &cells, M, M),
        );
        assert_eq!(
            run(11, &cells, &w, Rt0GapBudget::Relative { factor: u16::MAX }),
            Ok((top, 0))
        );
        assert_eq!(
            run(11, &cells, &w, Rt0GapBudget::Relative { factor: 255 }),
            Err(Rt0GapRefusal::InsufficientRelativeEvidence)
        );
    }
    assert!((top as i128).checked_mul(65_535 * 65_535).is_some());
    // At depth 12 the same leaf would overflow the relative product, so depth 12 is refused.
    // So would 64 root leaves at depth 11, which fail the area sum.
    assert!(((top << 2) as i128).checked_mul(65_535 * 65_535).is_none());
    assert_eq!(
        certify_rt0_quadtree(input(12, &[(0, 0, 0)], &[[Exterior; 4]])).unwrap_err(),
        Rt0MeshRefusal::Depth
    );
    assert!(((64 * top) as i128).checked_mul(65_535 * 65_535).is_none());
    assert_eq!(
        certify_rt0_quadtree(input(11, &[(0, 0, 0); 64], &[[Exterior; 4]; 64])).unwrap_err(),
        Rt0MeshRefusal::AreaMismatch
    );
    // Every residual at the guard 3 · 2^46 with the largest energy: gap 54 · 2^92, lower zero.
    let bound = 3i64 << 46;
    let m = (2 * M + M) << 13;
    let t = std::array::from_fn(|s| {
        if SGN[s] > 0 {
            (m - bound) / 2
        } else {
            -(m + bound) / 2
        }
    });
    let w = words(
        vec![[i32::MAX as i64; 4]],
        vec![[i32::MIN as i64; 4]],
        (vec![0], vec![t]),
    );
    assert_eq!(run(11, &[(0, 0, 0)], &w, NO_CAP), Ok((top, 54 << 92)));
    assert_eq!(
        run(
            11,
            &[(0, 0, 0)],
            &w,
            Rt0GapBudget::Relative { factor: u16::MAX }
        ),
        Err(Rt0GapRefusal::InsufficientRelativeEvidence)
    );
    // Without the guard the extreme dual words square past 2^127.
    let rho = 2 * i64::MAX as i128 - 2 * i64::MIN as i128;
    assert!(rho.checked_mul(rho).is_none());
    let w = words(
        vec![[0; 4]],
        zeros(1),
        (vec![i64::MAX], vec![[0, i64::MIN, 0, 0]]),
    );
    assert_eq!(
        run(0, &[(0, 0, 0)], &w, NO_CAP),
        Err(Rt0GapRefusal::ResidualRange { leaf: 0 })
    );
}

#[test]
fn the_residual_guard_is_inclusive_on_both_sides() {
    // On the seven-leaf mesh at depth two, coarse potentials and traces c = 3 · 2^35 give the
    // hanging residuals +R on (1,0,0) east and -R on (1,1,1) south, R = 3 · 2^36; every other
    // residual is zero. One more unit on a fine trace crosses the guard.
    let cells = seven();
    let c = 3i64 << 35;
    let base = |k: usize| if k < 3 { c } else { 0 };
    let mut w = words(
        zeros(7),
        zeros(7),
        (
            (0..7).map(base).collect(),
            (0..7).map(|k| [base(k); 4]).collect(),
        ),
    );
    w.t[0][1] = 0;
    w.t[2][2] = 0;
    let r = 3u128 << 36;
    assert_eq!(run(2, &cells, &w, NO_CAP), Ok((0, 2 * r * r)));
    let mut east = w.clone();
    east.t[3][0] = -1;
    assert_eq!(
        run(2, &cells, &east, NO_CAP),
        Err(Rt0GapRefusal::ResidualRange { leaf: 0 })
    );
    let mut south = w.clone();
    south.t[6][3] = -1;
    assert_eq!(
        run(2, &cells, &south, NO_CAP),
        Err(Rt0GapRefusal::ResidualRange { leaf: 2 })
    );
}

// ------------------------------------------------------------------ each gap check is needed

/// The oracle's energy minus gap for `w`, and the strong optimum for the data and target of
/// `data`.
fn wrong_lower(d: u8, cells: &[Cell], w: &Words, data: &Words) -> (Q, Q) {
    let nbrs = neighbours(d, cells);
    let (energy, gap) = exact(d, cells, &nbrs, w);
    (energy - gap, optimum(cells, &nbrs, data).1)
}

#[test]
fn each_gap_check_is_needed() {
    let quarters = kids((0, 0, 0)).to_vec();
    let circ = [[0, S, 0, -S], [S, 0, 0, S], [-S, 0, S, 0], [0, -S, -S, 0]];
    let nbrs = neighbours(1, &quarters);
    let claims = claims_of(&quarters, &nbrs);
    let verify = |d: u8, cells: &[Cell], r: Rt0GapRequest| {
        let claims = claims_of(cells, &neighbours(d, cells));
        verify_rt0_gap(certify_rt0_quadtree(input(d, cells, &claims)).unwrap(), r).map(|_| ())
    };
    // Net and exterior: a candidate optimal for its own data, zero data in the problem.
    let u = vec![[0, 4 * S, 0, 0], [4 * S, 0, 0, 0], [0; 4], [0; 4]];
    let mut w = words(u, circ.to_vec(), (vec![0; 4], zeros(4)));
    let (p, t, _) = near_optimal_dual(1, &quarters, &nbrs, &w);
    (w.p, w.t) = (p, t);
    let zero = words(zeros(4), circ.to_vec(), (vec![0; 4], zeros(4)));
    let (lower, best) = wrong_lower(1, &quarters, &w, &zero);
    assert!(lower > best && best == int(0));
    let mut r = request(&claims, &w, Rt0GapBudget::Relative { factor: 256 });
    assert_eq!(verify(1, &quarters, r), Ok(()));
    for problem in r.problem.iter_mut().take(4) {
        problem.net = 0;
    }
    assert_eq!(
        verify(1, &quarters, r),
        Err(Rt0GapRefusal::Inadmissible { leaf: 0 })
    );
    let flow = vec![[S, S, 0, 0]; 4];
    let w = words(flow, zeros(4), linear_dual(1, &quarters, S, 0));
    let (lower, best) = wrong_lower(
        1,
        &quarters,
        &w,
        &words(zeros(4), zeros(4), (vec![], vec![])),
    );
    assert_eq!((lower, best), (int(1), int(0)));
    let mut r = request(&claims, &w, Rt0GapBudget::Relative { factor: 256 });
    assert_eq!(verify(1, &quarters, r), Ok(()));
    for problem in r.problem.iter_mut().take(4) {
        problem.exterior = faces([0; 4]);
    }
    assert_eq!(
        verify(1, &quarters, r),
        Err(Rt0GapRefusal::Inadmissible { leaf: 0 })
    );
    // Equal-level tie: a jump on both sides of (2,1,0) against the x-flow target, x-dual.
    let uniform: Vec<Cell> = (0..4)
        .flat_map(|j| (0..4).map(move |i| (2, i, j)))
        .collect();
    let mut u = zeros(16);
    u[1][0] = -S;
    u[1][1] = -S;
    let w = words(u, vec![[S, S, 0, 0]; 16], linear_dual(2, &uniform, -S, 0));
    assert_eq!(wrong_lower(2, &uniform, &w, &w), (frac(9, 8), int(1)));
    assert_eq!(
        run(2, &uniform, &w, NO_CAP),
        Err(Rt0GapRefusal::Inadmissible { leaf: 0 })
    );
    // Hanging tie: the split of `seven` around its strong optimum, against the dual of that
    // optimum; one of the two directions overstates the optimum.
    let cells = seven();
    let nbrs7 = neighbours(3, &cells);
    let split = [
        [0; 4],
        [0; 4],
        [0; 4],
        [S, 0, 0, S],
        [0; 4],
        [0; 4],
        [-S, 0, S, 0],
    ];
    let saddle = |k: usize, s: usize| {
        let (l, i, j) = cells[k];
        let centre = |n: u16| ((2 * n as i64 + 1) << (16 - l - 1)) - S / 2;
        if s < 2 { -centre(j) } else { -centre(i) }
    };
    let target: Vec<Slots> = (0..7)
        .map(|k| std::array::from_fn(|s| split[k][s] + saddle(k, s)))
        .collect();
    let mut w = words(split.to_vec(), target, (vec![0; 7], zeros(7)));
    let (v, _) = optimum(&cells, &nbrs7, &w);
    assert!(v.iter().all(|x| (x * int(S as i128)).is_integer()));
    let v: Vec<Slots> = (0..7)
        .map(|k| {
            std::array::from_fn(|s| {
                i64::try_from(&(&v[4 * k + s] * int(S as i128)).to_integer()).unwrap()
            })
        })
        .collect();
    w.u = v.clone();
    let (p, t, _) = near_optimal_dual(3, &cells, &nbrs7, &w);
    let wrong = [1, -1].iter().any(|&c| {
        let u = (0..7)
            .map(|k| std::array::from_fn(|s| v[k][s] + c * (split[k][s] - v[k][s])))
            .collect();
        let x = Words {
            u,
            q: w.q.clone(),
            p: p.clone(),
            t: t.clone(),
        };
        let (lower, best) = wrong_lower(3, &cells, &x, &x);
        assert_eq!(
            run(3, &cells, &x, NO_CAP),
            Err(Rt0GapRefusal::Inadmissible { leaf: 0 })
        );
        lower > best
    });
    assert!(wrong);
    // Equal-level dual tie: traces of the circulation's own residual, jumping across sides.
    let t = (0..4)
        .map(|k| std::array::from_fn(|s| SGN[s] * 2 * (2 * circ[k][s] + circ[k][OPP[s]])))
        .collect();
    let w = words(circ.to_vec(), zeros(4), (vec![0; 4], t));
    let (energy, gap) = exact(1, &quarters, &nbrs, &w);
    assert_eq!((energy, gap), (frac(2, 3), int(0)));
    assert_eq!(
        run(1, &quarters, &w, NO_CAP),
        Err(Rt0GapRefusal::NoncanonicalDual { leaf: 0 })
    );
}

#[test]
fn a_weakly_tied_field_lies_below_the_strong_bound() {
    // Target the split of `seven`, candidate zero, west traces ±4 on the split leaves: energy
    // 1/12, lower 1/36, factor two passes. The split has zero mismatch and the same data but
    // is not strongly tied; every strongly tied field with those data stays above 1/36.
    let cells = seven();
    let nbrs = neighbours(2, &cells);
    let split = vec![
        [0; 4],
        [0; 4],
        [0; 4],
        [S, 0, 0, S],
        [0; 4],
        [0; 4],
        [-S, 0, S, 0],
    ];
    let mut t = zeros(7);
    (t[3][0], t[6][0]) = (4 * S, -4 * S);
    let w = words(zeros(7), split.clone(), (vec![0; 7], t));
    let (energy, gap) = run(2, &cells, &w, Rt0GapBudget::Relative { factor: 512 }).unwrap();
    assert_eq!(
        (over(energy, 2), over(energy - gap, 2)),
        (frac(1, 12), frac(1, 36))
    );
    let weak = words(split.clone(), split, (vec![0; 7], zeros(7)));
    assert!(!lean_hypotheses(&cells, &nbrs, &weak) && exact(2, &cells, &nbrs, &weak).0 == int(0));
    assert!(optimum(&cells, &nbrs, &w).1 >= frac(1, 36));
}

// ------------------------------------------------------------------ random balanced trees

fn face_mut(f: &mut Rt0Faces, s: usize) -> &mut i32 {
    match s {
        0 => &mut f.west,
        1 => &mut f.east,
        2 => &mut f.south,
        _ => &mut f.north,
    }
}

fn trace_mut(t: &mut Rt0Traces, s: usize) -> &mut i64 {
    match s {
        0 => &mut t.west,
        1 => &mut t.east,
        2 => &mut t.south,
        _ => &mut t.north,
    }
}

/// One mutation of a valid request in refusal class `class`, with the predicted refusal: the
/// first leaf whose own check reads the mutated word.
fn mutate(
    rng: &mut Rng,
    class: usize,
    n: usize,
    r: &mut Rt0GapRequest,
    claims: &[[Rt0SideClaim; 4]],
    gap: u128,
) -> Option<Rt0GapRefusal> {
    let (k, s) = (rng.below(n), rng.below(4));
    let across: Vec<usize> = match claims[k][s] {
        Exterior => vec![],
        Equal { leaf } | Coarser { leaf } => vec![leaf as usize],
        Finer { first, second } => vec![first as usize, second as usize],
    };
    let first = across.iter().fold(k, |a, &m| a.min(m)) as u16;
    let leaf = k as u16;
    Some(match (class, claims[k][s]) {
        (0, Exterior) => return None,
        (0, _) => {
            *face_mut(&mut r.problem[k].exterior, s) += 1;
            Rt0GapRefusal::NoncanonicalExterior { leaf }
        }
        (1, _) => {
            r.problem[k].net = r.problem[k].net.wrapping_add(1);
            Rt0GapRefusal::Inadmissible { leaf }
        }
        (2, Exterior) => {
            *face_mut(&mut r.problem[k].exterior, s) += 1;
            Rt0GapRefusal::Inadmissible { leaf }
        }
        (2, _) => {
            *face_mut(&mut r.candidate[k], s) += 1;
            Rt0GapRefusal::Inadmissible { leaf: first }
        }
        (3, Equal { .. }) => {
            *trace_mut(&mut r.dual[k].trace, s) += 1;
            Rt0GapRefusal::NoncanonicalDual { leaf: first }
        }
        (3, Finer { .. }) => {
            *trace_mut(&mut r.dual[k].trace, s) = 1;
            Rt0GapRefusal::NoncanonicalDual { leaf }
        }
        (4, _) => {
            r.dual[k].potential = i64::MAX / 2;
            Rt0GapRefusal::ResidualRange { leaf }
        }
        (5, _) if gap > 0 => {
            r.budget = Rt0GapBudget::Excess {
                max_gap_numerator: gap - 1,
            };
            Rt0GapRefusal::OverExcessBudget
        }
        _ => return None,
    })
}

fn rank(r: Rt0GapRefusal) -> usize {
    match r {
        Rt0GapRefusal::NoncanonicalExterior { .. } => 0,
        Rt0GapRefusal::Inadmissible { .. } => 1,
        Rt0GapRefusal::NoncanonicalDual { .. } => 2,
        Rt0GapRefusal::ResidualRange { .. } => 3,
        _ => 4,
    }
}

fn leaf_of(r: Rt0GapRefusal) -> u16 {
    match r {
        Rt0GapRefusal::NoncanonicalExterior { leaf }
        | Rt0GapRefusal::Inadmissible { leaf }
        | Rt0GapRefusal::NoncanonicalDual { leaf }
        | Rt0GapRefusal::ResidualRange { leaf } => leaf,
        _ => 0,
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(24))]

    #[test]
    fn random_balanced_trees_match_the_oracle_and_bound_the_optimum(seed in any::<u64>()) {
        let mut rng = Rng(seed | 1);
        let top = 1 + rng.below(4) as u8;
        let cells = random_tree(&mut rng, top, 13);
        let d = cells.iter().map(|c| c.0).max().unwrap() + rng.below(3) as u8;
        let nbrs = neighbours(d, &cells);
        let w = random_words(&mut rng, d, &cells, &nbrs, 8);
        let (energy, gap) = run(d, &cells, &w, NO_CAP).unwrap();
        prop_assert!(lean_hypotheses(&cells, &nbrs, &w));
        prop_assert_eq!(exact(d, &cells, &nbrs, &w), (over(energy, d), over(gap, d)));
        let (p, t, best) = near_optimal_dual(d, &cells, &nbrs, &w);
        let sharp = Words { p, t, ..w.clone() };
        for x in [&w, &sharp] {
            let (energy, gap) = run(d, &cells, x, NO_CAP).unwrap();
            prop_assert!(over(energy.saturating_sub(gap), d) <= best);
        }
        // Leaf order with claims re-indexed, and entries at `len` and above, change nothing.
        let order: Vec<usize> = { let mut o: Vec<usize> = (0..cells.len()).collect(); for k in (1..o.len()).rev() { o.swap(k, rng.below(k + 1)); } o };
        let pick = |v: &Vec<Slots>| order.iter().map(|&k| v[k]).collect::<Vec<_>>();
        let moved: Vec<Cell> = order.iter().map(|&k| cells[k]).collect();
        let x = Words { u: pick(&w.u), q: pick(&w.q), p: order.iter().map(|&k| w.p[k]).collect(), t: pick(&w.t) };
        prop_assert_eq!(run(d, &moved, &x, NO_CAP), Ok((energy, gap)));
        let claims = claims_of(&cells, &nbrs);
        let mut mesh = input(d, &cells, &claims);
        let mut r = request(&claims, &w, NO_CAP);
        for k in cells.len()..RT0_MESH_CAPACITY {
            mesh.leaves[k].cell.i = rng.next() as u16;
            r.candidate[k].east = rng.next() as i32;
            r.dual[k].potential = rng.next() as i64;
            r.problem[k].net = rng.next() as i32;
        }
        let c = verify_rt0_gap(certify_rt0_quadtree(mesh).unwrap(), r).unwrap();
        prop_assert_eq!((c.energy_numerator(), c.gap_numerator()), (energy, gap));
        // A strong optimum in words at the finest depth has a gap-zero dual in words.
        let d = cells.iter().map(|c| c.0).max().unwrap();
        let nbrs = neighbours(d, &cells);
        let e = optimum_in_words(&mut rng, &cells, &nbrs);
        let eq: Vec<[Q; 4]> = e.iter().map(|x| x.map(|y| int(y as i128))).collect();
        let (x, _) = zero_gap_duals(2, d, &cells, &nbrs, &eq).unwrap();
        prop_assert!(x.iter().all(|v| v.is_integer()));
        let q = e.iter().map(|x| x.map(|y| -y)).collect();
        let w = words(zeros(cells.len()), q, round_dual(&x, cells.len()));
        prop_assert_eq!(run(d, &cells, &w, NO_CAP).map(|(_, gap)| gap), Ok(0));
    }

    #[test]
    fn single_and_paired_mutations_meet_the_predicted_refusal(seed in any::<u64>()) {
        let mut rng = Rng(seed | 1);
        let top = 1 + rng.below(4) as u8;
        let cells = random_tree(&mut rng, top, 40);
        let d = cells.iter().map(|c| c.0).max().unwrap() + rng.below(2) as u8;
        let nbrs = neighbours(d, &cells);
        let claims = claims_of(&cells, &nbrs);
        let w = random_words(&mut rng, d, &cells, &nbrs, 1 << 20);
        let base = request(&claims, &w, NO_CAP);
        let mesh = certify_rt0_quadtree(input(d, &cells, &claims)).unwrap();
        let gap = verify_rt0_gap(mesh, base).unwrap().gap_numerator();
        for _ in 0..8 {
            // Classes differ in the pair, so no mutation undoes the other.
            let (ca, cb) = (rng.below(6), rng.below(5));
            let cb = if cb >= ca { cb + 1 } else { cb };
            let mut r = base;
            let Some(a) = mutate(&mut rng, ca, cells.len(), &mut r, &claims, gap) else { continue };
            prop_assert_eq!(verify_rt0_gap(mesh, r).unwrap_err(), a);
            let Some(b) = mutate(&mut rng, cb, cells.len(), &mut r, &claims, gap) else { continue };
            let want = if (rank(a), leaf_of(a)) <= (rank(b), leaf_of(b)) { a } else { b };
            prop_assert_eq!(verify_rt0_gap(mesh, r).unwrap_err(), want);
        }
    }
}
