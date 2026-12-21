//! Enclose the phase-free triangle price over the whole stirring ball.
//! Time is normalized separately on each slab. The state polynomial
//! has exact integer coefficients. Only its full residual needs bounds.

use super::{FINE, I, Margin, SCALE, margin};
use navier_arith::hom_poly::HomStatus;
use std::collections::BTreeMap;

const STEPS: usize = 32;
const N: usize = 10;
const ROWS: usize = 2 * N + 1;
const DEGREE: usize = 10;
type Mode = [i64; 2];
type Field = [Mode; ROWS];
type Point = [i64; 3];
const BETA: I = I::point(19_200_000_000_000);

fn int(n: usize) -> I {
    I::integer(n.try_into().unwrap())
}

fn magnitude(x: I) -> i64 {
    x.upper().max((I::ZERO - x).upper())
}

fn root(x: i128) -> i64 {
    let lo = x.isqrt();
    (lo + i128::from(lo * lo < x)).try_into().unwrap()
}

fn square([r, i]: Mode) -> i128 {
    i128::from(r).pow(2) + i128::from(i).pow(2)
}

fn norm(z: Mode) -> I {
    I::point(root(square(z)))
}

struct Slab {
    h: I,
    decay: [I; 2],
    // h exp(j(t-T)) (jh)^k / k! at the left node, j = 1,4.
    waves: [[I; 2]; DEGREE + 1],
}

impl Slab {
    fn new(index: usize) -> Self {
        let [lo, hi] = FINE.time.map(|t| I::point(t.try_into().unwrap()));
        let h = lo.hull(hi) / int(STEPS);
        assert!((int(4) * h).upper() <= SCALE / 2);
        let heat = (h * int(STEPS - index)).decay();
        let mut term = [h * heat, h * heat.square().square()];
        let waves = std::array::from_fn(|k| {
            let result = term;
            term = [term[0] * h / int(k + 1), term[1] * int(4) * h / int(k + 1)];
            result
        });
        Self {
            h,
            waves,
            decay: [index, index + 1].map(|j| (h * int(j)).decay()),
        }
    }

    // Bound the deviation of the mean from its chord by summing
    // |q_k| (x-x^k). The chord of exp(-t) is an upper bound.
    fn integral(&self, p: &[Field; DEGREE + 1], end: Mode) -> I {
        let [l, r] = self.decay;
        let mut fee = I::ZERO;
        for (k, row) in p.iter().enumerate().skip(2) {
            fee = fee + norm(row[N]) * (I::ONE / int(2) - I::ONE / int(k + 1));
        }
        self.h
            * ((norm(p[0][N]) * (int(2) * l + r) + norm(end) * (l + int(2) * r)) / int(6) + l * fee)
    }
}

// The induced l1 error on real and imaginary parts dominates l2.
// The two signed shifts of each wave both pay coefficient uncertainty.
struct Generator {
    heat: i64,
    shifts: [Point; DEGREE + 1],
    uncertainty: i64,
    tail: [i64; DEGREE + 1],
}

impl Generator {
    fn new(slab: &Slab, velocity: Point) -> Self {
        let mut uncertainty = 0;
        let mut center = |v: I, weight| {
            let mid = v.midpoint();
            uncertainty += weight * magnitude(v - mid);
            mid.upper()
        };
        let heat = center(slab.h, (N * N) as i64);
        let [a, b, c] = velocity.map(I::point);
        let mut tail = [0; DEGREE + 1];
        let shifts = std::array::from_fn(|k| {
            let [u, v] = slab.waves[k];
            let factors = [a * u, b * v, c * v];
            // Consecutive Taylor terms have ratio <= 1/2.
            tail[k] = 4 * factors.map(magnitude).iter().sum::<i64>();
            factors.map(|x| center(x, 2))
        });
        Self {
            heat,
            shifts,
            uncertainty,
            tail,
        }
    }

    // In units of SCALE². Only products of exact integers enter.
    fn coefficient(&self, p: &[Field], j: usize) -> [i128; 2] {
        let rate = -i128::from(self.heat) * (j.abs_diff(N) as i128).pow(2);
        let mut rhs = p.last().unwrap()[j].map(|x| rate * i128::from(x));
        for (row, factors) in p.iter().rev().zip(&self.shifts) {
            let [a, b, c] = factors.map(i128::from);
            let at = |offset| {
                row.get(j.wrapping_add_signed(offset))
                    .copied()
                    .unwrap_or_default()
                    .map(i128::from)
            };
            let [x, y] = at(-1);
            let [u, v] = at(1);
            let [l, m] = at(-2);
            let [r, s] = at(2);
            rhs[0] += a * (y + v) + b * (l - r) - c * (m + s);
            rhs[1] += -a * (x + u) + b * (m - s) + c * (l + r);
        }
        rhs
    }

    fn trial(&self, start: Field) -> [Field; DEGREE + 1] {
        let mut p = [[[0; 2]; ROWS]; DEGREE + 1];
        p[0] = start;
        for k in 1..=DEGREE {
            let divisor = (k as i128) * i128::from(SCALE);
            p[k] = std::array::from_fn(|j| {
                self.coefficient(&p[..k], j)
                    .map(|value| (value / divisor).try_into().unwrap())
            });
        }
        p
    }

    fn defect(&self, p: &[Field; DEGREE + 1]) -> I {
        // For each solved degree, truncating the quotient costs < k ticks
        // per component in the derivative. Charge the unsolved degrees
        // and outgoing jumps separately, including both exterior rows.
        let rounding = (ROWS * DEGREE * (DEGREE + 1)) as i64;
        let mut fee = i128::from(rounding) * i128::from(SCALE);
        for (k, row) in p.iter().enumerate() {
            for (j, z) in row.iter().enumerate() {
                let mut cost = self.uncertainty + self.tail[DEGREE - k];
                if k == DEGREE {
                    cost += self.heat * (j.abs_diff(N) as i64).pow(2);
                }
                if j.abs_diff(N) >= N - 1 {
                    cost += self.tail[0];
                }
                fee += i128::from(cost) * i128::from(z[0].abs() + z[1].abs());
            }
        }
        I::point(
            ((fee + i128::from(SCALE) - 1) / i128::from(SCALE))
                .try_into()
                .unwrap(),
        )
    }
}

fn vertex(slabs: &[Slab; STEPS], point: Point) -> i64 {
    let mut state = [[0; 2]; ROWS];
    state[N + 1][0] = SCALE;
    let mut error = I::ZERO;
    let mut integral = I::ZERO;
    for slab in slabs {
        let generator = Generator::new(slab, point);
        let p = generator.trial(state);
        for row in &p[1..] {
            for (z, [x, y]) in state.iter_mut().zip(row) {
                z[0] += x;
                z[1] += y;
            }
        }
        error = error + generator.defect(&p);
        integral = integral + slab.integral(&p, state[N]);
    }
    let q = slabs[STEPS - 1].decay[1];
    let size = I::point(root(state.into_iter().map(square).sum()));
    let passive = (q * (size + error)).square() / (int(4) * BETA);
    let signal = int(6) * (q * norm(state[N]) + integral + error);
    let [a, b, c] = point.map(I::point);
    (signal + passive - BETA * (a.square() + b.square() + c.square())).upper()
}

struct Cover {
    slabs: [Slab; STEPS],
    prices: BTreeMap<Point, i64>,
    leaves: usize,
}

// Twice differentiating the contractive detector costs A² along
// one coordinate. A <= .955 for a, .463 for b and c. Interpolate
// one axis at a time, paying the quadratic spend exactly once.
fn interpolation([x, y, z]: Point) -> I {
    let [x, y, z] = [x, y, z].map(I::point);
    I::point(326_000_000_000_000) * x.square()
        + I::point(92_000_000_000_000) * (y.square() + z.square())
}

impl Cover {
    fn new() -> Self {
        Self {
            slabs: std::array::from_fn(Slab::new),
            prices: BTreeMap::new(),
            leaves: 0,
        }
    }

    fn bound(&mut self, center: Point, half: Point, limit: i64) -> i64 {
        let nearest: Point = std::array::from_fn(|i| (center[i].abs() - half[i]).max(0));
        if nearest
            .into_iter()
            .map(|v| i128::from(v).pow(2))
            .sum::<i128>()
            >= 25 * i128::from(SCALE).pow(2)
        {
            return 0;
        }
        let corners = |width: Point| {
            std::array::from_fn::<_, 8, _>(|mask| {
                std::array::from_fn(|i| {
                    center[i]
                        + if mask & (1 << i) == 0 {
                            -width[i]
                        } else {
                            width[i]
                        }
                })
            })
        };
        let fee = interpolation(half).upper();
        if fee < limit {
            let mut upper = 0;
            for p in corners(half) {
                let value = *self
                    .prices
                    .entry(p)
                    .or_insert_with(|| vertex(&self.slabs, p));
                upper = upper.max(value + fee);
                if upper >= limit {
                    break;
                }
            }
            if upper < limit {
                self.leaves += 1;
                return upper;
            }
        }
        assert!(
            half.iter().all(|h| *h > SCALE / 1000 && h % 2 == 0),
            "unresolved box {center:?} {half:?}"
        );
        let child = half.map(|v| v / 2);
        corners(child)
            .map(|p| self.bound(p, child, limit))
            .into_iter()
            .max()
            .unwrap()
    }
}

fn pilot() -> Margin {
    let mut cover = Cover::new();
    let upper = cover.bound(
        [1700, -550, 175].map(|x| x * SCALE / 1000),
        [200, 250, 175].map(|x| x * SCALE / 1000),
        165 * SCALE / 100,
    );
    assert_eq!((cover.leaves, cover.prices.len()), (64, 125));
    margin(upper, 165)
}

fn global() -> Margin {
    // Reflection of a or c preserves every modulus. Split a at 2.5.
    let mut cover = Cover::new();
    let unit = 5 * SCALE / 2;
    let upper = [unit / 2, 3 * unit / 2]
        .map(|a| cover.bound([a, 0, unit], [unit / 2, 2 * unit, unit], 163 * SCALE / 100))
        .into_iter()
        .max()
        .unwrap();
    eprintln!(
        "{} leaves, {} vertices, {upper}",
        cover.leaves,
        cover.prices.len()
    );
    margin(upper, 163)
}

pub(in super::super) fn margins() -> [Margin; 2] {
    [pilot(), global()]
}

#[test]
fn phase_free_cover() {
    let rows = margins();
    assert_eq!(
        rows.map(|m| m.num),
        [164_256_950_115_415, 162_997_014_469_849]
    );
    for row in rows {
        assert_eq!(row.check(), HomStatus::Ok);
        assert_ne!(
            Margin {
                units: row.num,
                scale: row.den,
                ..row
            }
            .check(),
            HomStatus::Ok
        );
    }
}

#[test]
fn phase_free_controls() {
    let slabs = Cover::new().slabs;
    let at_rest = vertex(&slabs, [0; 3]);
    let q = slabs[STEPS - 1].decay[1];
    let exact = q.square().square() / (int(4) * BETA);
    assert!((exact.upper()..=exact.upper() + SCALE / 1_000_000).contains(&at_rest));

    // Independent point enclosure of the lower side of the priced maximum.
    let candidate = vertex(&slabs, [170_596_144_000_000, -54_270_866_000_000, 0]);
    assert!((162_908_016_002_070..163 * SCALE / 100).contains(&candidate));
    let [a, b, c] = [175, -49, 67].map(|n| n * SCALE / 100);
    let price = vertex(&slabs, [a, b, c]);
    assert_eq!(price, vertex(&slabs, [-a, b, c]));
    assert_eq!(price, vertex(&slabs, [a, b, -c]));
}
