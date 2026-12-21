//! Full velocity comparison for both launches. The weight is ε+c
//! with constant ε everywhere. Only c has finite support. Heat and all
//! linear transfers act on the entire weight, including the mean.

use super::{CELLS, Candidate, FINE, Field, R, SCALE, Wave, ceil, magnitude, sq};

const MAX_RADIUS: i64 = 12;
const WIDTH: i64 = 2 * MAX_RADIUS + 1;
const D: i64 = 1_000_000_000;
const EPS: i64 = 6 * D / 1000;
const CAP: i64 = 1_039_092_889;
const SQUARED: i64 = 204_494_497_502;
struct Limits {
    radius: i64,
    floor: i64,
    cap: i64,
    squared: i64,
    vorticity: i64,
    padding_divisor: i64,
}

const CHALLENGER: Limits = Limits {
    radius: 10,
    floor: EPS,
    cap: CAP,
    squared: SQUARED,
    vorticity: 11,
    padding_divisor: 250,
};
// Use less padding in the eight-pair proposal. Both centers must pass
// the same endpoint checks, cap and nonlinear budget.
const EIGHT: Limits = Limits {
    padding_divisor: 400,
    ..CHALLENGER
};
const SHIFTED: Limits = Limits {
    radius: 12,
    floor: 4 * D / 1000,
    cap: 105 * D / 100,
    squared: 162 * 162 * D / 100,
    vorticity: 13,
    padding_divisor: 250,
};
type Weights = [i64; (WIDTH * WIDTH) as usize];

fn waves(radius: i64) -> impl Iterator<Item = Wave> {
    (-radius..=radius)
        .flat_map(move |j| (-radius..=radius).map(move |l| Wave(j, l)))
        .filter(move |k| k.rate() <= radius * radius)
}

fn index(k: Wave) -> usize {
    if k.rate() <= MAX_RADIUS * MAX_RADIUS {
        ((k.0 + MAX_RADIUS) * WIDTH + k.1 + MAX_RADIUS) as usize
    } else {
        // The unused corner retains the constant exterior weight.
        0
    }
}

// Use reciprocal factors σ(m)/σ(n) and σ(n)/σ(m) in Young's inequality.
fn sigma(m: i64) -> i128 {
    if m == 0 {
        9
    } else {
        20 + 10 * i128::from((m - 1).min(4))
    }
}

struct Edge {
    neighbor: usize,
    a: i64,
    b: i64,
    coefficient: i64,
}

impl Edge {
    fn new(k: Wave, q: Wave, omega: i64) -> Self {
        let p = Wave(k.0 + q.0, k.1 + q.1);
        let (m, n, l) = (k.rate(), p.rate(), q.rate());
        let numerator = i128::from(omega) * sigma(m);
        let denominator = i128::from(SCALE) * sigma(n);
        let (a, b, coefficient) = if m == 0 || n == 0 {
            // Transport of the base by the mean uses the nonzero weight.
            (
                i64::from(n == 0),
                i64::from(m == 0),
                ceil(numerator * i128::from(D), denominator),
            )
        } else {
            let det = (k.0 * q.1 - k.1 * q.0).abs();
            let root = (sq(D) * i128::from(m * n)).isqrt();
            let mult = ceil(
                numerator * i128::from(det) * sq(D),
                denominator * i128::from(l) * root,
            );
            (n - l, l - m, mult)
        };
        Self {
            neighbor: index(p),
            a,
            b,
            coefficient,
        }
    }

    fn charge(&self, x: i64, w: &Weights) -> i128 {
        let factor = (self.a * x + self.b * w[self.neighbor]).abs();
        i128::from(self.coefficient) * i128::from(factor)
    }
}

struct Row {
    i: usize,
    m: i64,
    edges: Vec<Edge>,
}

impl Row {
    fn rate(&self, w: &Weights) -> i64 {
        let x = w[self.i];
        let incident = self.edges.iter().map(|e| e.charge(x, w)).sum();
        D + ceil(incident, i128::from(D)) - 2 * self.m * x
    }
}

impl Limits {
    fn slab(&self, field: &Field, right: &Weights) -> Weights {
        let mut shifts = Vec::new();
        for &q in &field.modes {
            let omega = q.rate() * magnitude(&field.rows[q.index()]);
            if omega > 0 {
                shifts.extend([(q, omega), (q.neg(), omega)]);
            }
        }
        assert!(shifts.iter().map(|&(_, omega)| omega).sum::<i64>() <= self.vorticity * SCALE);
        let rows: Vec<_> = waves(self.radius)
            .map(|k| {
                let row = Row {
                    i: index(k),
                    m: k.rate(),
                    edges: shifts.iter().map(|&(q, v)| Edge::new(k, q, v)).collect(),
                };
                let rate = row.rate(right);
                (row, rate)
            })
            .collect();
        let left = self.solve_rows(&rows, right);

        // If both ends are exterior the Schur factor is one. With j=k·p,
        // d=k×p, d²(n−m)²+(2mn−(m+n)j)²=mn l². The edge thus costs
        // at most ε|ω_q|. Charge them by the full vorticity cap, then
        // check every edge back into the disk at both slab endpoints.
        // Beyond the sum of the radii there are no inward edges.
        for k in waves(self.radius + R).filter(|k| k.rate() > self.radius * self.radius) {
            assert!(self.exterior(k, &shifts, &left, right), "{k:?}");
        }
        left
    }

    fn solve_rows(&self, rows: &[(Row, i64)], right: &Weights) -> Weights {
        let mut left = *right;
        // One common slope must cover both endpoints. The absolute values
        // are convex on the slab. The extra padding only helps propose a slope.
        for _ in 0..128 {
            let mut next = left;
            for (row, rate) in rows {
                let rise = ceil(
                    i128::from((*rate).max(row.rate(&left)).max(0)) * i128::from(FINE.time[1]),
                    i128::from(SCALE * CELLS),
                );
                if left[row.i] < right[row.i] + rise {
                    next[row.i] = right[row.i] + rise + rise / self.padding_divisor + 1;
                }
            }
            if left == next {
                return left;
            }
            assert!(next.iter().all(|&x| x <= self.cap));
            left = next;
        }
        panic!("weight proposal did not settle");
    }

    fn exterior(&self, k: Wave, shifts: &[(Wave, i64)], left: &Weights, right: &Weights) -> bool {
        let mut endpoints = [0_i128; 2];
        for &(q, v) in shifts {
            if Wave(k.0 + q.0, k.1 + q.1).rate() <= self.radius * self.radius {
                let edge = Edge::new(k, q, v);
                endpoints[0] += edge.charge(self.floor, left);
                endpoints[1] += edge.charge(self.floor, right);
            }
        }
        let inward = ceil(endpoints[0].max(endpoints[1]), i128::from(D));
        D + self.vorticity * self.floor + inward <= 2 * k.rate() * self.floor
    }

    fn verify(&self, b: &[Field]) {
        assert_eq!(b.len(), CELLS as usize);
        assert!((2..=MAX_RADIUS).contains(&self.radius));
        // Beyond the explicit rows even the closest neighbor is exterior.
        assert!(D + self.vorticity * self.floor <= 2 * (self.radius + R).pow(2) * self.floor);
        let mut w = [self.floor; (WIDTH * WIDTH) as usize];
        for field in b.iter().rev() {
            w = self.slab(field, &w);
        }
        // For the correction, the projected stress coefficient is bounded
        // by P since the two directions in its product are orthogonal.
        // Count both signs. Each c²/(ε+c) is largest at launch.
        let budget: i64 = waves(self.radius)
            .map(|k| {
                let x = w[index(k)];
                ceil(2 * i128::from(k.rate()) * sq(x - self.floor), i128::from(x))
            })
            .sum();
        assert!(budget <= self.squared, "squared nonlinear budget {budget}");
    }
}

pub(super) fn verify(candidate: Candidate, b: &[Field]) {
    match candidate {
        Candidate::Eight => EIGHT,
        Candidate::Challenger => CHALLENGER,
    }
    .verify(b)
}

pub(super) fn shifted(b: &[Field]) {
    SHIFTED.verify(b)
}

pub(super) fn compare_export<'a>(lines: &mut impl Iterator<Item = &'a str>) {
    let expected = format!("challenger.weights {D} {EPS} {CAP} {SQUARED}");
    assert_eq!(lines.next(), Some(expected.as_str()));
    let expected = format!(
        "challenger.block.weights {D} {} {} {}",
        SHIFTED.floor, SHIFTED.cap, SHIFTED.squared
    );
    assert_eq!(lines.next(), Some(expected.as_str()));
}

#[test]
fn an_exterior_row_can_fail_only_at_the_left_endpoint() {
    let k = Wave(10, 1);
    let shifts = [(Wave(-1, 0), SCALE), (Wave(1, 0), SCALE)];
    let right = [EPS; (WIDTH * WIDTH) as usize];
    assert!(CHALLENGER.exterior(k, &shifts, &right, &right));
    let mut left = right;
    left[index(Wave(9, 1))] = D;
    assert!(!CHALLENGER.exterior(k, &shifts, &left, &right));
}

#[test]
fn drift_and_its_neighbor_pay_reciprocal_prices() {
    let zero = Wave(0, 0);
    let q = Wave(1, 0);
    let mut w = [EPS; (WIDTH * WIDTH) as usize];
    w[index(q)] = D;
    // The weight of the mean drops out from each transfer.
    let from_mean = Edge::new(zero, q, SCALE);
    let to_mean = Edge::new(q, q.neg(), SCALE);
    for mean in [EPS, CAP] {
        w[index(zero)] = mean;
        assert_eq!(from_mean.charge(mean, &w) * 20, 9 * sq(D));
        assert_eq!(
            to_mean.charge(D, &w),
            i128::from(ceil(20 * i128::from(D), 9)) * i128::from(D)
        );
    }
}

#[test]
fn irrational_transfer_needs_both_outward_roundings() {
    // m = r = 1, n = 2. The Schur ratio is 2/3, so three units of
    // vorticity give √2. Rounding the root up or the quotient down
    // loses one tick for this edge.
    let edge = Edge::new(Wave(1, 0), Wave(0, 1), 3 * SCALE);
    let charge = edge.charge(D, &[D; (WIDTH * WIDTH) as usize]);
    let exact_square = 2 * sq(D).pow(2);
    assert!(charge.pow(2) >= exact_square);
    assert!((charge - i128::from(D)).pow(2) < exact_square);
}

proptest::proptest! {
    #[test]
    fn nonmean_charge_dominates_the_exact_transfer(
        (j,l) in (-3_i64..=3,-3_i64..=3),
        (a,b) in (-3_i64..=3,-3_i64..=3),
        intensity in 1_i64..=10,
        x in 1_i64..=10,
        y in 1_i64..=10,
    ) {
        let det = j*b-l*a;
        proptest::prop_assume!(det != 0);
        let (k,q,p) = (Wave(j,l),Wave(a,b),Wave(j+a,l+b));
        let (m,n,r) = (k.rate(),p.rate(),q.rate());
        let step = D/10;
        let mut w = [EPS; (WIDTH * WIDTH) as usize];
        w[index(p)] = y*step;
        let edge = Edge::new(k,q,intensity*SCALE/2);
        // Clear the half-unit vorticity, the weight grid and the
        // reciprocal Schur factors before squaring away √(mn).
        let charged = edge.charge(x*step,&w) / i128::from(step);
        let lhs = charged * i128::from(2*r) * sigma(n);
        let signed = det*((n-r)*x-(m-r)*y);
        let rhs = i128::from(intensity*signed)*i128::from(D)*sigma(m);
        proptest::prop_assert!(lhs >= 0 && lhs.pow(2)*i128::from(m*n) >= rhs.pow(2));
    }
}
