//! Backward comparison in the full signed velocity lattice, including drift.
//! Weight at k is ε + 1/m + c_k with m=|k|². Omit 1/m at zero.
//! Only c is truncated. The linear bound checks every incident transfer
//! touching its support and uses an analytic exterior estimate.
use super::{CELLS, FINE, Field, R, SCALE, Wave, ceil, magnitude, sq};

const K: i64 = 9;
const D: i64 = 1_000_000_000;
const GAMMA: i64 = 15 * D / 10;
const WIDTH: i64 = 2 * K + 1;
const LEN: usize = (WIDTH * WIDTH) as usize;
type Weight = [i64; LEN];

fn idx(k: Wave) -> usize {
    if k.rate() <= K * K {
        ((k.0 + K) * WIDTH + k.1 + K) as usize
    } else {
        // Unused corner always holds zero.
        0
    }
}

struct Edge {
    neighbor: usize,
    a: i64,
    b: i64,
    offset: i64,
    error: i64,
    coeff: i64,
}

impl Edge {
    fn new(k: Wave, q: Wave, omega: i64) -> Self {
        let p = Wave(k.0 + q.0, k.1 + q.1);
        let (m, n, r) = (k.rate(), p.rate(), q.rate());
        let (a, b, coeff) = if m == 0 || n == 0 {
            (
                i64::from(n == 0),
                i64::from(m == 0),
                ceil(i128::from(omega) * i128::from(D), i128::from(SCALE)),
            )
        } else {
            // Symmetrized vorticity transfer between energy amplitudes.
            let det = (k.0 * q.1 - k.1 * q.0).abs();
            let root = (sq(D) * i128::from(m * n)).isqrt();
            let mult = ceil(
                i128::from(det) * i128::from(omega) * sq(D),
                i128::from(SCALE * r) * root,
            );
            (n - r, r - m, mult)
        };
        // Use the reciprocal Schur factors 10/17 and 17/10 at the
        // mean and its neighbors. All other edges use unit factors.
        let scale = |z: i64| if z == 0 { 10 } else { 17 };
        let coeff = ceil(i128::from(coeff) * scale(m), scale(n));
        let offset = a * (D / m.max(1)) + b * (D / n.max(1));
        Self {
            neighbor: idx(p),
            a,
            b,
            offset,
            error: a.abs() + b.abs(),
            coeff,
        }
    }
}

struct Row {
    i: usize,
    m: i64,
    edges: Vec<Edge>,
}

impl Row {
    fn rate(&self, c: &Weight) -> i64 {
        let x = c[self.i];
        let linear: i128 = self
            .edges
            .iter()
            .map(|e| {
                let factor = (e.offset + e.a * x + e.b * c[e.neighbor]).abs() + e.error;
                i128::from(e.coeff) * i128::from(factor)
            })
            .sum();
        GAMMA + ceil(linear, i128::from(D)) - 2 * (D * i64::from(self.m > 0) + self.m * x)
    }
}

fn waves(cut: i64) -> impl Iterator<Item = Wave> {
    (-cut..=cut)
        .flat_map(move |j| (-cut..=cut).map(move |l| Wave(j, l)))
        .filter(move |k| k.rate() <= cut * cut)
}

fn slab(field: &Field, right: &Weight) -> Weight {
    let mut base = Vec::new();
    for &q in &field.modes {
        let omega = q.rate() * magnitude(&field.rows[q.index()]);
        if omega > 0 {
            base.extend([(q, omega), (q.neg(), omega)]);
        }
    }
    // At |k|>K+R each multiplier is at most (1/m+1/n)|ω_q|.
    let total: i64 = base.iter().map(|&(_, w)| w).sum();
    assert!(total <= 11 * SCALE);
    assert!(
        2 * i128::from(total) * i128::from(D)
            <= i128::from((2 * D - GAMMA) * K * K) * i128::from(SCALE)
    );
    let make = |k: Wave| Row {
        i: idx(k),
        m: k.rate(),
        edges: base.iter().map(|&(q, w)| Edge::new(k, q, w)).collect(),
    };
    let rows: Vec<_> = waves(K)
        .map(|k| {
            let row = make(k);
            let rate = row.rate(right);
            (row, rate)
        })
        .collect();
    let mut left = *right;
    // Convexity in the weights reduces a whole affine slab to both endpoints.
    // The extra 0.5% is proposal slack only. Exit requires every comparison.
    loop {
        let mut next = left;
        for (row, r0) in &rows {
            let rate = (*r0).max(row.rate(&left));
            if rate > 0 {
                let rise = ceil(
                    i128::from(rate) * i128::from(FINE.time[1]),
                    i128::from(SCALE * CELLS),
                );
                if left[row.i] < right[row.i] + rise {
                    next[row.i] = right[row.i] + rise + rise / 200 + 1;
                }
            }
        }
        if next == left {
            break;
        }
        assert!(next.iter().all(|&x| x <= 5 * D));
        left = next;
    }
    for k in waves(K + R).filter(|k| k.rate() > K * K) {
        let row = make(k);
        assert!(
            row.rate(&left).max(row.rate(right)) <= 0,
            "increase K at {k:?}"
        );
    }
    left
}

pub(super) fn verify(b: &[Field]) {
    assert_eq!(b.len(), CELLS as usize);
    let mut c = [0; LEN];
    for field in b.iter().rev() {
        c = slab(field, &c);
    }
    let high = waves(K)
        .map(|k| {
            c[idx(k)]
                + if k.rate() > 0 {
                    (D + k.rate() - 1) / k.rate()
                } else {
                    0
                }
        })
        .max()
        .unwrap();
    // Every c_k is nonincreasing in time. So is x²/(1+x) for x=m c_k.
    // Include both signs in the Cauchy cost, even for real fields.
    assert!(waves(K).filter(|k| k.rate() > 64).all(|k| c[idx(k)] == 0));
    assert!(high <= 2786 * D / 1000);
    let sharp: i64 = waves(K)
        .map(|k| {
            let x = c[idx(k)] * k.rate();
            ceil(sq(x), i128::from(x + D))
        })
        .sum();
    assert!(2 * sharp <= 5329 * D / 100);
}

// Unit stream amplitudes on the listed waves and their conjugates.
// Only opposite signs of the carriers contribute to the low outputs.
// Using the two ordered cross products avoids a finite evolution cut.
#[test]
fn high_pairs_and_a_packet_feed_low_waves() {
    use super::{Product, product};

    let low = |waves: &[Wave]| {
        let plus = vec![waves.iter().map(|&k| (k, 1)).collect()];
        let minus = vec![waves.iter().map(|&k| (k.neg(), 1)).collect()];
        let mut out = vec![0; super::LEN];
        product(&mut out, Product::Vorticity, &plus, &minus, 0);
        product(&mut out, Product::Vorticity, &minus, &plus, 0);
        (out[Wave(1, 0).index()], out[Wave(1, 2).index()])
    };
    // Both above N=18, then straddling the circular cut.
    assert_eq!(low(&[Wave(19, 1), Wave(18, 1)]), (-37, 0));
    assert_eq!(low(&[Wave(18, 1), Wave(17, 1)]), (-35, 0));
    let packet: Vec<_> = (19..=23)
        .flat_map(|j| (1..=5).map(move |l| Wave(j, l)))
        .collect();
    let spend: i64 = packet.iter().map(|k| k.rate()).sum();
    assert_eq!(spend, 11_350);
    assert_eq!(low(&packet), (-2520, 25_300));
}
