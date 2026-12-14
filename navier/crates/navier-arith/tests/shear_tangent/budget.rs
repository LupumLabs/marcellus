//! Uniform finite jet bounds on 0 ≤ r ≤ t ≤ 1. The Fourier formulas and
//! the heat estimate are analytical inputs to this rational regression.
//! This does not certify a weak solution or bound a Galerkin truncation.

use super::{Flow, Q, Vector, Wave, X, dot, ratio};
use std::collections::BTreeMap;

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
enum Axis {
    Streak,
    Roll,
}
use Axis::{Roll, Streak};

impl Axis {
    fn direction(self, k: Wave) -> Vector {
        match self {
            Streak => X,
            Roll => k.transverse(),
        }
    }

    fn weight(self, k: Wave) -> i32 {
        let v = self.direction(k);
        dot(v, v)
    }
}

// Nonnegative bounds for scalar coefficients in the orthogonal X,T basis.
// T changes sign at the opposite wave, so rebuild it at each signed label.
type Bounds = BTreeMap<(Wave, Axis), Q>;

fn pairs(entries: impl IntoIterator<Item = (Wave, Axis, Q)>) -> Bounds {
    let mut result = Bounds::new();
    for (k, axis, value) in entries {
        for sign in [-1, 1] {
            result.insert((Wave(sign * k.0, sign * k.1), axis), value.clone());
        }
    }
    result
}

fn linear_bounds() -> (Bounds, Bounds) {
    // x = exp(-t) ∈ [1/3,1], a = sqrt(G). On [1/3,3/4], 6x(1-x)
    // is at least the smaller endpoint value. Above 3/4, u = 1-x gives
    // a² ≥ x⁴ + 36x²u² ≥ 1 - 4u + (81/4)u² ≥ 1 - 16/81.
    let a_min = ratio(4, 5);
    assert!(ratio(4, 3).min(ratio(9, 8)) >= a_min);
    assert!(ratio(1, 1) - ratio(16, 81) >= &a_min * &a_min);

    // For each elapsed-time decay y, y-y² ≤ 1/4 and
    // y²-y⁵ ≤ 2y²(1-y²) ≤ 1/2. Thus a² ≤ 1 + (3/2)² + (4/5)(1/2)².
    let roll = ratio(6, 4);
    let upper = ratio(2, 5) * ratio(1, 2);
    assert!(ratio(1, 1) + &roll * &roll + ratio(5, 1) * &upper * &upper <= ratio(4, 1));
    let p = pairs([
        (Wave(1, 1), Streak, ratio(1, 1)),
        (Wave(1, 0), Roll, roll.clone()),
        (Wave(1, 2), Roll, upper),
    ]);

    // The two leading normalized inputs have modulus ≤ 1. For x < 1
    // the third is (2/5)(x²-x⁵)/a ≤ x(1+x+x²)/15. At x=1 it vanishes.
    let c = ratio(3, 15);
    let f = pairs([
        (Wave(1, 0), Roll, ratio(1, 1)),
        (Wave(1, 2), Roll, c.clone()),
        (Wave(1, -1), Streak, roll.clone()),
        // The upper roll contributes at most 2c(y²-y⁵) ≤ c.
        (Wave(1, 1), Streak, ratio(1, 1) + roll + &c),
        (Wave(1, 3), Streak, c * ratio(6, 5) * ratio(1, 4)),
    ]);
    (f, p)
}

fn source(flow: Flow, left: &Bounds, right: &Bounds) -> Bounds {
    let mut out = Bounds::new();
    for (&(i, a), x) in left {
        for (&(j, b), y) in right {
            let k = i.plus(j);
            if k.rate() == 0 {
                continue;
            }
            let (v, w, p) = (a.direction(i), b.direction(j), j.vector());
            for axis in [Streak, Roll] {
                let u = axis.direction(k);
                let mut projection = dot(v, p) * dot(w, u);
                if matches!(flow, Flow::Adjoint) {
                    // Both terms multiply the same pair of coefficients.
                    // Add the transpose with its sign before taking modulus.
                    projection += dot(v, w) * dot(p, u);
                }
                if projection != 0 {
                    *out.entry((k, axis)).or_default() +=
                        x * y * ratio(projection.abs(), axis.weight(k));
                }
            }
        }
    }
    out
}

fn solve(flow: Flow, mut seed: Bounds, forcing: Bounds) -> Bounds {
    // The heat kernel integrates to at most 1/μ in either time direction.
    for ((k, axis), value) in forcing {
        *seed.entry((k, axis)).or_default() += value * ratio(1, k.rate());
    }
    // There is exactly one possible shear insertion. It maps T to X
    // forward and X to projected T backward, then heat acts at the receiver.
    // At m=0 neither insertion contributes, but the seed and forcing remain.
    let (from, to) = match flow {
        Flow::Forward => (Roll, Streak),
        Flow::Adjoint => (Streak, Roll),
    };
    let mut out = seed.clone();
    for (&(Wave(m, n), axis), value) in &seed {
        if axis == from && m != 0 {
            for j in [Wave(m, n - 1), Wave(m, n + 1)] {
                *out.entry((j, to)).or_default() +=
                    value * ratio(6 * m.abs(), to.weight(j) * j.rate());
            }
        }
    }
    out
}

fn energy_sq(field: &Bounds) -> Q {
    field
        .iter()
        .map(|(&(k, axis), v)| v * v * ratio(axis.weight(k), 2))
        .sum()
}

fn gradient(field: &Bounds) -> Q {
    // Round |k| |direction| up to the next hundredth for each signed mode.
    field
        .iter()
        .map(|(&(k, axis), v)| {
            let square = k.rate() * axis.weight(k) * 10000;
            v * ratio((square - 1).isqrt() + 1, 100)
        })
        .sum()
}

#[test]
fn finite_jet_fits_the_uniform_comparison_budget() {
    let (f, p) = linear_bounds();
    let q = solve(Flow::Adjoint, Bounds::new(), source(Flow::Adjoint, &f, &p));
    // z = q(0)/a. The second forward coefficient includes this tilt.
    let z: Bounds = q.iter().map(|(&k, v)| (k, v * ratio(5, 4))).collect();
    assert!(energy_sq(&z) <= ratio(2 * 2, 1));
    let g = solve(Flow::Forward, z, source(Flow::Forward, &f, &f));
    assert_eq!((p.len(), f.len(), q.len(), g.len()), (6, 10, 14, 20));

    // These four bounds suffice for size M = 12 in JetComparison.
    assert!(energy_sq(&f) <= ratio(4 * 4, 1));
    assert!(energy_sq(&g) <= ratio(7 * 7, 1));
    assert!(gradient(&p) <= ratio(8, 1));
    assert!(gradient(&q) <= ratio(11, 1));
    assert!(gradient(&f) <= ratio(17, 1));
    assert!(gradient(&g) <= ratio(43, 1));
    let epsilon = ratio(2, 100_000_000);
    assert!(&epsilon * (gradient(&f) + &epsilon * gradient(&g)) <= ratio(1, 2));

    // Three ordered residuals in EnergyTests.jet_bound. Rounding each
    // norm up to a tenth gives D ≤ 42. The same bounds do not fit 41.
    let mut total = Q::default();
    for (x, y, tenths) in [(&f, &g, 151), (&g, &f, 81), (&g, &g, 184)] {
        let square = energy_sq(&source(Flow::Forward, x, y));
        let lower = ratio(tenths - 1, 10);
        let cap = ratio(tenths, 10);
        assert!(&lower * &lower < square && square <= &cap * &cap);
        total += cap;
    }
    assert!(total <= ratio(42, 1));
    // For exp(6), successive terms after degree 20 have ratio ≤ 6/21.
    let mut term = ratio(1, 1);
    let mut sum = term.clone();
    for n in 1..=20 {
        term *= ratio(6, n);
        sum += &term;
    }
    assert!(sum + term * ratio(6, 21 - 6) < ratio(404, 1));
    assert!(ratio(404, 1) * total <= ratio(17000, 1));
}

#[test]
fn transpose_cancels_part_of_the_vertical_source() {
    let f = pairs([(Wave(1, 0), Roll, ratio(1, 1))]);
    let p = pairs([(Wave(1, 2), Roll, ratio(1, 1))]);
    let vertical = (Wave(0, 2), Roll);
    // Projection onto T gives |-8+2|/4. Omitting the transpose gives
    // 2 and taking absolute values separately would give 5/2.
    assert_eq!(source(Flow::Forward, &f, &p)[&vertical], ratio(2, 1));
    let q = solve(Flow::Adjoint, Bounds::new(), source(Flow::Adjoint, &f, &p));
    for n in [-2, 2] {
        assert_eq!(q[&(Wave(0, n), Roll)], ratio(3, 8));
    }
}

#[test]
fn signed_shear_receivers_use_their_own_heat_and_projection_weights() {
    let seed = pairs([
        (Wave(2, 1), Streak, ratio(1, 1)),
        (Wave(0, 1), Streak, ratio(1, 1)),
    ]);
    let q = solve(Flow::Adjoint, seed, Bounds::new());
    for m in [-2, 2] {
        assert_eq!(q[&(Wave(m, 0), Roll)], ratio(12, 4 * 4));
        assert_eq!(q[&(Wave(m, m), Roll)], ratio(12, 8 * 8));
    }
    assert_eq!(q.len(), 8);
    let vertical = pairs([(Wave(0, 1), Roll, ratio(1, 1))]);
    assert_eq!(
        solve(Flow::Forward, vertical.clone(), Bounds::new()),
        vertical
    );
}
