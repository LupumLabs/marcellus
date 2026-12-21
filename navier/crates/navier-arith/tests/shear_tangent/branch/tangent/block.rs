//! The four largest normalized launch pairs, in their original real
//! phase. Off-diagonal entries include both orders of each product.
use super::super::{competitive, launch};
use super::{
    CELLS, Candidate, DEG, Field, LEN, ReplayCosts, SCALE, Trajectory, Variation, Wave, Work, ceil,
    envelope, norm, residual, spacetime, sq, strain, supremum,
};

const BASIS: [Wave; 4] = [Wave(1, 0), Wave(2, 0), Wave(1, 2), Wave(2, 2)];
// Negative of the measured part of the quadratic coefficient in millionths.
const MATRIX: [[i128; 4]; 4] = [
    [674491, 47761, 24839, 30687],
    [47761, 251851, -2797, 11794],
    [24839, -2797, 197955, -27492],
    [30687, 11794, -27492, 207950],
];

pub(in super::super) fn compare_export<'a>(lines: &mut impl Iterator<Item = &'a str>) {
    for (i, [a, b, c, d]) in MATRIX.into_iter().enumerate() {
        let expected = format!("challenger.block.{i} {a} {b} {c} {d}");
        assert_eq!(lines.next(), Some(expected.as_str()));
    }
}

#[derive(Default, Debug)]
struct Squares {
    velocity: i128,
    detector: i128,
    total: i128,
    adjoint: i128,
}

impl Squares {
    fn add(&mut self, other: &Self, multiplicity: i128) {
        self.velocity += multiplicity * other.velocity;
        self.detector += multiplicity * other.detector;
        self.total += multiplicity * other.total;
        self.adjoint += multiplicity * other.adjoint;
    }
}

struct Pair {
    product: Squares,
    work: Work,
}

// Check a noncentral slab against polarization of the full nonlinear
// forcings. An omitted order could pass a one-sided norm cap.
fn check_reverse(
    a: &Variation,
    b: &Variation,
    i: usize,
    vector: bool,
    mixed: &[residual::Product],
) {
    use super::{Equation, add, adj, shifted};
    let velocity = shifted(&a.velocity, &b.velocity);
    let (first, second, sum) = if vector {
        let total = shifted(&a.total, &b.total);
        let detector = shifted(&a.detector, &b.detector);
        (
            residual::forcing(adj(&a.velocity, &a.total, &a.detector), i, &a.adjoint[i]),
            residual::forcing(adj(&b.velocity, &b.total, &b.detector), i, &b.adjoint[i]),
            residual::forcing(
                adj(&velocity, &total, &detector),
                i,
                &add(&a.adjoint[i], &b.adjoint[i]),
            ),
        )
    } else {
        (
            residual::forcing(Equation::Detector(&a.velocity), i, &a.detector[i]),
            residual::forcing(Equation::Detector(&b.velocity), i, &b.detector[i]),
            residual::forcing(
                Equation::Detector(&velocity),
                i,
                &add(&a.detector[i], &b.detector[i]),
            ),
        )
    };
    assert!(mixed.iter().flatten().any(|&x| x != 0));
    for k in 0..LEN {
        for d in 0..=2 * DEG {
            assert_eq!(mixed[k][d], sum[k][d] - first[k][d] - second[k][d]);
        }
    }
}

impl Pair {
    fn diagonal(cost: &ReplayCosts) -> Self {
        Self {
            product: Squares {
                velocity: sq(cost.velocity.product),
                detector: sq(cost.detector.product),
                total: sq(cost.total.product),
                adjoint: sq(cost.adjoint.product),
            },
            work: cost.velocity.quadratic.plus(&cost.total.quadratic),
        }
    }

    fn mixed(a: &Variation, b: &Variation, center: &Trajectory, lambda: &[Field]) -> Self {
        let mut work = Work::default();
        let mut velocity = Vec::new();
        let mut detector = Vec::new();
        let mut total = Vec::new();
        let mut adjoint = Vec::new();
        let scalar = Field::new(false);
        let vector = Field::new(true);
        let mut rhs = vec![[0; 2 * DEG + 1]; LEN];
        use residual::Interaction::*;
        for i in 0..CELLS as usize {
            let rev = CELLS as usize - 1 - i;
            let mut measure = |zero: &Field,
                               dual: Option<&Field>,
                               xy: residual::Interaction<'_>,
                               yx: residual::Interaction<'_>| {
                rhs.fill([0; 2 * DEG + 1]);
                xy.add(&mut rhs);
                yx.add(&mut rhs);
                if let Some(f) = dual {
                    let mut reversed = f.clone();
                    reversed.reflect();
                    work.include(&reversed, &rhs);
                } else if i == 1 {
                    check_reverse(a, b, i, zero.vector, &rhs);
                }
                residual::bound(zero, &rhs)
            };
            velocity.push(measure(
                &vector,
                Some(&lambda[rev]),
                Velocity(&a.velocity[i], &b.velocity[i]),
                Velocity(&b.velocity[i], &a.velocity[i]),
            ));
            detector.push(measure(
                &scalar,
                None,
                Detector(&a.velocity[rev], &b.detector[i]),
                Detector(&b.velocity[rev], &a.detector[i]),
            ));
            total.push(measure(
                &scalar,
                Some(&center.detector[rev]),
                Total(&a.velocity[i], &b.total[i]),
                Total(&b.velocity[i], &a.total[i]),
            ));
            adjoint.push(measure(
                &vector,
                None,
                Adjoint {
                    velocity: &a.velocity[rev],
                    adjoint: &b.adjoint[i],
                    total: &a.total[rev],
                    detector: &b.detector[i],
                },
                Adjoint {
                    velocity: &b.velocity[rev],
                    adjoint: &a.adjoint[i],
                    total: &b.total[rev],
                    detector: &a.detector[i],
                },
            ));
        }
        // Halve after accumulation. Division of individual coefficients
        // would lose the cancellation in each symmetric product.
        let half_square = |v: &[i64]| sq(ceil(spacetime(v).into(), 2));
        Self {
            product: Squares {
                velocity: half_square(&velocity),
                detector: half_square(&detector),
                total: half_square(&total),
                adjoint: half_square(&adjoint),
            },
            work: Work {
                lower: work.lower.div_euclid(2),
                upper: -(-work.upper).div_euclid(2),
            },
        }
    }

    fn verify(&self, i: usize, j: usize, x: &Variation, y: &Variation) {
        let q = x.detector.last().unwrap();
        let p = y.detector.last().unwrap();
        let trace = q
            .modes
            .iter()
            .map(|&k| i128::from(q.end(k)) * i128::from(p.end(k)))
            .sum::<i128>();
        // Multiply by 96 S to clear the exact detector divisor 0.768.
        let scale = i128::from(SCALE);
        let tick = scale / 1_000_000;
        let penalty = if i == j { 192_000 } else { 0 };
        let error =
            |work: i128| (work + (MATRIX[i][j] - penalty) * tick) * 96 * scale - trace * 125;
        assert_eq!(MATRIX[i][j], MATRIX[j][i]);
        assert!(self.work.lower <= self.work.upper);
        for end in [self.work.lower, self.work.upper] {
            assert!(
                error(end).abs() <= tick * 96 * scale,
                "entry ({i},{j}) {:?}",
                self.work
            );
        }
    }
}

#[derive(Default)]
struct Columns {
    solution: Squares,
    linear: Squares,
    start: i128,
    mismatch: i128,
    strain: i128,
    centered: i128,
}

impl Columns {
    fn include(&mut self, x: &Variation, c: &ReplayCosts, start: i64) {
        let upper = |v: &[Field]| sq(v.iter().map(norm).max().unwrap());
        self.solution.velocity += upper(&x.velocity);
        self.solution.detector += upper(&x.detector);
        self.solution.total += upper(&x.total);
        self.solution.adjoint += upper(&x.adjoint);
        self.start += sq(start);
        self.mismatch += c.mismatch;
        self.linear.velocity += sq(c.velocity.linear);
        self.linear.detector += sq(c.detector.linear);
        self.linear.total += sq(c.total.linear);
        self.linear.adjoint += sq(c.adjoint.linear);
        self.strain += sq(x.adjoint.iter().map(strain).max().unwrap());
        self.centered += sq(x.total.iter().map(supremum).max().unwrap()
            + 5 * x.detector.iter().map(supremum).max().unwrap());
    }

    fn verify(&self) {
        let s = SCALE / 100;
        // Only velocity needs the time factor. The other suprema
        // also bound the traces and the integrated squared norms.
        assert!(super::FINE.time[1] <= (65 * s) as u64);
        assert!(65 * self.solution.velocity <= 100 * sq(2 * SCALE));
        assert!(self.solution.detector <= sq(21 * s));
        assert!(self.solution.total <= sq(230 * s));
        assert!(self.solution.adjoint <= sq(101 * s));
        assert!(self.start <= sq(100));
        assert!(self.mismatch <= sq(48 * 100));
        assert!(self.strain <= sq(263 * s));
        assert!(self.centered <= sq(1340 * s));
        assert!(self.linear.velocity <= sq(2_100_000));
        assert!(self.linear.detector <= sq(2_000_000));
        assert!(self.linear.total <= sq(27_000_000));
        assert!(self.linear.adjoint <= sq(19_000_000));
    }
}

#[test]
#[ignore = "four tangent paths and six mixed replays, included in VerifyShear"]
fn four_pair_block() {
    let center = Trajectory::compute(Candidate::Challenger);
    let (lambda, _) = center.adjoint_path();
    let mut columns = Columns::default();
    let axes = BASIS.map(|k| {
        let (unit, _, error) = launch(&[(k, 1)], SCALE);
        let (x, cost) = Variation::compute(&center, &lambda, &unit);
        columns.include(&x, &cost, error);
        (x, Pair::diagonal(&cost))
    });
    columns.verify();
    let mut products = Squares::default();
    for (i, (x, diagonal)) in axes.iter().enumerate() {
        diagonal.verify(i, i, x, x);
        products.add(&diagonal.product, 1);
        for (j, (y, _)) in axes.iter().enumerate().take(i) {
            let pair = Pair::mixed(x, y, &center, &lambda);
            pair.verify(i, j, x, y);
            products.add(&pair.product, 2);
        }
    }
    assert!(products.velocity <= sq(73 * SCALE / 100));
    assert!(products.detector <= sq(196 * SCALE / 1000));
    assert!(products.total <= sq(168 * SCALE / 100));
    assert!(products.adjoint <= sq(445 * SCALE / 1000));
    let upper = envelope(
        &center.velocity,
        axes.each_ref().map(|(x, _)| x.velocity.as_slice()),
        50,
    );
    competitive::shifted(&upper);
}
