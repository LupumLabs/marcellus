//! Unit perturbations of the challenger. The proposal uses the
//! product rule. Replay extracts both coefficients from full nonlinear
//! forcings and retains all exterior modes through degree fourteen.
use super::{
    CELLS, Candidate, DEG, Equation, FINE, Field, Inputs, LEN, Product, SCALE, Trajectory, Wave,
    ceil, norm, path, polynomial, product, residual, series, spacetime, sq, strain, supremum,
};

pub(super) mod block;

fn add(a: &Field, b: &Field) -> Field {
    assert_eq!(a.vector, b.vector);
    let mut sum = a.clone();
    for &k in &sum.modes {
        let i = k.index();
        sum.rows[i] = std::array::from_fn(|d| a.rows[i][d] + b.rows[i][d]);
    }
    sum
}

fn shifted(base: &[Field], tangent: &[Field]) -> Vec<Field> {
    assert_eq!(base.len(), tangent.len());
    base.iter().zip(tangent).map(|(a, b)| add(a, b)).collect()
}

fn propose(
    base: Equation<'_>,
    variation: Equation<'_>,
    fields: &[Field],
    start: &Field,
) -> Vec<Field> {
    let mut path = Vec::new();
    for (cell, f) in fields.iter().enumerate() {
        let a = series(f);
        let fixed = base.cell(cell);
        let linear = variation.cell(cell);
        let next = polynomial(path.last().unwrap_or(start), |out, x, d| {
            let mut pair = |kind, u, du, v, dv| {
                product(out, kind, u, dv, d);
                product(out, kind, du, v, d);
            };
            match (&fixed, &linear) {
                (Inputs::Velocity, Inputs::Velocity) => pair(Product::Vorticity, &a, x, &a, x),
                (Inputs::Detector(b), Inputs::Detector(t)) => pair(Product::Reverse, b, t, &a, x),
                (Inputs::Total(b), Inputs::Total(t)) => pair(Product::Transport, b, t, &a, x),
                (
                    Inputs::Adjoint {
                        velocity: b,
                        total: u,
                        detector: p,
                    },
                    Inputs::Adjoint {
                        velocity: t,
                        total: y,
                        detector: r,
                    },
                ) => {
                    pair(Product::Stretch, b, t, &a, x);
                    pair(Product::Reverse, u, y, p, r);
                }
                _ => panic!("inconsistent tangent equation"),
            }
        });
        path.push(next);
    }
    path
}

// The forcing has sign opposite to the quadratic residual. For velocity,
// the stream mass in the pairing cancels the curl divisor exactly.
#[derive(Default, Debug)]
struct Work {
    lower: i128,
    upper: i128,
}

impl Work {
    fn plus(&self, other: &Self) -> Self {
        Self {
            lower: self.lower + other.lower,
            upper: self.upper + other.upper,
        }
    }

    fn include(&mut self, dual: &Field, force: &[residual::Product]) {
        let scale = i128::from(SCALE);
        let mut lo = 0;
        let mut hi = 0;
        for &k in &dual.modes {
            for (i, &x) in dual.rows[k.index()].iter().enumerate() {
                if x == 0 {
                    continue;
                }
                for (j, &y) in force[k.index()].iter().enumerate() {
                    if y == 0 {
                        continue;
                    }
                    let l = i128::from(x) * y.div_euclid(scale);
                    let u = i128::from(x) * -(-y).div_euclid(scale);
                    let den = (i + j + 1) as i128 * scale;
                    lo += l.min(u).div_euclid(den);
                    hi -= (-l.max(u)).div_euclid(den);
                }
            }
        }
        let [a, b] = FINE.time.map(i128::from);
        let den = scale * i128::from(CELLS);
        self.lower += (lo * a).min(lo * b).div_euclid(den);
        self.upper -= (-hi * a).min(-hi * b).div_euclid(den);
    }
}

#[derive(Debug)]
struct Costs {
    linear: i64,
    product: i64,
    quadratic: Work,
    cubic: Work,
}

struct Replay<'a> {
    base: Equation<'a>,
    tangent: Equation<'a>,
    sum: Equation<'a>,
    fields: &'a [Field],
}

impl Replay<'_> {
    fn check(&self, start: &Field, path: &[Field], duals: Option<(&[Field], &[Field])>) -> Costs {
        assert_eq!(path.len(), CELLS as usize);
        assert_eq!(self.fields.len(), path.len());
        let zero = Field::new(self.base.vector());
        let mut linear = Vec::new();
        let mut product = Vec::new();
        let mut quadratic = Work::default();
        let mut cubic = Work::default();
        let mut prev = start;
        for (i, x) in path.iter().enumerate() {
            residual::validate(x, zero.vector).unwrap();
            for &k in &x.modes {
                assert_eq!(x.rows[k.index()][0], prev.end(k));
            }
            prev = x;
            let a = &self.fields[i];
            let fixed = residual::forcing(self.base, i, a);
            let mut square = residual::forcing(self.tangent, i, x);
            // Only the total scalar has a constant source.
            if matches!(self.tangent, Equation::Total(_)) {
                square[Wave(0, 1).index()][0] += 6 * sq(SCALE);
            }
            let mut first = residual::forcing(self.sum, i, &add(a, x));
            for m in 0..LEN {
                for d in 0..=2 * DEG {
                    first[m][d] -= fixed[m][d] + square[m][d];
                }
            }
            linear.push(residual::bound(x, &first));
            product.push(residual::bound(&zero, &square));
            if let Some((lambda, dlambda)) = duals {
                let reverse = |fields: &[Field]| {
                    let mut dual = fields[path.len() - 1 - i].clone();
                    dual.reflect();
                    dual
                };
                quadratic.include(&reverse(lambda), &square);
                cubic.include(&reverse(dlambda), &square);
            }
        }
        Costs {
            linear: spacetime(&linear),
            product: spacetime(&product),
            quadratic,
            cubic,
        }
    }
}

// The absolute value of the affine part peaks at an endpoint.
fn cell_bound(p: &super::Poly) -> i64 {
    p[0].abs().max((p[0] + p[1]).abs()) + p[2..].iter().map(|x| x.abs()).sum::<i64>()
}

// Cauchy in the launch coordinates, coefficient by coefficient.
// Each constant row encloses both signs on the entire slab.
fn envelope<const N: usize>(
    base: &[Field],
    tangents: [&[Field]; N],
    denominator: i128,
) -> Vec<Field> {
    let mut upper = base.to_vec();
    for (cell, f) in upper.iter_mut().enumerate() {
        for &k in &f.modes {
            let i = k.index();
            let sum = tangents
                .iter()
                .map(|v| sq(cell_bound(&v[cell].rows[i])))
                .sum();
            let cap = cell_bound(&f.rows[i]) + ceil(super::root(sum).into(), denominator);
            f.rows[i] = [0; DEG + 1];
            f.rows[i][0] = cap;
        }
    }
    upper
}

fn check_costs(name: &str, costs: &Costs, linear: i64, product: i64) {
    assert!(
        costs.linear <= linear && costs.product <= product,
        "{name}: {costs:?}"
    );
}

struct Variation {
    velocity: Vec<Field>,
    detector: Vec<Field>,
    total: Vec<Field>,
    adjoint: Vec<Field>,
}

struct ReplayCosts {
    velocity: Costs,
    detector: Costs,
    total: Costs,
    adjoint: Costs,
    mismatch: i128,
}

fn adj<'a>(velocity: &'a [Field], total: &'a [Field], detector: &'a [Field]) -> Equation<'a> {
    Equation::Adjoint {
        velocity,
        total,
        detector,
    }
}

impl Variation {
    fn compute(center: &Trajectory, lambda: &[Field], unit: &Field) -> (Self, ReplayCosts) {
        use Equation::*;
        let (b, p, u) = (&center.velocity, &center.detector, &center.total);
        let t = propose(Velocity, Velocity, b, unit);
        let r = propose(Detector(b), Detector(&t), p, &Field::new(false));
        let mut init = Field::new(false);
        for &k in &init.modes {
            init.rows[k.index()][0] = r.last().unwrap().end(k) * 125 / 48;
        }
        let y = propose(Total(b), Total(&t), u, &init);
        let l = propose(adj(b, u, p), adj(&t, &y, &r), lambda, &Field::new(true));
        let bs = shifted(b, &t);
        let ps = shifted(p, &r);
        let us = shifted(u, &y);
        let v = Replay {
            base: Velocity,
            tangent: Velocity,
            sum: Velocity,
            fields: b,
        }
        .check(unit, &t, Some((lambda, &l)));
        let d = Replay {
            base: Detector(b),
            tangent: Detector(&t),
            sum: Detector(&bs),
            fields: p,
        }
        .check(&Field::new(false), &r, None);
        let a = Replay {
            base: Total(b),
            tangent: Total(&t),
            sum: Total(&bs),
            fields: u,
        }
        .check(&init, &y, Some((p, &r)));
        let z = Replay {
            base: adj(b, u, p),
            tangent: adj(&t, &y, &r),
            sum: adj(&bs, &us, &ps),
            fields: lambda,
        }
        .check(&Field::new(true), &l, None);
        let trace = r.last().unwrap();
        let mismatch = trace
            .modes
            .iter()
            .map(|&k| sq(48 * init.end(k) - 125 * trace.end(k)))
            .sum::<i128>();
        (
            Self {
                velocity: t,
                detector: r,
                total: y,
                adjoint: l,
            },
            ReplayCosts {
                velocity: v,
                detector: d,
                total: a,
                adjoint: z,
                mismatch,
            },
        )
    }
}

// Bounds for the unit tangent. The price scales the linear, quadratic
// and cubic terms by s, s² and s³ for the signed launch amplitude s.
#[test]
fn principal_pair() {
    let center = Trajectory::compute(Candidate::Challenger);
    let (lambda, _) = center.adjoint_path();
    let b = &center.velocity;
    let mut unit = Field::new(true);
    unit.rows[Wave(1, 0).index()][0] = SCALE;
    let (
        Variation {
            velocity: t,
            detector: r,
            total: y,
            adjoint: l,
        },
        ReplayCosts {
            velocity: v,
            detector: d,
            total: a,
            adjoint: z,
            mismatch,
        },
    ) = Variation::compute(&center, &lambda, &unit);
    let trace = r.last().unwrap();
    let mass = trace.modes.iter().map(|&k| sq(trace.end(k))).sum::<i128>();
    let scale = i128::from(SCALE);
    assert!((3_364_000_000_000 * scale..=3_365_000_000_000 * scale).contains(&mass));
    assert!(mismatch <= sq(48 * 100));
    check_costs("velocity", &v, 500_000, 85 * SCALE / 1000);
    check_costs("detector", &d, 400_000, 153 * SCALE / 1000);
    check_costs("total scalar", &a, 6_000_000, 14 * SCALE / 10);
    check_costs("adjoint", &z, 8_000_000, 195 * SCALE / 1000);
    let quadratic = v.quadratic.plus(&a.quadratic);
    assert!(
        -43_869_000_000_000 <= quadratic.lower
            && quadratic.lower <= quadratic.upper
            && quadratic.upper <= -43_868_000_000_000,
        "{quadratic:?}"
    );
    let cubic = v.cubic.plus(&a.cubic);
    assert!(
        0 <= cubic.lower && cubic.lower <= cubic.upper && cubic.upper <= 36 * scale / 1000,
        "{cubic:?}"
    );

    // T < 1, so a uniform cap covers the trace and space-time norms.
    assert!(FINE.time[1] < SCALE as u64);
    for (fields, cap) in [(&t, 2), (&r, 2), (&y, 20), (&l, 3)] {
        assert!(fields.iter().all(|f| norm(f) <= cap * SCALE));
    }
    assert!(l.iter().all(|f| strain(f) <= 22 * SCALE / 10));
    assert!(
        y.iter().map(supremum).max().unwrap() + 5 * r.iter().map(supremum).max().unwrap()
            <= 13 * SCALE
    );
    // The adjoint variation has no trace outside the resolved disk.
    assert!(l.last().unwrap().modes.iter().all(|k| k.rate() <= 18 * 18));
    let upper = envelope(b, [&t], 100);
    path::verify(&upper);
}

#[test]
fn signed_work_encloses_both_clock_endpoints() {
    let mut dual = Field::new(true);
    let k = Wave(2, 0).index();
    dual.rows[k][DEG] = -SCALE;
    let mut force = vec![[0; 2 * DEG + 1]; LEN];
    for sign in [-1_i128, 1] {
        force[k][2 * DEG] = sign * (2 * sq(SCALE) + 1);
        let mut work = Work::default();
        work.include(&dual, &force);
        for clock in FINE.time {
            // The two magnitudes straddle an integer even before
            // the additional 1/S² forcing. Neither clock alone suffices.
            let den = i128::from(CELLS) * (3 * DEG + 1) as i128;
            let value = -sign * 2 * i128::from(clock);
            assert!(work.lower * den < value && value < work.upper * den);
            assert!(work.upper - work.lower <= 2);
        }
    }
}
