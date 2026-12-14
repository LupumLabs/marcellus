//! Recover the seven tangent polynomials by solving the second adjoint
//! for all modes at once. Pair the frozen cubic forcing with the first adjoint
//! to rebuild the quartic numerator. Replay the two-sensor coupling and
//! strict margins independently of the continuum comparison.

use num_rational::BigRational as Q;
use std::collections::BTreeMap;

#[path = "shear_tangent/budget.rs"]
mod budget;
#[path = "shear_tangent/crossover.rs"]
mod crossover;
#[path = "shear_tangent/frozen.rs"]
mod frozen;
#[path = "shear_tangent/growth.rs"]
mod growth;
#[path = "shear_tangent/jet.rs"]
mod jet;
#[path = "shear_tangent/replay.rs"]
mod replay;

type Vector = [i32; 3];
const X: Vector = [1, 0, 0];

fn ratio(n: i32, d: i32) -> Q {
    Q::new(n.into(), d.into())
}

fn dot(a: Vector, b: Vector) -> i32 {
    a[0] * b[0] + a[1] * b[1] + a[2] * b[2]
}

// All waves have zero streamwise label. The heat and shear operators preserve
// that label, and sums of such waves cannot feed another streamwise sector.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
struct Wave(i32, i32);

impl Wave {
    fn vector(self) -> Vector {
        [0, self.0, self.1]
    }

    fn plus(self, other: Wave) -> Wave {
        Wave(self.0 + other.0, self.1 + other.1)
    }

    fn rate(self) -> i32 {
        self.0 * self.0 + self.1 * self.1
    }

    fn transverse(self) -> Vector {
        [0, -self.1, self.0]
    }
}

// One Fourier coefficient direction times scale * exp(-rate * elapsed).
struct Term {
    wave: Wave,
    direction: Vector,
    rate: i32,
    scale: Q,
}

enum Flow {
    Forward,
    Adjoint,
}

// SΠ or S*Π applied to one wave. Π drops the mean and projects onto X and
// the transverse vector, whose squared length equals the heat rate.
fn propagate(flow: Flow, k: Wave, v: Vector) -> Vec<Term> {
    let mut terms = Vec::new();
    let mu = k.rate();
    if mu == 0 {
        return terms;
    }
    let mut add = |wave, direction, rate, n, d| {
        if n != 0 {
            terms.push(Term {
                wave,
                direction,
                rate,
                scale: ratio(n, d),
            });
        }
    };
    let cross = dot(v, k.transverse());
    add(k, X, mu, v[0], 1);
    add(k, k.transverse(), mu, cross, mu);

    // Only one shear insertion is possible. Forward shear sends z to x,
    // backward shear sends x to projected z. Adjacent rates are distinct.
    for j in [Wave(k.0, k.1 - 1), Wave(k.0, k.1 + 1)] {
        let nu = j.rate();
        if nu == 0 {
            continue;
        }
        let (direction, n, d) = match flow {
            Flow::Forward => (X, -6 * k.0 * cross, mu),
            Flow::Adjoint => (j.transverse(), -6 * v[0] * j.0, nu),
        };
        add(j, direction, mu, n, d * (nu - mu));
        add(j, direction, nu, -n, d * (nu - mu));
    }
    terms
}

// Emit (rate, power, coefficient) for the integral from 0 to t of
// r^degree exp(-lambda*r - rho*(t-r)). Integrate by parts down to degree zero.
fn convolve(lambda: i32, rho: i32, degree: i32, mut emit: impl FnMut(i32, i32, Q)) {
    if lambda == rho {
        emit(rho, degree + 1, ratio(1, degree + 1));
    } else {
        let mut c = ratio(1, rho - lambda);
        for j in (1..=degree).rev() {
            emit(lambda, j, c.clone());
            c *= ratio(-j, rho - lambda);
        }
        emit(lambda, 0, c.clone());
        emit(rho, 0, -c);
    }
}

fn sensor_adjoint() -> Vec<Term> {
    sensor_pair(1)
}

// The sensor ell has unit x coefficient at each conjugate wave.
fn sensor_pair(harmonic: i32) -> Vec<Term> {
    [Wave(harmonic, 1), Wave(-harmonic, -1)]
        .into_iter()
        .flat_map(|k| propagate(Flow::Adjoint, k, X))
        .collect()
}

// A term of a trajectory at elapsed time r with terminal time t.
// Its scalar factor is exp(-seed*t - rate*r) r^power.
#[derive(PartialEq, Eq, PartialOrd, Ord)]
struct Mode {
    wave: Wave,
    direction: Vector,
    seed: i32,
    rate: i32,
    power: i32,
}

type Path = BTreeMap<Mode, Q>;

// q f(r) = S(r) S*(t) ell.
fn linear(sensor: &[Term]) -> Path {
    let mut f = Path::new();
    for seed in sensor {
        for term in propagate(Flow::Forward, seed.wave, seed.direction) {
            let mode = Mode {
                wave: term.wave,
                direction: term.direction,
                seed: seed.rate,
                rate: term.rate,
                power: 0,
            };
            *f.entry(mode).or_default() += &seed.scale * term.scale;
        }
    }
    f.retain(|_, c| c != &Q::default());
    f
}

// Components of q b_t / i, indexed by wave, axis, exponent of s = exp(-t),
// and power of t. The gradient supplies i, so real Fourier coordinates pair to zero.
type Field = BTreeMap<(Wave, usize, i32, i32), Q>;

fn integrate(field: &mut Field, f: &Mode, coeff: &Q, phi: &Term, back: Term) {
    let scale = coeff * &phi.scale * back.scale;
    convolve(f.rate + back.rate, phi.rate, f.power, |rate, power, c| {
        for (axis, value) in back.direction.into_iter().enumerate() {
            if value != 0 {
                let key = (back.wave, axis, f.seed + rate, power);
                *field.entry(key).or_default() += &scale * &c * ratio(value, 1);
            }
        }
    });
}

fn tangent(include_transpose: bool) -> Field {
    tangent_for(&sensor_adjoint(), include_transpose)
}

fn tangent_for(sensor: &[Term], include_transpose: bool) -> Field {
    let mut field = Field::new();
    for (f, coeff) in linear(sensor) {
        for phi in sensor {
            // Source (grad phi) f + (grad phi)^T f before projection.
            let p = phi.wave.vector();
            let k = f.wave.plus(phi.wave);
            let a = dot(p, f.direction);
            let b = if include_transpose {
                dot(f.direction, phi.direction)
            } else {
                0
            };
            let source = std::array::from_fn(|i| a * phi.direction[i] + b * p[i]);
            for back in propagate(Flow::Adjoint, k, source) {
                integrate(&mut field, &f, &coeff, phi, back);
            }
        }
    }
    field.retain(|_, c| c != &Q::default());
    field
}

type Polynomial = BTreeMap<(u32, u32), Q>;

fn quartic_numerator() -> Polynomial {
    quartic_form(&sensor_adjoint())
}

// Homogeneous part of the optimized quartic before removing the radial
// projection. For a single harmonic the radial projection vanishes.
fn quartic_form(sensor: &[Term]) -> Polynomial {
    let mut total = frozen::numerator(sensor, true);
    for c in total.values_mut() {
        *c *= ratio(2, 1);
    }
    // Add ||q b_t||²_E. The sum over all signed waves carries a factor 1/2.
    let field = tangent_for(sensor, true);
    for (&(k, axis, s, t), a) in &field {
        for (&(l, component, u, v), b) in &field {
            if (k, axis) == (l, component) {
                *total.entry((s + u, t + v)).or_default() += a * b * ratio(1, 2);
            }
        }
    }
    total
        .into_iter()
        .filter(|(_, c)| c != &Q::default())
        .map(|((s, t), c)| ((s.try_into().unwrap(), t.try_into().unwrap()), c))
        .collect()
}

#[test]
fn tangent_gain_cancels_the_frozen_fourth_order_time_term() {
    // Substitute s = exp(-t). The frozen t^4 term -2232/25 cancels exactly,
    // leaving -48 t^5 as the first nonzero term of the combined numerator.
    let total = quartic_numerator();
    assert_eq!(total.len(), 80);
    let mut series: [Q; 6] = Default::default();
    for ((rate, power), mut c) in total {
        let rate = i32::try_from(rate).unwrap();
        for (j, term) in series.iter_mut().skip(power as usize).enumerate() {
            *term += &c;
            c *= ratio(-rate, j as i32 + 1);
        }
    }
    assert_eq!(series, [0, 0, 0, 0, 0, -48].map(|n| ratio(n, 1)));
}

#[test]
fn backward_riesz_field_matches_all_seven_responses() {
    let mut field = tangent(true);
    // Each row gives N as (s power, t power, numerator, denominator).
    // The pair has energy weight |v|², hence q b_t = i N v / |v|²
    // at the representative wave and its conjugate at the opposite wave.
    let mut check = |m, n, v: Vector, terms: &[(i32, i32, i32, i32)]| {
        assert_eq!(dot([0, m, n], v), 0);
        let weight = dot(v, v);
        for sign in [1, -1] {
            for (axis, value) in v.into_iter().enumerate().filter(|&(_, x)| x != 0) {
                for &(rate, power, num, den) in terms {
                    let key = (Wave(sign * m, sign * n), axis, rate, power);
                    let expected = ratio(sign * value * num, weight * den);
                    assert_eq!(field.remove(&key), Some(expected), "{key:?}");
                }
            }
        }
    };
    check(
        2,
        0,
        [0, 0, 1],
        &[
            (3, 0, 6, 1),
            (4, 0, -6, 1),
            (6, 0, -24, 1),
            (7, 0, 42, 1),
            (8, 0, -18, 1),
        ],
    );
    check(
        2,
        1,
        X,
        &[(3, 0, -3, 2), (4, 0, 3, 2), (7, 0, 3, 2), (8, 0, -3, 2)],
    );
    check(
        2,
        2,
        [0, -1, 1],
        &[
            (3, 0, 108, 35),
            (4, 0, -4689, 1540),
            (6, 0, -18, 5),
            (7, 0, 123, 220),
            (8, 0, 3, 1),
            (10, 0, 123, 35),
            (11, 0, -123, 35),
            (15, 0, -3, 275),
            (18, 0, 3, 275),
            (20, 0, -3, 100),
            (23, 0, 3, 100),
        ],
    );
    check(
        2,
        3,
        X,
        &[
            (4, 0, 1, 40),
            (7, 0, -1, 40),
            (20, 0, -1, 40),
            (23, 0, 1, 40),
        ],
    );
    check(
        2,
        4,
        [0, -2, 1],
        &[
            (4, 0, -33, 3220),
            (7, 0, 33, 3220),
            (20, 0, 3, 140),
            (23, 0, -3, 140),
            (27, 0, 24, 4025),
            (30, 0, -24, 4025),
            (32, 0, -3, 175),
            (35, 0, 3, 175),
        ],
    );
    check(
        0,
        1,
        X,
        &[
            (3, 1, -6, 1),
            (4, 0, -1, 10),
            (4, 1, 6, 1),
            (7, 0, 1, 10),
            (8, 0, 1, 10),
            (11, 0, -1, 10),
        ],
    );
    check(
        0,
        2,
        [0, 1, 0],
        &[
            (3, 0, 3, 10),
            (4, 0, -2, 7),
            (6, 0, -93, 10),
            (6, 1, 36, 5),
            (7, 0, 128, 7),
            (7, 1, -36, 5),
            (8, 0, -9, 1),
            (11, 0, 9, 350),
            (14, 0, -9, 350),
            (16, 0, -1, 25),
            (19, 0, 1, 25),
        ],
    );
    assert!(field.is_empty(), "unexpected terms {field:?}");
}

#[test]
fn omitting_the_transposed_gradient_changes_the_vertical_pair() {
    let partial = tangent(false);
    // The s³ term flips sign from 3/10, and the ts⁶ resonance changes from 36/5.
    assert_eq!(partial[&(Wave(0, 2), 1, 3, 0)], ratio(-16, 5));
    assert_eq!(partial[&(Wave(0, 2), 1, 6, 1)], ratio(48, 5));
}
