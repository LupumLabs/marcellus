//! Definiteness certificate of an interval Hermitian matrix: a hand example,
//! the 81-node scalar relaxation pencils at 10 m/s, refusal below
//! the finite top, mutation controls and a differential check against an
//! exact statement of Lean `Certificate.Checks`.
use super::*;
use navier::free_surface::response::piecewise_flow::charge::radius::kernel::drift::definite::{
    ComplexIntervalV1, ComplexWordsV1, DefiniteAssessment, DefiniteCandidatesV1, DefiniteRefusal,
    HermitianBoxV1, IntervalWordsV1, evaluate_definite_certificate,
};
use proptest::prelude::*;
use std::sync::LazyLock;
use std::time::Instant;

/// Nodes of the shape grid `x_j = j / 5` on `[0, 16]`.
const NODES: usize = 81;

type Box81 = HermitianBoxV1<NODES>;
type Proposal81 = DefiniteCandidatesV1<NODES>;

fn rational(numerator: i64, denominator: i64) -> Q {
    Q::new(BigInt::from(numerator), BigInt::from(denominator))
}

fn floor_div(a: &BigInt, b: &BigInt) -> BigInt {
    let quotient = a / b;
    let exact = &quotient * b == *a;
    if !exact && ((a.sign() == Sign::Minus) != (b.sign() == Sign::Minus)) {
        quotient - 1
    } else {
        quotient
    }
}

fn ceil_div(a: &BigInt, b: &BigInt) -> BigInt {
    -floor_div(&-a, b)
}

fn power_of_two(bits: usize) -> BigInt {
    BigInt::from(1) << bits
}

/// Largest (`up` false) or smallest binary64 value on the side of `x`;
/// normal range only, which the benchmark data respect.
fn outward(x: &Q, up: bool) -> f64 {
    let zero = q(0);
    if *x == zero {
        return 0.0;
    }
    if *x < zero {
        return -outward(&-x, !up);
    }
    let (n, d) = (x.numer(), x.denom());
    let mut shift = 53 + d.bits() as i64 - n.bits() as i64;
    loop {
        let (top, bottom) = if shift >= 0 {
            (n << shift as usize, d.clone())
        } else {
            (n.clone(), d << (-shift) as usize)
        };
        let m = if up {
            ceil_div(&top, &bottom)
        } else {
            floor_div(&top, &bottom)
        };
        if m.bits() > 53 && !(up && m == power_of_two(53)) {
            shift -= 1;
        } else if m.bits() < 53 {
            shift += 1;
        } else {
            let mantissa = u64::try_from(&m).unwrap() as f64;
            let value = mantissa * 2.0_f64.powi(-(shift as i32));
            let exact = Q::from_float(value).unwrap();
            assert!(if up { &exact >= x } else { &exact <= x });
            return value;
        }
    }
}

pub(super) fn below(x: &Q) -> u64 {
    outward(x, false).to_bits()
}

pub(super) fn above(x: &Q) -> u64 {
    outward(x, true).to_bits()
}

fn interval(lower: f64, upper: f64) -> IntervalWordsV1 {
    IntervalWordsV1 {
        lower: lower.to_bits(),
        upper: upper.to_bits(),
    }
}

pub(super) fn empty_box<const N: usize>() -> Box<HermitianBoxV1<N>> {
    Box::new(HermitianBoxV1 {
        floor: [0; N],
        lower: [[ComplexIntervalV1::ZERO; N]; N],
    })
}

fn empty_proposal<const N: usize>() -> Box<DefiniteCandidatesV1<N>> {
    Box::new(DefiniteCandidatesV1 {
        multipliers: [[ComplexWordsV1::ZERO; N]; N],
        pivots: [0; N],
    })
}

// ---------------------------------------------------------------------------
// Proposer: floats, outside the kernel.

pub(super) type Complex = (f64, f64);

fn times(a: Complex, b: Complex) -> Complex {
    (a.0 * b.0 - a.1 * b.1, a.0 * b.1 + a.1 * b.0)
}

fn conj(a: Complex) -> Complex {
    (a.0, -a.1)
}

fn middle(value: IntervalWordsV1) -> f64 {
    f64::from_bits(value.lower) / 2.0 + f64::from_bits(value.upper) / 2.0
}

/// The box's floors on the diagonal and interval midpoints off it.
fn center<const N: usize>(matrix: &HermitianBoxV1<N>) -> Vec<Vec<Complex>> {
    let mut h = vec![vec![(0.0, 0.0); N]; N];
    for (i, &diagonal) in matrix.floor.iter().enumerate() {
        let (before, after) = h.split_at_mut(i);
        let row = &mut after[0];
        row[i] = (f64::from_bits(diagonal), 0.0);
        for (j, earlier) in before.iter_mut().enumerate() {
            let cell = matrix.lower[i][j];
            row[j] = (middle(cell.real), middle(cell.imaginary));
            earlier[i] = conj(row[j]);
        }
    }
    h
}

pub(super) struct Factor {
    l: Vec<Vec<Complex>>,
    d: Vec<f64>,
    pub(super) positive: bool,
}

/// Floating `L D L*` of `h - tau I`. A pivot that is not positive is set to
/// zero with its column, so the proposal stays well formed.
pub(super) fn factor(h: &[Vec<Complex>], tau: f64) -> Factor {
    let n = h.len();
    let mut l = vec![vec![(0.0, 0.0); n]; n];
    let mut d = vec![0.0; n];
    let mut positive = true;
    for j in 0..n {
        let mut pivot = h[j][j].0 - tau;
        for k in 0..j {
            pivot -= d[k] * (l[j][k].0 * l[j][k].0 + l[j][k].1 * l[j][k].1);
        }
        if pivot <= 0.0 {
            positive = false;
            continue;
        }
        d[j] = pivot;
        for i in j + 1..n {
            let mut v = h[i][j];
            for k in 0..j {
                let t = times(l[i][k], conj(l[j][k]));
                v.0 -= d[k] * t.0;
                v.1 -= d[k] * t.1;
            }
            l[i][j] = (v.0 / pivot, v.1 / pivot);
        }
    }
    Factor { l, d, positive }
}

/// Solves `L D L* y = x`, skipping zero pivots.
fn solve(f: &Factor, x: &[Complex]) -> Vec<Complex> {
    let n = x.len();
    let mut z = x.to_vec();
    for i in 0..n {
        for k in 0..i {
            let t = times(f.l[i][k], z[k]);
            z[i] = (z[i].0 - t.0, z[i].1 - t.1);
        }
    }
    for (i, value) in z[..n].iter_mut().enumerate() {
        *value = if f.d[i] > 0.0 {
            (value.0 / f.d[i], value.1 / f.d[i])
        } else {
            (0.0, 0.0)
        };
    }
    for i in (0..n).rev() {
        for k in i + 1..n {
            let t = times(conj(f.l[k][i]), z[k]);
            z[i] = (z[i].0 - t.0, z[i].1 - t.1);
        }
    }
    z
}

/// Inverse iteration: the lowest eigenvector of `L D L*`, unit length.
fn lowest(f: &Factor) -> Vec<Complex> {
    let mut x = vec![(1.0, 0.0); f.d.len()];
    for _ in 0..12 {
        x = solve(f, &x);
        let norm = x.iter().map(|v| v.0 * v.0 + v.1 * v.1).sum::<f64>().sqrt();
        x = x.iter().map(|v| (v.0 / norm, v.1 / norm)).collect();
    }
    x
}

fn rayleigh(h: &[Vec<Complex>], x: &[Complex]) -> f64 {
    let mut s = 0.0;
    for i in 0..x.len() {
        for j in 0..x.len() {
            s += times(conj(x[i]), times(h[i][j], x[j])).0;
        }
    }
    s
}

/// A word of the proposal; magnitudes below `2^-200` are flushed to zero so
/// the common scale stays far inside the admitted 256 fractional bits.
fn proposed(value: f64) -> u64 {
    if value.abs() < 2.0_f64.powi(-200) {
        0
    } else {
        value.to_bits()
    }
}

fn words_of<const N: usize>(f: &Factor) -> Box<DefiniteCandidatesV1<N>> {
    let mut out = empty_proposal::<N>();
    for i in 0..N {
        out.pivots[i] = proposed(f.d[i]);
        for j in 0..i {
            out.multipliers[i][j] = ComplexWordsV1 {
                real: proposed(f.l[i][j].0),
                imaginary: proposed(f.l[i][j].1),
            };
        }
    }
    out
}

/// Untrusted proposal: the floating factor of the box center shifted by
/// half its smallest eigenvalue, estimated by inverse iteration.
pub(super) fn propose<const N: usize>(
    matrix: &HermitianBoxV1<N>,
) -> (Box<DefiniteCandidatesV1<N>>, Factor) {
    let h = center(matrix);
    let plain = factor(&h, 0.0);
    if !plain.positive {
        return (words_of(&plain), plain);
    }
    let x = lowest(&plain);
    let shifted = factor(&h, rayleigh(&h, &x) / 2.0);
    (words_of(&shifted), shifted)
}

// ---------------------------------------------------------------------------
// Exact statement of Lean `Certificate.Checks`, in integers at `2^-3F`.

/// Exact `(signed odd mantissa, power)` of a finite binary64 word.
fn dyadic(bits: u64) -> (BigInt, i32) {
    let value = f64::from_bits(bits);
    assert!(value.is_finite());
    if value == 0.0 {
        return (BigInt::from(0), 0);
    }
    let field = ((bits >> 52) & 0x7ff) as i32;
    let fraction = bits & ((1_u64 << 52) - 1);
    let (mut mantissa, mut power) = if field == 0 {
        (fraction, -1074)
    } else {
        (fraction | (1_u64 << 52), field - 1075)
    };
    while mantissa & 1 == 0 {
        mantissa >>= 1;
        power += 1;
    }
    let m = BigInt::from(mantissa);
    (if value < 0.0 { -m } else { m }, power)
}

struct Verdict {
    /// `None` when every check holds; else the first failing row.
    failing: Option<usize>,
    /// `min_i (floor_i - P_ii - demand_i)`.
    slack: f64,
    /// `max_i demand_i`.
    demand: f64,
}

fn oracle<const N: usize>(
    matrix: &HermitianBoxV1<N>,
    proposal: &DefiniteCandidatesV1<N>,
) -> Verdict {
    let mut words = vec![];
    for i in 0..N {
        words.push(matrix.floor[i]);
        words.push(proposal.pivots[i]);
        for j in 0..i {
            let c = matrix.lower[i][j];
            let l = proposal.multipliers[i][j];
            words.extend([
                c.real.lower,
                c.real.upper,
                c.imaginary.lower,
                c.imaginary.upper,
            ]);
            words.extend([l.real, l.imaginary]);
        }
    }
    let f = words
        .iter()
        .map(|w| -dyadic(*w).1)
        .max()
        .unwrap_or(0)
        .max(0) as usize;
    let at = |bits: u64, scale: usize| {
        let (m, p) = dyadic(bits);
        m << (p + scale as i32) as usize
    };
    let d: Vec<BigInt> = (0..N).map(|k| at(proposal.pivots[k], f)).collect();
    let lr = |i: usize, k: usize| at(proposal.multipliers[i][k].real, f);
    let li = |i: usize, k: usize| at(proposal.multipliers[i][k].imaginary, f);
    let lift = power_of_two(f);
    let spread = |lo: &BigInt, hi: &BigInt, c: &BigInt| std::cmp::max(hi - c, c - lo);
    let mut off = vec![vec![BigInt::from(0); N]; N];
    for (i, row) in off.iter_mut().enumerate() {
        for j in 0..i {
            let mut re = &d[j] * lr(i, j) * &lift;
            let mut im = &d[j] * li(i, j) * &lift;
            for (k, pivot) in d.iter().enumerate().take(j) {
                re += pivot * (lr(i, k) * lr(j, k) + li(i, k) * li(j, k));
                im += pivot * (li(i, k) * lr(j, k) - lr(i, k) * li(j, k));
            }
            let c = matrix.lower[i][j];
            row[j] = spread(&at(c.real.lower, 3 * f), &at(c.real.upper, 3 * f), &re)
                + spread(
                    &at(c.imaginary.lower, 3 * f),
                    &at(c.imaginary.upper, 3 * f),
                    &im,
                );
        }
    }
    let unit = power_of_two(3 * f);
    let real = |x: &BigInt| outward(&Q::new(x.clone(), unit.clone()), false);
    let mut failing = None;
    let mut slack = f64::INFINITY;
    let mut demand_top = 0.0_f64;
    for i in 0..N {
        let mut gram = &d[i] * &lift * &lift;
        for (k, pivot) in d.iter().enumerate().take(i) {
            gram += pivot * (lr(i, k) * lr(i, k) + li(i, k) * li(i, k));
        }
        let residual = at(matrix.floor[i], 3 * f) - gram;
        let demand: BigInt = (0..i).map(|j| off[i][j].clone()).sum::<BigInt>()
            + (i + 1..N).map(|j| off[j][i].clone()).sum::<BigInt>();
        let negative = d[i].sign() == Sign::Minus;
        if failing.is_none() && (negative || demand > residual) {
            failing = Some(i);
        }
        slack = slack.min(real(&(residual - &demand)));
        demand_top = demand_top.max(real(&demand));
    }
    Verdict {
        failing,
        slack,
        demand: demand_top,
    }
}

// ---------------------------------------------------------------------------
// Shape data from the exact formulas using a 300-term erfc
// series with the first omitted term as tail, Machin pi, integers over
// `2^160` with floor and ceiling.

const SCALE: usize = 160;

pub(super) type Enclosure = [BigInt; 2];

pub(super) fn unit160() -> BigInt {
    power_of_two(SCALE)
}

fn rat(x: &Q) -> Enclosure {
    let v = x.numer() << SCALE;
    [floor_div(&v, x.denom()), ceil_div(&v, x.denom())]
}

fn add(a: &Enclosure, b: &Enclosure) -> Enclosure {
    [&a[0] + &b[0], &a[1] + &b[1]]
}

fn sub(a: &Enclosure, b: &Enclosure) -> Enclosure {
    [&a[0] - &b[1], &a[1] - &b[0]]
}

fn mul(a: &Enclosure, b: &Enclosure) -> Enclosure {
    let c = [&a[0] * &b[0], &a[0] * &b[1], &a[1] * &b[0], &a[1] * &b[1]];
    let lo = c.iter().min().unwrap();
    let hi = c.iter().max().unwrap();
    [floor_div(lo, &unit160()), ceil_div(hi, &unit160())]
}

fn scale(a: &Enclosure, x: &Q) -> Enclosure {
    mul(a, &rat(x))
}

fn zero_enclosure() -> Enclosure {
    [BigInt::from(0), BigInt::from(0)]
}

/// `arctan(1 / n)` by 120 alternating terms and the first omitted one.
pub(super) fn arctan_inverse(n: i64) -> [Q; 2] {
    let n = BigInt::from(n);
    let mut sum = q(0);
    for j in 0..120_u32 {
        let term = Q::new(BigInt::from(1), BigInt::from(2 * j + 1) * n.pow(2 * j + 1));
        if j % 2 == 0 {
            sum += term;
        } else {
            sum -= term;
        }
    }
    let error = Q::new(BigInt::from(1), BigInt::from(241) * n.pow(241));
    [&sum - &error, &sum + &error]
}

/// The package's enclosure of `1 / sqrt(pi)`.
pub(super) fn inverse_root_pi() -> Enclosure {
    let a = arctan_inverse(5);
    let b = arctan_inverse(239);
    let pi = [q(16) * &a[0] - q(4) * &b[1], q(16) * &a[1] - q(4) * &b[0]];
    let square = unit160() * unit160();
    let lo = floor_div(&(&square * pi[1].denom()), pi[1].numer()).sqrt();
    let hi = floor_div(&(&square * pi[0].denom()), pi[0].numer()).sqrt() + 1;
    [lo, hi]
}

/// The package's `primitive[i][m]`, enclosing `F_m(i / 5)`. The series is
/// summed in integers over `2^(160 + 96)` with every term floored and
/// ceiled; the package's exact rational sum then rounds to the same words
/// unless it lies within `2^-96` units of a word boundary, which is asserted
/// not to happen.
pub(super) fn primitive(i: u64, m: u32, inverse_root: &Enclosure) -> Enclosure {
    let x = rational(i as i64, 5);
    let lead = rat(&(x.pow(m as i32 + 1) / q(m as i64 + 1)));
    if i == 0 {
        return sub(&lead, &mul(inverse_root, &zero_enclosure()));
    }
    const GUARD: usize = 96;
    let fine = SCALE + GUARD;
    let mut numerator = BigInt::from(i).pow(m + 2);
    let mut base = BigInt::from(5).pow(m + 2);
    let mut sum = zero_enclosure();
    let mut tail = zero_enclosure();
    for j in 0..=300_u64 {
        if j > 0 {
            numerator *= i * i;
            base *= 100 * j;
        }
        let denominator = &base * (2 * j + 1) * (u64::from(m) + 2 * j + 2);
        let lifted = &numerator << fine;
        let term = if lifted.bits() + 1 < denominator.bits() {
            [BigInt::from(0), BigInt::from(1)]
        } else {
            [
                floor_div(&lifted, &denominator),
                ceil_div(&lifted, &denominator),
            ]
        };
        if j == 300 {
            tail = term;
        } else if j % 2 == 0 {
            sum = [&sum[0] + &term[0], &sum[1] + &term[1]];
        } else {
            sum = [&sum[0] - &term[1], &sum[1] - &term[0]];
        }
    }
    let coarse = power_of_two(GUARD);
    let low = [
        floor_div(&(&sum[0] - &tail[1]), &coarse),
        floor_div(&(&sum[1] - &tail[0]), &coarse),
    ];
    let high = [
        ceil_div(&(&sum[0] + &tail[0]), &coarse),
        ceil_div(&(&sum[1] + &tail[1]), &coarse),
    ];
    assert_eq!(
        low[0], low[1],
        "series floor undetermined at node {i}, moment {m}"
    );
    assert_eq!(
        high[0], high[1],
        "series ceiling undetermined at node {i}, moment {m}"
    );
    let series = [low[0].clone(), high[0].clone()];
    sub(&lead, &mul(inverse_root, &series))
}

fn binomial(m: u32, r: u32) -> i64 {
    (0..r).fold(1_i64, |c, k| c * (m - k) as i64 / (k + 1) as i64)
}

/// The skew coefficient intervals `B = (H - H^T) / 2`, `H_ij = int g phi_i
/// int_0^x phi_j`, `g = erfc(x / 2)`, as the package builds them.
fn build_shape() -> Vec<Vec<Enclosure>> {
    let n = NODES - 1;
    let inverse_root = inverse_root_pi();
    let prim: Vec<Vec<Enclosure>> = (0..=n as u64)
        .map(|i| (0..4).map(|m| primitive(i, m, &inverse_root)).collect())
        .collect();
    let dx = rational(1, 5);
    let half = rational(1, 2);
    let mut h = vec![vec![zero_enclosure(); NODES]; NODES];
    for i in 0..n {
        let a = q(i as i64) * &dx;
        let gm: Vec<Enclosure> = (0..4).map(|m| sub(&prim[i + 1][m], &prim[i][m])).collect();
        let lm: Vec<Enclosure> = (0..4_u32)
            .map(|m| {
                (0..=m).fold(zero_enclosure(), |s, r| {
                    let c = q(binomial(m, r)) * (-&a).pow((m - r) as i32);
                    add(&s, &scale(&gm[r as usize], &c))
                })
            })
            .collect();
        let integrate = |poly: &[Q]| {
            poly.iter()
                .enumerate()
                .fold(zero_enclosure(), |s, (r, c)| add(&s, &scale(&lm[r], c)))
        };
        let inv = q(1) / &dx;
        let inv2 = &inv * &inv;
        let j0 = integrate(&[q(1), -&inv]);
        let j1 = integrate(&[q(0), inv.clone()]);
        let (before, after) = h.split_at_mut(i + 1);
        for (j, (left, right)) in before[i][..i]
            .iter_mut()
            .zip(&mut after[0][..i])
            .enumerate()
        {
            let area = if j == 0 { &dx * &half } else { dx.clone() };
            *left = add(left, &scale(&j0, &area));
            *right = add(right, &scale(&j1, &area));
        }
        let c = if i > 0 { &dx * &half } else { q(0) };
        let three_halves = rational(3, 2);
        h[i][i] = add(
            &h[i][i],
            &integrate(&[
                c.clone(),
                q(1) - &c * &inv,
                -&three_halves * &inv,
                &half * &inv2,
            ]),
        );
        h[i + 1][i] = add(
            &h[i + 1][i],
            &integrate(&[q(0), &c * &inv, inv.clone(), -&half * &inv2]),
        );
        h[i][i + 1] = add(
            &h[i][i + 1],
            &integrate(&[q(0), q(0), &half * &inv, -&half * &inv2]),
        );
        h[i + 1][i + 1] = add(
            &h[i + 1][i + 1],
            &integrate(&[q(0), q(0), q(0), &half * &inv2]),
        );
    }
    (0..NODES)
        .map(|i| {
            (0..NODES)
                .map(|j| scale(&sub(&h[i][j], &h[j][i]), &half))
                .collect()
        })
        .collect()
}

pub(super) static SHAPE: LazyLock<Vec<Vec<Enclosure>>> = LazyLock::new(build_shape);

/// One scalar relaxation pencil `lambda M + (d / t) K + i a B` at `S = 147`
/// (10 m/s), `alpha = 7/10`, `nu = 10^-6`: the box handed to the row and
/// the exact data it encloses.
struct Pencil {
    matrix: Box<Box81>,
    /// Exact real part of entry `(i, j)`, `j <= i`.
    real: Vec<Vec<Q>>,
    /// The package's imaginary enclosure of entry `(i, j)`, over `2^160`.
    imaginary: Vec<Vec<Enclosure>>,
}

fn pencil(t: &Q, d: &Q, lambda: &Q) -> Pencil {
    let shape = &*SHAPE;
    let n = NODES - 1;
    let dx = rational(1, 5);
    let nu_t = rational(1, 1_000_000) * t;
    let root = (nu_t.numer() * unit160() * unit160() / nu_t.denom()).sqrt();
    let a = scale(&[root.clone(), root + 1], &(rational(7, 10) * q(147)));
    let b = d / t;
    let mut matrix = empty_box::<NODES>();
    let mut real = vec![vec![q(0); NODES]; NODES];
    let mut imaginary = vec![vec![zero_enclosure(); NODES]; NODES];
    for i in 0..NODES {
        for j in 0..=i {
            let end = i == 0 || i == n;
            let (m, k) = if i == j {
                let weight = if end { q(1) } else { q(2) };
                (&dx / q(3) * &weight, weight / &dx)
            } else if i == j + 1 {
                (&dx / q(6), -(q(1) / &dx))
            } else {
                (q(0), q(0))
            };
            real[i][j] = lambda * m + &b * k;
            imaginary[i][j] = mul(&a, &shape[i][j]);
        }
        matrix.floor[i] = below(&real[i][i]);
        for j in 0..i {
            let im = &imaginary[i][j];
            matrix.lower[i][j] = ComplexIntervalV1 {
                real: IntervalWordsV1 {
                    lower: below(&real[i][j]),
                    upper: above(&real[i][j]),
                },
                imaginary: IntervalWordsV1 {
                    lower: below(&Q::new(im[0].clone(), unit160())),
                    upper: above(&Q::new(im[1].clone(), unit160())),
                },
            };
        }
    }
    Pencil {
        matrix,
        real,
        imaginary,
    }
}

/// Exact upper bound of `re (x* A x)` over every `A` the pencil encloses.
fn form_upper(p: &Pencil, x: &[Complex]) -> Q {
    let x: Vec<[Q; 2]> = x
        .iter()
        .map(|v| [Q::from_float(v.0).unwrap(), Q::from_float(v.1).unwrap()])
        .collect();
    let mut s = q(0);
    for i in 0..NODES {
        s += &p.real[i][i] * (&x[i][0] * &x[i][0] + &x[i][1] * &x[i][1]);
        for j in 0..i {
            let cr = &x[i][0] * &x[j][0] + &x[i][1] * &x[j][1];
            let ci = &x[i][0] * &x[j][1] - &x[i][1] * &x[j][0];
            let lo = Q::new(p.imaginary[i][j][0].clone(), unit160());
            let hi = Q::new(p.imaginary[i][j][1].clone(), unit160());
            let worst = std::cmp::max(-&lo * &ci, -&hi * &ci);
            s += q(2) * (&p.real[i][j] * cr + worst);
        }
    }
    s
}

fn evaluate<'m>(
    matrix: &'m Box81,
    proposal: &Proposal81,
) -> Result<DefiniteAssessment<'m, NODES>, DefiniteRefusal> {
    let start = Instant::now();
    let run = evaluate_definite_certificate(matrix, proposal);
    let elapsed = start.elapsed();
    if let Ok(assessment) = &run {
        let s = assessment.statistics();
        eprintln!(
            "definite row: {elapsed:?}, F = {}, bits {}, operations {}, limb work {}",
            assessment.fractional_bits(),
            s.maximum_intermediate_bits,
            s.arithmetic_operations,
            s.limb_work
        );
    } else {
        eprintln!(
            "definite row: {elapsed:?}, {run:?}",
            run = run.as_ref().err()
        );
    }
    run
}

/// `finite_upper` of cells 7, 31, 63 of `sharp_certificate.json`, at
/// `t = 1, 4, 8`, `d = 49/100`, `S = 147`.
const CERTIFIED: [(i64, i64, i64); 3] = [
    (1, 74_267, 1_000_000_000),
    (4, 954_329, 500_000_000),
    (8, 14_597_331, 1_000_000_000),
];

/// The package's `sharp_shape_intervals.json` (sha256 0917d669...),
/// entries `B[i][j]` over `2^160`.
const PUBLISHED: [(usize, usize, &str, &str); 6] = [
    (
        1,
        0,
        "10675493144685394369454383586526029892194761680",
        "10675493144685394369454383586526029892194761721",
    ),
    (
        2,
        1,
        "20704144477507619992953579897012980545567757929",
        "20704144477507619992953579897012980545567758137",
    ),
    (
        40,
        39,
        "418408461183626876715840737020630932321",
        "418408461183626876715840737020631576555",
    ),
    (
        40,
        10,
        "475874259392285177070756634175555464507",
        "475874259392285177070756634175555464845",
    ),
    (80, 79, "237366929823853728", "237366929834514605"),
    (80, 0, "151207531750532653", "151207531750532992"),
];

#[test]
fn shape_reproduces_the_published_intervals() {
    let shape = &*SHAPE;
    for (i, j, lo, hi) in PUBLISHED {
        assert_eq!(shape[i][j][0].to_string(), lo, "B[{i}][{j}] lower");
        assert_eq!(shape[i][j][1].to_string(), hi, "B[{i}][{j}] upper");
        assert_eq!(shape[j][i], [-&shape[i][j][1], -&shape[i][j][0]]);
    }
}

// ---------------------------------------------------------------------------
// Hand example. `L = [1; (1+i)/2, 1; 1/4, (1-i)/8, 1]`, `D = (4, 4, 37/8)`
// give `L D L*` with lower entries `2 + 2i`, `1`, `1 - i` and diagonal
// `4, 6, 5`. The box adds `1/4` to the diagonal and `1/64` of slack to every
// part, so the residual centre is `I/4`: each `u_ij` is `2/64`, each row
// demand `1/16`, each residual floor `1/4`, slack `3/16`.

fn hand() -> (Box<HermitianBoxV1<3>>, Box<DefiniteCandidatesV1<3>>) {
    let mut matrix = empty_box::<3>();
    matrix.floor = [4.25_f64.to_bits(), 6.25_f64.to_bits(), 5.25_f64.to_bits()];
    let r = 1.0 / 64.0;
    let entry = |re: f64, im: f64| ComplexIntervalV1 {
        real: interval(re - r, re + r),
        imaginary: interval(im - r, im + r),
    };
    matrix.lower[1][0] = entry(2.0, 2.0);
    matrix.lower[2][0] = entry(1.0, 0.0);
    matrix.lower[2][1] = entry(1.0, -1.0);
    let mut proposal = empty_proposal::<3>();
    let l = |re: f64, im: f64| ComplexWordsV1 {
        real: re.to_bits(),
        imaginary: im.to_bits(),
    };
    proposal.multipliers[1][0] = l(0.5, 0.5);
    proposal.multipliers[2][0] = l(0.25, 0.0);
    proposal.multipliers[2][1] = l(0.125, -0.125);
    proposal.pivots = [4.0_f64.to_bits(), 4.0_f64.to_bits(), 4.625_f64.to_bits()];
    (matrix, proposal)
}

#[test]
fn hand_example_accepts_with_the_slack_computed_by_hand() {
    let (matrix, proposal) = hand();
    let assessment = evaluate_definite_certificate(&matrix, &proposal).unwrap();
    assert!(std::ptr::eq(assessment.matrix(), &*matrix));
    let verdict = oracle(&matrix, &proposal);
    assert!(verdict.failing.is_none());
    assert_eq!(verdict.slack, 3.0 / 16.0);
    assert_eq!(verdict.demand, 1.0 / 16.0);
    // The point box of `L D L*` itself is accepted with zero slack.
    let mut point = matrix.clone();
    point.floor = [4.0_f64.to_bits(), 6.0_f64.to_bits(), 5.0_f64.to_bits()];
    for (i, j, re, im) in [(1, 0, 2.0, 2.0), (2, 0, 1.0, 0.0), (2, 1, 1.0, -1.0)] {
        point.lower[i][j] = ComplexIntervalV1 {
            real: interval(re, re),
            imaginary: interval(im, im),
        };
    }
    assert!(evaluate_definite_certificate(&point, &proposal).is_ok());
    assert_eq!(oracle(&point, &proposal).slack, 0.0);
}

#[test]
fn hand_example_refuses_each_failing_check_with_its_row() {
    let (matrix, proposal) = hand();
    let refuse = |m: &HermitianBoxV1<3>, p: &DefiniteCandidatesV1<3>| {
        evaluate_definite_certificate(m, p).unwrap_err()
    };
    let mut low = matrix.clone();
    low.floor[2] = 5.0_f64.to_bits();
    assert!(matches!(
        refuse(&low, &proposal),
        DefiniteRefusal::Undominated(2)
    ));
    assert_eq!(oracle(&low, &proposal).failing, Some(2));
    let mut wide = matrix.clone();
    wide.lower[1][0].real = interval(1.5, 2.5);
    assert!(matches!(
        refuse(&wide, &proposal),
        DefiniteRefusal::Undominated(0)
    ));
    let mut inverted = matrix.clone();
    inverted.lower[2][1].imaginary = interval(-0.99, -1.01);
    assert!(matches!(
        refuse(&inverted, &proposal),
        DefiniteRefusal::Inverted(2)
    ));
    let mut negative = proposal.clone();
    negative.pivots[1] = (-4.0_f64).to_bits();
    assert!(matches!(
        refuse(&matrix, &negative),
        DefiniteRefusal::NegativePivot(1)
    ));
    let mut nonfinite = proposal.clone();
    nonfinite.multipliers[1][0].real = f64::NAN.to_bits();
    assert!(matches!(
        refuse(&matrix, &nonfinite),
        DefiniteRefusal::Nonfinite(1)
    ));
    let mut unused = proposal.clone();
    unused.multipliers[0][1].real = 1.0_f64.to_bits();
    assert!(matches!(
        refuse(&matrix, &unused),
        DefiniteRefusal::Unused(0)
    ));
    let mut diagonal = matrix.clone();
    diagonal.lower[1][1].imaginary = interval(0.0, 1.0);
    assert!(matches!(
        refuse(&diagonal, &proposal),
        DefiniteRefusal::Unused(1)
    ));
    let mut fine = proposal.clone();
    fine.multipliers[2][0].imaginary = 2.0_f64.powi(-300).to_bits();
    assert!(matches!(
        refuse(&matrix, &fine),
        DefiniteRefusal::InputCapacity
    ));
    // An indefinite box admits no proposal: `x = (1, -1, 0)` gives
    // `x* A x <= 4.25 + 6.25 - 2 (2 - 1/64) < 0` once the diagonal drops by 4.
    let mut indefinite = matrix.clone();
    indefinite.floor = [0.25_f64.to_bits(), 2.25_f64.to_bits(), 1.25_f64.to_bits()];
    let (guess, _) = propose(&indefinite);
    assert!(evaluate_definite_certificate(&indefinite, &guess).is_err());
}

/// Capacity boundary of the admission: words with exactly 256 fractional
/// bits and with exactly 64 integer bits pass, in one box, inside the
/// 1024-bit register; one more bit of either refuses.
#[test]
fn admission_accepts_the_capacity_boundary_and_refuses_beyond() {
    let (matrix, proposal) = hand();
    let mut fine = proposal.clone();
    fine.multipliers[2][0].imaginary = 2.0_f64.powi(-256).to_bits();
    let mut wide = matrix.clone();
    // `0x1.fffffffffffffp63`: 53-bit mantissa at power 11, top bit 63.
    wide.floor[0] = (2.0_f64.powi(64) - 2048.0).to_bits();
    let assessment = evaluate_definite_certificate(&wide, &fine).unwrap();
    assert_eq!(assessment.fractional_bits(), 256);
    let bits = assessment.statistics().maximum_intermediate_bits;
    eprintln!("boundary box: F = 256, 64 integer bits, largest intermediate {bits} bits");
    assert!(bits <= 1024);
    assert!(oracle(&wide, &fine).failing.is_none());
    let mut finer = fine.clone();
    finer.multipliers[2][0].imaginary = 2.0_f64.powi(-257).to_bits();
    assert!(matches!(
        evaluate_definite_certificate(&wide, &finer),
        Err(DefiniteRefusal::InputCapacity)
    ));
    let mut wider = wide.clone();
    wider.floor[0] = 2.0_f64.powi(64).to_bits();
    assert!(matches!(
        evaluate_definite_certificate(&wider, &fine),
        Err(DefiniteRefusal::InputCapacity)
    ));
}

// ---------------------------------------------------------------------------
// The scalar relaxation drops every `q`-dependent term, so one
// pencil serves modes (1,0) and (1,2) alike (`alpha = 7/10` for both).

fn certified(index: usize) -> Pencil {
    let (t, numerator, denominator) = CERTIFIED[index];
    pencil(&q(t), &rational(49, 100), &rational(numerator, denominator))
}

#[test]
fn cells_accept_at_their_certified_finite_tops() {
    for (index, &(t, _, _)) in CERTIFIED.iter().enumerate() {
        let cell = certified(index);
        let (proposal, _) = propose(&cell.matrix);
        let assessment = evaluate(&cell.matrix, &proposal).unwrap();
        assert!(assessment.statistics().maximum_intermediate_bits < 1024);
        let verdict = oracle(&cell.matrix, &proposal);
        assert!(verdict.failing.is_none());
        eprintln!(
            "t = {t}: slack {:e}, largest demand {:e}",
            verdict.slack, verdict.demand
        );
        assert!(verdict.demand < verdict.slack * 1e-5);
    }
}

/// At `t = 8` the row accepts `0.014597230585`, `6e-13` above the floating
/// top `0.0145972305844`, and refuses `0.014597230583` and the block top
/// `0.0143579`; below the top an exact vector proves `x* A x < 0` for every
/// matrix of the box, so no proposal can pass there.
#[test]
fn refuses_below_the_finite_top_at_eight_seconds() {
    let t = q(8);
    let d = rational(49, 100);
    let sharp = pencil(&t, &d, &rational(14_597_230_585, 1_000_000_000_000));
    let (proposal, factor) = propose(&sharp.matrix);
    assert!(evaluate(&sharp.matrix, &proposal).is_ok());
    assert!(oracle(&sharp.matrix, &proposal).failing.is_none());
    let x = lowest(&factor);
    assert!(form_upper(&sharp, &x) > q(0));
    for (numerator, denominator) in [(14_597_230_583, 1_000_000_000_000), (143_579, 10_000_000)] {
        let cell = pencil(&t, &d, &rational(numerator, denominator));
        assert!(
            form_upper(&cell, &x) < q(0),
            "no witness at {numerator}/{denominator}"
        );
        let (guess, _) = propose(&cell.matrix);
        let refusal = evaluate(&cell.matrix, &guess).unwrap_err();
        assert!(matches!(refusal, DefiniteRefusal::Undominated(_)));
        assert!(oracle(&cell.matrix, &guess).failing.is_some());
    }
}

#[test]
fn mutations_refuse_with_their_variant() {
    let cell = certified(2);
    let (proposal, _) = propose(&cell.matrix);
    let expect = |m: &Box81, p: &Proposal81| {
        let refusal = evaluate_definite_certificate(m, p).unwrap_err();
        let row = oracle(m, p).failing;
        (refusal, row)
    };
    // One multiplier word, raised by a part in a thousand.
    let mut moved = proposal.clone();
    let value = f64::from_bits(moved.multipliers[40][39].real);
    moved.multipliers[40][39].real = (value * 1.001).to_bits();
    let (refusal, row) = expect(&cell.matrix, &moved);
    assert!(matches!(refusal, DefiniteRefusal::Undominated(r) if Some(r) == row));
    // One pivot word made negative.
    let mut negative = proposal.clone();
    negative.pivots[20] = (-f64::from_bits(negative.pivots[20])).to_bits();
    assert!(matches!(
        evaluate_definite_certificate(&cell.matrix, &negative),
        Err(DefiniteRefusal::NegativePivot(20))
    ));
    // One interval endpoint: moved outward by `10^-6`, then past the other.
    let mut widened = cell.matrix.clone();
    let lower = f64::from_bits(widened.lower[50][10].real.lower);
    widened.lower[50][10].real.lower = (lower - 1e-6).to_bits();
    let (refusal, row) = expect(&widened, &proposal);
    assert!(matches!(refusal, DefiniteRefusal::Undominated(r) if Some(r) == row));
    let mut inverted = cell.matrix.clone();
    let cell_50 = inverted.lower[50][10].imaginary;
    inverted.lower[50][10].imaginary = IntervalWordsV1 {
        lower: cell_50.upper,
        upper: (f64::from_bits(cell_50.lower) - 1e-9).to_bits(),
    };
    assert!(matches!(
        evaluate_definite_certificate(&inverted, &proposal),
        Err(DefiniteRefusal::Inverted(50))
    ));
    // Rows 30 and 31 of `L` exchanged on their common columns.
    let mut swapped = proposal.clone();
    for j in 0..30 {
        let first = swapped.multipliers[30][j];
        swapped.multipliers[30][j] = swapped.multipliers[31][j];
        swapped.multipliers[31][j] = first;
    }
    let (refusal, row) = expect(&cell.matrix, &swapped);
    assert!(matches!(refusal, DefiniteRefusal::Undominated(r) if Some(r) == row));
}

// ---------------------------------------------------------------------------
// Differential check on random small boxes and proposals.

fn small_word() -> impl Strategy<Value = f64> {
    (-64_i64..=64, -6_i32..=2).prop_map(|(m, e)| m as f64 * 2.0_f64.powi(e))
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]
    #[test]
    fn kernel_and_exact_statement_agree_on_random_boxes(
        floors in proptest::collection::vec(0_i64..=64, 4),
        centres in proptest::collection::vec((small_word(), small_word()), 6),
        radius in 0_i32..=6,
        noise in proptest::collection::vec((small_word(), small_word()), 6),
        jitter in 0_i32..=12,
        flip in proptest::bool::ANY,
    ) {
        let mut matrix = empty_box::<4>();
        let r = 2.0_f64.powi(-radius - 4);
        let mut cell = 0;
        for (i, row) in matrix.lower.iter_mut().enumerate() {
            for slot in row.iter_mut().take(i) {
                let (re, im) = centres[cell];
                *slot = ComplexIntervalV1 {
                    real: interval(re / 8.0 - r, re / 8.0 + r),
                    imaginary: interval(im / 8.0 - r, im / 8.0 + r),
                };
                cell += 1;
            }
        }
        matrix.floor = std::array::from_fn(|i| (floors[i] as f64).to_bits());
        let (mut proposal, _) = propose(&matrix);
        let scale = 2.0_f64.powi(-jitter - 6);
        let mut cell = 0;
        for (i, row) in proposal.multipliers.iter_mut().enumerate() {
            for l in row.iter_mut().take(i) {
                l.real = (f64::from_bits(l.real) + noise[cell].0 * scale).to_bits();
                l.imaginary = (f64::from_bits(l.imaginary) + noise[cell].1 * scale).to_bits();
                cell += 1;
            }
        }
        if flip {
            proposal.pivots[3] = (-f64::from_bits(proposal.pivots[3]) - 1.0).to_bits();
        }
        let kernel = evaluate_definite_certificate(&matrix, &proposal);
        let exact = oracle(&matrix, &proposal);
        match (kernel, exact.failing) {
            (Ok(_), None) => {}
            (Err(DefiniteRefusal::NegativePivot(r)), Some(s)) => prop_assert!(flip && r == 3 && s <= 3),
            (Err(DefiniteRefusal::Undominated(r)), Some(s)) => prop_assert_eq!(r, s),
            (kernel, exact) => prop_assert!(false, "kernel {:?}, exact {:?}", kernel.err(), exact),
        }
    }
}
