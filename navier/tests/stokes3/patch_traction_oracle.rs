//! Independent test-only 192-bit interval arithmetic and direct Taylor phases.
//! No production phase, patch weight, stress stencil or transform is called.
use num_bigint::BigInt;
use num_rational::BigRational as R;
use std::sync::LazyLock;

fn scale() -> BigInt {
    BigInt::from(1) << 192
}
fn floor(n: BigInt, d: &BigInt) -> BigInt {
    let q = &n / d;
    let r = &n % d;
    if n < BigInt::from(0) && r != BigInt::from(0) {
        q - 1
    } else {
        q
    }
}
fn ceil(n: BigInt, d: &BigInt) -> BigInt {
    -floor(-n, d)
}
pub fn r(n: i64, d: i64) -> R {
    R::new(n.into(), d.into())
}
#[derive(Debug, Clone)]
pub struct I {
    pub lo: BigInt,
    pub hi: BigInt,
}
impl I {
    pub fn rational(value: R) -> Self {
        Self {
            lo: floor(value.numer() * scale(), value.denom()),
            hi: ceil(value.numer() * scale(), value.denom()),
        }
    }
    pub fn integer(n: i64) -> Self {
        Self::rational(r(n, 1))
    }
    pub fn word(value: f64) -> Self {
        Self::rational(R::from_float(value).unwrap())
    }
    pub fn add(&self, other: &Self) -> Self {
        Self {
            lo: &self.lo + &other.lo,
            hi: &self.hi + &other.hi,
        }
    }
    pub fn neg(&self) -> Self {
        Self {
            lo: -&self.hi,
            hi: -&self.lo,
        }
    }
    pub fn sub(&self, other: &Self) -> Self {
        self.add(&other.neg())
    }
    pub fn mul(&self, other: &Self) -> Self {
        let p = [
            &self.lo * &other.lo,
            &self.lo * &other.hi,
            &self.hi * &other.lo,
            &self.hi * &other.hi,
        ];
        Self {
            lo: floor(p.iter().min().unwrap().clone(), &scale()),
            hi: ceil(p.iter().max().unwrap().clone(), &scale()),
        }
    }
    pub fn div(&self, other: &Self) -> Self {
        if other.hi < BigInt::from(0) {
            return self.neg().div(&other.neg());
        }
        assert!(other.lo > BigInt::from(0));
        let p = [
            (&self.lo, &other.lo),
            (&self.lo, &other.hi),
            (&self.hi, &other.lo),
            (&self.hi, &other.hi),
        ];
        Self {
            lo: p.iter().map(|(n, d)| floor(*n * scale(), d)).min().unwrap(),
            hi: p.iter().map(|(n, d)| ceil(*n * scale(), d)).max().unwrap(),
        }
    }
    pub fn bounds(&self) -> (R, R) {
        (
            R::new(self.lo.clone(), scale()),
            R::new(self.hi.clone(), scale()),
        )
    }
}
/// Display only. Acceptance predicates compare exact rational endpoints.
pub fn diagnostic(value: &R) -> f64 {
    value.numer().to_string().parse::<f64>().unwrap()
        / value.denom().to_string().parse::<f64>().unwrap()
}

static PI: LazyLock<I> = LazyLock::new(|| {
    fn atan(n: i64) -> (R, R) {
        let mut sum = r(0, 1);
        let mut power = BigInt::from(n);
        for k in 0..100_i64 {
            sum += R::new(
                BigInt::from(if k % 2 == 0 { 1 } else { -1 }),
                BigInt::from(2 * k + 1) * &power,
            );
            power *= n * n;
        }
        let pad = R::new(1.into(), BigInt::from(201) * power);
        (sum.clone() - &pad, sum + pad)
    }
    let (a, b) = atan(5);
    let (c, d) = atan(239);
    let lower = a * r(16, 1) - d * r(4, 1);
    let upper = b * r(16, 1) - c * r(4, 1);
    I {
        lo: floor(lower.numer() * scale(), lower.denom()),
        hi: ceil(upper.numer() * scale(), upper.denom()),
    }
});
pub fn pi() -> I {
    PI.clone()
}

pub fn trig(turn: R) -> [I; 2] {
    let whole = floor(turn.numer().clone(), turn.denom());
    let mut reduced = turn - R::from_integer(whole);
    if reduced > r(1, 2) {
        reduced -= r(1, 1);
    }
    if reduced == r(0, 1) {
        return [I::integer(1), I::integer(0)];
    }
    let x = pi().mul(&I::rational(reduced * r(2, 1)));
    let square = x.mul(&x);
    let mut cosine = I::integer(1);
    let mut sine = x.clone();
    let mut c = cosine.clone();
    let mut s = sine.clone();
    for k in 1..=40 {
        c = c.mul(&square).neg().div(&I::integer((2 * k - 1) * (2 * k)));
        s = s.mul(&square).neg().div(&I::integer((2 * k) * (2 * k + 1)));
        cosine = cosine.add(&c);
        sine = sine.add(&s);
    }
    // |x|<4, and 4^81/81!<2^-192: one unit covers both Taylor remainders.
    cosine.lo -= 1;
    cosine.hi += 1;
    sine.lo -= 1;
    sine.hi += 1;
    [cosine, sine]
}

pub fn weight(count: usize, index: usize, offset: i64, plane: R, span: Option<R>) -> I {
    let location = r(2 * index as i64 + offset, 2 * count as i64);
    let mut total = I::rational(span.clone().unwrap_or_else(|| r(1, 1)));
    for m in 1..=(count - 1) / 2 {
        if let Some(width) = &span {
            let periods = width * r(m as i64, 1);
            if periods.denom() == &BigInt::from(1) {
                continue;
            }
            let end = trig((plane.clone() + width - &location) * r(m as i64, 1))[1].clone();
            let start = trig((plane.clone() - &location) * r(m as i64, 1))[1].clone();
            total = total.add(&end.sub(&start).div(&pi().mul(&I::integer(m as i64))));
        } else {
            total = total
                .add(&trig((plane.clone() - &location) * r(m as i64, 1))[0].mul(&I::integer(2)));
        }
    }
    total.div(&I::integer(count as i64))
}

pub const LENGTHS: [f64; 3] = [2.0, 3.0, 5.0];
pub const EXACT_LENGTHS: [[i64; 2]; 3] = [[2, 1], [3, 1], [5, 1]];
pub const VISCOSITY: [i64; 2] = [1, 20];
type Mode = ([i64; 3], [[i64; 2]; 3], [i64; 2], [i64; 2]);
pub const MODES: [Mode; 3] = [
    ([1, 1, 1], [[1, 10], [-3, 10], [1, 4]], [1, 7], [1, 10]),
    ([1, -1, 2], [[1, 20], [9, 40], [1, 8]], [2, 9], [-7, 100]),
    ([2, 1, -1], [[1, 25], [-3, 50], [1, 10]], [3, 11], [1, 25]),
];
const AXIAL: [[i64; 2]; 3] = [[2, 25], [3, 50], [-1, 20]];
const AXIAL_PHASE: [[i64; 2]; 3] = [[1, 13], [2, 17], [3, 19]];
fn pair(value: [i64; 2]) -> R {
    r(value[0], value[1])
}
fn sinc(m: i64, span: R) -> I {
    let q = span * r(m, 1);
    if q == r(0, 1) {
        return I::integer(1);
    }
    if q.denom() == &BigInt::from(1) {
        return I::integer(0);
    }
    trig(q.clone() * r(1, 2))[1].div(&pi().mul(&I::rational(q)))
}
pub fn physical(axis: usize, negative: bool, plane: R, starts: [R; 2], spans: [R; 2]) -> [I; 3] {
    let tangents = [(axis + 1) % 3, (axis + 2) % 3];
    let mut middle = [r(0, 1), r(0, 1), r(0, 1)];
    middle[axis] = plane;
    for t in 0..2 {
        middle[tangents[t]] = &starts[t] + &spans[t] * r(1, 2);
    }
    let area = I::rational(
        r(LENGTHS[tangents[0]] as i64, 1)
            * r(LENGTHS[tangents[1]] as i64, 1)
            * &spans[0]
            * &spans[1],
    );
    let mut result = [I::integer(0), I::integer(0), I::integer(0)];
    for (k, v, phase, p) in MODES {
        let mut turn = pair(phase);
        for j in 0..3 {
            turn += r(k[j], 1) * &middle[j];
        }
        let integral = trig(turn)[0]
            .mul(&sinc(k[tangents[0]], spans[0].clone()))
            .mul(&sinc(k[tangents[1]], spans[1].clone()));
        for i in 0..3 {
            let coefficient = pi()
                .mul(&I::rational(
                    r(1, 10)
                        * (r(k[axis], LENGTHS[axis] as i64) * pair(v[i])
                            + pair(v[axis]) * r(k[i], LENGTHS[i] as i64)),
                ))
                .sub(&I::rational(if i == axis { pair(p) } else { r(0, 1) }));
            result[i] = result[i].add(&coefficient.mul(&integral));
        }
    }
    for j in 0..3 {
        let turn = &middle[j] + pair(AXIAL_PHASE[j]);
        let integral = trig(turn)[0]
            .mul(&sinc(i64::from(j == tangents[0]), spans[0].clone()))
            .mul(&sinc(i64::from(j == tangents[1]), spans[1].clone()));
        result[axis] = result[axis].sub(&I::rational(pair(AXIAL[j])).mul(&integral));
    }
    result.map(|value| {
        let value = value.mul(&area);
        if negative { value.neg() } else { value }
    })
}

/// Literal binding shared by both independent initial traction target consumers.
pub fn assert_fixture() {
    assert_eq!(LENGTHS, [2.0, 3.0, 5.0]);
    assert_eq!(EXACT_LENGTHS, [[2, 1], [3, 1], [5, 1]]);
    assert_eq!(VISCOSITY, [1, 20]);
    assert_eq!(
        MODES,
        [
            ([1, 1, 1], [[1, 10], [-3, 10], [1, 4]], [1, 7], [1, 10]),
            ([1, -1, 2], [[1, 20], [9, 40], [1, 8]], [2, 9], [-7, 100]),
            ([2, 1, -1], [[1, 25], [-3, 50], [1, 10]], [3, 11], [1, 25]),
        ]
    );
    assert_eq!(AXIAL, [[2, 25], [3, 50], [-1, 20]]);
    assert_eq!(AXIAL_PHASE, [[1, 13], [2, 17], [3, 19]]);
}

/// Independent targets for the fixed initial traction query. The nonlinear part
/// is the signed 512-bit certificate b03ff0d2..., not the new runtime result.
pub fn initial_targets(
    axis: usize,
    negative: bool,
    plane: R,
    starts: [R; 2],
    spans: [R; 2],
) -> ([I; 3], [I; 3]) {
    assert_fixture();
    assert_eq!(plane, r(7, 20));
    assert_eq!(starts, [r(9, 10), r(22, 25)]);
    assert_eq!(spans, [r(4, 15), r(6, 25)]);
    let linear = physical(axis, negative, plane, starts, spans);
    fn decimal(value: &str) -> R {
        let (whole, fraction) = value.split_once('.').unwrap();
        R::new(
            BigInt::parse_bytes(format!("{whole}{fraction}").as_bytes(), 10).unwrap(),
            BigInt::from(10).pow(fraction.len() as u32),
        )
    }
    let [lower, upper] = [
        [
            "0.037539495406374093509956756861",
            "0.037539495406374093509956756862",
        ],
        [
            "-0.035575382520032202195856220137",
            "-0.035575382520032202195856220136",
        ],
        [
            "-0.017211062507601101581372194812",
            "-0.017211062507601101581372194811",
        ],
    ][axis];
    let integral = I {
        lo: I::rational(decimal(lower)).lo,
        hi: I::rational(decimal(upper)).hi,
    };
    let mut nonlinear = linear.clone();
    nonlinear[axis] = nonlinear[axis].add(&if negative { integral } else { integral.neg() });
    (linear, nonlinear)
}

/// Exact distance bounds from decoded binary64 centres to an interval target.
/// No returned arithmetic radius is added to this direct word comparison.
pub fn squared_distance(centers: [f64; 3], target: &[I; 3]) -> (R, R) {
    let mut lower = r(0, 1);
    let mut upper = r(0, 1);
    for (center, truth) in centers.into_iter().zip(target) {
        let center = R::from_float(center).unwrap();
        let (lo, hi) = truth.bounds();
        let nearest = if center < lo {
            &lo - &center
        } else if center > hi {
            &center - &hi
        } else {
            r(0, 1)
        };
        let abs = |x: R| if x < r(0, 1) { -x } else { x };
        let farthest = abs(&center - lo).max(abs(hi - &center));
        lower += &nearest * &nearest;
        upper += &farthest * &farthest;
    }
    (lower, upper)
}

/// Native sample initialization only; this f64 routine is not an enclosing oracle.
/// The common force is -nu*Delta U + grad P, with nu=1/20 and no nonlinear compensation.
pub fn samples(shape: [usize; 3]) -> (Vec<f64>, Vec<f64>, Vec<f64>) {
    assert_fixture();
    let n: usize = shape.iter().product();
    let mut u = vec![0.0; 3 * n];
    let mut p = vec![0.0; n];
    let mut f = vec![0.0; 3 * n];
    let tau = std::f64::consts::TAU;
    let sinc = |x: f64| if x == 0.0 { 1.0 } else { x.sin() / x };
    for z in 0..shape[2] {
        for y in 0..shape[1] {
            for x in 0..shape[0] {
                let coordinates = [x, y, z];
                let cell = x + shape[0] * (y + shape[1] * z);
                for (k, v, phase, pressure) in MODES {
                    let wave = k.map(|m| m as f64);
                    let v = v.map(|v| v[0] as f64 / v[1] as f64);
                    let kappa = std::array::from_fn::<_, 3, _>(|a| tau * wave[a] / LENGTHS[a]);
                    let phase = phase[0] as f64 / phase[1] as f64;
                    let pressure = pressure[0] as f64 / pressure[1] as f64;
                    let center = phase
                        + (0..3)
                            .map(|a| wave[a] * (coordinates[a] as f64 + 0.5) / shape[a] as f64)
                            .sum::<f64>();
                    let average = (0..3)
                        .map(|a| sinc(std::f64::consts::PI * wave[a] / shape[a] as f64))
                        .product::<f64>();
                    p[cell] += pressure * (tau * center).cos() * average;
                    for a in 0..3 {
                        let face = center + wave[a] * 0.5 / shape[a] as f64;
                        let average = (0..3)
                            .filter(|j| *j != a)
                            .map(|j| sinc(std::f64::consts::PI * wave[j] / shape[j] as f64))
                            .product::<f64>();
                        u[a * n + cell] += v[a] * (tau * face).sin() * average;
                        let nu = VISCOSITY[0] as f64 / VISCOSITY[1] as f64;
                        f[a * n + cell] += (nu * kappa.iter().map(|v| v * v).sum::<f64>() * v[a]
                            - pressure * kappa[a])
                            * (tau * face).sin()
                            * average;
                    }
                }
                for a in 0..3 {
                    let amplitude = AXIAL[a][0] as f64 / AXIAL[a][1] as f64;
                    let phase = AXIAL_PHASE[a][0] as f64 / AXIAL_PHASE[a][1] as f64;
                    p[cell] += amplitude
                        * (tau * ((coordinates[a] as f64 + 0.5) / shape[a] as f64 + phase)).cos()
                        * sinc(std::f64::consts::PI / shape[a] as f64);
                    f[a * n + cell] -= amplitude * tau / LENGTHS[a]
                        * (tau * ((coordinates[a] as f64 + 1.0) / shape[a] as f64 + phase)).sin();
                }
            }
        }
    }
    let gauge = p[0];
    for value in &mut p {
        *value -= gauge;
    }
    (u, p, f)
}

/// Full-field native check of the declared common force -nu*Delta U+grad P.
/// This direct coordinate calculation contains no velocity-dependent transport.
/// It guards fixture use, not an enclosing bridge from libm words to exact data.
pub fn assert_stationary_forcing(shape: [usize; 3], actual: &[f64]) {
    assert_fixture();
    let cells = shape.into_iter().product::<usize>();
    assert_eq!(actual.len(), 3 * cells);
    let tau = std::f64::consts::TAU;
    let nu = VISCOSITY[0] as f64 / VISCOSITY[1] as f64;
    for (face, word) in actual.iter().enumerate() {
        let component = face / cells;
        let cell = face % cells;
        let coordinate = [
            cell % shape[0],
            cell / shape[0] % shape[1],
            cell / (shape[0] * shape[1]),
        ];
        let position: [f64; 3] = std::array::from_fn(|a| {
            (coordinate[a] as f64 + if a == component { 1.0 } else { 0.5 }) / shape[a] as f64
        });
        let mut expected = 0.0;
        for (frequency, velocity, phase, pressure) in MODES {
            let kappa: [f64; 3] = std::array::from_fn(|a| tau * frequency[a] as f64 / LENGTHS[a]);
            let angle = tau
                * (phase[0] as f64 / phase[1] as f64
                    + (0..3)
                        .map(|a| frequency[a] as f64 * position[a])
                        .sum::<f64>());
            let mut average = 1.0;
            for (a, count) in shape.into_iter().enumerate() {
                if a != component && frequency[a] != 0 {
                    let x = std::f64::consts::PI * frequency[a] as f64 / count as f64;
                    average *= x.sin() / x;
                }
            }
            let velocity = velocity[component][0] as f64 / velocity[component][1] as f64;
            let pressure = pressure[0] as f64 / pressure[1] as f64;
            expected += (nu * kappa.into_iter().map(|x| x * x).sum::<f64>() * velocity
                - pressure * kappa[component])
                * angle.sin()
                * average;
        }
        let amplitude = AXIAL[component][0] as f64 / AXIAL[component][1] as f64;
        let phase = AXIAL_PHASE[component][0] as f64 / AXIAL_PHASE[component][1] as f64;
        expected -=
            amplitude * tau / LENGTHS[component] * (tau * (position[component] + phase)).sin();
        assert!(
            (*word - expected).abs() <= 8e-14 * (1.0 + expected.abs()),
            "common forcing mismatch at {face}: {word} vs {expected}"
        );
    }
}
