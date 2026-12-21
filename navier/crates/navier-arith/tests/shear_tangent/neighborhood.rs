//! Full residuals around B_z = -(10/3) exp(-s) cos y. Scalar coefficients
//! at (j,1) have phase i^(j-1). Store m⊥·λ_m with phase i^(j+1) at
//! vertical frequencies 0 and 2. Negative vertical rows follow by reality.

use super::{FINE, I, Margin, SCALE};
use navier_arith::hom_poly::HomStatus;

const CELLS: i64 = 192;
const DEG: usize = 8;
const BAND: i64 = 10;
const ZERO: [I; DEG + 1] = [I::ZERO; DEG + 1];
type Poly = [I; DEG + 1];
type Source = [I; 2 * DEG + 1];

fn int(n: i64) -> I {
    I::integer(n)
}

fn magnitude(x: I) -> I {
    I::point(x.upper().max((I::ZERO - x).upper()))
}

fn sum(xs: impl IntoIterator<Item = I>) -> I {
    xs.into_iter().fold(I::ZERO, |a, b| a + b)
}

fn maximum(x: I, y: I) -> I {
    I::point(x.upper().max(y.upper()))
}

// Polynomial in the local time fraction. Unknowns are exact grid points.
// Reflected coefficients use only sums and products by small integers.
struct Field {
    radius: i64,
    rows: Vec<Poly>,
}

impl Field {
    fn new(radius: i64, initial: impl Fn(i64) -> I) -> Self {
        let rows = (-radius..=radius)
            .map(|j| {
                let mut p = ZERO;
                p[0] = initial(j);
                p
            })
            .collect();
        Self { radius, rows }
    }

    fn at(&self, j: i64) -> &Poly {
        if j.abs() > self.radius {
            &ZERO
        } else {
            &self.rows[(j + self.radius) as usize]
        }
    }

    fn end(&self, j: i64) -> I {
        sum(*self.at(j))
    }

    fn reflected(&self) -> Self {
        let rows = self
            .rows
            .iter()
            .map(|p| {
                // Horner substitution x ↦ 1-x.
                let mut q = ZERO;
                for c in p.iter().rev() {
                    for k in (1..=DEG).rev() {
                        q[k] = q[k] - q[k - 1];
                    }
                    q[0] = q[0] + *c;
                }
                q
            })
            .collect();
        Self {
            radius: self.radius,
            rows,
        }
    }

    fn norm(&self, eq: Equation) -> I {
        sum((-self.radius..=self.radius)
            .map(|j| eq.weight(j) * sum(self.at(j).iter().copied().map(magnitude))))
    }
}

#[derive(Clone, Copy)]
enum Equation {
    Detector,
    Total,
    CurlZero,
    CurlTwo,
}

impl Equation {
    fn weight(self, j: i64) -> I {
        match self {
            Self::Detector | Self::Total => int(2 * (1 + j.abs())),
            Self::CurlZero => I::ONE,
            Self::CurlTwo => int(2),
        }
    }

    fn rate(self, j: i64) -> i64 {
        j * j
            + match self {
                Self::Detector | Self::Total => 1,
                Self::CurlZero => 0,
                Self::CurlTwo => 4,
            }
    }

    // Incoming shifts after factoring out (5/3) exp(-s). In the curl
    // equation, projection and both velocity terms give (|m|²-1)/|k|².
    fn shift(self, j: i64, d: i64) -> I {
        match self {
            Self::Detector => int(-d),
            Self::Total => int(d),
            Self::CurlZero => I::ZERO,
            Self::CurlTwo => int(-2 * d * (self.rate(j) - 1)) / int(self.rate(j - d)),
        }
    }
}

struct Cell {
    h: I,
    forward: Poly,
    reverse: Poly,
}

impl Cell {
    fn new(i: i64) -> Self {
        let [l, r] = FINE.time.map(|n| I::point(n.try_into().unwrap()));
        let h = l.hull(r) / int(CELLS);
        assert!(h.upper() < SCALE / 2);
        let wave = |j, sign| {
            let mut term = h * int(5) / int(3) * (h * int(j)).decay();
            std::array::from_fn(|k| {
                let result = term;
                term = term * int(sign) * h / int(k as i64 + 1);
                result
            })
        };
        Self {
            h,
            forward: wave(i, -1),
            reverse: wave(i + 1, 1),
        }
    }

    fn advance(&self, eq: Equation, start: &Field, source: impl Fn(i64) -> Source) -> (Field, I) {
        let n = start.radius;
        let mut field = Field::new(n, |j| start.end(j));
        let wave = if matches!(eq, Equation::Total) {
            &self.forward
        } else {
            &self.reverse
        };
        let guard = n + 1;
        let mut rhs: Vec<_> = (-guard..=guard).map(source).collect();
        let mut defect = I::ZERO;
        for k in 0..=DEG {
            for j in -guard..=guard {
                let row = &mut rhs[(j + guard) as usize];
                row[k] = row[k] - self.h * int(eq.rate(j)) * field.at(j)[k];
                let incoming =
                    eq.shift(j, 1) * field.at(j - 1)[k] + eq.shift(j, -1) * field.at(j + 1)[k];
                for (l, c) in wave.iter().enumerate() {
                    row[k + l] = row[k + l] + *c * incoming;
                }
                // All omitted exponential coefficients together cost less
                // than one final retained term, since h < 1/2.
                defect = defect + eq.weight(j) * magnitude(wave[DEG]) * magnitude(incoming);
                if k < DEG && j.abs() <= n {
                    let trial = (row[k] / int(k as i64 + 1)).midpoint();
                    field.rows[(j + n) as usize][k + 1] = trial;
                    row[k] = row[k] - int(k as i64 + 1) * trial;
                }
            }
        }
        for (j, row) in (-guard..=guard).zip(rhs) {
            defect = defect + eq.weight(j) * sum(row.into_iter().map(magnitude));
        }
        (field, defect)
    }
}

// Curl of U ∇p. For m=(j,l) the signed derivative is j*l_p - l*j_p.
// At l=0 both orders of the two opposite vertical frequencies contribute.
fn forcing(eq: Equation, j: i64, u: &Field, p: &Field, h: I) -> Source {
    let mut row = [I::ZERO; 2 * DEG + 1];
    let mut add = |factor: i64, x: &Poly, y: &Poly| {
        if factor == 0 {
            return;
        }
        for (k, a) in x.iter().enumerate() {
            let c = *a * int(factor);
            for (l, b) in y.iter().enumerate() {
                row[k + l] = row[k + l] + c * *b;
            }
        }
    };
    for k in -BAND..=BAND {
        if (j - k).abs() > BAND {
            continue;
        }
        match eq {
            Equation::CurlTwo => add(j - 2 * k, u.at(k), p.at(j - k)),
            Equation::CurlZero => {
                add(j, u.at(-k), p.at(j - k));
                add(-j, u.at(k), p.at(k - j));
            }
            _ => unreachable!(),
        }
    }
    row.map(|c| h * c)
}

fn sqrt(x: I) -> I {
    let ticks = |n| (i128::from(n) * i128::from(SCALE)).isqrt() as i64;
    let lo = ticks(-(I::ZERO - x).upper());
    I::point(lo).hull(I::point(ticks(x.upper()) + 1))
}

// Equally spaced angular samples on [0,π]. Reflection covers the other
// half by reality of the phase-stripped coefficients.
const HALF: i64 = 128;
type Sample = [(I, I); (2 * BAND + 1) as usize];

fn samples() -> Vec<Sample> {
    let mut cos = I::ZERO;
    let mut count = 2;
    while count < HALF {
        cos = sqrt((I::ONE + cos) / int(2));
        count *= 2;
    }
    assert_eq!(count, HALF);
    let sin = sqrt(I::ONE - cos.square());
    let mut x = I::ONE;
    let mut y = I::ZERO;
    (0..=HALF)
        .map(|_| {
            let mut values = [(I::ONE, I::ZERO); (2 * BAND + 1) as usize];
            let mut c = I::ONE;
            let mut s = I::ZERO;
            for j in 1..=BAND {
                (c, s) = (x * c - y * s, x * s + y * c);
                values[(BAND + j) as usize] = (c, s);
                values[(BAND - j) as usize] = (c, I::ZERO - s);
            }
            (x, y) = (x * cos - y * sin, x * sin + y * cos);
            values
        })
        .collect()
}

// Interpolate the complex field before taking its norm. In space the
// chord defect costs at most π²/(8 HALF²) times the second derivative.
// In time |x^k - x| ≤ 1 for every higher coefficient on the unit slab.
fn centered(u: &Field, p: &Field, grid: &[Sample]) -> I {
    let mut ends = [[I::ZERO; (2 * BAND + 1) as usize]; 2];
    let mut time = I::ZERO;
    let mut spatial = I::ZERO;
    for j in -BAND..=BAND {
        let i = (j + BAND) as usize;
        let q: Poly = std::array::from_fn(|k| u.at(j)[k] - int(5) * p.at(j)[k]);
        ends[0][i] = q[0];
        ends[1][i] = sum(q);
        time = time + sum(q[2..].iter().copied().map(magnitude));
        spatial = spatial + int(j * j) * maximum(magnitude(q[0]), magnitude(sum(q)));
    }
    let mut peak = I::ZERO;
    for point in grid {
        for end in &ends {
            let r = sum(point.iter().zip(end).map(|(&(c, _), a)| c * *a));
            let i = sum(point.iter().zip(end).map(|(&(_, s), a)| s * *a));
            peak = maximum(peak, sqrt(r.square() + i.square()));
        }
    }
    int(2) * (peak + time + spatial * int(10) / int(8) / int(HALF) / int(HALF))
}

struct Trial {
    detector_defect: I,
    total_defect: I,
    detector_norm: I,
    total_norm: I,
    center: I,
    curl_defect: I,
    curl_norm: I,
    price: I,
    tails: [I; 4],
    slope: I,
    tilt: I,
}

fn replay() -> Trial {
    use Equation::*;
    let cells: Vec<_> = (0..CELLS).map(Cell::new).collect();
    let mut detector = Vec::new();
    let terminal = Field::new(BAND, |j| if j == 1 { I::ONE } else { I::ZERO });
    let mut detector_defect = I::ZERO;
    let mut detector_norm = I::ZERO;
    for slab in cells.iter().rev() {
        let (p, fee) = slab.advance(Detector, detector.last().unwrap_or(&terminal), |_| {
            [I::ZERO; 2 * DEG + 1]
        });
        detector_defect = detector_defect + fee;
        detector_norm = maximum(detector_norm, p.norm(Detector));
        detector.push(p);
    }
    let launch = detector.last().unwrap();
    let twice_beta = I::point(38_400_000_000_000);
    let initial = |j| launch.end(j) / twice_beta + if j == 0 { int(6) } else { I::ZERO };
    let mut u = Field::new(BAND, |j| initial(j).midpoint());
    let mut total_defect =
        sum((-BAND..=BAND).map(|j| Total.weight(j) * magnitude(initial(j) - u.end(j))));
    let mut total_norm = I::ZERO;
    let mut total = Vec::new();
    let mut center = I::ZERO;
    let grid = samples();
    for (slab, p) in cells.iter().zip(detector.iter().rev()) {
        let (next, fee) = slab.advance(Total, &u, |j| {
            let mut rhs = [I::ZERO; 2 * DEG + 1];
            if j == 0 {
                rhs[0] = slab.h * int(6);
            }
            rhs
        });
        total_defect = total_defect + fee;
        total_norm = maximum(total_norm, next.norm(Total));
        total.push(next.reflected());
        center = maximum(center, centered(total.last().unwrap(), p, &grid));
        u = next;
    }
    let prize = sum((-BAND..=BAND).map(|j| launch.end(j).square())) / (int(2) * twice_beta);
    let price = u.end(1) - prize - twice_beta * int(25) / int(18);
    let mut curl_defect = I::ZERO;
    let mut curl_norm = I::ZERO;
    let mut zero = Field::new(2 * BAND, |_| I::ZERO);
    let mut two = Field::new(2 * BAND, |_| I::ZERO);
    for ((slab, u), p) in cells.iter().rev().zip(total.iter().rev()).zip(&detector) {
        for (field, eq) in [(&mut zero, CurlZero), (&mut two, CurlTwo)] {
            let (next, fee) = slab.advance(eq, field, |j| forcing(eq, j, u, p, slab.h));
            curl_defect = curl_defect + fee;
            *field = next;
        }
        curl_norm = maximum(curl_norm, zero.norm(CurlZero) + two.norm(CurlTwo));
    }
    let tails = [8, 12, 16, 18].map(|n| {
        let tail = |eq: Equation, x: &Field| {
            sum((-x.radius..=x.radius)
                .filter(|&j| eq.rate(j) > n * n)
                .map(|j| eq.weight(j) * magnitude(x.end(j))))
        };
        tail(CurlZero, &zero) + tail(CurlTwo, &two)
    });
    let slope = sum((-2 * BAND..=2 * BAND).map(|j| {
        let aligned = if j.abs() == 1 {
            I::point(64_000_000_000_000)
        } else {
            I::ZERO
        };
        let axial = if j == 0 {
            I::ZERO
        } else {
            (zero.end(j) - aligned).square() / int(2 * j * j)
        };
        axial + two.end(j).square() / int(j * j + 4)
    }));
    // A unit launch at (1,2) with real polarization (2,-1)/√5.
    let tilt = two.end(1) / sqrt(int(5));
    Trial {
        detector_defect,
        total_defect,
        detector_norm,
        total_norm,
        center,
        curl_defect,
        curl_norm,
        price,
        tails,
        slope,
        tilt,
    }
}

// The input limits are outward rounding targets. Export the actual
// operands as well so a changed replay cannot silently reuse a certificate.
impl Trial {
    fn margins(&self) -> [Margin; 14] {
        let row = |x: I, cap| Margin {
            num: x.upper().try_into().unwrap(),
            den: SCALE as u128,
            units: cap,
            scale: SCALE as u128,
        };
        [
            row(self.detector_defect, 1_600_000),
            row(self.total_defect, 2_000_000),
            row(self.detector_norm, 410_000_000_000_000),
            row(self.total_norm, 3_300_000_000_000_000),
            row(self.center, 2_001_200_000_000_000),
            row(self.curl_defect, 700_000),
            row(self.curl_norm, 616_200_000_000_000),
            row(self.price, 155_724_000_000_000),
            row(self.slope, 11_940_000_000_000),
            row(I::ONE - self.tilt, 84_360_000_000_000),
            row(self.tails[0], 390_000_000),
            row(self.tails[1], 400),
            row(self.tails[2], 10),
            row(self.tails[3], 5),
        ]
    }
}

pub(in super::super) fn margins() -> [Margin; 14] {
    replay().margins()
}

#[test]
fn competitive_neighborhood() {
    let trial = replay();
    assert_eq!(trial.margins().map(Margin::check), [HomStatus::Ok; 14]);
    assert!((I::ONE - trial.price).upper() < -55_723_000_000_000);
}

#[test]
fn both_directed_shifts_are_needed_in_the_curl_budget() {
    for j in -2 * BAND..=2 * BAND {
        let left = Equation::CurlTwo.shift(j - 1, -1);
        let right = Equation::CurlTwo.shift(j + 1, 1);
        let gap = left - right - int(4);
        assert!(gap.upper() >= 0 && (I::ZERO - gap).upper() >= 0);
    }
    // At input m=2 the larger edge alone costs 3 instead of 2.
    assert_eq!(Equation::CurlTwo.shift(3, 1).upper(), -3 * SCALE);
}

// With a resolved perturbation of 10⁻⁴, check both sides of first
// contact on the milliradius grid. A failed charge test only rejects
// the estimate, not the launch.
#[test]
fn weighted_path_radii_and_price_thresholds() {
    let low = I::point(SCALE / 10_000);
    let half_price = I::point(96 * (SCALE / 1000));
    let work = int(2311) / int(100);
    for (n, narrow, wide) in [
        (8, (17, 1774), (41, 2535)),
        (12, (29, 612), (68, 914)),
        (16, (41, 313), (93, 498)),
        (18, (47, 243), (104, 399)),
    ] {
        let gap = I::ONE / int(n * n + 1);
        for (rho, eps, q, (radius, gain), pays_half) in [
            (3, 216, 1560, narrow, n >= 16),
            (7, 900, 1119, wide, n == 18),
        ] {
            let epsilon = I::point(eps * (SCALE / 1_000_000));
            let high = gap + int(51) * gap.square() + epsilon;
            let limit = (int(rho) / int(1000)).square();
            let charge =
                |r| (int(52) + epsilon) * low.square() + high * (int(r) / int(1000)).square();
            assert!((charge(radius) - limit).upper() < 0);
            assert!((limit - charge(radius + 1)).upper() < 0);
            let cap = I::point(gain * (SCALE / 100_000));
            assert!((high - cap * (int(q) / int(1000))).upper() < 0);
            assert_eq!((work * cap - half_price).upper() < 0, pays_half);
        }
    }
}
