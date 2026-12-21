//! Nonvertical launches. Translate y by −π/2. Scalars have
//! coefficient i u_k and velocities i (k_z,−k_y) a_k. The real scalar
//! rows are odd and the stream rows even. All four fields have zero mean.
//!
//! A cell polynomial is an exact trial, including at its two endpoints.
//! Convolve integer coefficients before rounding. Test every coefficient
//! of the residual on the doubled disk, including frequencies and powers
//! outside the trial. No solution of a truncated ODE is assumed exact.

use super::{FINE, Margin};
use navier_arith::hom_poly::HomStatus;
mod competitive;
pub(super) mod ellipse;
mod path;
mod residual;
mod tangent;

const SCALE: i64 = 100_000_000_000_000;
const CELLS: i64 = 120;
const DEG: usize = 7;
const R: i64 = 16;
const SIDE: i64 = 4 * R + 1;
const LEN: usize = ((2 * R + 1) * SIDE) as usize;
type Poly = [i64; DEG + 1];

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct Wave(i64, i64);

impl Wave {
    fn rate(self) -> i64 {
        self.0 * self.0 + self.1 * self.1
    }
    fn positive(self) -> bool {
        self.0 > 0 || self.0 == 0 && self.1 > 0
    }
    fn neg(self) -> Self {
        Self(-self.0, -self.1)
    }
    fn index(self) -> usize {
        debug_assert!(self.positive() && self.0 <= 2 * R && self.1.abs() <= 2 * R);
        (self.0 * SIDE + self.1 + 2 * R) as usize
    }
}

fn disk(radius: i64, vector: bool) -> Vec<Wave> {
    (0..=radius)
        .flat_map(|j| (-radius..=radius).map(move |l| Wave(j, l)))
        .filter(|m| m.positive() && m.rate() <= radius * radius && (m.1 % 2 == 0) == vector)
        .collect()
}

fn ticks(n: i128) -> i64 {
    n.try_into().expect("fixed-point range")
}

fn ceil(n: i128, d: i128) -> i64 {
    assert!(n >= 0 && d > 0);
    ticks((n + d - 1) / d)
}

fn root(n: i128) -> i64 {
    let q = n.isqrt();
    ticks(q + i128::from(q * q < n))
}

fn sq(x: i64) -> i128 {
    i128::from(x).pow(2)
}

#[derive(Clone, Copy)]
enum Equation<'a> {
    Velocity,
    Detector(&'a [Field]),
    Total(&'a [Field]),
    Adjoint {
        velocity: &'a [Field],
        total: &'a [Field],
        detector: &'a [Field],
    },
}

enum Inputs {
    Velocity,
    Detector(Atoms),
    Total(Atoms),
    Adjoint {
        velocity: Atoms,
        total: Atoms,
        detector: Atoms,
    },
}

impl Equation<'_> {
    // Paths retain their native solve direction. Only the two reverse
    // equations read forward inputs against the clock.
    fn cell(self, i: usize) -> Inputs {
        let backward = |path: &[Field]| {
            let mut f = path[CELLS as usize - 1 - i].clone();
            f.reflect();
            series(&f)
        };
        match self {
            Self::Velocity => Inputs::Velocity,
            Self::Detector(v) => Inputs::Detector(backward(v)),
            Self::Total(v) => Inputs::Total(series(&v[i])),
            Self::Adjoint {
                velocity,
                total,
                detector,
            } => Inputs::Adjoint {
                velocity: backward(velocity),
                total: backward(total),
                detector: series(&detector[i]),
            },
        }
    }

    fn vector(self) -> bool {
        matches!(self, Self::Velocity | Self::Adjoint { .. })
    }
}

#[derive(Clone)]
struct Field {
    vector: bool,
    modes: Vec<Wave>,
    rows: Vec<Poly>,
}

impl Field {
    fn new(vector: bool) -> Self {
        Self {
            vector,
            modes: disk(R, vector),
            rows: vec![[0; DEG + 1]; LEN],
        }
    }
    fn end(&self, m: Wave) -> i64 {
        self.rows[m.index()].iter().sum()
    }
    fn reflect(&mut self) {
        // Horner substitution x ↦ 1−x. No rounding across direction changes.
        for &m in &self.modes {
            let p = &mut self.rows[m.index()];
            let mut q = [0; DEG + 1];
            for c in p.iter().rev() {
                for k in (1..=DEG).rev() {
                    q[k] -= q[k - 1];
                }
                q[0] += c;
            }
            *p = q;
        }
    }
    fn atoms(&self, d: usize) -> Vec<(Wave, i64)> {
        let mut terms = Vec::new();
        for &m in &self.modes {
            let x = self.rows[m.index()][d];
            if x != 0 {
                terms.push((m, x));
                terms.push((m.neg(), if self.vector { x } else { -x }));
            }
        }
        terms
    }
}

type Atoms = Vec<Vec<(Wave, i64)>>;

fn series(field: &Field) -> Atoms {
    (0..=DEG).map(|i| field.atoms(i)).collect()
}

#[derive(Clone, Copy)]
enum Product {
    Vorticity,
    Transport,
    Reverse,
    Stretch,
}

// In the velocity equations use the curl, leaving |m|² on the time
// derivative. Pressure drops out. The adjoint shear and stretching
// together give |m|²−|k|². Both reverse scalar and U∇p use −(Rk·l).
fn product(sum: &mut [i128], kind: Product, a: &Atoms, b: &Atoms, d: usize) {
    for i in d.saturating_sub(DEG)..=d.min(DEG) {
        for &(k, x) in &a[i] {
            for &(l, y) in &b[d - i] {
                let m = Wave(k.0 + l.0, k.1 + l.1);
                if !m.positive() {
                    continue;
                }
                let cross = k.1 * l.0 - k.0 * l.1;
                let weight = match kind {
                    Product::Vorticity => l.rate(),
                    Product::Transport => 1,
                    Product::Reverse => -1,
                    Product::Stretch => k.rate() - m.rate(),
                };
                sum[m.index()] += i128::from(cross * weight) * i128::from(x) * i128::from(y);
            }
        }
    }
}

// Propose interior coefficients only. Residual replay reads the finished path.
fn propose(eq: Equation<'_>, prev: &Field, cell: usize) -> Field {
    let input = eq.cell(cell);
    polynomial(prev, |rhs, x, d| match &input {
        Inputs::Velocity => product(rhs, Product::Vorticity, x, x, d),
        Inputs::Detector(v) => product(rhs, Product::Reverse, v, x, d),
        Inputs::Total(v) => {
            product(rhs, Product::Transport, v, x, d);
            if d == 0 {
                rhs[Wave(0, 1).index()] -= 6 * sq(SCALE);
            }
        }
        Inputs::Adjoint {
            velocity: v,
            total: u,
            detector: p,
        } => {
            product(rhs, Product::Stretch, v, x, d);
            product(rhs, Product::Reverse, u, p, d);
        }
    })
}

fn polynomial(prev: &Field, mut force: impl FnMut(&mut [i128], &Atoms, usize)) -> Field {
    let mut next = Field::new(prev.vector);
    for &m in &next.modes {
        next.rows[m.index()][0] = prev.end(m);
    }
    let mut x = Vec::new();
    let mut rhs = vec![0_i128; LEN];
    for d in 0..DEG {
        x.push(next.atoms(d));
        rhs.fill(0);
        force(&mut rhs, &x, d);
        for &m in &next.modes {
            let i = m.index();
            let mass = if next.vector { m.rate() } else { 1 };
            let row = &mut next.rows[i];
            let heat = row[d];
            let num = rhs[i] - i128::from(mass * m.rate()) * i128::from(heat) * i128::from(SCALE);
            if num == 0 {
                continue;
            }
            // Divide out one scale before multiplying by the time
            // endpoints. Round outwards even for negative coefficients.
            let rate = i128::from(SCALE) * i128::from(mass);
            let lo = num.div_euclid(rate);
            let hi = lo + i128::from(num.rem_euclid(rate) != 0);
            let [t0, t1] = FINE.time.map(i128::from);
            let den = i128::from(CELLS) * i128::from(SCALE);
            let low = (lo * t0).min(lo * t1).div_euclid(den);
            let top = (hi * t0).max(hi * t1);
            let high = -(-top).div_euclid(den);
            row[d + 1] = ticks(low.midpoint(high) / (d + 1) as i128);
        }
    }
    next
}

// Amplitude after translation, in thousandths, before normalization.
const LAUNCH: [(Wave, i64); 8] = [
    (Wave(1, 0), -1710),
    (Wave(2, 0), 530),
    (Wave(1, 2), -340),
    (Wave(2, 2), 240),
    (Wave(1, -2), 120),
    (Wave(3, 2), -80),
    (Wave(3, 0), -70),
    (Wave(2, -2), 25),
];

// A counterexample to optimality of the eight-pair center. In units of
// 10⁻⁸, using the same phase convention. No rounded unit vectors as input.
const REFINED: [(Wave, i64); 61] = [
    (Wave(0, 2), 392807),
    (Wave(0, 4), 8484),
    (Wave(0, 6), 1654),
    (Wave(0, 8), -17),
    (Wave(1, -6), 1286),
    (Wave(1, -4), -85614),
    (Wave(1, -2), 11909465),
    (Wave(1, 0), -170901875),
    (Wave(1, 2), -34230430),
    (Wave(1, 4), -132087),
    (Wave(1, 6), -798),
    (Wave(2, -6), -217),
    (Wave(2, -4), -18493),
    (Wave(2, -2), 2461816),
    (Wave(2, 0), 52913125),
    (Wave(2, 2), 23645800),
    (Wave(2, 4), -82388),
    (Wave(2, 6), -1275),
    (Wave(3, -6), -230),
    (Wave(3, -4), 17125),
    (Wave(3, -2), 289972),
    (Wave(3, 0), -6780618),
    (Wave(3, 2), -7806032),
    (Wave(3, 4), 274245),
    (Wave(3, 6), 1568),
    (Wave(3, 8), -12),
    (Wave(4, -6), 79),
    (Wave(4, -4), 4850),
    (Wave(4, -2), -76980),
    (Wave(4, 0), 704898),
    (Wave(4, 2), 1881896),
    (Wave(4, 4), -235038),
    (Wave(4, 6), 344),
    (Wave(4, 8), 18),
    (Wave(5, -6), 44),
    (Wave(5, -4), -895),
    (Wave(5, -2), -7730),
    (Wave(5, 0), -80467),
    (Wave(5, 2), -391422),
    (Wave(5, 4), 123018),
    (Wave(5, 6), -1851),
    (Wave(5, 8), -12),
    (Wave(6, -4), -308),
    (Wave(6, -2), 878),
    (Wave(6, 0), 9055),
    (Wave(6, 2), 73693),
    (Wave(6, 4), -48241),
    (Wave(6, 6), 1881),
    (Wave(7, -4), 19),
    (Wave(7, -2), 160),
    (Wave(7, 0), -762),
    (Wave(7, 2), -12857),
    (Wave(7, 4), 15534),
    (Wave(7, 6), -1202),
    (Wave(7, 8), 13),
    (Wave(8, -2), -20),
    (Wave(8, 0), 32),
    (Wave(8, 2), 2130),
    (Wave(8, 4), -4329),
    (Wave(8, 6), 583),
    (Wave(8, 8), -13),
];

fn launch(waves: &[(Wave, i64)], unit: i64) -> (Field, i128, i64) {
    let mut f = Field::new(true);
    let mut spend = 0;
    let mut errors = 0;
    for &(k, x) in waves {
        assert!(f.modes.contains(&k) && f.end(k) == 0);
        let power = sq(x * unit);
        let a = ticks((power / i128::from(k.rate())).isqrt());
        // The stream coefficient is rounded down in magnitude by less
        // than one tick before the velocity polarization is applied.
        assert!(
            a > 0
                && sq(a) * i128::from(k.rate()) <= power
                && power < sq(a + 1) * i128::from(k.rate())
        );
        f.rows[k.index()][0] = x.signum() * a;
        spend += power;
        errors += i128::from(k.rate());
    }
    (f, spend, root(errors))
}

fn advance_path(eq: Equation<'_>, start: Field) -> (Vec<Field>, Vec<i64>) {
    let mut out: Vec<Field> = Vec::with_capacity(CELLS as usize);
    for i in 0..CELLS as usize {
        out.push(propose(eq, out.last().unwrap_or(&start), i));
    }
    let errors = residual::check(eq, &start, &out).expect("invalid polynomial path");
    (out, errors)
}

fn magnitude(row: &Poly) -> i64 {
    row.iter().map(|v| v.abs()).sum()
}

fn norm(f: &Field) -> i64 {
    root(
        f.modes
            .iter()
            .map(|&m| {
                sq(magnitude(&f.rows[m.index()])) * i128::from(if f.vector { m.rate() } else { 1 })
            })
            .sum(),
    )
}

fn strain(f: &Field) -> i64 {
    f.modes
        .iter()
        .map(|&m| m.rate() * magnitude(&f.rows[m.index()]))
        .sum()
}

// Each cell bound is for h times the spatial norm. Use the smallest
// possible h to convert the sum of squares to a space-time norm.
fn spacetime(errors: &[i64]) -> i64 {
    let squares = errors.iter().map(|&e| sq(e)).sum::<i128>();
    let den = i128::from(FINE.time[0]);
    let scale = i128::from(SCALE * CELLS);
    // The squared nonlinear tangent error can exceed a single i64
    // before taking the root. Divide before restoring the time scale.
    root((squares / den) * scale + ((squares % den) * scale + den - 1) / den)
}

fn supremum(f: &Field) -> i64 {
    f.modes
        .iter()
        .map(|&m| 2 * magnitude(&f.rows[m.index()]))
        .sum()
}

fn margin(x: i64, bound: i64) -> Margin {
    Margin {
        num: x.try_into().unwrap(),
        den: SCALE as u128,
        units: bound.try_into().unwrap(),
        scale: SCALE as u128,
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Candidate {
    Eight,
    Challenger,
}

struct TrialBounds {
    velocity_mismatch: Margin,
    scalar_mismatch: Margin,
    integrated_strain: Margin,
    velocity_l1: Margin,
    detector_l1: Margin,
    scalar_l1: Margin,
    scalar_max: Margin,
    mass_complement: Margin,
    mass: Margin,
    price_complement: Margin,
    price: Margin,
    velocity_l2: Margin,
    detector_l2: Margin,
    scalar_l2: Margin,
}

struct Certificate {
    candidate: Candidate,
    trial: TrialBounds,
    centered_max: Margin,
    adjoint_norm: Margin,
    adjoint_strain: Margin,
    adjoint_l2: Margin,
    gradient: Margin,
}

impl Certificate {
    fn endpoints(&self) -> [(&'static str, Margin); 19] {
        [
            ("velocityMismatch", self.trial.velocity_mismatch),
            ("scalarMismatch", self.trial.scalar_mismatch),
            ("integratedStrain", self.trial.integrated_strain),
            ("velocityL1", self.trial.velocity_l1),
            ("detectorL1", self.trial.detector_l1),
            ("scalarL1", self.trial.scalar_l1),
            ("scalarMax", self.trial.scalar_max),
            ("massComplement", self.trial.mass_complement),
            ("mass", self.trial.mass),
            ("priceComplement", self.trial.price_complement),
            ("price", self.trial.price),
            ("velocityL2", self.trial.velocity_l2),
            ("detectorL2", self.trial.detector_l2),
            ("scalarL2", self.trial.scalar_l2),
            ("centeredMax", self.centered_max),
            ("adjointNorm", self.adjoint_norm),
            ("adjointStrain", self.adjoint_strain),
            ("adjointL2", self.adjoint_l2),
            ("gradient", self.gradient),
        ]
    }

    fn name(&self) -> &'static str {
        match self.candidate {
            Candidate::Eight => "eight",
            Candidate::Challenger => "challenger",
        }
    }
}

struct Trajectory {
    candidate: Candidate,
    velocity: Vec<Field>,
    detector: Vec<Field>,
    total: Vec<Field>,
    trial: TrialBounds,
}

impl Candidate {
    fn launch(self) -> (Field, i128, i64) {
        match self {
            Self::Eight => launch(&LAUNCH, SCALE / 1000),
            Self::Challenger => launch(&REFINED, SCALE / 100_000_000),
        }
    }
}

impl Trajectory {
    fn compute(candidate: Candidate) -> Self {
        let refined = candidate == Candidate::Challenger;
        use Equation::*;
        assert_eq!(SCALE as u64, FINE.scale);
        let (v, spend, launch_error) = candidate.launch();
        assert_eq!(
            spend,
            if refined {
                33_997_531_320_670_501
            } else {
                34_045_250_000_000_000
            } * sq(SCALE / 100_000_000)
        );
        let (b, rb) = advance_path(Velocity, v);
        path::verify(&b);
        let growth = ceil(
            b.iter().map(strain).sum::<i64>() as i128 * i128::from(FINE.time[1]),
            i128::from(CELLS) * i128::from(SCALE),
        );
        let mut g = Field::new(false);
        g.rows[Wave(1, 1).index()][0] = -SCALE;
        let (p, rp) = advance_path(Detector(&b), g);
        let q = p.last().unwrap();
        let mut init = Field::new(false);
        for &m in &init.modes {
            init.rows[m.index()][0] = q.end(m) * 125 / 48;
        }
        // Truncation above costs less than one tick per signed pair.
        let mismatch = root(init.modes.len() as i128);
        init.rows[Wave(0, 1).index()][0] -= 6 * SCALE;
        let prize = q.modes.iter().map(|&m| sq(q.end(m))).sum::<i128>();
        let (u, ru) = advance_path(Total(&b), init);
        let read = -u.last().unwrap().end(Wave(1, 1));
        let den = 96 * 125 * i128::from(SCALE);
        let cost = i128::from(read) * den - prize * 125 * 125 - spend * 24 * 96;
        let (lower, upper, qlo, qhi) = if refined {
            (
                167_702_649_700_000,
                167_702_649_800_000,
                8_733_000_000_000,
                8_734_000_000_000,
            )
        } else {
            (
                167_692_990_100_000,
                167_692_990_200_000,
                8_735_000_000_000,
                8_736_000_000_000,
            )
        };
        let trial = TrialBounds {
            velocity_mismatch: margin(launch_error, 100),
            scalar_mismatch: margin(mismatch, 100),
            integrated_strain: margin(growth, 2 * SCALE),
            velocity_l1: margin(rb.iter().sum(), 350_000),
            detector_l1: margin(rp.iter().sum(), 100_000),
            scalar_l1: margin(ru.iter().sum(), 460_000),
            scalar_max: margin(u.iter().map(supremum).max().unwrap(), 21 * SCALE),
            mass_complement: margin(SCALE - ticks(prize / i128::from(SCALE)), SCALE - qlo),
            mass: margin(ceil(prize, SCALE.into()), qhi),
            price_complement: margin(2 * SCALE - ticks(cost / den), 2 * SCALE - lower),
            price: margin(ceil(cost, den), upper),
            velocity_l2: margin(spacetime(&rb), 1_000_000),
            detector_l2: margin(spacetime(&rp), 400_000),
            scalar_l2: margin(spacetime(&ru), 6_000_000),
        };
        Self {
            candidate,
            velocity: b,
            detector: p,
            total: u,
            trial,
        }
    }

    fn adjoint_path(&self) -> (Vec<Field>, Vec<i64>) {
        advance_path(
            Equation::Adjoint {
                velocity: &self.velocity,
                total: &self.total,
                detector: &self.detector,
            },
            Field::new(true),
        )
    }

    fn adjoint(self) -> Certificate {
        competitive::verify(self.candidate, &self.velocity);
        let p = &self.detector;
        let u = &self.total;
        let center = u
            .iter()
            .rev()
            .zip(p)
            .map(|(a, b)| {
                let mut a = a.clone();
                a.reflect();
                a.modes
                    .iter()
                    .map(|&m| {
                        2 * magnitude(&std::array::from_fn(|j| {
                            a.rows[m.index()][j] - 5 * b.rows[m.index()][j]
                        }))
                    })
                    .sum::<i64>()
            })
            .max()
            .unwrap();
        let (adj, ra) = self.adjoint_path();
        let last = adj.last().unwrap();
        let (v, _, launch_error) = self.candidate.launch();
        // Clear the denominator before squaring, then restore the exact
        // center in the price gradient by its launch mismatch.
        let grad = root(
            last.modes
                .iter()
                .map(|&m| sq(last.end(m) * 125 - v.end(m) * 48) * i128::from(m.rate()))
                .sum(),
        );
        let slope = ceil(i128::from(grad) + 48 * i128::from(launch_error), 125);
        Certificate {
            candidate: self.candidate,
            trial: self.trial,
            centered_max: margin(center, 1934 * (SCALE / 100)),
            adjoint_norm: margin(adj.iter().map(norm).max().unwrap(), 81 * (SCALE / 100)),
            adjoint_strain: margin(adj.iter().map(strain).max().unwrap(), 29 * (SCALE / 10)),
            adjoint_l2: margin(spacetime(&ra), 3_100_000),
            gradient: margin(
                slope,
                match self.candidate {
                    Candidate::Eight => 880_000_000_000,
                    Candidate::Challenger => 460_000_000,
                },
            ),
        }
    }
}

// Keep the trajectories local to each solve. Only the endpoints are shared.
fn certificates() -> &'static [Certificate; 2] {
    static TRIALS: std::sync::OnceLock<[Certificate; 2]> = std::sync::OnceLock::new();
    TRIALS.get_or_init(|| {
        [Candidate::Eight, Candidate::Challenger].map(|c| Trajectory::compute(c).adjoint())
    })
}

pub(super) fn compare_export<'a>(lines: &mut impl Iterator<Item = &'a str>) {
    let mut expected = std::collections::BTreeMap::new();
    for cert in certificates() {
        for (quantity, row) in cert.endpoints() {
            let key = format!("{}.{}", cert.name(), quantity);
            assert!(expected.insert(key, row).is_none());
        }
    }
    for _ in 0..expected.len() {
        let line = lines.next().expect("missing nonvertical endpoint");
        let (key, operands) = line.split_once(' ').expect("named endpoint");
        let Margin {
            num,
            den,
            units,
            scale,
        } = expected
            .remove(key)
            .unwrap_or_else(|| panic!("unknown or duplicate endpoint {key}"));
        assert_eq!(operands, format!("{num} {den} {units} {scale}"), "{key}");
    }
    residual::compare_export(lines);

    let mut shells = [0_i128; 9];
    for (k, amplitude) in REFINED {
        shells[usize::try_from(k.0).unwrap()] += sq(amplitude);
    }
    for (j, mass) in shells.into_iter().enumerate() {
        let expected = format!("challenger.shell.{j} {mass}");
        assert_eq!(lines.next(), Some(expected.as_str()));
    }
    competitive::compare_export(lines);
    tangent::block::compare_export(lines);
    for (Wave(j, l), amplitude) in REFINED {
        let expected = format!("challenger.pair {j} {l} {amplitude}");
        assert_eq!(lines.next(), Some(expected.as_str()));
    }
}

#[test]
fn nonvertical_replay() {
    for cert in certificates() {
        for (quantity, row) in cert.endpoints() {
            assert_eq!(row.check(), HomStatus::Ok, "{}.{quantity}", cert.name());
        }
    }
}

// Two interior waves drive a mode far outside the trial. Projecting
// the product back onto the disk would erase this entire defect.
#[test]
fn unresolved_product_survives_velocity_projection() {
    let mut field = Field::new(true);
    field.rows[Wave(15, 4).index()][0] = SCALE;
    field.rows[Wave(14, -4).index()][0] = SCALE;
    let atoms = series(&field);
    let mut out = vec![0; LEN];
    product(&mut out, Product::Vorticity, &atoms, &atoms, 0);
    assert_eq!(out[Wave(29, 0).index()], 116 * (212 - 241) * sq(SCALE));
    // Equal lengths cancel by incompressibility even though each ordered
    // interaction separately has nonzero curl.
    field.rows[Wave(14, -4).index()][0] = 0;
    field.rows[Wave(15, -4).index()][0] = SCALE;
    let paired = series(&field);
    out.fill(0);
    product(&mut out, Product::Vorticity, &paired, &paired, 0);
    assert!(out.iter().all(|&v| v == 0));
}

proptest::proptest! {
    #[test]
    fn clock_reversal_preserves_the_polynomial(
        coeffs in proptest::array::uniform8(-1_000_000_i64..1_000_000),
        tick in 0_i128..=32,
    ) {
        let mut field=Field::new(false);
        let i=Wave(1,1).index();
        field.rows[i]=coeffs;
        field.reflect();
        let eval=|p:Poly,t:i128|p.iter().enumerate().map(|(k,&x)|
            i128::from(x)*t.pow(k as u32)*32_i128.pow((DEG-k) as u32)).sum::<i128>();
        proptest::prop_assert_eq!(eval(field.rows[i],tick),eval(coeffs,32-tick));
    }
}
