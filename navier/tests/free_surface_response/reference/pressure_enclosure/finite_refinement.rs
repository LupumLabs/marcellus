//! One fixed original-word, continuous-time n=80 certificate. No degree ladder.
//!
//! In pressure-valued coordinates x=(u,zeta), u=(mu/h)W, zeta=K H,
//! tau=nu*t/h^2, the exact equations are
//! M u_tau=-D u-e zeta+N e+(S/alpha)d, zeta_tau=kappa e^T u.
//! M,D are the original dimensionless weak forms, not rounded generators.
//! E=diag(M,1/kappa) satisfies (G^T E+E G)/2=diag(-D,0)<=0.
//! This exact homogeneous contraction transports local errors; the affine
//! augmented matrix is used only for each finite Taylor calculation.
//!
//! A verified interval A contains the exact augmented generator. A0 is a
//! dyadic point matrix, eta>=||A-A0||_inf. For delta max(||A||,||A0||)<=8,
//! a degree-80 rounded Taylor step at an exact dyadic approximate state x has
//! local infinity defect <=6561(delta*eta*||x||+8^81||x||/81!+80/(2*2^192)).
//! The three terms are variation of constants, the complete Taylor tail,
//! and recurrence rounding. The last coordinate stays exactly one. Therefore
//! C_inf times the sum of local defects bounds the physical energy error,
//! where C_inf^2>=sum|M_ij|+1/kappa. Separate verified energy-dual norms
//! convert that error to the original rate-sensitive P and Tzz in Pa.
//! No continuum, positive-time PDE, or native profile qualification follows.

use super::{Arithmetic, BITS, BigInt, BigRational, Cell, Checked, Counts, I, Refusal, Sign};
use std::io::Write;
use std::time::{Duration, Instant};

const DEGREE: usize = 80;
const DIMENSION: usize = DEGREE + 2;
const BAND: usize = 4;
const STEPS: usize = 512;
const TAYLOR_DEGREE: usize = 80;
const LOCAL_NORM_LIMIT: i64 = 8;
const EXPONENTIAL_BOUND: i64 = 6561; // exp(8)<3^8.
const MAX_OPERATIONS: u64 = 800_000_000;
const MAX_INTERVAL_ENTRIES: usize = 2 * DIMENSION * DIMENSION + 8 * DIMENSION;
const MAX_INTEGER_ENTRIES: usize = DIMENSION * DIMENSION + 8 * DIMENSION;
const MAX_RATIONAL_ENTRIES: usize = 4096;
const MAX_OUTPUT_BYTES: usize = 1024 * 1024;
const RECORDS: usize = 9;
const WALL_LIMIT: Duration = Duration::from_secs(600);
const CONDITIONAL_LOG_SHA256: &str =
    "3afcf1ba05b23189032f216362f8a5781ed42a7a0813f3436f843383d1b340a1";

type R = BigRational;

#[derive(Clone, Copy, Debug, Default)]
struct Work {
    rational_operations: u64,
    assembled_pairs: usize,
    zero_pairs: usize,
    mass_factorizations: usize,
    right_sides: usize,
    generator_entries: usize,
    grid_roundings: u64,
    taylor_updates: u64,
    dot_terms: u64,
    steps: usize,
    live_intervals: usize,
    peak_intervals: usize,
    live_integers: usize,
    peak_integers: usize,
}

struct Budget {
    arithmetic: Arithmetic,
    work: Cell<Work>,
    started: Instant,
}

impl Budget {
    fn new() -> Self {
        Self {
            arithmetic: Arithmetic {
                counts: Cell::new(Counts::default()),
                operation_limit: MAX_OPERATIONS,
                bit_limit: super::MAX_BITS,
            },
            work: Cell::new(Work::default()),
            started: Instant::now(),
        }
    }

    fn wall(&self) -> Checked<()> {
        if self.started.elapsed() >= WALL_LIMIT {
            Err(Refusal::Resource("finite refinement wall time"))
        } else {
            Ok(())
        }
    }

    fn rational_charge(&self) -> Checked<()> {
        self.arithmetic.charge()?;
        let mut w = self.work.get();
        w.rational_operations += 1;
        self.work.set(w);
        Ok(())
    }

    fn lease(&self, entries: usize, integers: bool) -> Checked<Lease<'_>> {
        let mut w = self.work.get();
        let (live, maximum) = if integers {
            (&mut w.live_integers, MAX_INTEGER_ENTRIES)
        } else {
            (&mut w.live_intervals, MAX_INTERVAL_ENTRIES)
        };
        *live = live
            .checked_add(entries)
            .ok_or(Refusal::Resource("finite refinement storage"))?;
        if *live > maximum {
            return Err(Refusal::Resource("finite refinement storage"));
        }
        w.peak_intervals = w.peak_intervals.max(w.live_intervals);
        w.peak_integers = w.peak_integers.max(w.live_integers);
        self.work.set(w);
        Ok(Lease {
            budget: self,
            entries,
            integers,
        })
    }
}

struct Lease<'a> {
    budget: &'a Budget,
    entries: usize,
    integers: bool,
}

impl Drop for Lease<'_> {
    fn drop(&mut self) {
        let mut w = self.budget.work.get();
        if self.integers {
            w.live_integers -= self.entries;
        } else {
            w.live_intervals -= self.entries;
        }
        self.budget.work.set(w);
    }
}

fn integer_add(b: &Budget, x: &BigInt, y: &BigInt) -> Checked<BigInt> {
    b.arithmetic.charge()?;
    b.arithmetic.integer(x + y)
}

fn integer_sub(b: &Budget, x: &BigInt, y: &BigInt) -> Checked<BigInt> {
    b.arithmetic.charge()?;
    b.arithmetic.integer(x - y)
}

fn integer_product(b: &Budget, x: &BigInt, y: &BigInt) -> Checked<BigInt> {
    b.arithmetic.charge()?;
    b.arithmetic.product(x, y)
}

// One counted nearest-grid primitive includes quotient, remainder and tie
// handling. Ties go away from zero; the absolute error is at most half a grid.
fn nearest(b: &Budget, numerator: &BigInt, denominator: &BigInt) -> Checked<BigInt> {
    b.arithmetic.charge()?;
    b.arithmetic.integer(numerator.clone())?;
    b.arithmetic.integer(denominator.clone())?;
    if denominator <= &BigInt::from(0) {
        return Err(Refusal::Admission(
            "finite refinement positive grid divisor",
        ));
    }
    let negative = numerator.sign() == Sign::Minus;
    let magnitude = b.arithmetic.integer(if negative {
        -numerator
    } else {
        numerator.clone()
    })?;
    let quotient = &magnitude / denominator;
    let remainder = &magnitude % denominator;
    let twice = b.arithmetic.product(&remainder, &BigInt::from(2))?;
    let rounded = b
        .arithmetic
        .integer(quotient + i32::from(twice >= *denominator))?;
    let result = b
        .arithmetic
        .integer(if negative { -rounded } else { rounded })?;
    let mut w = b.work.get();
    w.grid_roundings += 1;
    b.work.set(w);
    Ok(result)
}

fn r_checked(b: &Budget, value: R) -> Checked<R> {
    b.arithmetic.integer(value.numer().clone())?;
    b.arithmetic.integer(value.denom().clone())?;
    Ok(value)
}

fn r_integer(b: &Budget, n: i64) -> Checked<R> {
    b.rational_charge()?;
    r_checked(b, R::from_integer(n.into()))
}

fn r_fraction(b: &Budget, n: i64, d: i64) -> Checked<R> {
    b.rational_charge()?;
    if d == 0 {
        return Err(Refusal::DivisionThroughZero);
    }
    r_checked(b, R::new(n.into(), d.into()))
}

fn r_word(b: &Budget, word: u64) -> Checked<R> {
    b.rational_charge()?;
    let mut counts = b.arithmetic.counts.get();
    counts.word_decodes += 1;
    b.arithmetic.counts.set(counts);
    r_checked(b, super::decode_word(word)?)
}

// A rational scalar operation charges once, including gcd normalization. All
// unreduced integer products are preflighted against the same 4096-bit cap.
fn r_binary(b: &Budget, x: &R, y: &R, op: char) -> Checked<R> {
    b.rational_charge()?;
    let a = &b.arithmetic;
    let (n, d) = match op {
        '+' | '-' => {
            let left = a.product(x.numer(), y.denom())?;
            let right = a.product(y.numer(), x.denom())?;
            let n = a.integer(if op == '+' {
                left + right
            } else {
                left - right
            })?;
            (n, a.product(x.denom(), y.denom())?)
        }
        '*' => (
            a.product(x.numer(), y.numer())?,
            a.product(x.denom(), y.denom())?,
        ),
        '/' => {
            if y.numer().sign() == Sign::NoSign {
                return Err(Refusal::DivisionThroughZero);
            }
            (
                a.product(x.numer(), y.denom())?,
                a.product(x.denom(), y.numer())?,
            )
        }
        _ => unreachable!(),
    };
    r_checked(b, R::new(n, d))
}

fn r_add(b: &Budget, x: &R, y: &R) -> Checked<R> {
    r_binary(b, x, y, '+')
}
fn r_sub(b: &Budget, x: &R, y: &R) -> Checked<R> {
    r_binary(b, x, y, '-')
}
fn r_mul(b: &Budget, x: &R, y: &R) -> Checked<R> {
    r_binary(b, x, y, '*')
}
fn r_div(b: &Budget, x: &R, y: &R) -> Checked<R> {
    r_binary(b, x, y, '/')
}

struct Intervals<'a> {
    lease: Lease<'a>,
    rows: usize,
    cols: usize,
    values: Vec<I<'a>>,
}

impl<'a> Intervals<'a> {
    fn from_fn(
        b: &'a Budget,
        rows: usize,
        cols: usize,
        mut f: impl FnMut(usize, usize) -> Checked<I<'a>>,
    ) -> Checked<Self> {
        if rows == 0 || cols == 0 || rows > DIMENSION || cols > DIMENSION {
            return Err(Refusal::Admission("finite refinement table shape"));
        }
        let lease = b.lease(rows * cols, false)?;
        let mut values = Vec::with_capacity(rows * cols);
        for i in 0..rows {
            for j in 0..cols {
                let x = f(i, j)?;
                if !std::ptr::eq(x.a, &b.arithmetic) {
                    return Err(Refusal::Admission("finite refinement arithmetic context"));
                }
                x.b()?;
                values.push(x);
            }
        }
        Ok(Self {
            lease,
            rows,
            cols,
            values,
        })
    }

    fn zero(b: &'a Budget, rows: usize, cols: usize) -> Checked<Self> {
        Self::from_fn(b, rows, cols, |_, _| Ok(b.arithmetic.i(0)))
    }

    fn copy(&self) -> Checked<Self> {
        Self::from_fn(self.lease.budget, self.rows, self.cols, |i, j| {
            Ok(self.get(i, j).clone())
        })
    }

    fn get(&self, i: usize, j: usize) -> &I<'a> {
        &self.values[i * self.cols + j]
    }

    fn set(&mut self, i: usize, j: usize, x: I<'a>) -> Checked<()> {
        if !std::ptr::eq(x.a, &self.lease.budget.arithmetic) {
            return Err(Refusal::Admission("finite refinement arithmetic context"));
        }
        x.b()?;
        self.values[i * self.cols + j] = x;
        Ok(())
    }
}

struct Integers<'a> {
    lease: Lease<'a>,
    rows: usize,
    cols: usize,
    values: Vec<BigInt>,
}

impl<'a> Integers<'a> {
    fn zero(b: &'a Budget, rows: usize, cols: usize) -> Checked<Self> {
        if rows == 0 || cols == 0 || rows > DIMENSION || cols > DIMENSION {
            return Err(Refusal::Admission("finite refinement grid shape"));
        }
        Ok(Self {
            lease: b.lease(rows * cols, true)?,
            rows,
            cols,
            values: vec![BigInt::from(0); rows * cols],
        })
    }

    fn copy(&self) -> Checked<Self> {
        let mut result = Self::zero(self.lease.budget, self.rows, self.cols)?;
        result.values.clone_from(&self.values);
        Ok(result)
    }

    fn get(&self, i: usize, j: usize) -> &BigInt {
        &self.values[i * self.cols + j]
    }

    fn set(&mut self, i: usize, j: usize, x: BigInt) -> Checked<()> {
        self.lease.budget.arithmetic.integer(x.clone())?;
        self.values[i * self.cols + j] = x;
        Ok(())
    }
}

// Ordinary shifted Legendre coefficients, sorted by index. Four terms suffice
// even for beta_1. Orthogonality is integral P_i P_j=delta_ij/(2i+1).
struct Series(Vec<(usize, R)>);

impl Series {
    fn new(terms: Vec<(usize, R)>) -> Checked<Self> {
        if terms.is_empty()
            || terms.len() > 4
            || terms.iter().any(|(j, _)| *j > DEGREE + 1)
            || terms.windows(2).any(|w| w[0].0 >= w[1].0)
        {
            return Err(Refusal::Admission("finite refinement Legendre support"));
        }
        Ok(Self(terms))
    }
}

struct Shape {
    value: Series,
    first: Series,
    second: Series,
    top: R,
    slope: R,
    third: R,
}

fn shape(b: &Budget, i: usize) -> Checked<Shape> {
    if i >= DEGREE {
        return Err(Refusal::Admission("finite refinement basis index"));
    }
    let (value, first, second, top, slope, third) = if i == 0 {
        (
            vec![
                (0, r_fraction(b, 1, 3)?),
                (1, r_fraction(b, 1, 2)?),
                (2, r_fraction(b, 1, 6)?),
            ],
            vec![(0, r_integer(b, 1)?), (1, r_integer(b, 1)?)],
            vec![(0, r_integer(b, 2)?)],
            1,
            2,
            0,
        )
    } else if i == 1 {
        (
            vec![
                (0, r_fraction(b, -1, 12)?),
                (1, r_fraction(b, -1, 20)?),
                (2, r_fraction(b, 1, 12)?),
                (3, r_fraction(b, 1, 20)?),
            ],
            vec![(1, r_fraction(b, 1, 2)?), (2, r_fraction(b, 1, 2)?)],
            vec![(0, r_integer(b, 1)?), (1, r_integer(b, 3)?)],
            0,
            1,
            6,
        )
    } else {
        let j = i as i64;
        let lower = r_fraction(b, 1, 4 * (2 * j + 1) * (2 * j - 1))?;
        let upper = r_fraction(b, 1, 4 * (2 * j + 1) * (2 * j + 3))?;
        let middle = r_sub(b, &r_integer(b, 0)?, &r_add(b, &lower, &upper)?)?;
        (
            vec![(i - 2, lower), (i, middle), (i + 2, upper)],
            vec![
                (i - 1, r_fraction(b, -1, 2 * (2 * j + 1))?),
                (i + 1, r_fraction(b, 1, 2 * (2 * j + 1))?),
            ],
            vec![(i, r_integer(b, 1)?)],
            0,
            0,
            j * (j + 1),
        )
    };
    Ok(Shape {
        value: Series::new(value)?,
        first: Series::new(first)?,
        second: Series::new(second)?,
        top: r_integer(b, top)?,
        slope: r_integer(b, slope)?,
        third: r_integer(b, third)?,
    })
}

fn series_inner(b: &Budget, x: &Series, y: &Series) -> Checked<R> {
    let mut sum = r_integer(b, 0)?;
    for (i, xi) in &x.0 {
        for (j, yj) in &y.0 {
            if i == j {
                let product = r_mul(b, xi, yj)?;
                let term = r_div(b, &product, &r_integer(b, (2 * i + 1) as i64)?)?;
                sum = r_add(b, &sum, &term)?;
            }
        }
    }
    Ok(sum)
}

fn curvature(b: &Budget, s: &Shape, relative: &R) -> Checked<Series> {
    let mut terms = Vec::with_capacity(4);
    for index in 0..=DEGREE + 1 {
        let v = s.value.0.iter().find(|(j, _)| *j == index);
        let c = s.second.0.iter().find(|(j, _)| *j == index);
        if v.is_none() && c.is_none() {
            continue;
        }
        let mut coefficient = r_integer(b, 0)?;
        if let Some((_, x)) = v {
            coefficient = r_mul(b, relative, x)?;
        }
        if let Some((_, x)) = c {
            coefficient = r_add(b, &coefficient, x)?;
        }
        terms.push((index, coefficient));
    }
    Series::new(terms)
}

struct Inputs {
    relative: R,
    alpha: R,
    restoring: R,
    kappa: R,
    normal: R,
    shear: R,
    time: R,
    tau: R,
}

impl Inputs {
    fn physical(b: &Budget, p: [R; 6], normal: R, shear: R, time: R) -> Checked<Self> {
        let [h, rho, mu, gravity, tension, q] = p;
        if [&h, &rho, &mu, &gravity, &tension, &q, &time]
            .iter()
            .any(|x| x.numer().sign() != Sign::Plus)
        {
            return Err(Refusal::Admission(
                "finite refinement positive parameters/time",
            ));
        }
        let nu = r_div(b, &mu, &rho)?;
        let h2 = r_mul(b, &h, &h)?;
        let alpha = r_mul(b, &q, &h)?;
        let relative = r_mul(b, &alpha, &alpha)?;
        let restoring = r_add(
            b,
            &r_mul(b, &rho, &gravity)?,
            &r_mul(b, &tension, &r_mul(b, &q, &q)?)?,
        )?;
        let kappa = r_div(
            b,
            &r_mul(b, &restoring, &r_mul(b, &h2, &h)?)?,
            &r_mul(b, &rho, &r_mul(b, &nu, &nu)?)?,
        )?;
        let tau = r_div(b, &r_mul(b, &nu, &time)?, &h2)?;
        Ok(Self {
            relative,
            alpha,
            restoring,
            kappa,
            normal,
            shear,
            time,
            tau,
        })
    }

    fn frozen(b: &Budget, binding: &super::ParameterLoadBinding) -> Checked<Self> {
        super::check_observation(binding.observation)?;
        let p: [R; 6] = super::PARAMETER_WORDS
            .into_iter()
            .map(|word| r_word(b, word))
            .collect::<Checked<Vec<_>>>()?
            .try_into()
            .map_err(|_| Refusal::Admission("finite refinement parameter shape"))?;
        if super::super::WAVES[0] != [1, 0] || super::super::WAVES[2] != [1, 2] {
            return Err(Refusal::Admission(
                "finite refinement phase reduction waves",
            ));
        }
        // The only other driven mode is exactly transverse: its Cartesian
        // longitudinal source is q*(-.002)+2q*.001=0 in exact word arithmetic.
        let other = r_add(
            b,
            &r_word(b, (-0.002_f64).to_bits())?,
            &r_mul(b, &r_integer(b, 2)?, &r_word(b, 0.001_f64.to_bits())?)?,
        )?;
        if other.numer().sign() != Sign::NoSign {
            return Err(Refusal::Admission(
                "finite refinement transverse decoupling",
            ));
        }
        let normal = r_add(
            b,
            &r_word(b, 0.01_f64.to_bits())?,
            &r_word(b, 0.02_f64.to_bits())?,
        )?;
        let shear = r_sub(
            b,
            &r_word(b, 0.002_f64.to_bits())?,
            &r_word(b, (-0.001_f64).to_bits())?,
        )?;
        let time = r_word(b, binding.observation.time_word)?;
        if time > r_fraction(b, 1, 32)? {
            return Err(Refusal::Admission("finite refinement constant prefix"));
        }
        Self::physical(b, p, normal, shear, time)
    }
}

struct Model<'a> {
    mass: Intervals<'a>,
    dissipation: Intervals<'a>,
    forcing: Intervals<'a>,
    top: Intervals<'a>,
    derivative: Intervals<'a>,
    viscous_output: Intervals<'a>,
}

fn band_value<'a>(band: &Intervals<'a>, i: usize, j: usize) -> I<'a> {
    let (row, col) = if i >= j { (i, j) } else { (j, i) };
    if row - col > BAND {
        band.lease.budget.arithmetic.i(0)
    } else {
        band.get(row, row - col).clone()
    }
}

fn weak_entries(
    b: &Budget,
    q2: &R,
    x: &Shape,
    y: &Shape,
    cx: &Series,
    cy: &Series,
) -> Checked<(R, R)> {
    let first = series_inner(b, &x.first, &y.first)?;
    let mass = r_add(
        b,
        &series_inner(b, &x.value, &y.value)?,
        &r_div(b, &first, q2)?,
    )?;
    let dissipation = r_add(
        b,
        &r_mul(b, &r_integer(b, 4)?, &first)?,
        &r_div(b, &series_inner(b, cx, cy)?, q2)?,
    )?;
    Ok((mass, dissipation))
}

fn assemble<'a>(b: &'a Budget, inputs: &Inputs, n: usize) -> Checked<Model<'a>> {
    if !(2..=DEGREE).contains(&n) || 16 * n + 256 > MAX_RATIONAL_ENTRIES {
        return Err(Refusal::Admission(
            "finite refinement assembly degree/storage",
        ));
    }
    let a = &b.arithmetic;
    let shapes = (0..n).map(|i| shape(b, i)).collect::<Checked<Vec<_>>>()?;
    let curvatures = shapes
        .iter()
        .map(|s| curvature(b, s, &inputs.relative))
        .collect::<Checked<Vec<_>>>()?;
    let mut mass = Intervals::zero(b, n, BAND + 1)?;
    let mut dissipation = Intervals::zero(b, n, BAND + 1)?;
    // Check every pair, including every entry omitted from band storage. This
    // makes accidental support/band changes a refusal, not silent truncation.
    for i in 0..n {
        b.wall()?;
        for j in 0..=i {
            let (m, d) = weak_entries(
                b,
                &inputs.relative,
                &shapes[i],
                &shapes[j],
                &curvatures[i],
                &curvatures[j],
            )?;
            let mut w = b.work.get();
            w.assembled_pairs += 1;
            if i - j > BAND {
                if m.numer().sign() != Sign::NoSign || d.numer().sign() != Sign::NoSign {
                    return Err(Refusal::Admission("finite refinement exact band zeros"));
                }
                w.zero_pairs += 1;
            } else {
                mass.set(i, i - j, a.rational(&m))?;
                dissipation.set(i, i - j, a.rational(&d))?;
            }
            b.work.set(w);
        }
    }
    let forcing = Intervals::from_fn(b, n, 1, |i, _| {
        Ok(a.rational(&r_add(
            b,
            &r_mul(b, &inputs.normal, &shapes[i].top)?,
            &r_mul(
                b,
                &r_div(b, &inputs.shear, &inputs.alpha)?,
                &shapes[i].slope,
            )?,
        )?))
    })?;
    let top = Intervals::from_fn(b, n, 1, |i, _| Ok(a.rational(&shapes[i].top)))?;
    let derivative = Intervals::from_fn(b, n, 1, |i, _| Ok(a.rational(&shapes[i].slope)))?;
    let viscous_output = Intervals::from_fn(b, n, 1, |i, _| {
        Ok(a.rational(&r_sub(
            b,
            &r_div(b, &shapes[i].third, &inputs.relative)?,
            &shapes[i].slope,
        )?))
    })?;
    Ok(Model {
        mass,
        dissipation,
        forcing,
        top,
        derivative,
        viscous_output,
    })
}

struct Factor<'a> {
    lower: Intervals<'a>,
    diagonal: Intervals<'a>,
}

fn mass_factor<'a>(mass: &Intervals<'a>) -> Checked<Factor<'a>> {
    let b = mass.lease.budget;
    let n = mass.rows;
    if mass.cols != BAND + 1 || !(2..=DEGREE).contains(&n) {
        return Err(Refusal::Admission("finite refinement mass shape"));
    }
    let mut w = b.work.get();
    if w.mass_factorizations != 0 {
        return Err(Refusal::Resource("finite refinement mass factorizations"));
    }
    w.mass_factorizations = 1;
    b.work.set(w);
    let mut lower = Intervals::zero(b, n, BAND + 1)?;
    let mut diagonal = Intervals::zero(b, n, 1)?;
    for j in 0..n {
        b.wall()?;
        lower.set(j, 0, b.arithmetic.i(1))?;
        let mut pivot = mass.get(j, 0).clone();
        for k in j.saturating_sub(BAND)..j {
            pivot = pivot - lower.get(j, j - k).square() * diagonal.get(k, 0);
        }
        pivot.positive()?;
        diagonal.set(j, 0, pivot)?;
        for i in j + 1..n.min(j + BAND + 1) {
            let mut value = mass.get(i, i - j).clone();
            for k in i.saturating_sub(BAND)..j {
                value = value - lower.get(i, i - k) * lower.get(j, j - k) * diagonal.get(k, 0);
            }
            lower.set(i, i - j, value / diagonal.get(j, 0))?;
        }
    }
    Ok(Factor { lower, diagonal })
}

fn mass_solve<'a>(factor: &Factor<'a>, right: &Intervals<'a>) -> Checked<Intervals<'a>> {
    let b = factor.lower.lease.budget;
    let n = factor.lower.rows;
    if right.rows != n || right.cols != 1 || !std::ptr::eq(b, right.lease.budget) {
        return Err(Refusal::Admission("finite refinement mass right side"));
    }
    let mut w = b.work.get();
    if w.right_sides >= DEGREE + 4 {
        return Err(Refusal::Resource("finite refinement mass right sides"));
    }
    w.right_sides += 1;
    b.work.set(w);
    let mut solved = right.copy()?;
    for i in 0..n {
        let mut x = solved.get(i, 0).clone();
        for j in i.saturating_sub(BAND)..i {
            x = x - factor.lower.get(i, i - j) * solved.get(j, 0);
        }
        solved.set(i, 0, x)?;
    }
    for i in 0..n {
        solved.set(i, 0, solved.get(i, 0) / factor.diagonal.get(i, 0))?;
    }
    for i in (0..n).rev() {
        let mut x = solved.get(i, 0).clone();
        for j in i + 1..n.min(i + BAND + 1) {
            x = x - factor.lower.get(j, j - i) * solved.get(j, 0);
        }
        solved.set(i, 0, x)?;
    }
    Ok(solved)
}

fn generator<'a>(
    b: &'a Budget,
    model: &Model<'a>,
    factor: &Factor<'a>,
    kappa: &R,
) -> Checked<Intervals<'a>> {
    let n = model.mass.rows;
    let a = &b.arithmetic;
    let mut matrix = Intervals::zero(b, n + 2, n + 2)?;
    for j in 0..n + 2 {
        b.wall()?;
        let right = Intervals::from_fn(b, n, 1, |i, _| {
            Ok(if j < n {
                -band_value(&model.dissipation, i, j)
            } else if j == n {
                -model.top.get(i, 0)
            } else {
                model.forcing.get(i, 0).clone()
            })
        })?;
        let column = mass_solve(factor, &right)?;
        for i in 0..n {
            matrix.set(i, j, column.get(i, 0).clone())?;
        }
        if j < n {
            matrix.set(n, j, a.rational(kappa) * model.top.get(j, 0))?;
        }
    }
    let mut w = b.work.get();
    w.generator_entries = (n + 2) * (n + 2);
    b.work.set(w);
    Ok(matrix)
}

struct OutputRows<'a> {
    rows: Intervals<'a>,
    feed: Intervals<'a>,
    dual: Intervals<'a>,
}

fn dual_norm<'a>(factor: &Factor<'a>, row: &Intervals<'a>, kappa: &I<'a>) -> Checked<I<'a>> {
    let b = factor.lower.lease.budget;
    let n = factor.lower.rows;
    if row.rows != n + 1 || row.cols != 1 {
        return Err(Refusal::Admission("finite refinement output dual shape"));
    }
    let velocity = Intervals::from_fn(b, n, 1, |i, _| Ok(row.get(i, 0).clone()))?;
    let solved = mass_solve(factor, &velocity)?;
    let mut square = kappa * row.get(n, 0).square();
    for i in 0..n {
        square = square + row.get(i, 0) * solved.get(i, 0);
    }
    // The actual quadratic form is nonnegative by the verified positive mass
    // pivots. Its interval upper endpoint is all the square root needs.
    if square.b()?.hi < BigInt::from(0) {
        return Err(Refusal::Admission(
            "finite refinement nonnegative output dual",
        ));
    }
    let upper = square.upper().sqrt().upper();
    upper.b()?;
    Ok(upper)
}

fn output_rows<'a>(
    b: &'a Budget,
    model: &Model<'a>,
    factor: &Factor<'a>,
    matrix: &Intervals<'a>,
    inputs: &Inputs,
) -> Checked<OutputRows<'a>> {
    let n = model.mass.rows;
    let a = &b.arithmetic;
    let relative = a.rational(&inputs.relative);
    let mut rows = Intervals::zero(b, 2, n + 1)?;
    let mut feed = Intervals::zero(b, 2, 1)?;
    for j in 0..n + 2 {
        let mut rate = a.i(0);
        for i in 0..n {
            let d = model.derivative.get(i, 0);
            if d.b()?.lo != BigInt::from(0) || d.b()?.hi != BigInt::from(0) {
                rate = rate + d * matrix.get(i, j);
            }
        }
        let viscous = if j < n {
            model.viscous_output.get(j, 0).clone()
        } else {
            a.i(0)
        };
        let pressure = viscous - rate / &relative;
        if j == n + 1 {
            feed.set(0, 0, pressure.clone())?;
            feed.set(1, 0, -pressure)?;
        } else {
            let derivative = if j < n {
                model.derivative.get(j, 0).clone()
            } else {
                a.i(0)
            };
            rows.set(0, j, pressure.clone())?;
            rows.set(1, j, derivative * 2 - pressure)?;
        }
    }
    let kappa = a.rational(&inputs.kappa);
    let dual = Intervals::from_fn(b, 2, 1, |channel, _| {
        let row = Intervals::from_fn(b, n + 1, 1, |i, _| Ok(rows.get(channel, i).clone()))?;
        dual_norm(factor, &row, &kappa)
    })?;
    Ok(OutputRows { rows, feed, dual })
}

fn energy_from_infinity<'a>(model: &Model<'a>, kappa: &I<'a>) -> Checked<I<'a>> {
    let b = model.mass.lease.budget;
    let mut square = b.arithmetic.i(1) / kappa;
    for i in 0..model.mass.rows {
        for offset in 0..=BAND.min(i) {
            let entry = model.mass.get(i, offset).abs_upper();
            square = square + if offset == 0 { entry } else { entry * 2 };
        }
    }
    let result = square.upper().sqrt().upper();
    result.b()?;
    Ok(result)
}

struct Approximation<'a> {
    matrix: Integers<'a>,
    eta: I<'a>,
    norm: I<'a>,
}

fn replacement_bounds<'a>(
    b: &'a Budget,
    exact: &Intervals<'a>,
    point: &Integers<'a>,
) -> Checked<(I<'a>, I<'a>)> {
    if exact.rows != exact.cols || point.rows != exact.rows || point.cols != exact.cols {
        return Err(Refusal::Admission(
            "finite refinement matrix replacement shape",
        ));
    }
    let mut norm = BigInt::from(0);
    let mut eta = BigInt::from(0);
    for i in 0..exact.rows {
        let mut exact_sum = BigInt::from(0);
        let mut point_sum = BigInt::from(0);
        let mut error_sum = BigInt::from(0);
        for j in 0..exact.cols {
            let bounds = exact.get(i, j).b()?;
            let x = point.get(i, j);
            if i + 1 == exact.rows
                && (bounds.lo != BigInt::from(0)
                    || bounds.hi != BigInt::from(0)
                    || x != &BigInt::from(0))
            {
                return Err(Refusal::Admission(
                    "finite refinement exact affine matrix row",
                ));
            }
            let magnitude = std::cmp::max(-&bounds.lo, bounds.hi.clone());
            exact_sum = integer_add(b, &exact_sum, &magnitude)?;
            point_sum = integer_add(b, &point_sum, &std::cmp::max(-x, x.clone()))?;
            let left = integer_sub(b, x, &bounds.lo)?;
            let right = integer_sub(b, &bounds.hi, x)?;
            error_sum = integer_add(b, &error_sum, &std::cmp::max(left, right))?;
        }
        norm = norm.max(exact_sum).max(point_sum);
        eta = eta.max(error_sum);
    }
    let norm = b.arithmetic.bounds(norm.clone(), norm);
    let eta = b.arithmetic.bounds(eta.clone(), eta);
    norm.b()?;
    eta.b()?;
    Ok((eta, norm))
}

fn dyadic_generator<'a>(b: &'a Budget, exact: &Intervals<'a>) -> Checked<Approximation<'a>> {
    let mut matrix = Integers::zero(b, exact.rows, exact.cols)?;
    for i in 0..exact.rows {
        for j in 0..exact.cols {
            let x = exact.get(i, j).b()?;
            let sum = integer_add(b, &x.lo, &x.hi)?;
            matrix.set(i, j, nearest(b, &sum, &BigInt::from(2))?)?;
        }
    }
    let (eta, norm) = replacement_bounds(b, exact, &matrix)?;
    Ok(Approximation { matrix, eta, norm })
}

struct Prepared<'a> {
    approximation: Approximation<'a>,
    outputs: OutputRows<'a>,
    energy_from_infinity: I<'a>,
    smallest_pivot: I<'a>,
}

fn prepare<'a>(b: &'a Budget, inputs: &Inputs, n: usize) -> Checked<Prepared<'a>> {
    let model = assemble(b, inputs, n)?;
    let factor = mass_factor(&model.mass)?;
    let exact = generator(b, &model, &factor, &inputs.kappa)?;
    let outputs = output_rows(b, &model, &factor, &exact, inputs)?;
    let energy_from_infinity = energy_from_infinity(&model, &b.arithmetic.rational(&inputs.kappa))?;
    let mut lower = factor.diagonal.get(0, 0).b()?.lo.clone();
    for i in 1..n {
        b.arithmetic.charge()?;
        lower = lower.min(factor.diagonal.get(i, 0).b()?.lo.clone());
    }
    let smallest_pivot = b.arithmetic.bounds(lower.clone(), lower);
    smallest_pivot.positive()?;
    let approximation = dyadic_generator(b, &exact)?;
    Ok(Prepared {
        approximation,
        outputs,
        energy_from_infinity,
        smallest_pivot,
    })
}

fn local_parameters<'a>(
    b: &'a Budget,
    approximation: &Approximation<'a>,
    dt: &R,
) -> Checked<(I<'a>, I<'a>, I<'a>)> {
    if dt.numer().sign() != Sign::Plus {
        return Err(Refusal::Admission("finite refinement positive substep"));
    }
    let a = &b.arithmetic;
    let delta = a.rational(dt);
    let norm = (&delta * &approximation.norm).upper();
    if norm.b()?.lo < BigInt::from(0) || norm.b()?.hi > a.i(LOCAL_NORM_LIMIT).b()?.lo {
        return Err(Refusal::Resource("finite refinement local norm"));
    }
    let mut tail = a.i(EXPONENTIAL_BOUND);
    for k in 1..=TAYLOR_DEGREE + 1 {
        tail = tail * &norm / (k as i64);
    }
    let rounding = a.bounds(
        BigInt::from(EXPONENTIAL_BOUND * TAYLOR_DEGREE as i64 / 2),
        BigInt::from(EXPONENTIAL_BOUND * TAYLOR_DEGREE as i64 / 2),
    );
    norm.b()?;
    tail.b()?;
    rounding.b()?;
    Ok((norm, tail.upper(), rounding))
}

fn point_norm<'a>(b: &'a Budget, x: &Integers<'a>) -> Checked<I<'a>> {
    let mut maximum = BigInt::from(0);
    for value in &x.values {
        b.arithmetic.charge()?;
        maximum = maximum.max(std::cmp::max(-value, value.clone()));
    }
    let result = b.arithmetic.bounds(maximum.clone(), maximum);
    result.b()?;
    Ok(result)
}

fn taylor_step<'a>(
    b: &'a Budget,
    matrix: &Integers<'a>,
    x: &Integers<'a>,
    numerator: &BigInt,
    denominators: &Integers<'a>,
) -> Checked<Integers<'a>> {
    let d = matrix.rows;
    if matrix.cols != d
        || x.rows != d
        || x.cols != 1
        || denominators.rows != TAYLOR_DEGREE
        || denominators.cols != 1
    {
        return Err(Refusal::Admission("finite refinement Taylor shape"));
    }
    let mut term = x.copy()?;
    let mut sum = x.copy()?;
    for k in 0..TAYLOR_DEGREE {
        let mut next = Integers::zero(b, d, 1)?;
        for i in 0..d {
            let mut dot = BigInt::from(0);
            for j in 0..d {
                let mut w = b.work.get();
                if w.dot_terms >= (STEPS * TAYLOR_DEGREE * DIMENSION * DIMENSION) as u64 {
                    return Err(Refusal::Resource("finite refinement dot terms"));
                }
                let product = integer_product(b, matrix.get(i, j), term.get(j, 0))?;
                w.dot_terms += 1;
                b.work.set(w);
                dot = integer_add(b, &dot, &product)?;
            }
            let scaled = integer_product(b, &dot, numerator)?;
            next.set(i, 0, nearest(b, &scaled, denominators.get(k, 0))?)?;
        }
        term = next;
        for i in 0..d {
            sum.set(i, 0, integer_add(b, sum.get(i, 0), term.get(i, 0))?)?;
        }
        if term.get(d - 1, 0) != &BigInt::from(0) || sum.get(d - 1, 0) != x.get(d - 1, 0) {
            return Err(Refusal::Admission(
                "finite refinement exact affine recurrence",
            ));
        }
        let mut w = b.work.get();
        w.taylor_updates += 1;
        b.work.set(w);
    }
    Ok(sum)
}

struct Evolution<'a> {
    state: Integers<'a>,
    local_norm: I<'a>,
    taylor_tail: I<'a>,
    rounding_defect: I<'a>,
    sum_local_defects: I<'a>,
    energy_error: I<'a>,
}

fn propagate<'a>(
    b: &'a Budget,
    approximation: &Approximation<'a>,
    dt: &R,
    energy_from_infinity: &I<'a>,
    steps: usize,
) -> Checked<Evolution<'a>> {
    if steps == 0 || steps > STEPS {
        return Err(Refusal::Admission("finite refinement substep count"));
    }
    let a = &b.arithmetic;
    let (local_norm, taylor_tail, rounding_defect) = local_parameters(b, approximation, dt)?;
    let d = approximation.matrix.rows;
    let mut state = Integers::zero(b, d, 1)?;
    state.set(d - 1, 0, BigInt::from(1) << BITS)?;
    let mut denominators = Integers::zero(b, TAYLOR_DEGREE, 1)?;
    let grid_denominator = integer_product(b, &(BigInt::from(1) << BITS), dt.denom())?;
    for k in 0..TAYLOR_DEGREE {
        denominators.set(
            k,
            0,
            integer_product(b, &grid_denominator, &BigInt::from(k + 1))?,
        )?;
    }
    let delta = a.rational(dt);
    let mut sum_local_defects = a.i(0);
    for _ in 0..steps {
        b.wall()?;
        let size = point_norm(b, &state)?;
        let next = taylor_step(b, &approximation.matrix, &state, dt.numer(), &denominators)?;
        let replacement = &delta * &approximation.eta * &size * EXPONENTIAL_BOUND;
        let local = replacement + &taylor_tail * &size + &rounding_defect;
        sum_local_defects = (sum_local_defects + local).upper();
        sum_local_defects.b()?;
        state = next;
        let mut w = b.work.get();
        w.steps += 1;
        b.work.set(w);
    }
    let energy_error = (energy_from_infinity * &sum_local_defects).upper();
    energy_error.b()?;
    b.wall()?;
    Ok(Evolution {
        state,
        local_norm,
        taylor_tail,
        rounding_defect,
        sum_local_defects,
        energy_error,
    })
}

fn readout<'a>(
    b: &'a Budget,
    rows: &OutputRows<'a>,
    evolution: &Evolution<'a>,
) -> Checked<[I<'a>; 2]> {
    let d = evolution.state.rows;
    if rows.rows.cols + 1 != d || rows.rows.rows != 2 || evolution.state.cols != 1 {
        return Err(Refusal::Admission("finite refinement readout shape"));
    }
    let mut results = Vec::with_capacity(2);
    for channel in 0..2 {
        let mut center = rows.feed.get(channel, 0).clone();
        for j in 0..d - 1 {
            let x = evolution.state.get(j, 0);
            center = center + rows.rows.get(channel, j) * b.arithmetic.bounds(x.clone(), x.clone());
        }
        let allowance = (rows.dual.get(channel, 0) * &evolution.energy_error).upper();
        let enclosed = center.widen(&allowance)?;
        enclosed.b()?;
        results.push(enclosed);
    }
    results
        .try_into()
        .map_err(|_| Refusal::Admission("finite refinement output channels"))
}

struct Stream<W> {
    writer: W,
    bytes: usize,
    records: usize,
}

impl<W: Write> Stream<W> {
    fn write(&mut self, mut bytes: &[u8]) -> Checked<()> {
        while !bytes.is_empty() {
            let n = self.writer.write(bytes).map_err(|_| Refusal::Output)?;
            if n == 0 || n > bytes.len() {
                return Err(Refusal::Output);
            }
            self.bytes += n;
            bytes = &bytes[n..];
        }
        Ok(())
    }

    fn line(&mut self, line: &str) -> Checked<()> {
        let bytes = self
            .bytes
            .checked_add(line.len() + 1)
            .ok_or(Refusal::Output)?;
        if bytes > MAX_OUTPUT_BYTES {
            return Err(Refusal::Resource("finite refinement output bytes"));
        }
        self.write(line.as_bytes())?;
        self.write(b"\n")?;
        debug_assert_eq!(self.bytes, bytes);
        self.records += 1;
        Ok(())
    }
}

fn text(b: &Budget, x: &I<'_>) -> Checked<String> {
    let bounds = x.b()?;
    let scale = BigInt::from(10).pow(62);
    let denominator = BigInt::from(1) << BITS;
    let low = integer_product(b, &bounds.lo, &scale)?;
    let high = integer_product(b, &bounds.hi, &scale)?;
    b.arithmetic.charge()?;
    let low = super::floor_div(&low, &denominator);
    b.arithmetic.charge()?;
    let high = super::ceil_div(&high, &denominator);
    Ok(format!("[{low}e-62,{high}e-62]"))
}

fn conditional_reference(b: &Budget) -> Checked<[I<'_>; 2]> {
    let endpoints = [
        ["-2995709763318106585", "-2994383154124630071"],
        ["2999999227213230860", "2999999230798520083"],
    ];
    let mut output = Vec::with_capacity(2);
    for pair in endpoints {
        let mut values = Vec::with_capacity(2);
        for value in pair {
            b.rational_charge()?;
            let n = BigInt::parse_bytes(value.as_bytes(), 10)
                .ok_or(Refusal::Admission("finite refinement conditional endpoint"))?;
            let exact = r_checked(b, R::new(n, BigInt::from(10).pow(20)))?;
            values.push(b.arithmetic.rational(&exact));
        }
        let interval = b
            .arithmetic
            .bounds(values[0].b()?.lo.clone(), values[1].b()?.hi.clone());
        interval.b()?;
        output.push(interval);
    }
    output
        .try_into()
        .map_err(|_| Refusal::Admission("finite refinement conditional channels"))
}

fn decision(distance: &I<'_>, allowance: &I<'_>) -> Checked<&'static str> {
    let distance = distance.b()?;
    let allowance = allowance.b()?;
    Ok(if distance.hi <= allowance.lo {
        "WithinAllowance"
    } else if distance.lo > allowance.hi {
        "OutsideAllowance"
    } else {
        "OverlappingAllowance"
    })
}

fn check_width(b: &Budget, values: &[I<'_>; 2]) -> Checked<()> {
    for (channel, value) in values.iter().enumerate() {
        let maximum_width = b.arithmetic.word(super::REFERENCE_LIMIT_WORDS[channel]) / 10;
        b.arithmetic.charge()?;
        if value.width()? > maximum_width.b()?.lo {
            return Err(Refusal::Resource("finite refinement output width"));
        }
    }
    Ok(())
}

fn completion_guard(b: &Budget) -> Checked<()> {
    b.wall()?;
    let w = b.work.get();
    if w.assembled_pairs != DEGREE * (DEGREE + 1) / 2
        || w.zero_pairs != DEGREE * (DEGREE + 1) / 2 - ((BAND + 1) * DEGREE - BAND * (BAND + 1) / 2)
        || w.mass_factorizations != 1
        || w.right_sides != DEGREE + 4
        || w.generator_entries != DIMENSION * DIMENSION
        || w.steps != STEPS
        || w.taylor_updates != (STEPS * TAYLOR_DEGREE) as u64
        || w.dot_terms != (STEPS * TAYLOR_DEGREE * DIMENSION * DIMENSION) as u64
        || w.grid_roundings != (DIMENSION * DIMENSION + STEPS * TAYLOR_DEGREE * DIMENSION) as u64
        || w.live_intervals != 0
        || w.live_integers != 0
    {
        return Err(Refusal::Resource(
            "finite refinement incomplete work/storage coverage",
        ));
    }
    Ok(())
}

fn run_case(
    b: &Budget,
    stream: &mut Stream<impl Write>,
    binding: &super::ParameterLoadBinding,
) -> Checked<()> {
    b.wall()?;
    let a = &b.arithmetic;
    let inputs = Inputs::frozen(b, binding)?;
    stream.line(&format!(
        "finite_refinement_inputs completed=false parameter_words={:?} Q_exact={} alpha_exact={} K_exact={} kappa_exact={} physical_time={} diffusive_time={} normal_realized={} rotated_shear_realized={}",
        super::PARAMETER_WORDS,
        text(b, &a.rational(&inputs.relative))?,
        text(b, &a.rational(&inputs.alpha))?,
        text(b, &a.rational(&inputs.restoring))?,
        text(b, &a.rational(&inputs.kappa))?,
        text(b, &a.rational(&inputs.time))?,
        text(b, &a.rational(&inputs.tau))?,
        text(b, &a.rational(&inputs.normal))?,
        text(b, &a.rational(&inputs.shear))?
    ))?;
    let prepared = prepare(b, &inputs, DEGREE)?;
    let dt = r_div(b, &inputs.tau, &r_integer(b, STEPS as i64)?)?;
    stream.line(&format!(
        "finite_refinement_prepared completed=false weak_pairs={} exact_band_zero_pairs={} positive_mass_pivot_lower={} mass_factorizations={} right_sides={} generator_maximum_row_norm={} replacement_eta={} energy_from_infinity={} pressure_dual={} traction_dual={} pressure_feedthrough={} traction_feedthrough={} substep={}",
        b.work.get().assembled_pairs, b.work.get().zero_pairs,
        text(b, &prepared.smallest_pivot)?, b.work.get().mass_factorizations, b.work.get().right_sides,
        text(b, &prepared.approximation.norm)?, text(b, &prepared.approximation.eta)?,
        text(b, &prepared.energy_from_infinity)?, text(b, prepared.outputs.dual.get(0,0))?,
        text(b, prepared.outputs.dual.get(1,0))?, text(b, prepared.outputs.feed.get(0,0))?,
        text(b, prepared.outputs.feed.get(1,0))?, text(b, &a.rational(&dt))?
    ))?;
    let evolution = propagate(
        b,
        &prepared.approximation,
        &dt,
        &prepared.energy_from_infinity,
        STEPS,
    )?;
    let values = readout(b, &prepared.outputs, &evolution)?;
    check_width(b, &values)?;
    stream.line(&format!(
        "finite_refinement_endpoint completed=false degree={DEGREE} steps={STEPS} t=1/1024 cell=63 theta=1 side=Left r=1 turns=[1/8,0] pressure_Pa={} Tzz_Pa={} arithmetic_whole_width_pressure_Pa={} arithmetic_whole_width_Tzz_Pa={} local_norm={} local_Taylor_tail={} local_rounding_allowance={} sum_local_infinity_defects={} energy_error={} pressure_transport_allowance={} traction_transport_allowance={} affine_coordinate=exact_one rate_source=original_mass_equation pressure_source=original_longitudinal_momentum",
        text(b, &values[0])?, text(b, &values[1])?,
        text(b, &a.bounds(values[0].width()?, values[0].width()?))?,
        text(b, &a.bounds(values[1].width()?, values[1].width()?))?, text(b, &evolution.local_norm)?,
        text(b, &evolution.taylor_tail)?, text(b, &evolution.rounding_defect)?,
        text(b, &evolution.sum_local_defects)?, text(b, &evolution.energy_error)?,
        text(b, &(prepared.outputs.dual.get(0,0)*&evolution.energy_error).upper())?,
        text(b, &(prepared.outputs.dual.get(1,0)*&evolution.energy_error).upper())?
    ))?;
    let reference = conditional_reference(b)?;
    for channel in 0..2 {
        let signed = &values[channel] - &reference[channel];
        let distance = super::absolute_range(&signed)?;
        let allowance = a.word(super::REFERENCE_LIMIT_WORDS[channel]);
        stream.line(&format!(
            "finite_refinement_conditional completed=false channel={} finite_value={} conditional_reference={} conditional_absolute_discrepancy={} unchanged_allowance={} conditional_decision={} continuum_transfer=AssumedNotFormalized reference_log_sha256={CONDITIONAL_LOG_SHA256} stored_n80_trajectory=NotSupplied",
            ["P", "Tzz"][channel], text(b, &values[channel])?, text(b, &reference[channel])?,
            text(b, &distance)?, text(b, &allowance)?, decision(&distance, &allowance)?
        ))?;
    }
    Ok(())
}

#[derive(Debug)]
pub(crate) struct Completion {
    pub degree: usize,
    pub steps: usize,
    pub counts: Counts,
    pub bytes: usize,
}

pub(crate) fn run(writer: impl Write, binding: super::ParameterLoadBinding) -> Checked<Completion> {
    let b = Budget::new();
    let mut stream = Stream {
        writer,
        bytes: 0,
        records: 0,
    };
    stream.line(&format!(
        "finite_refinement format=1 completed=false degree={DEGREE} dimension={DIMENSION} precision_bits={BITS} integer_bits_cap={} operations_cap={MAX_OPERATIONS} interval_entry_cap={MAX_INTERVAL_ENTRIES} integer_entry_cap={MAX_INTEGER_ENTRIES} rational_entry_bound={MAX_RATIONAL_ENTRIES} numeric_storage_forecast_MiB=64 output_bytes_cap={MAX_OUTPUT_BYTES} wall_seconds=600 substeps={STEPS} Taylor_degree={TAYLOR_DEGREE} local_norm_limit={LOCAL_NORM_LIMIT} no_automatic_escalation=true",
        super::MAX_BITS
    ))?;
    stream.line("finite_refinement_contract completed=false target=ContinuousTimeFiniteGalerkinFromOriginalBinary64Words physical_instrument=[original_P,upward_Tzz] initial_velocity_and_height_rest=Premise original_bulk_and_kinematic_sources_zero=Premise original_cells=32 active_cells=0..15 prefix_cells=64 source_constant_on_entire_prefix=true startup_load_right_limit=true final_receipt=Left_cell63_theta1_r1_turns[1/8,0] realized_phases=[1,1] mode0=cos_plus_sin other_poloidal_source=ExactZero coordinates=[u/(1_Pa),zeta/(1_Pa),dimensionless_affine_one] u=(mu/h)W zeta=K_H clock=tau=nu*t/h^2 energy=ScalarRealizedPhaseSum no_stored_n80_correspondence=true higher_degree_ladder=HOLD")?;
    stream.line(super::ANALYTIC_CONTRACT)?;
    let result = run_case(&b, &mut stream, &binding).and_then(|()| {
        if stream.records != RECORDS - 1 {
            return Err(Refusal::Resource(
                "finite refinement incomplete output coverage",
            ));
        }
        completion_guard(&b)
    });
    if let Err(refusal) = result {
        stream.line(&format!(
            "finite_refinement_refusal completed=false reason={refusal:?} no_retry=true counts={:?} work={:?}",
            b.arithmetic.counts.get(), b.work.get()
        ))?;
        stream.writer.flush().map_err(|_| Refusal::Output)?;
        return Err(refusal);
    }
    stream.line(&format!(
        "finite_refinement_completion finite_completed=true caller_return_and_flush_required=true degree={DEGREE} steps={STEPS} channels=2 conditional_comparisons=2 counts_before_record={:?} work={:?} records_before_record={} bytes_before_record={} physical_fidelity=ConditionalAtOnePoint no_stored_n80_qualification=true no_profile_qualification=true higher_degree_ladder=HOLD",
        b.arithmetic.counts.get(), b.work.get(), stream.records, stream.bytes
    ))?;
    stream.writer.flush().map_err(|_| Refusal::Output)?;
    b.wall()?;
    let mut counts = b.arithmetic.counts.get();
    counts.bytes = stream.bytes;
    Ok(Completion {
        degree: DEGREE,
        steps: STEPS,
        counts,
        bytes: stream.bytes,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn fraction(n: i64, d: i64) -> R {
        R::new(n.into(), d.into())
    }

    fn contains(x: &I<'_>, exact: &R) {
        let bounds = x.b().unwrap();
        let scale = BigInt::from(1) << BITS;
        assert!(R::new(bounds.lo.clone(), scale.clone()) <= *exact);
        assert!(R::new(bounds.hi.clone(), scale) >= *exact);
    }

    fn choose(n: usize, k: usize) -> i64 {
        (0..k).fold(1_i64, |x, j| x * (n - j) as i64 / (j + 1) as i64)
    }

    // Independent closed monomial formula, rather than the sparse integration
    // identities used by the checker. Only small degrees are exercised here.
    fn legendre(n: usize) -> Vec<R> {
        (0..=n)
            .map(|j| {
                fraction(
                    if (n + j).is_multiple_of(2) { 1 } else { -1 }
                        * choose(n, j)
                        * choose(n + j, j),
                    1,
                )
            })
            .collect()
    }

    fn derivative(p: &[R]) -> Vec<R> {
        p.iter()
            .enumerate()
            .skip(1)
            .map(|(j, x)| x * BigInt::from(j))
            .collect()
    }

    fn polynomial(i: usize) -> Vec<R> {
        if i == 0 {
            vec![fraction(0, 1), fraction(0, 1), fraction(1, 1)]
        } else if i == 1 {
            vec![
                fraction(0, 1),
                fraction(0, 1),
                fraction(-1, 1),
                fraction(1, 1),
            ]
        } else {
            let mut p = vec![fraction(0, 1); i + 3];
            for (j, x) in legendre(i).into_iter().enumerate() {
                p[j + 2] = x / BigInt::from((j + 1) * (j + 2));
            }
            p
        }
    }

    fn expand(series: &Series) -> Vec<R> {
        let mut p = vec![fraction(0, 1); series.0.last().unwrap().0 + 1];
        for (j, x) in &series.0 {
            for (i, coefficient) in legendre(*j).into_iter().enumerate() {
                p[i] += x * coefficient;
            }
        }
        p
    }

    fn inner(x: &[R], y: &[R]) -> R {
        let mut sum = fraction(0, 1);
        for (i, a) in x.iter().enumerate() {
            for (j, b) in y.iter().enumerate() {
                sum += a * b / BigInt::from(i + j + 1);
            }
        }
        sum
    }

    fn nonunit_inputs(b: &Budget) -> Inputs {
        Inputs::physical(
            b,
            [2, 3, 5, 7, 11, 1].map(|x| fraction(x, 1)),
            fraction(1, 1),
            fraction(2, 1),
            fraction(1, 2),
        )
        .unwrap()
    }

    #[test]
    fn finite_refinement_sparse_weak_forms_equal_independent_small_monomials() {
        let b = Budget::new();
        let q2 = fraction(9, 4);
        for i in 0..8 {
            let s = shape(&b, i).unwrap();
            let p = polynomial(i);
            let first = derivative(&p);
            let second = derivative(&first);
            let third = derivative(&second);
            assert_eq!(expand(&s.value), p);
            assert_eq!(expand(&s.first), first);
            assert_eq!(expand(&s.second), second);
            assert_eq!(p[0], fraction(0, 1));
            assert_eq!(first[0], fraction(0, 1));
            assert_eq!(s.top, p.iter().sum::<R>());
            assert_eq!(s.slope, first.iter().sum::<R>());
            assert_eq!(s.third, third.iter().sum::<R>());
            for j in 0..8 {
                let t = shape(&b, j).unwrap();
                let cx = curvature(&b, &s, &q2).unwrap();
                let cy = curvature(&b, &t, &q2).unwrap();
                let (m, d) = weak_entries(&b, &q2, &s, &t, &cx, &cy).unwrap();
                let other = polynomial(j);
                let df = derivative(&other);
                let ddf = derivative(&df);
                let mut pc = second.clone();
                pc.resize(p.len(), fraction(0, 1));
                for (x, y) in pc.iter_mut().zip(&p) {
                    *x += &q2 * y;
                }
                let mut oc = ddf.clone();
                oc.resize(other.len(), fraction(0, 1));
                for (x, y) in oc.iter_mut().zip(&other) {
                    *x += &q2 * y;
                }
                assert_eq!(m, inner(&p, &other) + inner(&first, &df) / &q2);
                assert_eq!(
                    d,
                    fraction(4, 1) * inner(&first, &df) + inner(&pc, &oc) / &q2
                );
                if i.abs_diff(j) > BAND {
                    assert_eq!(m, fraction(0, 1));
                    assert_eq!(d, fraction(0, 1));
                }
            }
        }
    }

    #[test]
    fn finite_refinement_nonunit_clock_weak_entries_and_rotated_forcing_are_hand_values() {
        let b = Budget::new();
        let p = nonunit_inputs(&b);
        assert_eq!(p.alpha, fraction(2, 1));
        assert_eq!(p.relative, fraction(4, 1));
        assert_eq!(p.restoring, fraction(32, 1));
        assert_eq!(p.kappa, fraction(768, 25));
        assert_eq!(p.tau, fraction(5, 24));
        let m = assemble(&b, &p, 2).unwrap();
        for (i, j, n, d) in [(0, 0, 8, 15), (1, 0, 1, 120), (1, 1, 3, 70)] {
            contains(&band_value(&m.mass, i, j), &fraction(n, d));
        }
        for (i, j, n, d) in [(0, 0, 127, 15), (1, 0, 17, 10), (1, 1, 137, 105)] {
            contains(&band_value(&m.dissipation, i, j), &fraction(n, d));
        }
        contains(m.forcing.get(0, 0), &fraction(3, 1));
        contains(m.forcing.get(1, 0), &fraction(1, 1));
    }

    #[test]
    fn finite_refinement_positive_band_solve_and_original_rate_pressure_match_hand_system() {
        let b = Budget::new();
        let p = nonunit_inputs(&b);
        let prepared = prepare(&b, &p, 2).unwrap();
        contains(prepared.outputs.feed.get(0, 0), &fraction(-18870, 2297));
        contains(prepared.outputs.feed.get(1, 0), &fraction(18870, 2297));
        let mut state = Integers::zero(&b, 4, 1).unwrap();
        for (i, x) in [1, -2, 3, 1].into_iter().enumerate() {
            state.set(i, 0, BigInt::from(x) << BITS).unwrap();
        }
        let z = b.arithmetic.i(0);
        let evolution = Evolution {
            state,
            local_norm: z.clone(),
            taylor_tail: z.clone(),
            rounding_defect: z.clone(),
            sum_local_defects: z.clone(),
            energy_error: z,
        };
        let outputs = readout(&b, &prepared.outputs, &evolution).unwrap();
        // M=[[8/15,1/120],[1/120,3/70]], rhs=[-76/15,401/210].
        // Actual u_tau=[-23492,106912]/2297, so P=-3-d*u_tau/4.
        contains(&outputs[0], &fraction(-21873, 2297));
        contains(&outputs[1], &fraction(21873, 2297));
        assert_eq!(b.work.get().right_sides, 6); // n+2 generator and two dual rows.
    }

    #[test]
    fn finite_refinement_dual_norm_uses_mass_and_nonunit_height_weight() {
        let b = Budget::new();
        let mut mass = Intervals::zero(&b, 2, BAND + 1).unwrap();
        mass.set(0, 0, b.arithmetic.i(4)).unwrap();
        mass.set(1, 0, b.arithmetic.i(9)).unwrap();
        let factor = mass_factor(&mass).unwrap();
        let row = Intervals::from_fn(&b, 3, 1, |i, _| {
            Ok(if i == 2 {
                b.arithmetic.frac(1, 4)
            } else {
                b.arithmetic.i([2, 3][i])
            })
        })
        .unwrap();
        let norm = dual_norm(&factor, &row, &b.arithmetic.i(16)).unwrap();
        let grid = BigInt::from(1) << BITS;
        let exact_square = R::new(norm.b().unwrap().hi.pow(2), grid.pow(2));
        assert!(exact_square >= fraction(3, 1));
        assert!(exact_square < fraction(3, 1) + R::new(1.into(), BigInt::from(10).pow(40)));
    }

    #[test]
    fn finite_refinement_nearest_grid_is_signed_and_midpoint_error_covers_outside_rounding() {
        let b = Budget::new();
        for (n, d, expected) in [
            (-7, 4, -2),
            (-5, 2, -3),
            (-1, 2, -1),
            (1, 2, 1),
            (5, 2, 3),
            (7, 4, 2),
        ] {
            assert_eq!(
                nearest(&b, &BigInt::from(n), &BigInt::from(d)).unwrap(),
                BigInt::from(expected)
            );
        }
        for sign in [-1, 1] {
            let mut exact = Intervals::zero(&b, 2, 2).unwrap();
            exact
                .set(
                    0,
                    0,
                    b.arithmetic
                        .bounds(BigInt::from(sign.min(0)), BigInt::from(sign.max(0))),
                )
                .unwrap();
            let approximation = dyadic_generator(&b, &exact).unwrap();
            assert_eq!(approximation.matrix.get(0, 0), &BigInt::from(sign));
            assert_eq!(approximation.eta.b().unwrap().hi, BigInt::from(1));
            assert_eq!(approximation.norm.b().unwrap().hi, BigInt::from(1));
        }
        assert_eq!(
            nearest(&b, &BigInt::from(1), &BigInt::from(0)).unwrap_err(),
            Refusal::Admission("finite refinement positive grid divisor")
        );
    }

    fn scalar_matrix(b: &Budget, decay: i64, force: i64) -> Intervals<'_> {
        Intervals::from_fn(b, 2, 2, |i, j| {
            Ok(b.arithmetic.i(if i == 0 { [-decay, force][j] } else { 0 }))
        })
        .unwrap()
    }

    fn exp_negative_interval(x: i64) -> (R, R) {
        let mut term = fraction(1, 1);
        let mut sum = term.clone();
        for k in 1..=160 {
            term *= fraction(-x, k);
            sum += &term;
        }
        let lower = &sum + term * fraction(-x, 161);
        (lower, sum)
    }

    fn assert_scalar_truth(evolution: &Evolution<'_>, decay: i64, force: i64) {
        let (low_exp, high_exp) = exp_negative_interval(decay);
        let true_low = (fraction(1, 1) - high_exp) * fraction(force, decay);
        let true_high = (fraction(1, 1) - low_exp) * fraction(force, decay);
        let grid = BigInt::from(1) << BITS;
        let point = R::new(evolution.state.get(0, 0).clone(), grid.clone());
        let radius = R::new(evolution.energy_error.b().unwrap().hi.clone(), grid);
        assert!(&point - &radius <= true_low);
        assert!(&point + &radius >= true_high);
    }

    #[test]
    fn finite_refinement_whole_contracting_trajectory_preserves_affine_coordinate() {
        let b = Budget::new();
        let exact = scalar_matrix(&b, 1, 1);
        let approximation = dyadic_generator(&b, &exact).unwrap();
        let evolution =
            propagate(&b, &approximation, &fraction(1, 4), &b.arithmetic.i(1), 4).unwrap();
        assert_scalar_truth(&evolution, 1, 1);
        assert_eq!(evolution.state.get(1, 0), &(BigInt::from(1) << BITS));
        assert_eq!(b.work.get().steps, 4);
        assert_eq!(b.work.get().dot_terms, 4 * 80 * 4);
    }

    #[test]
    fn finite_refinement_exact_model_perturbation_is_transported_in_homogeneous_energy() {
        let b = Budget::new();
        let exact = scalar_matrix(&b, 1, 1);
        let mut approximation = dyadic_generator(&b, &exact).unwrap();
        approximation
            .matrix
            .set(0, 0, -(BigInt::from(7) << (BITS - 3)))
            .unwrap();
        (approximation.eta, approximation.norm) =
            replacement_bounds(&b, &exact, &approximation.matrix).unwrap();
        contains(&approximation.eta, &fraction(1, 8));
        let evolution =
            propagate(&b, &approximation, &fraction(1, 4), &b.arithmetic.i(1), 4).unwrap();
        assert_scalar_truth(&evolution, 1, 1);
        let point = R::new(evolution.state.get(0, 0).clone(), BigInt::from(1) << BITS);
        let (_, high_exp) = exp_negative_interval(1);
        assert!(point - (fraction(1, 1) - high_exp) > fraction(1, 1000));
    }

    #[test]
    fn finite_refinement_local_norm_includes_interval_radii_affine_column_and_full_tail() {
        let b = Budget::new();
        let mut exact = scalar_matrix(&b, 1, 1);
        exact
            .set(
                0,
                1,
                b.arithmetic
                    .bounds(BigInt::from(1) << BITS, BigInt::from(3) << BITS),
            )
            .unwrap();
        let approximation = dyadic_generator(&b, &exact).unwrap();
        contains(&approximation.norm, &fraction(4, 1));
        let (norm, _, _) = local_parameters(&b, &approximation, &fraction(1, 4)).unwrap();
        contains(&norm, &fraction(1, 1));
        let large = scalar_matrix(&b, 8, 0);
        let large = dyadic_generator(&b, &large).unwrap();
        let (_, tail, _) = local_parameters(&b, &large, &fraction(1, 1)).unwrap();
        let factorial = (1..=81).fold(BigInt::from(1), |x, j| x * j);
        let first = R::new(BigInt::from(8).pow(81), factorial);
        // Subsequent absolute terms have ratio at most8/82.
        let entire_tail_upper = &first / fraction(37, 41);
        let grid = BigInt::from(1) << BITS;
        let supplied_upper = R::new(tail.b().unwrap().hi.clone(), grid);
        assert!(supplied_upper >= entire_tail_upper);
        let exact_declared = first * BigInt::from(EXPONENTIAL_BOUND);
        assert!(supplied_upper >= exact_declared);
        assert!(supplied_upper - exact_declared < R::new(1.into(), BigInt::from(10).pow(48)));
        assert_eq!(
            local_parameters(&b, &large, &fraction(2, 1)).err().unwrap(),
            Refusal::Resource("finite refinement local norm")
        );
    }

    fn small_propagation(b: &Budget) -> Checked<()> {
        let exact = scalar_matrix(b, 1, 1);
        let approximation = dyadic_generator(b, &exact)?;
        let result = propagate(b, &approximation, &fraction(1, 4), &b.arithmetic.i(1), 1)?;
        result.energy_error.b()?;
        Ok(())
    }

    #[test]
    fn finite_refinement_last_operation_failure_releases_all_leases_and_never_completes() {
        let full = Budget::new();
        small_propagation(&full).unwrap();
        let operations = full.arithmetic.counts.get().operations;
        assert_eq!(full.work.get().live_intervals, 0);
        assert_eq!(full.work.get().live_integers, 0);
        let mut limited = Budget::new();
        limited.arithmetic.operation_limit = operations - 1;
        assert_eq!(
            small_propagation(&limited).unwrap_err(),
            Refusal::Operations
        );
        assert_eq!(limited.arithmetic.counts.get().operations, operations - 1);
        assert_eq!(limited.work.get().live_intervals, 0);
        assert_eq!(limited.work.get().live_integers, 0);
        assert_eq!(
            completion_guard(&limited).unwrap_err(),
            Refusal::Resource("finite refinement incomplete work/storage coverage")
        );
        let exhausted = Budget::new();
        let mut work = exhausted.work.get();
        work.dot_terms = (STEPS * TAYLOR_DEGREE * DIMENSION * DIMENSION) as u64;
        exhausted.work.set(work);
        let matrix = Integers::zero(&exhausted, 2, 2).unwrap();
        let state = Integers::zero(&exhausted, 2, 1).unwrap();
        let denominators = Integers::zero(&exhausted, TAYLOR_DEGREE, 1).unwrap();
        let before = exhausted.arithmetic.counts.get().operations;
        assert!(matches!(
            taylor_step(&exhausted, &matrix, &state, &BigInt::from(1), &denominators),
            Err(Refusal::Resource("finite refinement dot terms"))
        ));
        assert_eq!(exhausted.arithmetic.counts.get().operations, before);
    }

    #[test]
    fn finite_refinement_partial_output_storage_pivot_bits_and_wall_refuse_explicitly() {
        struct Partial {
            bytes: Vec<u8>,
            limit: usize,
        }
        impl Write for Partial {
            fn write(&mut self, bytes: &[u8]) -> std::io::Result<usize> {
                if self.bytes.len() == self.limit {
                    return Err(std::io::Error::other("deliberate partial sink"));
                }
                let n = bytes.len().min(self.limit - self.bytes.len());
                self.bytes.extend_from_slice(&bytes[..n]);
                Ok(n)
            }
            fn flush(&mut self) -> std::io::Result<()> {
                Ok(())
            }
        }
        let mut stream = Stream {
            writer: Partial {
                bytes: Vec::new(),
                limit: 5,
            },
            bytes: 0,
            records: 0,
        };
        assert_eq!(stream.line("completed=false").unwrap_err(), Refusal::Output);
        assert_eq!(stream.bytes, 5);
        assert_eq!(stream.records, 0);
        assert!(
            !String::from_utf8(stream.writer.bytes)
                .unwrap()
                .contains("true")
        );
        let mut capped = Stream {
            writer: Vec::new(),
            bytes: MAX_OUTPUT_BYTES - 2,
            records: 0,
        };
        assert_eq!(
            capped.line("ab").unwrap_err(),
            Refusal::Resource("finite refinement output bytes")
        );
        assert!(capped.writer.is_empty());
        let b = Budget::new();
        assert!(b.lease(MAX_INTERVAL_ENTRIES + 1, false).is_err());
        assert_eq!(b.work.get().live_intervals, 0);
        let zero = Intervals::zero(&b, 2, BAND + 1).unwrap();
        assert!(matches!(
            mass_factor(&zero),
            Err(Refusal::UnderresolvedPositive)
        ));
        assert_eq!(
            r_word(&b, f64::NAN.to_bits()).unwrap_err(),
            Refusal::Admission("nonfinite binary64 word")
        );
        let mut bits = Budget::new();
        bits.arithmetic.bit_limit = 8;
        assert_eq!(
            nearest(&bits, &BigInt::from(127), &BigInt::from(255)).unwrap_err(),
            Refusal::IntegerBits
        );
        let mut wall = Budget::new();
        wall.started = Instant::now().checked_sub(WALL_LIMIT).unwrap();
        assert_eq!(
            wall.wall().unwrap_err(),
            Refusal::Resource("finite refinement wall time")
        );
    }

    #[test]
    fn finite_refinement_original_words_phase_prefix_and_output_width_are_bound() {
        use super::super::super::{Parameters, Traction};
        let cells = std::array::from_fn(|cell| {
            let mut loads = [Traction::ZERO; 3];
            if cell < 16 {
                loads[0].normal = [0.01, 0.02];
                loads[0].shear[0] = [0.002, -0.001];
                loads[2].shear = [[-0.002, 0.0], [0.001, 0.0]];
            }
            loads
        });
        let parameters = Parameters::new([1.0, 1.0, 0.1, 1.0, 0.2, 0.7]).unwrap();
        let binding = super::super::bind_parameter_load_words(parameters, cells).unwrap();
        let b = Budget::new();
        let inputs = Inputs::frozen(&b, &binding).unwrap();
        let q = super::super::decode_word(0.7_f64.to_bits()).unwrap();
        assert_eq!(inputs.relative, &q * &q);
        assert_ne!(
            inputs.relative,
            super::super::decode_word((0.7_f64 * 0.7).to_bits()).unwrap()
        );
        assert_eq!(inputs.time, fraction(1, 1024));
        assert_eq!(
            inputs.tau,
            super::super::decode_word(0.1_f64.to_bits()).unwrap() / BigInt::from(1024)
        );
        assert_eq!(
            inputs.normal,
            super::super::decode_word(0.01_f64.to_bits()).unwrap()
                + super::super::decode_word(0.02_f64.to_bits()).unwrap()
        );
        assert_eq!(
            inputs.shear,
            super::super::decode_word(0.002_f64.to_bits()).unwrap()
                - super::super::decode_word((-0.001_f64).to_bits()).unwrap()
        );
        let mut corrupt = cells;
        corrupt[5][0].normal[0] = f64::from_bits(corrupt[5][0].normal[0].to_bits() ^ 1);
        assert!(matches!(
            super::super::bind_parameter_load_words(parameters, corrupt),
            Err(Refusal::Admission("original constant-cell load words"))
        ));
        let mut wrong_side = *binding.observation;
        wrong_side.side = super::super::ReceiptSide::Right;
        assert!(super::super::check_observation(&wrong_side).is_err());
        check_width(&b, &[b.arithmetic.i(0), b.arithmetic.i(0)]).unwrap();
        assert_eq!(
            check_width(
                &b,
                &[
                    b.arithmetic
                        .bounds(BigInt::from(0), BigInt::from(1) << BITS),
                    b.arithmetic.i(0)
                ]
            )
            .unwrap_err(),
            Refusal::Resource("finite refinement output width")
        );
    }

    #[test]
    fn finite_refinement_each_whole_width_between_tenth_and_fifth_is_refused() {
        let b = Budget::new();
        let grid = BigInt::from(1) << BITS;
        for channel in 0..2 {
            let cap =
                super::super::decode_word(super::super::REFERENCE_LIMIT_WORDS[channel]).unwrap();
            // Independent exact 3/20-cap width lies strictly between the two
            // policies. A point in the other channel must not mask it.
            let chosen = &cap * fraction(3, 20);
            let numerator = chosen.numer() * &grid;
            let upper = (&numerator + chosen.denom() - BigInt::from(1)) / chosen.denom();
            let realized = R::new(upper.clone(), grid.clone());
            assert!(realized > &cap * fraction(1, 10));
            assert!(realized < &cap * fraction(1, 5));
            let mut values = [b.arithmetic.i(0), b.arithmetic.i(0)];
            values[channel] = b.arithmetic.bounds(BigInt::from(0), upper);
            assert_eq!(
                check_width(&b, &values).unwrap_err(),
                Refusal::Resource("finite refinement output width")
            );
        }
    }

    #[test]
    fn finite_refinement_derived_work_and_numeric_storage_fit_fixed_caps() {
        const DOTS: usize = STEPS * TAYLOR_DEGREE * DIMENSION * DIMENSION;
        const VECTORS: usize = STEPS * TAYLOR_DEGREE * DIMENSION;
        const PROPAGATION: usize = 2 * DOTS + 3 * VECTORS;
        const FORECAST: usize = PROPAGATION + 1_000_000;
        const INTEGER_SLOTS: usize = 2 * MAX_INTERVAL_ENTRIES
            + MAX_INTEGER_ENTRIES
            + 2 * MAX_RATIONAL_ENTRIES
            + 2 * 256
            + 256;
        const CAPACITY_MARGIN: usize = 2 * INTEGER_SLOTS * (super::super::MAX_BITS as usize / 8);
        const NUMERIC_STORAGE: usize = CAPACITY_MARGIN
            + INTEGER_SLOTS * std::mem::size_of::<BigInt>()
            + MAX_INTERVAL_ENTRIES * std::mem::size_of::<I<'static>>()
            + MAX_RATIONAL_ENTRIES * std::mem::size_of::<R>()
            + 1024 * 1024;
        const {
            assert!(DOTS == 275_415_040);
            assert!(PROPAGATION == 560_906_240);
            assert!(FORECAST <= MAX_OPERATIONS as usize);
            assert!(NUMERIC_STORAGE <= 64 * 1024 * 1024);
            assert!(DEGREE + 4 == 84);
            assert!(DIMENSION * DIMENSION + VECTORS == 3_365_444);
        }
        assert_eq!(
            completion_guard(&Budget::new()).unwrap_err(),
            Refusal::Resource("finite refinement incomplete work/storage coverage")
        );
    }
}
