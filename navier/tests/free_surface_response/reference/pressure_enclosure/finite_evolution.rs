//! Continuous-time finite Galerkin audit, independent of quadrature and Radau.
//! Completing this finite computation does not prove the contour/PDE transfer.
//! Numerical coordinates are W/(1 m/s), H/(1 m), and the dimensionless affine
//! constant. Only the time-scaled numerical generator has a dimensionless norm.
use super::{Arithmetic, BITS, BigInt, BigRational, Cell, Checked, Counts, I, Refusal, Sign};
use std::io::Write;

const DEGREES: [usize; 2] = [20, 22];
const MAX_DEGREE: usize = 22;
const MAX_DIMENSION: usize = MAX_DEGREE + 2;
const TAYLOR_TERMS: usize = 64;
const MAX_SQUARINGS: usize = 32;
const MAX_MATRIX_PRODUCTS: usize = TAYLOR_TERMS - 1 + MAX_SQUARINGS;
const MAX_DOT_TERMS: usize = MAX_MATRIX_PRODUCTS * MAX_DIMENSION.pow(3);
const MAX_OPERATIONS_PER_DEGREE: u64 = 16_000_000;
const MAX_INTERVAL_ENTRIES: usize = 16 * MAX_DIMENSION * MAX_DIMENSION;
const MAX_RATIONAL_ENTRIES: usize = 4096;
const MAX_SCALE_EXPONENT: i32 = 128;
const MAX_OUTPUT_BYTES: usize = 1024 * 1024;
const CONDITIONAL_LOG_SHA256: &str =
    "3afcf1ba05b23189032f216362f8a5781ed42a7a0813f3436f843383d1b340a1";

type R = BigRational;
type Polynomial = Vec<R>;

#[derive(Clone, Copy, Debug, Default)]
struct Work {
    rational_operations: u64,
    mass_factorizations: usize,
    right_sides: usize,
    matrix_products: usize,
    dot_terms: usize,
    live_interval_entries: usize,
    peak_interval_entries: usize,
    peak_split_integer_entries: usize,
    squarings: usize,
}

struct Budget {
    arithmetic: Arithmetic,
    work: Cell<Work>,
}

impl Budget {
    fn new() -> Self {
        Self {
            arithmetic: Arithmetic {
                counts: Cell::new(Counts::default()),
                operation_limit: MAX_OPERATIONS_PER_DEGREE,
                bit_limit: super::MAX_BITS,
            },
            work: Cell::new(Work::default()),
        }
    }

    fn rational_charge(&self) -> Checked<()> {
        self.arithmetic.charge()?;
        let mut work = self.work.get();
        work.rational_operations += 1;
        self.work.set(work);
        Ok(())
    }

    fn reserve(&self, entries: usize) -> Checked<()> {
        let mut work = self.work.get();
        let next = work
            .live_interval_entries
            .checked_add(entries)
            .ok_or(Refusal::Resource("finite evolution interval storage"))?;
        if next > MAX_INTERVAL_ENTRIES {
            return Err(Refusal::Resource("finite evolution interval storage"));
        }
        work.live_interval_entries = next;
        work.peak_interval_entries = work.peak_interval_entries.max(next);
        self.work.set(work);
        Ok(())
    }
}

// Rational operations preflight every integer product, including unreduced
// denominators. Their one charge includes normalization, just as an interval
// primitive includes all endpoint products and its directed rounding.
fn r_checked(budget: &Budget, value: R) -> Checked<R> {
    budget.arithmetic.integer(value.numer().clone())?;
    budget.arithmetic.integer(value.denom().clone())?;
    Ok(value)
}

fn r_integer(budget: &Budget, value: i64) -> Checked<R> {
    budget.rational_charge()?;
    r_checked(budget, R::from_integer(value.into()))
}

fn r_word(budget: &Budget, word: u64) -> Checked<R> {
    budget.rational_charge()?;
    let mut counts = budget.arithmetic.counts.get();
    counts.word_decodes += 1;
    budget.arithmetic.counts.set(counts);
    r_checked(budget, super::decode_word(word)?)
}

fn r_binary(budget: &Budget, left: &R, right: &R, op: char) -> Checked<R> {
    budget.rational_charge()?;
    let a = &budget.arithmetic;
    let (numerator, denominator) = match op {
        '+' | '-' => {
            let x = a.product(left.numer(), right.denom())?;
            let y = a.product(right.numer(), left.denom())?;
            let numerator = a.integer(if op == '+' { x + y } else { x - y })?;
            (numerator, a.product(left.denom(), right.denom())?)
        }
        '*' => (
            a.product(left.numer(), right.numer())?,
            a.product(left.denom(), right.denom())?,
        ),
        '/' => {
            if right.numer().sign() == Sign::NoSign {
                return Err(Refusal::DivisionThroughZero);
            }
            (
                a.product(left.numer(), right.denom())?,
                a.product(left.denom(), right.numer())?,
            )
        }
        _ => unreachable!(),
    };
    r_checked(budget, R::new(numerator, denominator))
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

struct Matrix<'a> {
    budget: &'a Budget,
    rows: usize,
    cols: usize,
    values: Vec<I<'a>>,
}

impl Drop for Matrix<'_> {
    fn drop(&mut self) {
        let mut work = self.budget.work.get();
        work.live_interval_entries -= self.rows * self.cols;
        self.budget.work.set(work);
    }
}

impl<'a> Matrix<'a> {
    fn from_fn(
        budget: &'a Budget,
        rows: usize,
        cols: usize,
        mut value: impl FnMut(usize, usize) -> Checked<I<'a>>,
    ) -> Checked<Self> {
        if rows == 0 || cols == 0 || rows > MAX_DIMENSION || cols > MAX_DIMENSION {
            return Err(Refusal::Admission("finite evolution matrix shape"));
        }
        budget.reserve(rows * cols)?;
        let mut result = Self {
            budget,
            rows,
            cols,
            values: Vec::with_capacity(rows * cols),
        };
        for i in 0..rows {
            for j in 0..cols {
                let x = value(i, j)?;
                if !std::ptr::eq(x.a, &budget.arithmetic) {
                    return Err(Refusal::Admission("finite evolution arithmetic context"));
                }
                x.b()?;
                result.values.push(x);
            }
        }
        Ok(result)
    }

    fn zero(budget: &'a Budget, rows: usize, cols: usize) -> Checked<Self> {
        Self::from_fn(budget, rows, cols, |_, _| Ok(budget.arithmetic.i(0)))
    }

    fn identity(budget: &'a Budget, dimension: usize) -> Checked<Self> {
        Self::from_fn(budget, dimension, dimension, |i, j| {
            Ok(budget.arithmetic.i(i64::from(i == j)))
        })
    }

    fn copy(&self) -> Checked<Self> {
        Self::from_fn(self.budget, self.rows, self.cols, |i, j| {
            Ok(self.get(i, j).clone())
        })
    }

    fn get(&self, row: usize, col: usize) -> &I<'a> {
        &self.values[row * self.cols + col]
    }

    fn set(&mut self, row: usize, col: usize, value: I<'a>) -> Checked<()> {
        value.b()?;
        self.values[row * self.cols + col] = value;
        Ok(())
    }

    fn map(&self, mut f: impl FnMut(&I<'a>) -> Checked<I<'a>>) -> Checked<Self> {
        Self::from_fn(self.budget, self.rows, self.cols, |i, j| f(self.get(i, j)))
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

struct Split {
    center: BigInt,
    radius: BigInt,
}

fn split(matrix: &Matrix<'_>) -> Checked<Vec<Split>> {
    matrix
        .values
        .iter()
        .map(|x| {
            let bounds = x.b()?;
            let sum = integer_add(matrix.budget, &bounds.lo, &bounds.hi)?;
            matrix.budget.arithmetic.charge()?;
            let center = super::floor_div(&sum, &BigInt::from(2));
            let radius = std::cmp::max(
                integer_sub(matrix.budget, &center, &bounds.lo)?,
                integer_sub(matrix.budget, &bounds.hi, &center)?,
            );
            Ok(Split { center, radius })
        })
        .collect()
}

// For x=c+dx, y=d+dy, the product radius is
// |c|*ry+rx*|d|+rx*ry. Sum these exact integer centers/radii and round once
// per dot product; no dependency is discarded by midpoint selection.
fn matrix_product<'a>(left: &Matrix<'a>, right: &Matrix<'a>) -> Checked<Matrix<'a>> {
    let b = left.budget;
    if !std::ptr::eq(b, right.budget) || left.cols != right.rows {
        return Err(Refusal::Admission("finite evolution matrix product"));
    }
    let mut work = b.work.get();
    let terms = left.rows * left.cols * right.cols;
    if work.matrix_products == MAX_MATRIX_PRODUCTS || work.dot_terms + terms > MAX_DOT_TERMS {
        return Err(Refusal::Resource("finite evolution matrix products"));
    }
    work.matrix_products += 1;
    work.dot_terms += terms;
    work.peak_split_integer_entries = work
        .peak_split_integer_entries
        .max(2 * (left.values.len() + right.values.len()));
    b.work.set(work);
    let x = split(left)?;
    let y = split(right)?;
    let scale = BigInt::from(1) << BITS;
    Matrix::from_fn(b, left.rows, right.cols, |i, j| {
        let mut center = BigInt::from(0);
        let mut radius = BigInt::from(0);
        for k in 0..left.cols {
            let l = &x[i * left.cols + k];
            let r = &y[k * right.cols + j];
            center = integer_add(b, &center, &integer_product(b, &l.center, &r.center)?)?;
            let abs_l = if l.center.sign() == Sign::Minus {
                -&l.center
            } else {
                l.center.clone()
            };
            let abs_r = if r.center.sign() == Sign::Minus {
                -&r.center
            } else {
                r.center.clone()
            };
            let first = integer_product(b, &abs_l, &r.radius)?;
            let second = integer_product(b, &l.radius, &abs_r)?;
            let third = integer_product(b, &l.radius, &r.radius)?;
            let term = integer_add(b, &integer_add(b, &first, &second)?, &third)?;
            radius = integer_add(b, &radius, &term)?;
        }
        let low = integer_sub(b, &center, &radius)?;
        let high = integer_add(b, &center, &radius)?;
        b.arithmetic.charge()?;
        let low = super::floor_div(&low, &scale);
        b.arithmetic.charge()?;
        let high = super::ceil_div(&high, &scale);
        Ok(b.arithmetic.bounds(low, high))
    })
}

fn matrix_add<'a>(left: &Matrix<'a>, right: &Matrix<'a>) -> Checked<Matrix<'a>> {
    if left.rows != right.rows
        || left.cols != right.cols
        || !std::ptr::eq(left.budget, right.budget)
    {
        return Err(Refusal::Admission("finite evolution matrix sum"));
    }
    Matrix::from_fn(left.budget, left.rows, left.cols, |i, j| {
        Ok(left.get(i, j) + right.get(i, j))
    })
}

fn scale_pow2<'a>(budget: &'a Budget, x: &I<'a>, power: i32) -> Checked<I<'a>> {
    if !(-2 * MAX_SCALE_EXPONENT..=2 * MAX_SCALE_EXPONENT).contains(&power) {
        return Err(Refusal::Resource("finite evolution similarity exponent"));
    }
    budget.arithmetic.charge()?;
    let x = x.b()?;
    let (lo, hi) = if power >= 0 {
        let shift = power as usize;
        if x.lo.bits() + shift as u64 > super::MAX_BITS
            || x.hi.bits() + shift as u64 > super::MAX_BITS
        {
            return Err(Refusal::IntegerBits);
        }
        (
            budget.arithmetic.integer(&x.lo << shift)?,
            budget.arithmetic.integer(&x.hi << shift)?,
        )
    } else {
        let denominator = BigInt::from(1) << (-power as usize);
        (
            super::floor_div(&x.lo, &denominator),
            super::ceil_div(&x.hi, &denominator),
        )
    };
    let result = budget.arithmetic.bounds(lo, hi);
    result.b()?;
    Ok(result)
}

fn similarity<'a>(matrix: &Matrix<'a>, powers: &[i32], inverse: bool) -> Checked<Matrix<'a>> {
    if matrix.rows != matrix.cols
        || powers.len() != matrix.rows
        || powers
            .iter()
            .any(|power| !(-MAX_SCALE_EXPONENT..=MAX_SCALE_EXPONENT).contains(power))
    {
        return Err(Refusal::Admission("finite evolution similarity shape"));
    }
    Matrix::from_fn(matrix.budget, matrix.rows, matrix.cols, |i, j| {
        let power = if inverse {
            powers[j] - powers[i]
        } else {
            powers[i] - powers[j]
        };
        scale_pow2(matrix.budget, matrix.get(i, j), power)
    })
}

fn row_norm<'a>(matrix: &Matrix<'a>) -> Checked<I<'a>> {
    let mut maximum = BigInt::from(0);
    for row in 0..matrix.rows {
        let mut sum = BigInt::from(0);
        for col in 0..matrix.cols {
            let bounds = matrix.get(row, col).b()?;
            let magnitude = std::cmp::max(-&bounds.lo, bounds.hi.clone());
            sum = integer_add(matrix.budget, &sum, &magnitude)?;
        }
        maximum = maximum.max(sum);
    }
    Ok(matrix.budget.arithmetic.bounds(maximum.clone(), maximum))
}

struct Exponential<'a> {
    value: Matrix<'a>,
    initial_norm: I<'a>,
    scaled_norm: I<'a>,
    series_tail: I<'a>,
    squarings: usize,
}

fn matrix_exponential<'a>(argument: &Matrix<'a>) -> Checked<Exponential<'a>> {
    if argument.rows != argument.cols {
        return Err(Refusal::Admission("finite evolution exponential shape"));
    }
    let a = &argument.budget.arithmetic;
    let initial_norm = row_norm(argument)?;
    let threshold = a.frac(1, 16);
    let mut scaled = argument.copy()?;
    let mut scaled_norm = row_norm(&scaled)?;
    let mut squarings = 0;
    while scaled_norm.b()?.hi > threshold.b()?.lo {
        if squarings == MAX_SQUARINGS {
            return Err(Refusal::Resource("finite evolution exponential range"));
        }
        scaled = scaled.map(|x| scale_pow2(argument.budget, x, -1))?;
        scaled_norm = row_norm(&scaled)?;
        squarings += 1;
    }
    let mut term = Matrix::identity(argument.budget, argument.rows)?;
    let mut sum = term.copy()?;
    for k in 1..TAYLOR_TERMS {
        let product = matrix_product(&term, &scaled)?;
        let divisor = a.i(k as i64);
        term = product.map(|x| Ok(x / &divisor))?;
        sum = matrix_add(&sum, &term)?;
    }
    // ||Z||<=1/16 gives successive omitted-term ratios <=1/1040.
    // Thus 2*r^64/64! bounds the entire tail in the induced row norm.
    let mut tail = a.i(1);
    for k in 1..=TAYLOR_TERMS {
        tail = tail * &scaled_norm / (k as i64);
    }
    let series_tail = (tail * 2).upper();
    let mut value = sum.map(|x| {
        let widened = x.widen(&series_tail)?;
        widened.b()?;
        Ok(widened)
    })?;
    for _ in 0..squarings {
        value = matrix_product(&value, &value)?;
    }
    let mut work = argument.budget.work.get();
    work.squarings = squarings;
    argument.budget.work.set(work);
    Ok(Exponential {
        value,
        initial_norm,
        scaled_norm,
        series_tail,
        squarings,
    })
}

fn polynomial_check(p: Polynomial) -> Checked<Polynomial> {
    if p.is_empty() || p.len() > 2 * MAX_DEGREE + 3 {
        Err(Refusal::Resource("finite evolution polynomial degree"))
    } else {
        Ok(p)
    }
}

fn polynomial_scale(b: &Budget, p: &[R], scale: &R) -> Checked<Polynomial> {
    polynomial_check(
        p.iter()
            .map(|coefficient| r_mul(b, coefficient, scale))
            .collect::<Checked<_>>()?,
    )
}

fn polynomial_add(b: &Budget, left: &[R], right: &[R]) -> Checked<Polynomial> {
    let zero = r_integer(b, 0)?;
    let mut result = Vec::with_capacity(left.len().max(right.len()));
    for i in 0..left.len().max(right.len()) {
        result.push(r_add(
            b,
            left.get(i).unwrap_or(&zero),
            right.get(i).unwrap_or(&zero),
        )?);
    }
    polynomial_check(result)
}

fn polynomial_derivative(b: &Budget, p: &[R]) -> Checked<Polynomial> {
    if p.len() == 1 {
        return Ok(vec![r_integer(b, 0)?]);
    }
    polynomial_check(
        p.iter()
            .enumerate()
            .skip(1)
            .map(|(i, coefficient)| r_mul(b, coefficient, &r_integer(b, i as i64)?))
            .collect::<Checked<_>>()?,
    )
}

fn polynomial_primitive(b: &Budget, p: &[R]) -> Checked<Polynomial> {
    let mut result = vec![r_integer(b, 0)?];
    for (i, coefficient) in p.iter().enumerate() {
        result.push(r_div(b, coefficient, &r_integer(b, (i + 1) as i64)?)?);
    }
    polynomial_check(result)
}

fn polynomial_at_one(b: &Budget, p: &[R]) -> Checked<R> {
    p.iter().try_fold(r_integer(b, 0)?, |sum, coefficient| {
        r_add(b, &sum, coefficient)
    })
}

fn polynomial_inner(b: &Budget, left: &[R], right: &[R]) -> Checked<R> {
    let mut result = r_integer(b, 0)?;
    for (i, x) in left.iter().enumerate() {
        for (j, y) in right.iter().enumerate() {
            let numerator = r_mul(b, x, y)?;
            let term = r_div(b, &numerator, &r_integer(b, (i + j + 1) as i64)?)?;
            result = r_add(b, &result, &term)?;
        }
    }
    Ok(result)
}

struct Shape {
    value: Polynomial,
    first: Polynomial,
    second: Polynomial,
}

fn basis(b: &Budget, n: usize) -> Checked<Vec<Shape>> {
    if !(2..=MAX_DEGREE).contains(&n) {
        return Err(Refusal::Admission("finite evolution degree"));
    }
    // Shifted Legendre polynomials in monomial coefficients. The bubble is
    // obtained by integrating P_i(2r-1) twice from zero, independently of the
    // existing difference-of-Legendre shape evaluator.
    let mut polynomials = vec![
        vec![r_integer(b, 1)?],
        vec![r_integer(b, -1)?, r_integer(b, 2)?],
    ];
    for j in 1..n - 1 {
        let p = &polynomials[j];
        let negative = polynomial_scale(b, p, &r_integer(b, -1)?)?;
        let mut shifted = vec![r_integer(b, 0)?];
        shifted.extend(polynomial_scale(b, p, &r_integer(b, 2)?)?);
        let product = polynomial_add(b, &negative, &shifted)?;
        let product = polynomial_scale(b, &product, &r_integer(b, (2 * j + 1) as i64)?)?;
        let previous = polynomial_scale(b, &polynomials[j - 1], &r_integer(b, -(j as i64))?)?;
        let next = polynomial_add(b, &product, &previous)?;
        let divisor = r_div(b, &r_integer(b, 1)?, &r_integer(b, (j + 1) as i64)?)?;
        polynomials.push(polynomial_scale(b, &next, &divisor)?);
    }
    let mut result = Vec::with_capacity(n);
    for (i, polynomial) in polynomials.into_iter().enumerate() {
        let value = match i {
            0 => vec![r_integer(b, 0)?, r_integer(b, 0)?, r_integer(b, 1)?],
            1 => vec![
                r_integer(b, 0)?,
                r_integer(b, 0)?,
                r_integer(b, -1)?,
                r_integer(b, 1)?,
            ],
            _ => polynomial_primitive(b, &polynomial_primitive(b, &polynomial)?)?,
        };
        let first = polynomial_derivative(b, &value)?;
        let second = polynomial_derivative(b, &first)?;
        result.push(Shape {
            value,
            first,
            second,
        });
    }
    Ok(result)
}

struct Inputs {
    h: R,
    rho: R,
    mu: R,
    square: R,
    relative: R,
    restoring: R,
    normal: R,
    longitudinal: R,
    time: R,
}

impl Inputs {
    fn frozen(b: &Budget, binding: &super::ParameterLoadBinding) -> Checked<Self> {
        super::check_observation(binding.observation)?;
        let [h, rho, mu, gravity, tension, q] = super::PARAMETER_WORDS
            .map(|word| r_word(b, word))
            .into_iter()
            .collect::<Checked<Vec<_>>>()?
            .try_into()
            .map_err(|_| Refusal::Admission("finite evolution parameter shape"))?;
        for value in [&h, &rho, &mu, &gravity, &tension, &q] {
            if value.numer().sign() != Sign::Plus {
                return Err(Refusal::Admission("finite evolution positive parameters"));
            }
        }
        let waves = super::super::WAVES;
        if waves[0] != [1, 0] || waves[2] != [1, 2] {
            return Err(Refusal::Admission("finite evolution phase reduction waves"));
        }
        let transverse_poloidal = r_add(
            b,
            &r_mul(b, &q, &r_word(b, (-0.002_f64).to_bits())?)?,
            &r_mul(
                b,
                &r_mul(b, &q, &r_integer(b, 2)?)?,
                &r_word(b, 0.001_f64.to_bits())?,
            )?,
        )?;
        if transverse_poloidal.numer().sign() != Sign::NoSign {
            return Err(Refusal::Admission("finite evolution transverse decoupling"));
        }
        let square = r_mul(b, &q, &q)?;
        let relative = r_mul(b, &square, &r_mul(b, &h, &h)?)?;
        let restoring = r_add(b, &r_mul(b, &rho, &gravity)?, &r_mul(b, &tension, &square)?)?;
        let normal = r_add(
            b,
            &r_word(b, 0.01_f64.to_bits())?,
            &r_word(b, 0.02_f64.to_bits())?,
        )?;
        let longitudinal = r_div(
            b,
            &r_sub(
                b,
                &r_word(b, 0.002_f64.to_bits())?,
                &r_word(b, (-0.001_f64).to_bits())?,
            )?,
            &r_mul(b, &q, &h)?,
        )?;
        let time = r_word(b, binding.observation.time_word)?;
        // The whole 64-cell prefix lies in original constant source cell zero.
        if time <= r_integer(b, 0)? || time > r_div(b, &r_integer(b, 1)?, &r_integer(b, 32)?)? {
            return Err(Refusal::Admission(
                "finite evolution constant source prefix",
            ));
        }
        Ok(Self {
            h,
            rho,
            mu,
            square,
            relative,
            restoring,
            normal,
            longitudinal,
            time,
        })
    }
}

struct Model {
    mass: Vec<Vec<R>>,
    dissipation: Vec<Vec<R>>,
    forcing: Vec<R>,
    top: Vec<R>,
    restoring: R,
}

fn assemble(b: &Budget, inputs: &Inputs, n: usize) -> Checked<Model> {
    let shapes = basis(b, n)?;
    // A conservative static live-coefficient bound covers cached shapes,
    // curvatures, two symmetric matrices, and all polynomial temporaries.
    let rational_bound = 4 * n * (n + 2) + 2 * n * n + 256;
    if rational_bound > MAX_RATIONAL_ENTRIES {
        return Err(Refusal::Resource("finite evolution rational storage"));
    }
    let zero = r_integer(b, 0)?;
    let mut mass = vec![vec![zero.clone(); n]; n];
    let mut dissipation = mass.clone();
    let rho_h = r_mul(b, &inputs.rho, &inputs.h)?;
    let mu_h = r_div(b, &inputs.mu, &inputs.h)?;
    let curvature = shapes
        .iter()
        .map(|shape| {
            polynomial_add(
                b,
                &shape.second,
                &polynomial_scale(b, &shape.value, &inputs.relative)?,
            )
        })
        .collect::<Checked<Vec<_>>>()?;
    for i in 0..n {
        for j in 0..=i {
            let velocity = polynomial_inner(b, &shapes[i].value, &shapes[j].value)?;
            let first = polynomial_inner(b, &shapes[i].first, &shapes[j].first)?;
            let second = polynomial_inner(b, &curvature[i], &curvature[j])?;
            let m = r_mul(
                b,
                &rho_h,
                &r_add(b, &velocity, &r_div(b, &first, &inputs.relative)?)?,
            )?;
            let d = r_mul(
                b,
                &mu_h,
                &r_add(
                    b,
                    &r_mul(b, &r_integer(b, 4)?, &first)?,
                    &r_div(b, &second, &inputs.relative)?,
                )?,
            )?;
            mass[i][j] = m.clone();
            mass[j][i] = m;
            dissipation[i][j] = d.clone();
            dissipation[j][i] = d;
        }
    }
    let mut top = Vec::with_capacity(n);
    let mut forcing = Vec::with_capacity(n);
    for shape in &shapes {
        let value = polynomial_at_one(b, &shape.value)?;
        let derivative = polynomial_at_one(b, &shape.first)?;
        forcing.push(r_add(
            b,
            &r_mul(b, &inputs.normal, &value)?,
            &r_mul(b, &inputs.longitudinal, &derivative)?,
        )?);
        top.push(value);
    }
    Ok(Model {
        mass,
        dissipation,
        forcing,
        top,
        restoring: inputs.restoring.clone(),
    })
}

struct Ldl<'a> {
    lower: Matrix<'a>,
    diagonal: Matrix<'a>,
}

fn mass_factor<'a>(mass: &Matrix<'a>) -> Checked<Ldl<'a>> {
    if mass.rows != mass.cols || mass.rows > MAX_DEGREE {
        return Err(Refusal::Admission("finite evolution mass shape"));
    }
    let b = mass.budget;
    for i in 0..mass.rows {
        for j in 0..i {
            b.arithmetic.charge()?;
            let left = mass.get(i, j).b()?;
            let right = mass.get(j, i).b()?;
            if left.lo != right.lo || left.hi != right.hi {
                return Err(Refusal::Admission(
                    "finite evolution symmetric mass enclosure",
                ));
            }
        }
    }
    let mut work = b.work.get();
    if work.mass_factorizations != 0 {
        return Err(Refusal::Resource("finite evolution mass factorizations"));
    }
    work.mass_factorizations += 1;
    b.work.set(work);
    let mut lower = Matrix::identity(b, mass.rows)?;
    let mut diagonal = Matrix::zero(b, mass.rows, 1)?;
    for j in 0..mass.rows {
        let mut pivot = mass.get(j, j).clone();
        for k in 0..j {
            pivot = pivot - lower.get(j, k).square() * diagonal.get(k, 0);
        }
        pivot.b()?;
        if pivot.b()?.lo <= BigInt::from(0) {
            return Err(Refusal::Resource("finite evolution positive mass pivot"));
        }
        diagonal.set(j, 0, pivot)?;
        for i in j + 1..mass.rows {
            let mut value = mass.get(i, j).clone();
            for k in 0..j {
                value = value - lower.get(i, k) * lower.get(j, k) * diagonal.get(k, 0);
            }
            lower.set(i, j, value / diagonal.get(j, 0))?;
        }
    }
    Ok(Ldl { lower, diagonal })
}

fn mass_solve<'a>(factor: &Ldl<'a>, right: &Matrix<'a>) -> Checked<Matrix<'a>> {
    let n = factor.lower.rows;
    if right.rows != n || !std::ptr::eq(factor.lower.budget, right.budget) {
        return Err(Refusal::Admission("finite evolution mass right side"));
    }
    let mut work = right.budget.work.get();
    if work.right_sides + right.cols > MAX_DEGREE + 2 {
        return Err(Refusal::Resource("finite evolution mass right sides"));
    }
    work.right_sides += right.cols;
    right.budget.work.set(work);
    let mut solution = right.copy()?;
    for col in 0..right.cols {
        for i in 0..n {
            let mut value = solution.get(i, col).clone();
            for k in 0..i {
                value = value - factor.lower.get(i, k) * solution.get(k, col);
            }
            solution.set(i, col, value)?;
        }
        for i in 0..n {
            solution.set(i, col, solution.get(i, col) / factor.diagonal.get(i, 0))?;
        }
        for i in (0..n).rev() {
            let mut value = solution.get(i, col).clone();
            for k in i + 1..n {
                value = value - factor.lower.get(k, i) * solution.get(k, col);
            }
            solution.set(i, col, value)?;
        }
    }
    Ok(solution)
}

struct Generator<'a> {
    augmented: Matrix<'a>,
    powers: Vec<i32>,
    pivots: Matrix<'a>,
}

fn normalization_power(x: &I<'_>) -> Checked<i32> {
    x.positive()?;
    let root = x.sqrt();
    root.positive()?;
    let power = root.b()?.hi.bits() as i32 - BITS as i32;
    if power.abs() > MAX_SCALE_EXPONENT {
        return Err(Refusal::Resource("finite evolution normalization range"));
    }
    Ok(power)
}

fn generator<'a>(b: &'a Budget, model: &Model) -> Checked<Generator<'a>> {
    let n = model.mass.len();
    let a = &b.arithmetic;
    let mass = Matrix::from_fn(b, n, n, |i, j| Ok(a.rational(&model.mass[i][j])))?;
    let factor = mass_factor(&mass)?;
    let right = Matrix::from_fn(b, n, n + 2, |i, j| {
        Ok(if j < n {
            -a.rational(&model.dissipation[i][j])
        } else if j == n {
            -a.rational(&r_mul(b, &model.restoring, &model.top[i])?)
        } else {
            a.rational(&model.forcing[i])
        })
    })?;
    let solved = mass_solve(&factor, &right)?;
    let augmented = Matrix::from_fn(b, n + 2, n + 2, |i, j| {
        Ok(if i < n {
            solved.get(i, j).clone()
        } else if i == n && j < n {
            a.rational(&model.top[j])
        } else {
            a.i(0)
        })
    })?;
    let mut powers = (0..n)
        .map(|i| normalization_power(mass.get(i, i)))
        .collect::<Checked<Vec<_>>>()?;
    powers.push(normalization_power(&a.rational(&model.restoring))?);
    powers.push(0); // The affine constant is exactly one in these coordinates.
    Ok(Generator {
        augmented,
        powers,
        pivots: factor.diagonal,
    })
}

fn endpoint_state<'a>(evolution: &Exponential<'a>, powers: &[i32]) -> Checked<Vec<I<'a>>> {
    let n = evolution.value.rows;
    if powers.len() != n
        || powers[n - 1] != 0
        || powers
            .iter()
            .any(|power| !(-MAX_SCALE_EXPONENT..=MAX_SCALE_EXPONENT).contains(power))
    {
        return Err(Refusal::Admission("finite evolution affine initial state"));
    }
    // Exact rest is [0,...,0,1] in augmented coordinates. Extracting the last
    // column covers the whole startup interval, not a locally seeded solve.
    (0..n - 1)
        .map(|i| {
            scale_pow2(
                evolution.value.budget,
                evolution.value.get(i, n - 1),
                -powers[i],
            )
        })
        .collect()
}

fn endpoint_rate<'a>(generator: &Matrix<'a>, state: &[I<'a>]) -> Checked<Vec<I<'a>>> {
    if generator.rows != generator.cols || state.len() + 1 != generator.rows {
        return Err(Refusal::Admission("finite evolution endpoint rate shape"));
    }
    (0..state.len())
        .map(|i| {
            let mut rate = generator.get(i, state.len()).clone();
            for (j, value) in state.iter().enumerate() {
                rate = rate + generator.get(i, j) * value;
            }
            rate.b()?;
            Ok(rate)
        })
        .collect()
}

struct Stream<W> {
    inner: W,
    bytes: usize,
}

impl<W: Write> Stream<W> {
    fn line(&mut self, line: &str) -> Checked<()> {
        let next = self
            .bytes
            .checked_add(line.len() + 1)
            .ok_or(Refusal::Output)?;
        if next > MAX_OUTPUT_BYTES {
            return Err(Refusal::Resource("finite evolution output bytes"));
        }
        self.inner
            .write_all(line.as_bytes())
            .map_err(|_| Refusal::Output)?;
        self.inner.write_all(b"\n").map_err(|_| Refusal::Output)?;
        self.bytes = next;
        Ok(())
    }
}

fn interval_text(b: &Budget, x: &I<'_>) -> Checked<String> {
    let value = x.b()?;
    let scale = BigInt::from(10).pow(62);
    let denominator = BigInt::from(1) << BITS;
    let lo = integer_product(b, &value.lo, &scale)?;
    let hi = integer_product(b, &value.hi, &scale)?;
    b.arithmetic.charge()?;
    let lo = super::floor_div(&lo, &denominator);
    b.arithmetic.charge()?;
    let hi = super::ceil_div(&hi, &denominator);
    Ok(format!("[{lo}e-62,{hi}e-62]"))
}

fn interval_vector_text(b: &Budget, values: &[I<'_>]) -> Checked<String> {
    Ok(format!(
        "[{}]",
        values
            .iter()
            .map(|value| interval_text(b, value))
            .collect::<Checked<Vec<_>>>()?
            .join(",")
    ))
}

fn conditional_reference(b: &Budget) -> Checked<[I<'_>; 2]> {
    // Outward 20-place endpoints from the completed native enclosure, not a
    // fresh contour run. Its analytic transfer assumptions remain unchanged.
    let endpoints = [
        ["-2995709763318106585", "-2994383154124630071"],
        ["2999999227213230860", "2999999230798520083"],
    ];
    let mut result = Vec::with_capacity(2);
    for pair in endpoints {
        let mut bounds = Vec::with_capacity(2);
        for endpoint in pair {
            b.rational_charge()?;
            let numerator = BigInt::parse_bytes(endpoint.as_bytes(), 10)
                .ok_or(Refusal::Admission("finite evolution conditional endpoint"))?;
            let value = r_checked(b, R::new(numerator, BigInt::from(10).pow(20)))?;
            bounds.push(b.arithmetic.rational(&value));
        }
        let interval = b
            .arithmetic
            .bounds(bounds[0].b()?.lo.clone(), bounds[1].b()?.hi.clone());
        interval.b()?;
        result.push(interval);
    }
    result
        .try_into()
        .map_err(|_| Refusal::Admission("finite evolution conditional shape"))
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

fn check_output_width(b: &Budget, outputs: &[I<'_>; 2]) -> Checked<()> {
    for (channel, output) in outputs.iter().enumerate() {
        let radius_limit = b.arithmetic.word(super::REFERENCE_LIMIT_WORDS[channel]) / 10;
        let maximum_width = radius_limit * 2;
        // A width bound is separate from both the frozen physical allowance
        // and the actual distance of this finite trajectory from a candidate.
        b.arithmetic.charge()?;
        if output.width()? > maximum_width.b()?.lo {
            return Err(Refusal::Resource("finite evolution output width"));
        }
    }
    Ok(())
}

fn run_case(
    b: &Budget,
    out: &mut Stream<impl Write>,
    binding: &super::ParameterLoadBinding,
    degree: usize,
) -> Checked<usize> {
    let a = &b.arithmetic;
    let inputs = Inputs::frozen(b, binding)?;
    out.line(&format!(
        "finite_evolution_case degree={degree} stage=ExactPolynomialAssembly parameter_words={:?} intended_q2={} intended_K={} normal_phase_sum={} rotated_longitudinal_force={} whole_time={} initial_W_H=exact_zero constant_affine_coordinate=exact_one",
        super::PARAMETER_WORDS,
        interval_text(b, &a.rational(&inputs.square))?,
        interval_text(b, &a.rational(&inputs.restoring))?,
        interval_text(b, &a.rational(&inputs.normal))?,
        interval_text(b, &a.rational(&inputs.longitudinal))?,
        interval_text(b, &a.rational(&inputs.time))?
    ))?;
    let model = assemble(b, &inputs, degree)?;
    let generator = generator(b, &model)?;
    out.line(&format!(
        "finite_evolution_generator degree={degree} dimension={} factorization=VerifiedPositiveLDL mass_pivots={} similarity_powers={:?} coordinates=[W_m_s,H_m,affine_one] phase_reduction=mode0_cos_plus_sin other_poloidal_forcing=exact_zero",
        generator.augmented.rows,
        interval_vector_text(b, &generator.pivots.values)?,
        generator.powers
    ))?;
    let balanced = similarity(&generator.augmented, &generator.powers, false)?;
    let time = a.rational(&inputs.time);
    let argument = balanced.map(|x| Ok(x * &time))?;
    let evolution = matrix_exponential(&argument)?;
    out.line(&format!(
        "finite_evolution_exponential degree={degree} argument_row_norm={} scaled_row_norm={} taylor_terms={TAYLOR_TERMS} pre_squaring_tail_row_norm={} squarings={} midpoint_radius_products=true implicit_nonlinear_remainder=not_applicable_linear_system",
        interval_text(b, &evolution.initial_norm)?,
        interval_text(b, &evolution.scaled_norm)?,
        interval_text(b, &evolution.series_tail)?,
        evolution.squarings
    ))?;
    let state = endpoint_state(&evolution, &generator.powers)?;
    let rate = endpoint_rate(&generator.augmented, &state)?;
    let outputs = super::endpoint_output(
        &a.rational(&inputs.h),
        &a.rational(&inputs.rho),
        &a.rational(&inputs.mu),
        &a.rational(&inputs.square),
        &state[..degree],
        &rate[..degree],
    )?;
    check_output_width(b, &outputs)?;
    out.line(&format!(
        "finite_evolution_endpoint degree={degree} t=1/1024 cell=63 theta=1 side=Left r=1 turns=[1/8,0] state={} rate={} pressure_Pa={} Tzz_Pa={} rate_source=original_M_yprime_equals_L_y_plus_F pressure_source=original_longitudinal_momentum",
        interval_vector_text(b, &state)?,
        interval_vector_text(b, &rate)?,
        interval_text(b, &outputs[0])?,
        interval_text(b, &outputs[1])?
    ))?;
    let conditional = conditional_reference(b)?;
    for channel in 0..2 {
        let discrepancy = &outputs[channel] - &conditional[channel];
        let distance = super::absolute_range(&discrepancy)?;
        let allowance = a.word(super::REFERENCE_LIMIT_WORDS[channel]);
        out.line(&format!(
            "finite_evolution_conditional degree={degree} channel={} finite_value={} conditional_reference={} conditional_absolute_discrepancy={} unchanged_allowance={} conditional_decision={} continuum_transfer=AssumedNotFormalized reference_log_sha256={CONDITIONAL_LOG_SHA256}",
            ["P","Tzz"][channel],
            interval_text(b, &outputs[channel])?,
            interval_text(b, &conditional[channel])?,
            interval_text(b, &distance)?,
            interval_text(b, &allowance)?,
            decision(&distance, &allowance)?
        ))?;
    }
    let mut candidates = 0;
    for snapshot in super::SNAPSHOTS.iter().filter(|s| s.degree == degree) {
        let candidate = super::stored_candidate(a, snapshot)?;
        for channel in 0..2 {
            let error = &outputs[channel] - &candidate[channel];
            let distance = super::absolute_range(&error)?;
            let numerical_screen = a.word(super::REFERENCE_LIMIT_WORDS[channel]) / 10;
            out.line(&format!(
                "finite_evolution_candidate degree={degree} formulation={} channel={} stored_reconstruction={} finite_minus_stored={} absolute_difference={} diagnostic_screen={} diagnostic_decision={} difference_meaning=AggregateNumericalRealizationError component_attribution=NotEstablished source_rounded_candidate_preserved=true",
                snapshot.formulation,
                ["P","Tzz"][channel],
                interval_text(b, &candidate[channel])?,
                interval_text(b, &error)?,
                interval_text(b, &distance)?,
                interval_text(b, &numerical_screen)?,
                decision(&distance, &numerical_screen)?
            ))?;
        }
        candidates += 1;
    }
    if candidates != 2 {
        return Err(Refusal::Admission(
            "finite evolution stored candidate coverage",
        ));
    }
    Ok(candidates)
}

#[derive(Debug)]
pub(crate) struct Completion {
    pub cases: usize,
    pub candidates: usize,
    pub counts: [Counts; 2],
    pub bytes: usize,
}

pub(crate) fn run(writer: impl Write, binding: super::ParameterLoadBinding) -> Checked<Completion> {
    super::check_observation(binding.observation)?;
    let mut out = Stream {
        inner: writer,
        bytes: 0,
    };
    out.line(&format!(
        "finite_evolution format=1 degrees={DEGREES:?} precision_bits={BITS} integer_bits_cap={} operations_per_degree={MAX_OPERATIONS_PER_DEGREE} aggregate_operations_cap={} maximum_dimension={MAX_DIMENSION} mass_factorizations=2 right_sides=46 matrix_products_per_degree={MAX_MATRIX_PRODUCTS} dot_terms_per_degree={MAX_DOT_TERMS} taylor_terms={TAYLOR_TERMS} maximum_squarings={MAX_SQUARINGS} matrix_interval_entry_cap={MAX_INTERVAL_ENTRIES} rational_entry_bound={MAX_RATIONAL_ENTRIES} output_bytes_cap={MAX_OUTPUT_BYTES} no_Radau_advance=true no_quadrature=true no_new_dependency=true no_automatic_escalation=true",
        super::MAX_BITS,
        2 * MAX_OPERATIONS_PER_DEGREE
    ))?;
    out.line("finite_evolution_contract target=ContinuousTimeFiniteGalerkinFromOriginalBinary64ParameterWords original_mass_form=M_yprime_equals_L_y_plus_F exact_rest=true original_cells=32 active_cells=0..15 full_horizon_steps=65536 prefix_cells=64 source_constant_on_entire_prefix=true startup_load_right_limit=true t=1/1024 side=Left depth=1 turns=[1/8,0] phase=[1,1] numerical_unit_coordinates=[W/(1_m_s),H/(1_m),dimensionless_constant] norm=dimensionless_time_scaled_numerical_matrix pressure=DynamicNonzeroModePa Tzz=UpwardReferencePlanePa proof_scope=FiniteArithmeticEnclosure no_condition_number_claim=true no_profile_qualification=true")?;
    out.line(super::ANALYTIC_CONTRACT)?;
    let mut counts = [Counts::default(); 2];
    let mut candidates = 0;
    for (index, degree) in DEGREES.into_iter().enumerate() {
        let b = Budget::new();
        let start_bytes = out.bytes;
        match run_case(&b, &mut out, &binding, degree) {
            Ok(comparisons) => candidates += comparisons,
            Err(refusal) => {
                out.line(&format!(
                    "finite_evolution_refusal degree={degree} reason={refusal:?} completed=false no_retry=true counts={:?} work={:?}",
                    b.arithmetic.counts.get(), b.work.get()
                ))?;
                out.inner.flush().map_err(|_| Refusal::Output)?;
                return Err(refusal);
            }
        }
        let work = b.work.get();
        if work.live_interval_entries != 0 {
            return Err(Refusal::Resource(
                "finite evolution released matrix storage",
            ));
        }
        out.line(&format!(
            "finite_evolution_case_completion degree={degree} counts_before_record={:?} work={work:?} case_completed=true overall_completed=false continuum_transfer=AssumedNotFormalized",
            b.arithmetic.counts.get()
        ))?;
        counts[index] = b.arithmetic.counts.get();
        counts[index].bytes = out.bytes - start_bytes;
    }
    out.line(&format!(
        "finite_evolution_completion cases=2 stored_candidates={candidates} finite_completed=true counts={counts:?} bytes_before_record={} physical_fidelity=Unqualified no_component_attribution=true higher_degree_ladder=HOLD",
        out.bytes
    ))?;
    out.inner.flush().map_err(|_| Refusal::Output)?;
    Ok(Completion {
        cases: 2,
        candidates,
        counts,
        bytes: out.bytes,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn fraction(n: i64, d: i64) -> R {
        R::new(n.into(), d.into())
    }

    fn contains(x: &I<'_>, exact: &R) {
        let bounds = x.b().expect("checked interval");
        let scale = BigInt::from(1) << BITS;
        assert!(R::new(bounds.lo.clone(), scale.clone()) <= *exact);
        assert!(R::new(bounds.hi.clone(), scale) >= *exact);
    }

    fn binding() -> super::super::ParameterLoadBinding {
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
        super::super::bind_parameter_load_words(
            Parameters::new([1.0, 1.0, 0.1, 1.0, 0.2, 0.7]).unwrap(),
            cells,
        )
        .unwrap()
    }

    #[test]
    fn finite_evolution_rational_basis_and_nonunit_weak_entries_are_hand_integrals() {
        let b = Budget::new();
        let shapes = basis(&b, 4).unwrap();
        assert_eq!(
            shapes[2].value,
            vec![
                fraction(0, 1),
                fraction(0, 1),
                fraction(1, 2),
                fraction(-1, 1),
                fraction(1, 2)
            ]
        );
        assert_eq!(
            shapes[2].second,
            vec![fraction(1, 1), fraction(-6, 1), fraction(6, 1)]
        );
        let inputs = Inputs {
            h: fraction(2, 1),
            rho: fraction(7, 5),
            mu: fraction(3, 10),
            square: fraction(5, 4),
            relative: fraction(5, 1),
            restoring: fraction(151, 100),
            normal: fraction(7, 10),
            longitudinal: fraction(-19, 500),
            time: fraction(1, 64),
        };
        let model = assemble(&b, &inputs, 2).unwrap();
        assert_eq!(model.mass[0][0], fraction(98, 75));
        assert_eq!(model.mass[0][1], fraction(0, 1));
        assert_eq!(model.mass[1][1], fraction(266, 2625));
        assert_eq!(model.dissipation[0][0], fraction(127, 100));
        assert_eq!(model.forcing, vec![fraction(78, 125), fraction(-19, 500)]);
        assert_eq!(model.top, vec![fraction(1, 1), fraction(0, 1)]);
    }

    #[test]
    fn finite_evolution_high_bubble_jets_and_source_word_target_are_independent() {
        let b = Budget::new();
        let shapes = basis(&b, 22).unwrap();
        for (i, shape) in shapes.iter().enumerate().skip(2) {
            assert_eq!(polynomial_at_one(&b, &shape.value).unwrap(), fraction(0, 1));
            assert_eq!(polynomial_at_one(&b, &shape.first).unwrap(), fraction(0, 1));
            let third = polynomial_derivative(&b, &shape.second).unwrap();
            assert_eq!(
                polynomial_at_one(&b, &third).unwrap(),
                fraction((i * (i + 1)) as i64, 1)
            );
        }
        let inputs = Inputs::frozen(&b, &binding()).unwrap();
        let rounded = super::super::decode_word((0.7_f64 * 0.7).to_bits()).unwrap();
        assert_ne!(inputs.square, rounded);
        assert_eq!(
            inputs.normal,
            super::super::decode_word(0.01_f64.to_bits()).unwrap()
                + super::super::decode_word(0.02_f64.to_bits()).unwrap()
        );
        assert_eq!(inputs.time, fraction(1, 1024));
        assert_eq!(
            r_word(&b, f64::INFINITY.to_bits()).unwrap_err(),
            Refusal::Admission("nonfinite binary64 word")
        );
    }

    #[test]
    fn finite_evolution_verified_mass_factor_solves_a_known_signed_vector() {
        let b = Budget::new();
        let a = &b.arithmetic;
        let entries = [[4, 2, 2], [2, 5, 1], [2, 1, 3]];
        let mass = Matrix::from_fn(&b, 3, 3, |i, j| Ok(a.i(entries[i][j]))).unwrap();
        let factor = mass_factor(&mass).unwrap();
        for (i, value) in [4, 4, 2].into_iter().enumerate() {
            contains(factor.diagonal.get(i, 0), &fraction(value, 1));
        }
        let right = Matrix::from_fn(&b, 3, 1, |i, _| Ok(a.i([6, -5, 9][i]))).unwrap();
        let solution = mass_solve(&factor, &right).unwrap();
        for (i, value) in [1, -2, 3].into_iter().enumerate() {
            contains(solution.get(i, 0), &fraction(value, 1));
        }
        assert_eq!(b.work.get().right_sides, 1);
        let rejected = Budget::new();
        let singular = Matrix::zero(&rejected, 2, 2).unwrap();
        assert!(matches!(
            mass_factor(&singular),
            Err(Refusal::Resource("finite evolution positive mass pivot"))
        ));
        let asymmetric_budget = Budget::new();
        let asymmetric = Matrix::from_fn(&asymmetric_budget, 2, 2, |i, j| {
            Ok(asymmetric_budget.arithmetic.i([[2, 1], [0, 2]][i][j]))
        })
        .unwrap();
        assert!(matches!(
            mass_factor(&asymmetric),
            Err(Refusal::Admission(
                "finite evolution symmetric mass enclosure"
            ))
        ));
    }

    #[test]
    fn finite_evolution_actual_generator_preserves_forcing_and_restoring_rate_couplings() {
        let b = Budget::new();
        let model = Model {
            mass: vec![
                vec![fraction(2, 1), fraction(1, 1)],
                vec![fraction(1, 1), fraction(2, 1)],
            ],
            dissipation: vec![
                vec![fraction(3, 1), fraction(0, 1)],
                vec![fraction(0, 1), fraction(5, 1)],
            ],
            forcing: vec![fraction(11, 1), fraction(13, 1)],
            top: vec![fraction(1, 1), fraction(0, 1)],
            restoring: fraction(7, 1),
        };
        let generator = generator(&b, &model).unwrap();
        let a = &b.arithmetic;
        // M^-1=(1/3)[2,-1;-1,2]. The expected rates follow by
        // hand from M W'= -D W-7*H*e0+[11,13], H'=W0.
        let rates = endpoint_rate(&generator.augmented, &[a.i(2), a.i(-1), a.i(3)]).unwrap();
        for (actual, expected) in
            rates
                .iter()
                .zip([fraction(-50, 3), fraction(52, 3), fraction(2, 1)])
        {
            contains(actual, &expected);
        }
        let rest_rates = endpoint_rate(&generator.augmented, &[a.i(0), a.i(0), a.i(0)]).unwrap();
        for (actual, expected) in
            rest_rates
                .iter()
                .zip([fraction(3, 1), fraction(5, 1), fraction(0, 1)])
        {
            contains(actual, &expected);
        }
        assert_eq!(b.work.get().right_sides, 4);
    }

    #[test]
    fn finite_evolution_center_radius_product_contains_exact_signed_corners() {
        let b = Budget::new();
        let a = &b.arithmetic;
        let scale = BigInt::from(1) << BITS;
        let left = Matrix::from_fn(&b, 1, 2, |_, j| {
            Ok(if j == 0 {
                a.bounds(-&scale * 2, scale.clone())
            } else {
                a.bounds(&scale / 3, &scale / 2)
            })
        })
        .unwrap();
        let right = Matrix::from_fn(&b, 2, 1, |i, _| {
            Ok(if i == 0 {
                a.bounds(-&scale, &scale * 3)
            } else {
                a.bounds(-&scale * 4, &scale * 2)
            })
        })
        .unwrap();
        let product = matrix_product(&left, &right).unwrap();
        // These attain the independent rectangle's exact extrema, apart from
        // the lower endpoint 1/3 being rounded downward in the input.
        contains(product.get(0, 0), &fraction(-8, 1));
        contains(product.get(0, 0), &fraction(4, 1));
        assert_eq!(b.work.get().dot_terms, 2);
    }

    #[test]
    fn finite_evolution_matrix_product_directs_subgrid_quantization_both_signs() {
        let b = Budget::new();
        let one_grid_unit = Matrix::from_fn(&b, 1, 1, |_, _| {
            Ok(b.arithmetic.bounds(BigInt::from(1), BigInt::from(1)))
        })
        .unwrap();
        let negative_grid_unit = Matrix::from_fn(&b, 1, 1, |_, _| {
            Ok(b.arithmetic.bounds(BigInt::from(-1), BigInt::from(-1)))
        })
        .unwrap();
        let positive = matrix_product(&one_grid_unit, &one_grid_unit).unwrap();
        let negative = matrix_product(&negative_grid_unit, &one_grid_unit).unwrap();
        // Exact point products are +/-2^-384. On the Q192 grid their
        // smallest outward enclosures are [0,1] and [-1,0] grid units.
        let positive_bounds = positive.get(0, 0).b().unwrap();
        assert_eq!(positive_bounds.lo, BigInt::from(0));
        assert_eq!(positive_bounds.hi, BigInt::from(1));
        let negative_bounds = negative.get(0, 0).b().unwrap();
        assert_eq!(negative_bounds.lo, BigInt::from(-1));
        assert_eq!(negative_bounds.hi, BigInt::from(0));
        let exact_positive = R::new(BigInt::from(1), BigInt::from(1) << 384);
        let exact_negative = R::new(BigInt::from(-1), BigInt::from(1) << 384);
        contains(positive.get(0, 0), &exact_positive);
        contains(negative.get(0, 0), &exact_negative);
    }

    #[test]
    fn finite_evolution_interval_norm_tail_and_nilpotent_exponential_are_inclusions() {
        let b = Budget::new();
        let a = &b.arithmetic;
        let argument = Matrix::from_fn(&b, 2, 2, |i, j| {
            Ok(if i == 0 && j == 1 {
                let endpoint = a.frac(1, 16).b()?.hi.clone();
                a.bounds(-&endpoint, endpoint)
            } else {
                a.i(0)
            })
        })
        .unwrap();
        let exponential = matrix_exponential(&argument).unwrap();
        assert_eq!(exponential.squarings, 0);
        // The affine forcing column has zero midpoint here. Its full radius
        // must still appear in the induced row norm and Taylor remainder.
        contains(&exponential.scaled_norm, &fraction(1, 16));
        assert!(exponential.scaled_norm.b().unwrap().lo > BigInt::from(0));
        contains(exponential.value.get(0, 0), &fraction(1, 1));
        contains(exponential.value.get(1, 1), &fraction(1, 1));
        contains(exponential.value.get(0, 1), &fraction(-1, 16));
        contains(exponential.value.get(0, 1), &fraction(1, 16));
        let r = fraction(1, 16);
        let mut term = fraction(1, 1);
        for k in 1..=64 {
            term = term * &r / fraction(k, 1);
        }
        let geometric_tail = term / (fraction(1, 1) - r / fraction(65, 1));
        let upper = exponential.series_tail.b().unwrap().hi.clone();
        assert!(R::new(upper, BigInt::from(1) << BITS) >= geometric_tail);
        let maximum = Budget::new();
        let enormous = Matrix::from_fn(&maximum, 1, 1, |_, _| {
            Ok(maximum.arithmetic.bounds(
                BigInt::from(1) << (BITS + 40),
                BigInt::from(1) << (BITS + 40),
            ))
        })
        .unwrap();
        assert!(matches!(
            matrix_exponential(&enormous),
            Err(Refusal::Resource("finite evolution exponential range"))
        ));
    }

    #[test]
    fn finite_evolution_similarity_and_whole_affine_history_match_constant_acceleration() {
        let b = Budget::new();
        let a = &b.arithmetic;
        let original = Matrix::from_fn(&b, 3, 3, |i, j| Ok(a.i(i64::from(j == i + 1)))).unwrap();
        let powers = [3, -2, 0];
        let balanced = similarity(&original, &powers, false).unwrap();
        let round_trip = similarity(&balanced, &powers, true).unwrap();
        for i in 0..3 {
            for j in 0..3 {
                contains(round_trip.get(i, j), &fraction(i64::from(j == i + 1), 1));
            }
        }
        let argument = balanced.map(|x| Ok(x / 8)).unwrap();
        let exponential = matrix_exponential(&argument).unwrap();
        let state = endpoint_state(&exponential, &powers).unwrap();
        let rate = endpoint_rate(&original, &state).unwrap();
        contains(&state[0], &fraction(1, 128));
        contains(&state[1], &fraction(1, 8));
        contains(&rate[0], &fraction(1, 8));
        contains(&rate[1], &fraction(1, 1));
        assert!(matches!(
            endpoint_state(&exponential, &[3, -2, 1]),
            Err(Refusal::Admission("finite evolution affine initial state"))
        ));
        assert!(state[0].width().unwrap() < a.frac(1, 1_000_000_000_000).b().unwrap().lo);
    }

    #[test]
    fn finite_evolution_original_pressure_observes_endpoint_time_derivative() {
        let b = Budget::new();
        let a = &b.arithmetic;
        let h = a.frac(3, 2);
        let rho = a.frac(7, 5);
        let mu = a.frac(2, 9);
        let square = a.frac(25, 16);
        // W=(7/10)r², Wt=(1/5)r². These are independent physical monomials.
        let outputs = super::super::endpoint_output(
            &h,
            &rho,
            &mu,
            &square,
            &[a.frac(7, 10), a.i(0)],
            &[a.frac(1, 5), a.i(0)],
        )
        .unwrap();
        let expected_p = -fraction(2, 9) / fraction(3, 2) * fraction(14, 10)
            - fraction(7, 5) / (fraction(25, 16) * fraction(3, 2)) * fraction(2, 5);
        let expected_tzz =
            fraction(2, 1) * fraction(2, 9) / fraction(3, 2) * fraction(14, 10) - &expected_p;
        contains(&outputs[0], &expected_p);
        contains(&outputs[1], &expected_tzz);
    }

    fn product_control(b: &Budget) -> Checked<()> {
        let identity = Matrix::identity(b, 2)?;
        let _ = matrix_product(&identity, &identity)?;
        Ok(())
    }

    fn solve_control(b: &Budget) -> Checked<()> {
        let mass = Matrix::from_fn(b, 2, 2, |i, j| Ok(b.arithmetic.i([[2, 1], [1, 2]][i][j])))?;
        let factor = mass_factor(&mass)?;
        let right = Matrix::from_fn(b, 2, 1, |i, _| Ok(b.arithmetic.i(1 - i as i64)))?;
        let _ = mass_solve(&factor, &right)?;
        Ok(())
    }

    #[test]
    fn finite_evolution_last_rounding_operation_refuses_and_releases_partial_storage() {
        let baseline = Budget::new();
        product_control(&baseline).unwrap();
        let limit = baseline.arithmetic.counts.get().operations - 1;
        let mut bounded = Budget::new();
        bounded.arithmetic.operation_limit = limit;
        assert_eq!(product_control(&bounded).unwrap_err(), Refusal::Operations);
        assert_eq!(bounded.arithmetic.counts.get().operations, limit);
        assert_eq!(bounded.work.get().live_interval_entries, 0);
        let solved = Budget::new();
        solve_control(&solved).unwrap();
        let solve_limit = solved.arithmetic.counts.get().operations - 1;
        let mut limited_solve = Budget::new();
        limited_solve.arithmetic.operation_limit = solve_limit;
        assert_eq!(
            solve_control(&limited_solve).unwrap_err(),
            Refusal::Operations
        );
        assert_eq!(
            limited_solve.arithmetic.counts.get().operations,
            solve_limit
        );
        assert_eq!(limited_solve.work.get().live_interval_entries, 0);
        assert!(matches!(
            scale_pow2(&baseline, &baseline.arithmetic.i(1), i32::MIN),
            Err(Refusal::Resource("finite evolution similarity exponent"))
        ));
        let mut output = Stream {
            inner: Vec::new(),
            bytes: MAX_OUTPUT_BYTES - 2,
        };
        output.line("x").unwrap();
        assert_eq!(
            output.line("").unwrap_err(),
            Refusal::Resource("finite evolution output bytes")
        );
        let width = Budget::new();
        let wide = [
            width.arithmetic.i(0),
            width
                .arithmetic
                .bounds(BigInt::from(0), BigInt::from(1) << BITS),
        ];
        assert_eq!(
            check_output_width(&width, &wide).unwrap_err(),
            Refusal::Resource("finite evolution output width")
        );
    }

    #[test]
    fn finite_evolution_limits_cover_all_dense_and_exact_assembly_work_before_admission() {
        assert_eq!(MAX_MATRIX_PRODUCTS, 95);
        assert_eq!(95 * (22_usize.pow(3) + 24_usize.pow(3)), 2_324_840);
        let dense_primitives = 8 * MAX_DOT_TERMS + 13 * MAX_MATRIX_PRODUCTS * MAX_DIMENSION.pow(2);
        // 2.4m covers <=253 symmetric pairs, three <=24x24 inner
        // products at four rational charges per term, basis and row assembly.
        let rational_assembly = 2_400_000;
        // Covers all remaining triangular solves, normalization, norm/series
        // arithmetic, output recovery, snapshot comparison and formatting.
        let remaining_primitives = 1_000_000;
        assert!(
            dense_primitives + rational_assembly + remaining_primitives
                < MAX_OPERATIONS_PER_DEGREE as usize
        );
        const { assert!(4 * 22 * 24 + 2 * 22 * 22 + 256 < MAX_RATIONAL_ENTRIES) };
        // Matrix leases, rational coefficients, split-dot buffers and 256
        // scalar intervals: integer payload bound, separate from Vec overhead.
        let integer_endpoints = 2 * MAX_INTERVAL_ENTRIES
            + 2 * MAX_RATIONAL_ENTRIES
            + 4 * MAX_DIMENSION.pow(2)
            + 2 * 256;
        assert!(integer_endpoints * (super::super::MAX_BITS as usize / 8) < 16 * 1024 * 1024);
        assert_eq!(2 * MAX_OPERATIONS_PER_DEGREE, 32_000_000);
    }

    #[test]
    fn finite_evolution_exact_rest_and_output_failure_cannot_complete_falsely() {
        let b = Budget::new();
        let homogeneous = Matrix::from_fn(&b, 2, 2, |i, j| {
            Ok(b.arithmetic.i(if i == 0 && j == 0 { -1 } else { 0 }))
        })
        .unwrap();
        let exponential = matrix_exponential(&homogeneous).unwrap();
        let state = endpoint_state(&exponential, &[0, 0]).unwrap();
        let rate = endpoint_rate(&homogeneous, &state).unwrap();
        contains(&state[0], &fraction(0, 1));
        contains(&rate[0], &fraction(0, 1));
        struct RejectOutput;
        impl Write for RejectOutput {
            fn write(&mut self, _: &[u8]) -> std::io::Result<usize> {
                Err(std::io::Error::other("deliberate output refusal"))
            }
            fn flush(&mut self) -> std::io::Result<()> {
                Ok(())
            }
        }
        let mut output = Stream {
            inner: RejectOutput,
            bytes: 0,
        };
        assert_eq!(output.line("refused").unwrap_err(), Refusal::Output);
        assert_eq!(output.bytes, 0);
    }
}
