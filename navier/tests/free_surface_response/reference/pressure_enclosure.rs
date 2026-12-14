//! Bounded finite arithmetic for one stored startup observation. The analytic
//! transfer from the exact coupled PDE to this contour remains an assumption.
use num_bigint::{BigInt, Sign};
use num_rational::BigRational;
use std::cell::Cell;
use std::io::Write;
use std::ops::{Add, Div, Mul, Neg, Sub};

#[path = "pressure_enclosure/finite_evolution.rs"]
pub(crate) mod finite_evolution;

#[path = "pressure_enclosure/finite_refinement.rs"]
pub(crate) mod finite_refinement;

const BITS: usize = 192;
const MAX_OPERATIONS: u64 = 8_000_000;
const MAX_BITS: u64 = 4_096;
const MAX_BYTES: usize = 4 * 1024 * 1024;
const MAX_ROOT_STEPS: usize = 128;
const SERIES_TERMS: usize = 64;
const MAX_HALVINGS: usize = 16;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum Refusal {
    Admission(&'static str),
    UnderresolvedPositive,
    DivisionThroughZero,
    Operations,
    IntegerBits,
    SquareRoot,
    SeriesRange,
    RootIsolation,
    Resource(&'static str),
    Output,
}
type Checked<T> = Result<T, Refusal>;

#[derive(Clone, Copy, Debug, Default)]
pub(crate) struct Counts {
    operations: u64,
    largest_integer_bits: u64,
    square_root_iterations: u64,
    maximum_square_root_iterations: usize,
    exponential_terms: u64,
    exponential_halvings: u64,
    maximum_exponential_halvings: usize,
    trigonometric_terms: u64,
    root_steps: u64,
    maximum_root_steps: usize,
    last_root_mirror_operation: u64,
    node_solves: usize,
    word_decodes: usize,
    bytes: usize,
}
struct Arithmetic {
    counts: Cell<Counts>,
    operation_limit: u64,
    bit_limit: u64,
}
impl Arithmetic {
    fn new() -> Self {
        Self {
            counts: Cell::new(Counts::default()),
            operation_limit: MAX_OPERATIONS,
            bit_limit: MAX_BITS,
        }
    }
    fn charge(&self) -> Checked<()> {
        let mut c = self.counts.get();
        if c.operations >= self.operation_limit {
            return Err(Refusal::Operations);
        }
        c.operations += 1;
        self.counts.set(c);
        Ok(())
    }
    fn integer(&self, x: BigInt) -> Checked<BigInt> {
        let mut c = self.counts.get();
        c.largest_integer_bits = c.largest_integer_bits.max(x.bits());
        self.counts.set(c);
        if x.bits() > self.bit_limit {
            Err(Refusal::IntegerBits)
        } else {
            Ok(x)
        }
    }
    fn product(&self, a: &BigInt, b: &BigInt) -> Checked<BigInt> {
        if a.bits() + b.bits() > self.bit_limit {
            return Err(Refusal::IntegerBits);
        }
        self.integer(a * b)
    }
    fn i(&self, n: i64) -> I<'_> {
        self.bounds(BigInt::from(n) << BITS, BigInt::from(n) << BITS)
    }
    fn bounds(&self, lo: BigInt, hi: BigInt) -> I<'_> {
        I {
            a: self,
            value: (|| {
                self.charge()?;
                self.integer(lo.clone())?;
                self.integer(hi.clone())?;
                if lo > hi {
                    return Err(Refusal::Admission("reversed interval"));
                }
                Ok(Bounds { lo, hi })
            })(),
        }
    }
    fn rational(&self, r: &BigRational) -> I<'_> {
        let result = (|| {
            self.integer(r.numer().clone())?;
            self.integer(r.denom().clone())?;
            let n = self.integer(r.numer() << BITS)?;
            Ok(Bounds {
                lo: floor_div(&n, r.denom()),
                hi: ceil_div(&n, r.denom()),
            })
        })();
        I {
            a: self,
            value: self.charge().and(result),
        }
    }
    fn frac(&self, n: i64, d: i64) -> I<'_> {
        self.rational(&BigRational::new(n.into(), d.into()))
    }
    fn word(&self, bits: u64) -> I<'_> {
        let mut counts = self.counts.get();
        counts.word_decodes += 1;
        self.counts.set(counts);
        match decode_word(bits) {
            Ok(r) => self.rational(&r),
            Err(e) => I {
                a: self,
                value: Err(e),
            },
        }
    }
}
fn floor_div(n: &BigInt, d: &BigInt) -> BigInt {
    assert!(d > &BigInt::from(0));
    let q = n / d;
    if n.sign() == Sign::Minus && n % d != BigInt::from(0) {
        q - 1
    } else {
        q
    }
}
fn ceil_div(n: &BigInt, d: &BigInt) -> BigInt {
    -floor_div(&(-n), d)
}
fn decode_word(bits: u64) -> Checked<BigRational> {
    let exponent = ((bits >> 52) & 2047) as i32;
    if exponent == 2047 {
        return Err(Refusal::Admission("nonfinite binary64 word"));
    }
    let fraction = bits & ((1_u64 << 52) - 1);
    let (m, e) = if exponent == 0 {
        (fraction, -1074)
    } else {
        (fraction | (1_u64 << 52), exponent - 1075)
    };
    let n = BigInt::from(m) * if bits >> 63 == 0 { 1 } else { -1 };
    Ok(if e < 0 {
        BigRational::new(n, BigInt::from(1) << (-e as usize))
    } else {
        BigRational::from_integer(n << e as usize)
    })
}
#[derive(Clone, Debug)]
struct Bounds {
    lo: BigInt,
    hi: BigInt,
}
#[derive(Clone)]
struct I<'a> {
    a: &'a Arithmetic,
    value: Checked<Bounds>,
}
impl<'a> I<'a> {
    fn b(&self) -> Checked<&Bounds> {
        self.value.as_ref().map_err(Clone::clone)
    }
    fn positive(&self) -> Checked<()> {
        if self.b()?.lo <= BigInt::from(0) {
            Err(Refusal::UnderresolvedPositive)
        } else {
            Ok(())
        }
    }
    fn contains_zero(&self) -> Checked<bool> {
        let b = self.b()?;
        Ok(b.lo <= BigInt::from(0) && b.hi >= BigInt::from(0))
    }
    fn upper(&self) -> Self {
        match self.b() {
            Ok(b) => self.a.bounds(b.hi.clone(), b.hi.clone()),
            Err(e) => Self {
                a: self.a,
                value: Err(e),
            },
        }
    }
    fn lower(&self) -> Self {
        match self.b() {
            Ok(b) => self.a.bounds(b.lo.clone(), b.lo.clone()),
            Err(e) => Self {
                a: self.a,
                value: Err(e),
            },
        }
    }
    fn abs_upper(&self) -> Self {
        match self.b() {
            Ok(b) => {
                let m = std::cmp::max(-b.lo.clone(), b.hi.clone());
                self.a.bounds(m.clone(), m)
            }
            Err(e) => Self {
                a: self.a,
                value: Err(e),
            },
        }
    }
    fn width(&self) -> Checked<BigInt> {
        let b = self.b()?;
        Ok(&b.hi - &b.lo)
    }
    fn pow(&self, n: usize) -> Self {
        if n == 0 {
            return self.a.i(1);
        }
        let half = self.pow(n / 2);
        let square = half.square();
        if n.is_multiple_of(2) {
            square
        } else {
            square * self
        }
    }
    fn square(&self) -> Self {
        let value = (|| {
            self.a.charge()?;
            let b = self.b()?;
            let x = self.a.product(&b.lo, &b.lo)?;
            let y = self.a.product(&b.hi, &b.hi)?;
            let lo = if self.contains_zero()? {
                BigInt::from(0)
            } else {
                std::cmp::min(x.clone(), y.clone())
            };
            Ok(Bounds {
                lo: floor_div(&lo, &(BigInt::from(1) << BITS)),
                hi: ceil_div(&std::cmp::max(x, y), &(BigInt::from(1) << BITS)),
            })
        })();
        Self { a: self.a, value }
    }
    fn sqrt(&self) -> Self {
        let value = (|| {
            self.a.charge()?;
            let b = self.b()?;
            if b.lo < BigInt::from(0) {
                return Err(Refusal::SquareRoot);
            }
            let lo = self.a.integer(&b.lo << BITS)?;
            let hi = self.a.integer(&b.hi << BITS)?;
            let l = isqrt(self.a, &lo)?;
            let mut h = isqrt(self.a, &hi)?;
            if &h * &h < hi {
                h += 1;
            }
            Ok(Bounds { lo: l, hi: h })
        })();
        Self { a: self.a, value }
    }
    fn exp(&self) -> Self {
        let value = (|| {
            let mut y = self.clone();
            let mut halves = 0;
            while y.abs_upper().b()?.hi > self.a.frac(1, 16).b()?.hi {
                if halves == MAX_HALVINGS {
                    return Err(Refusal::SeriesRange);
                }
                y = y / 2;
                halves += 1;
            }
            let mut term = self.a.i(1);
            let mut sum = term.clone();
            for k in 1..SERIES_TERMS {
                term = term * &y / (k as i64);
                sum = sum + &term;
            }
            let remainder = (term * &y / (SERIES_TERMS as i64)).abs_upper() * 2;
            let mut result = sum.widen(&remainder)?;
            result.positive()?;
            for _ in 0..halves {
                result = result.square();
            }
            let mut c = self.a.counts.get();
            c.exponential_terms += SERIES_TERMS as u64;
            c.exponential_halvings += halves as u64;
            c.maximum_exponential_halvings = c.maximum_exponential_halvings.max(halves);
            self.a.counts.set(c);
            result.b().cloned()
        })();
        Self { a: self.a, value }
    }
    fn widen(&self, radius: &Self) -> Checked<Self> {
        let b = self.b()?;
        let r = &radius.b()?.hi;
        if radius.b()?.lo < BigInt::from(0) {
            return Err(Refusal::Admission("negative radius"));
        }
        Ok(self.a.bounds(&b.lo - r, &b.hi + r))
    }
    fn text(&self) -> Checked<String> {
        let b = self.b()?;
        let scale = BigInt::from(10).pow(62);
        let denominator = BigInt::from(1) << BITS;
        let lo = floor_div(&(&b.lo * &scale), &denominator);
        let hi = ceil_div(&(&b.hi * &scale), &denominator);
        Ok(format!("[{}e-62,{}e-62]", lo, hi))
    }
}
fn isqrt(a: &Arithmetic, n: &BigInt) -> Checked<BigInt> {
    if n == &BigInt::from(0) {
        return Ok(BigInt::from(0));
    }
    let mut x = BigInt::from(1) << n.bits().div_ceil(2) as usize;
    for k in 1..=128 {
        a.charge()?;
        let y = (&x + n / &x) / 2;
        if y >= x {
            let mut c = a.counts.get();
            c.square_root_iterations += k as u64;
            c.maximum_square_root_iterations = c.maximum_square_root_iterations.max(k);
            a.counts.set(c);
            return Ok(x);
        }
        x = y;
    }
    Err(Refusal::SquareRoot)
}
fn binary<'a>(a: &I<'a>, b: &I<'a>, op: char) -> I<'a> {
    let value = (|| {
        a.a.charge()?;
        if !std::ptr::eq(a.a, b.a) {
            return Err(Refusal::Admission("different arithmetic contexts"));
        }
        let x = a.b()?;
        let y = b.b()?;
        let scale = BigInt::from(1) << BITS;
        let bounds = match op {
            '+' => Bounds {
                lo: &x.lo + &y.lo,
                hi: &x.hi + &y.hi,
            },
            '-' => Bounds {
                lo: &x.lo - &y.hi,
                hi: &x.hi - &y.lo,
            },
            '*' => {
                let mut products = Vec::with_capacity(4);
                for l in [&x.lo, &x.hi] {
                    for r in [&y.lo, &y.hi] {
                        products.push(a.a.product(l, r)?);
                    }
                }
                Bounds {
                    lo: floor_div(products.iter().min().unwrap(), &scale),
                    hi: ceil_div(products.iter().max().unwrap(), &scale),
                }
            }
            '/' => {
                if b.contains_zero()? {
                    return Err(Refusal::DivisionThroughZero);
                }
                let mut low = Vec::with_capacity(4);
                let mut high = Vec::with_capacity(4);
                for l in [&x.lo, &x.hi] {
                    let numerator = a.a.product(l, &scale)?;
                    for r in [&y.lo, &y.hi] {
                        let (n, d) = if r.sign() == Sign::Minus {
                            (-numerator.clone(), -r)
                        } else {
                            (numerator.clone(), r.clone())
                        };
                        low.push(floor_div(&n, &d));
                        high.push(ceil_div(&n, &d));
                    }
                }
                Bounds {
                    lo: low.into_iter().min().unwrap(),
                    hi: high.into_iter().max().unwrap(),
                }
            }
            _ => unreachable!(),
        };
        a.a.integer(bounds.lo.clone())?;
        a.a.integer(bounds.hi.clone())?;
        Ok(bounds)
    })();
    I { a: a.a, value }
}
macro_rules! real_op {
    ($trait:ident,$method:ident,$op:expr) => {
        impl<'a> $trait<&I<'a>> for &I<'a> {
            type Output = I<'a>;
            fn $method(self, r: &I<'a>) -> I<'a> {
                binary(self, r, $op)
            }
        }
        impl<'a> $trait<I<'a>> for I<'a> {
            type Output = I<'a>;
            fn $method(self, r: I<'a>) -> I<'a> {
                binary(&self, &r, $op)
            }
        }
        impl<'a> $trait<&I<'a>> for I<'a> {
            type Output = I<'a>;
            fn $method(self, r: &I<'a>) -> I<'a> {
                binary(&self, r, $op)
            }
        }
        impl<'a> $trait<I<'a>> for &I<'a> {
            type Output = I<'a>;
            fn $method(self, r: I<'a>) -> I<'a> {
                binary(self, &r, $op)
            }
        }
        impl<'a> $trait<i64> for I<'a> {
            type Output = I<'a>;
            fn $method(self, r: i64) -> I<'a> {
                binary(&self, &self.a.i(r), $op)
            }
        }
        impl<'a> $trait<i64> for &I<'a> {
            type Output = I<'a>;
            fn $method(self, r: i64) -> I<'a> {
                binary(self, &self.a.i(r), $op)
            }
        }
    };
}
real_op!(Add, add, '+');
real_op!(Sub, sub, '-');
real_op!(Mul, mul, '*');
real_op!(Div, div, '/');
impl<'a> Neg for &I<'a> {
    type Output = I<'a>;
    fn neg(self) -> I<'a> {
        match self.b() {
            Ok(b) => self.a.bounds(-b.hi.clone(), -b.lo.clone()),
            Err(e) => I {
                a: self.a,
                value: Err(e),
            },
        }
    }
}
impl<'a> Neg for I<'a> {
    type Output = I<'a>;
    fn neg(self) -> I<'a> {
        -&self
    }
}
#[derive(Clone)]
struct C<'a> {
    r: I<'a>,
    i: I<'a>,
}
impl<'a> C<'a> {
    fn real(r: I<'a>) -> Self {
        let i = r.a.i(0);
        Self { r, i }
    }
    fn sqrt(&self) -> Self {
        let modulus = (&self.r.square() + self.i.square()).sqrt();
        let u = ((modulus + &self.r) / 2).sqrt();
        Self {
            r: u.clone(),
            i: &self.i / (u * 2),
        }
    }
    fn exp(&self, pi: &I<'a>) -> Checked<Self> {
        let (sn, cs) = sincos(&self.i, pi)?;
        let e = self.r.exp();
        Ok(Self {
            r: &e * cs,
            i: e * sn,
        })
    }
    fn checked(&self) -> Checked<()> {
        self.r.b()?;
        self.i.b()?;
        Ok(())
    }
}
fn complex<'a>(a: &C<'a>, b: &C<'a>, op: char) -> C<'a> {
    match op {
        '+' => C {
            r: &a.r + &b.r,
            i: &a.i + &b.i,
        },
        '-' => C {
            r: &a.r - &b.r,
            i: &a.i - &b.i,
        },
        '*' => C {
            r: &a.r * &b.r - &a.i * &b.i,
            i: &a.r * &b.i + &a.i * &b.r,
        },
        '/' => {
            let d = b.r.square() + b.i.square();
            C {
                r: (&a.r * &b.r + &a.i * &b.i) / &d,
                i: (&a.i * &b.r - &a.r * &b.i) / d,
            }
        }
        _ => unreachable!(),
    }
}
macro_rules! complex_op {
    ($trait:ident,$method:ident,$op:expr) => {
        impl<'a> $trait<&C<'a>> for &C<'a> {
            type Output = C<'a>;
            fn $method(self, r: &C<'a>) -> C<'a> {
                complex(self, r, $op)
            }
        }
        impl<'a> $trait<C<'a>> for C<'a> {
            type Output = C<'a>;
            fn $method(self, r: C<'a>) -> C<'a> {
                complex(&self, &r, $op)
            }
        }
        impl<'a> $trait<&C<'a>> for C<'a> {
            type Output = C<'a>;
            fn $method(self, r: &C<'a>) -> C<'a> {
                complex(&self, r, $op)
            }
        }
        impl<'a> $trait<C<'a>> for &C<'a> {
            type Output = C<'a>;
            fn $method(self, r: C<'a>) -> C<'a> {
                complex(self, &r, $op)
            }
        }
        impl<'a> $trait<&I<'a>> for &C<'a> {
            type Output = C<'a>;
            fn $method(self, r: &I<'a>) -> C<'a> {
                complex(self, &C::real(r.clone()), $op)
            }
        }
        impl<'a> $trait<&I<'a>> for C<'a> {
            type Output = C<'a>;
            fn $method(self, r: &I<'a>) -> C<'a> {
                complex(&self, &C::real(r.clone()), $op)
            }
        }
        impl<'a> $trait<i64> for &C<'a> {
            type Output = C<'a>;
            fn $method(self, r: i64) -> C<'a> {
                complex(self, &C::real(self.r.a.i(r)), $op)
            }
        }
        impl<'a> $trait<i64> for C<'a> {
            type Output = C<'a>;
            fn $method(self, r: i64) -> C<'a> {
                complex(&self, &C::real(self.r.a.i(r)), $op)
            }
        }
    };
}
complex_op!(Add, add, '+');
complex_op!(Sub, sub, '-');
complex_op!(Mul, mul, '*');
complex_op!(Div, div, '/');
impl<'a> Neg for &C<'a> {
    type Output = C<'a>;
    fn neg(self) -> C<'a> {
        C {
            r: -&self.r,
            i: -&self.i,
        }
    }
}
impl<'a> Neg for C<'a> {
    type Output = C<'a>;
    fn neg(self) -> C<'a> {
        -&self
    }
}
fn pi(a: &Arithmetic) -> I<'_> {
    let atan = |n: i64, terms: usize| {
        let mut sum = a.i(0);
        let mut power = a.frac(1, n);
        let ratio = a.frac(1, n * n);
        for j in 0..terms {
            let t = &power / (2 * j + 1) as i64;
            sum = if j % 2 == 0 { sum + t } else { sum - t };
            power = power * &ratio;
        }
        let remainder = (power / (2 * terms + 1) as i64).abs_upper();
        sum.widen(&remainder)
    };
    match (atan(5, 70), atan(239, 30)) {
        (Ok(x), Ok(y)) => x * 16 - y * 4,
        (Err(e), _) | (_, Err(e)) => I { a, value: Err(e) },
    }
}
fn sincos<'a>(x: &I<'a>, pi: &I<'a>) -> Checked<(I<'a>, I<'a>)> {
    let a = x.a;
    let twopi = pi * 2;
    let xb = x.b()?;
    let pb = twopi.b()?;
    let numerator = &xb.lo + &xb.hi;
    let denominator = &pb.lo + &pb.hi;
    let quotient = floor_div(&(&numerator * 2 + &denominator), &(&denominator * 2));
    if quotient.bits() > 8 {
        return Err(Refusal::SeriesRange);
    }
    let y = x - &(twopi * a.bounds(&quotient << BITS, &quotient << BITS));
    if y.abs_upper().b()?.hi > a.i(4).b()?.hi {
        return Err(Refusal::SeriesRange);
    }
    let yy = y.square();
    let mut st = y.clone();
    let mut ct = a.i(1);
    let mut sn = st.clone();
    let mut cs = ct.clone();
    for k in 1..SERIES_TERMS {
        st = -st * &yy / ((2 * k * (2 * k + 1)) as i64);
        ct = -ct * &yy / ((2 * k * (2 * k - 1)) as i64);
        sn = sn + &st;
        cs = cs + &ct;
    }
    let mut remainder = a.i(1);
    let mut rc = a.i(0);
    for k in 1..=2 * SERIES_TERMS {
        remainder = remainder * y.abs_upper() / (k as i64);
        if k == 2 * SERIES_TERMS - 1 {
            rc = remainder.clone();
        }
    }
    let mut c = a.counts.get();
    c.trigonometric_terms += 2 * SERIES_TERMS as u64;
    a.counts.set(c);
    Ok((
        sn.widen(&remainder.abs_upper())?,
        cs.widen(&rc.abs_upper())?,
    ))
}

fn legendre<'a>(n: usize, x: &I<'a>) -> (I<'a>, I<'a>) {
    let mut p0 = x.a.i(1);
    let mut p1 = x.clone();
    for k in 2..=n {
        let next = (x * &p1 * (2 * k - 1) as i64 - &p0 * (k - 1) as i64) / (k as i64);
        p0 = p1;
        p1 = next;
    }
    let derivative = (&p0 - x * &p1) * (n as i64) / (x.a.i(1) - x.square());
    (p1, derivative)
}
fn gauss(a: &Arithmetic) -> Checked<Vec<(I<'_>, I<'_>)>> {
    // Guesses have no authority. Every resulting bracket, derivative and weight
    // is checked, and sixteen disjoint roots exhaust this degree16 polynomial.
    const GUESSES: [i64; 8] = [
        95_012_509_837_637,
        281_603_550_779_259,
        458_016_777_657_227,
        617_876_244_402_644,
        755_404_408_355_003,
        865_631_202_387_832,
        944_575_023_073_233,
        989_400_934_991_650,
    ];
    let mut result = Vec::with_capacity(16);
    for seed in GUESSES {
        let mut lo = a.frac(seed - 10, 1_000_000_000_000_000).lower();
        let mut hi = a.frac(seed + 10, 1_000_000_000_000_000).upper();
        let sign = |x: &I<'_>| -> Checked<i8> {
            let (p, _) = legendre(16, x);
            let b = p.b()?;
            if b.lo > BigInt::from(0) {
                Ok(1)
            } else if b.hi < BigInt::from(0) {
                Ok(-1)
            } else {
                Err(Refusal::RootIsolation)
            }
        };
        let left_sign = sign(&lo)?;
        if left_sign == sign(&hi)? {
            return Err(Refusal::RootIsolation);
        }
        let mut steps = 0;
        while &hi.b()?.hi - &lo.b()?.lo > BigInt::from(1_u8) << (BITS - 150) {
            if steps == MAX_ROOT_STEPS {
                return Err(Refusal::RootIsolation);
            }
            let midpoint: BigInt = (&lo.b()?.lo + &hi.b()?.hi) / 2;
            let mid = a.bounds(midpoint.clone(), midpoint);
            if sign(&mid)? == left_sign {
                lo = mid;
            } else {
                hi = mid;
            }
            steps += 1;
        }
        let root = a.bounds(lo.b()?.lo.clone(), hi.b()?.hi.clone());
        let (_, derivative) = legendre(16, &root);
        if derivative.contains_zero()? {
            return Err(Refusal::RootIsolation);
        }
        let weight = a.i(2) / ((a.i(1) - root.square()) * derivative.square());
        weight.positive()?;
        let mut counts = a.counts.get();
        counts.last_root_mirror_operation = counts.operations;
        a.counts.set(counts);
        let negative = -&root;
        negative.b()?;
        result.push((negative, weight.clone()));
        result.push((root, weight));
        let mut c = a.counts.get();
        c.root_steps += steps as u64;
        c.maximum_root_steps = c.maximum_root_steps.max(steps);
        a.counts.set(c);
    }
    for (root, weight) in &result {
        root.b()?;
        weight.b()?;
    }
    result.sort_by(|x, y| x.0.b().unwrap().lo.cmp(&y.0.b().unwrap().lo));
    for pair in result.windows(2) {
        if pair[0].0.b()?.hi >= pair[1].0.b()?.lo {
            return Err(Refusal::RootIsolation);
        }
    }
    if result.len() != 16
        || result[0].0.b()?.lo <= a.i(-1).b()?.lo
        || result[15].0.b()?.hi >= a.i(1).b()?.hi
    {
        return Err(Refusal::RootIsolation);
    }
    Ok(result)
}
struct RotatedLongitudinalShear<'a> {
    minus_j_realization: I<'a>,
}
struct Inputs<'a> {
    h: I<'a>,
    rho: I<'a>,
    nu: I<'a>,
    q: I<'a>,
    q2: I<'a>,
    k: I<'a>,
    normal: I<'a>,
    rotated: RotatedLongitudinalShear<'a>,
    tanh: I<'a>,
    sech: I<'a>,
}
impl<'a> Inputs<'a> {
    fn frozen(a: &'a Arithmetic) -> Checked<Self> {
        let [h, rho, mu, g, gamma, q] = PARAMETER_WORDS.map(|b| a.word(b));
        for x in [&h, &rho, &mu, &g, &gamma, &q] {
            x.positive()?;
        }
        let q2 = q.square();
        let k = &rho * &g + &gamma * &q2;
        let nu = &mu / &rho;
        let normal = a.word(0.01_f64.to_bits()) + a.word(0.02_f64.to_bits());
        // E=(1,1); -J(b_l)=(-b_s,b_c), not the unrotated shear sum.
        let rotated = RotatedLongitudinalShear {
            minus_j_realization: -a.word((-0.001_f64).to_bits()) + a.word(0.002_f64.to_bits()),
        };
        let exponential = (&q * &h).exp();
        let reciprocal = a.i(1) / &exponential;
        let tanh = (&exponential - &reciprocal) / (&exponential + &reciprocal);
        let sech = a.i(2) / (&exponential + &reciprocal);
        tanh.positive()?;
        sech.positive()?;
        Ok(Self {
            h,
            rho,
            nu,
            q,
            q2,
            k,
            normal,
            rotated,
            tanh,
            sech,
        })
    }
}
struct Sector<'a> {
    r: I<'a>,
    cb: I<'a>,
    ct: I<'a>,
    theta: I<'a>,
}
fn sector<'a>(p: &Inputs<'a>) -> Checked<Sector<'a>> {
    let a = p.h.a;
    let r = a.frac(6273, 1000);
    let kappa = ((a.i(2) - a.i(2).sqrt()) / 4).sqrt();
    let requirements = [
        &p.nu * &p.q2 * 128,
        &p.nu * 9 / (kappa.square() * p.h.square()),
        (&p.k * &p.q / &p.rho * 32).sqrt(),
    ];
    for threshold in requirements {
        if r.b()?.lo < threshold.b()?.hi {
            return Err(Refusal::Admission("sector radius"));
        }
    }
    let alpha = &p.q * (&p.nu * 2 / &r).sqrt();
    let x = kappa * &p.h * (&r / &p.nu).sqrt();
    let epsilon = &p.k * &p.q / (&p.rho * r.square());
    if alpha.b()?.hi > a.frac(1, 8).b()?.hi
        || x.b()?.lo < a.i(3).b()?.lo
        || epsilon.b()?.hi > a.frac(1, 32).b()?.hi
    {
        return Err(Refusal::Admission("sector smallness"));
    }
    let e = (-x).exp();
    let hm = (a.i(1) + e.square()) / (a.i(1) - e.square());
    let sm = &e * 2 / (a.i(1) - e.square());
    let ar = (a.i(1) + alpha.square()) / (a.i(1) - alpha.square());
    let e11 = alpha.square() * 2 / (a.i(1) - alpha.square())
        + alpha.pow(3) * &hm * &p.tanh * 4 / (a.i(1) - alpha.pow(4))
        + &epsilon * &ar * &p.tanh;
    let e12 = &alpha * &sm * 2 / (a.i(1) - alpha.square())
        + alpha.pow(3) * &hm * &p.sech * 4 / (a.i(1) - alpha.pow(4))
        + &epsilon * &ar * &p.sech;
    let e21 = &alpha * &p.sech + alpha.square() * &sm * &p.tanh * 2 / (a.i(1) - alpha.square());
    let e22 =
        &hm - 1 + &alpha * &p.tanh + alpha.square() * &sm * &p.sech * 2 / (a.i(1) - alpha.square());
    let maximum = |x: &I<'a>, y: &I<'a>| -> Checked<I<'a>> {
        let m = std::cmp::max(x.b()?.hi.clone(), y.b()?.hi.clone());
        Ok(a.bounds(m.clone(), m))
    };
    let theta = maximum(&(&e11 + &e12), &(&e21 + &e22))?;
    if theta.b()?.hi >= a.i(1).b()?.lo {
        return Err(Refusal::Admission("whole-sector inverse margin"));
    }
    let dn = maximum(&e11, &e21)?;
    let dl = maximum(
        &(&alpha * &hm * 2 / (a.i(1) - alpha.square()) + &epsilon * &ar),
        &(&sm * &ar),
    )?;
    let cn = r.sqrt() * dn / (a.i(1) - &theta);
    let cl = r.sqrt() * &dl / (a.i(1) - &theta);
    let cb = cn * p.normal.abs_upper() + cl * p.rotated.minus_j_realization.abs_upper();
    let z = (p.normal.abs_upper() + &dl * p.rotated.minus_j_realization.abs_upper())
        / (a.i(1) - &theta);
    let ct = &p.k * &p.q / &p.rho
        * &ar
        * ((&p.tanh + &p.sech) * z + p.rotated.minus_j_realization.abs_upper());
    cb.positive()?;
    ct.positive()?;
    Ok(Sector { r, cb, ct, theta })
}
fn transfer<'a>(p: &Inputs<'a>, s: &C<'a>) -> Checked<(C<'a>, C<'a>, I<'a>)> {
    let a = p.h.a;
    let root_argument = C::real(p.q2.clone()) + s / &p.nu;
    root_argument.r.positive()?;
    let m = root_argument.sqrt();
    let alpha = C::real(p.q.clone()) / &m;
    let e = (-(&m * &p.h)).exp(&pi(a))?;
    let one = C::real(a.i(1));
    let aa = &alpha * &alpha;
    let aaaa = &aa * &aa;
    let hm = (&one + &e * &e) / (&one - &e * &e);
    let sm = &e * 2 / (&one - &e * &e);
    let epsilon = C::real(&p.k * &p.q / &p.rho) / (s * s);
    let ratio = (&one - &aa) / (&one + &aa);
    let m11 = (&one + &aa) / (&one - &aa) - &alpha * &aa * &hm * &p.tanh * 4 / (&one - &aaaa)
        + &epsilon * &ratio * &p.tanh;
    let m12 = &alpha * &sm * 2 / (&one - &aa) - &alpha * &aa * &hm * &p.sech * 4 / (&one - &aaaa)
        + &epsilon * &ratio * &p.sech;
    let m21 = &alpha * &p.sech - &aa * &sm * &p.tanh * 2 / (&one + &aa);
    let m22 = &hm - &alpha * &p.tanh - &aa * &sm * &p.sech * 2 / (&one + &aa);
    let dtop = &alpha * &hm * 2 / (&one + &aa) + &epsilon * &ratio;
    let dbot = &sm * &ratio;
    let rhs1 = C::real(-&p.normal) + dtop * &p.rotated.minus_j_realization;
    let rhs2 = dbot * &p.rotated.minus_j_realization;
    let determinant = &m11 * &m22 - &m12 * &m21;
    let modulus2 = determinant.r.square() + determinant.i.square();
    modulus2.positive()?;
    let pressure = (&rhs1 * &m22 - &m12 * &rhs2) / &determinant;
    let v = (&m11 * &rhs2 - &rhs1 * &m21) / &determinant;
    let eta = -(C::real(p.q.clone()) * &ratio) / (s * s) / &p.rho
        * (&pressure * &p.tanh + &v * &p.sech - C::real(p.rotated.minus_j_realization.clone()));
    pressure.checked()?;
    eta.checked()?;
    Ok((pressure, eta, modulus2.sqrt()))
}
struct PanelBound<'a> {
    error: I<'a>,
    radius: I<'a>,
    ratio: I<'a>,
    majorant: I<'a>,
}
#[derive(Clone, Copy)]
enum ContourChannel {
    Pressure,
    NormalStress,
}
fn panel_error<'a>(
    p: &Inputs<'a>,
    sector: &Sector<'a>,
    center: &I<'a>,
    half: &I<'a>,
    channel: ContourChannel,
) -> Checked<PanelBound<'a>> {
    let a = p.h.a;
    let radius = (a.i(16).square() + center.square()).sqrt().lower() / 2;
    if radius.b()?.lo < sector.r.b()?.hi {
        return Err(Refusal::Admission("panel disk sector radius"));
    }
    let ratio = half / &radius;
    if ratio.b()?.hi > a.frac(1, 4).b()?.lo {
        return Err(Refusal::Admission("panel disk width"));
    }
    let majorant = ((a.i(16) + &radius) / 1024).exp()
        * match channel {
            ContourChannel::NormalStress => sector.ct.clone(),
            ContourChannel::Pressure => sector.cb.clone(),
        }
        / match channel {
            ContourChannel::NormalStress => radius.pow(3),
            ContourChannel::Pressure => &radius * radius.sqrt(),
        };
    let error = half * &majorant * ratio.pow(32) * 4 / (a.i(1) - &ratio);
    error.b()?;
    Ok(PanelBound {
        error,
        radius,
        ratio,
        majorant,
    })
}
struct Output<'a, W> {
    a: &'a Arithmetic,
    inner: W,
}
impl<W: Write> Output<'_, W> {
    fn line(&mut self, s: &str) -> Checked<()> {
        let mut c = self.a.counts.get();
        if c.bytes + s.len() + 1 > MAX_BYTES {
            return Err(Refusal::Resource("stream bytes"));
        }
        let mut remaining = s.as_bytes();
        while !remaining.is_empty() {
            let n = self.inner.write(remaining).map_err(|_| Refusal::Output)?;
            if n == 0 {
                return Err(Refusal::Output);
            }
            remaining = &remaining[n..];
            c.bytes += n;
            self.a.counts.set(c);
        }
        self.inner.write_all(b"\n").map_err(|_| Refusal::Output)?;
        c.bytes += 1;
        self.a.counts.set(c);
        Ok(())
    }
}
// These premises are not earned by completing finite arithmetic. In particular,
// no Lean theorem currently identifies the coupled solution with this contour.
const ANALYTIC_CONTRACT: &str = "ASSUMED_NOT_FORMALIZED: exact finite-depth coupled pencil equivalence; positive-delay solution and same Bromwich representative; whole-sector Neumann and Cauchy bounds; exact Gauss root/weight rule; complete two-sided tail; exact source/phase/units correspondence";
#[derive(Debug)]
pub(crate) struct FiniteCompletion {
    pub counts: Counts,
    pub candidates: usize,
    pub analytic_contract: &'static str,
}

pub(crate) fn run(w: impl Write, binding: ParameterLoadBinding) -> Checked<FiniteCompletion> {
    let a = Arithmetic::new();
    let mut out = Output { a: &a, inner: w };
    check_observation(binding.observation)?;
    out.line(&format!("finite_pressure format=1 snapshot_source_contents_commit={SNAPSHOT_HEAD} raw_run_base=87af34f337c87b50781651293e854cd2acb7bfa2 raw_sha256={RAW_SHA256} q192=true no_time_replay=true"))?;
    out.line(ANALYTIC_CONTRACT)?;
    out.line(&format!("checked_observation={:?} stored_carrier=SourcePlusIntegratedActualRates actual_readout=SeparateBinary64Word",binding.observation))?;
    out.line("point t=1/1024 cell=63 theta=1 side=Left r=1 turns=[1/8,0] phase_exact=[1,1] assumed_initial_rest_velocity_and_height=true assumed_bulk_force=0 assumed_kinematic_source=0 original_cells=32 active_cells=0..15 cut=1/2; only startup jump precedes observation; pressure=dynamic_nonzero_mode_Pa Tzz=upward_reference_plane_Pa")?;
    let p = Inputs::frozen(&a)?;
    let sec = sector(&p)?;
    let pi = pi(&a);
    let roots = gauss(&a)?;
    out.line(&format!("inputs parameter_words={PARAMETER_WORDS:?} q2_exact={} nu_exact={} K_exact={} normal_realized={} rotated_minus_J_longitudinal_shear_realized={} theta_sector_upper={} sector_R={} pressure_Cb={} normal_CT={}",p.q2.text()?,p.nu.text()?,p.k.text()?,p.normal.text()?,p.rotated.minus_j_realization.text()?,sec.theta.text()?,sec.r.text()?,sec.cb.text()?,sec.ct.text()?))?;
    for (j, (root, weight)) in roots.iter().enumerate() {
        out.line(&format!(
            "gauss root={j} bracket={} positive_weight={}",
            root.text()?,
            weight.text()?
        ))?;
    }
    let mut left = a.i(0);
    let end = a.i(20000);
    let mut panels = 0;
    let mut totalp = a.i(0);
    let mut totalt = a.i(0);
    let mut qp = a.i(0);
    let mut qt = a.i(0);
    while left.b()?.lo < end.b()?.lo {
        if panels == 36 {
            return Err(Refusal::Resource("panel count"));
        }
        let step = if left.b()?.lo > a.i(16).b()?.lo {
            &left / 4
        } else {
            a.i(4)
        };
        let proposed = &left + step;
        let right = if proposed.b()?.hi > end.b()?.lo {
            end.clone()
        } else {
            proposed
        };
        let center = (&left + &right) / 2;
        let half = (&right - &left) / 2;
        let ep = panel_error(&p, &sec, &center, &half, ContourChannel::Pressure)?;
        let et = panel_error(&p, &sec, &center, &half, ContourChannel::NormalStress)?;
        let mut sp = a.i(0);
        let mut st = a.i(0);
        for (node, (root, weight)) in roots.iter().enumerate() {
            if a.counts.get().node_solves >= 576 {
                return Err(Refusal::Resource("node solves"));
            }
            let omega = &center + &half * root;
            let s = C {
                r: a.i(16),
                i: omega.clone(),
            };
            let (pressure, eta, det) = transfer(&p, &s)?;
            let exponential = (&s / 1024).exp(&pi)?;
            let fp = &exponential * (&pressure + &p.normal) / &s;
            let ft = &exponential * (-eta * &p.k) / &s;
            sp = sp + weight * &fp.r;
            st = st + weight * &ft.r;
            let mut counts = a.counts.get();
            counts.node_solves += 1;
            a.counts.set(counts);
            out.line(&format!("node panel={panels} index={node} omega={} determinant_modulus={} pressure_integrand_real={} traction_integrand_real={}",omega.text()?,det.text()?,fp.r.text()?,ft.r.text()?))?;
        }
        totalp = totalp + &half * sp;
        totalt = totalt + &half * st;
        qp = qp + &ep.error;
        qt = qt + &et.error;
        out.line(&format!("panel index={panels} left={} right={} disk_radius={} halfwidth_over_radius={} pressure_disk_majorant={} traction_disk_majorant={} analytic_pressure_error={} analytic_traction_error={}",left.text()?,right.text()?,ep.radius.text()?,ep.ratio.text()?,ep.majorant.text()?,et.majorant.text()?,ep.error.text()?,et.error.text()?))?;
        left = right;
        panels += 1;
    }
    if panels != 36 || a.counts.get().node_solves != 576 {
        return Err(Refusal::Resource("incomplete contour coverage"));
    }
    let finitep = -&p.normal + totalp / &pi;
    let finitet = &p.normal + totalt / &pi;
    qp = qp / &pi;
    qt = qt / &pi;
    let omega = a.i(20000);
    if omega.b()?.lo < (&sec.r * 2).b()?.hi {
        return Err(Refusal::Admission("tail cutoff"));
    }
    let prefactor = a.frac(16, 1024).exp();
    let tail_abs = &prefactor * &sec.cb * 2 / (&pi * omega.sqrt());
    let tail_ibp = &prefactor * &sec.cb * (a.i(1) + a.i(2).sqrt() * 8 / 3) * 1024
        / (&pi * &omega * omega.sqrt());
    let tailp = if tail_abs.b()?.hi < tail_ibp.b()?.hi {
        tail_abs.clone()
    } else {
        tail_ibp.clone()
    }
    .upper();
    let tailt = &prefactor * &sec.ct / (&pi * omega.square() * 2);
    let reference = [
        finitep.widen(&(&qp + &tailp).upper())?,
        finitet.widen(&(&qt + &tailt).upper())?,
    ];
    out.line(&format!("finite_contour pressure={} normal={} arithmetic_width_pressure={} arithmetic_width_normal={} quadrature_pressure={} quadrature_normal={} tail_absolute_pressure={} tail_ibp_pressure={} tail_normal={} conditional_reference_pressure={} conditional_reference_normal={}",finitep.text()?,finitet.text()?,(&finitep.upper()-finitep.lower()).text()?,(&finitet.upper()-finitet.lower()).text()?,qp.text()?,qt.text()?,tail_abs.text()?,tail_ibp.text()?,tailt.text()?,reference[0].text()?,reference[1].text()?))?;
    // This cap is an arithmetic diagnostic; it changes no physical tolerance.
    for finite in [&finitep, &finitet] {
        if finite.width()? > a.frac(1, 1_000_000_000).b()?.lo {
            return Err(Refusal::Resource("finite arithmetic width above 1e-9 Pa"));
        }
    }
    for (index, snapshot) in SNAPSHOTS.iter().enumerate() {
        let candidate = stored_candidate(&a, snapshot)?;
        let q = f64::from_bits(PARAMETER_WORDS[5]);
        let square = q * q;
        let restoring = f64::from_bits(PARAMETER_WORDS[1]) * f64::from_bits(PARAMETER_WORDS[3])
            + f64::from_bits(PARAMETER_WORDS[4]) * square;
        out.line(&format!("candidate_inputs index={index} source_derived_rounded_square_word={} source_derived_rounded_restoring_word={} dt_word={} reconstruction_phase=ExactNormalizedCosSinAtTurns no_stored_carry_substitution=true",square.to_bits(),restoring.to_bits(),snapshot.observation.duration_word))?;
        for channel in 0..2 {
            let observed = a.word(snapshot.readout.words()[channel]);
            let rounding = &observed - &candidate[channel];
            let discrepancy = &candidate[channel] - &reference[channel];
            let distance = absolute_range(&discrepancy)?;
            let allowance = a.word(REFERENCE_LIMIT_WORDS[channel]);
            let decision = if distance.b()?.lo > allowance.b()?.hi {
                "OutsideAllowance"
            } else if distance.b()?.hi <= allowance.b()?.lo {
                "WithinAllowance"
            } else {
                "OverlappingAllowance"
            };
            out.line(&format!("stored_candidate index={index} degree={} formulation={} channel={} reconstruction={} actual_f64_readout_word={} actual_f64_readout={} readout_minus_reconstruction={} conditional_absolute_discrepancy={} unchanged_allowance={} conditional_decision={decision} propagation_allowance=not_applicable_to_stored_reconstruction",snapshot.degree,snapshot.formulation,["P","Tzz"][channel],candidate[channel].text()?,snapshot.readout.words()[channel],observed.text()?,rounding.text()?,distance.text()?,allowance.text()?))?;
        }
    }
    out.inner.flush().map_err(|_| Refusal::Output)?;
    let counts = a.counts.get();
    out.line(&format!("finite_completion counts_before_completion_record={counts:?} analytic_transfer_status=AssumedNotFormalized stored_candidates=4 no_continuum_or_profile_qualification=true"))?;
    out.inner.flush().map_err(|_| Refusal::Output)?;
    Ok(FiniteCompletion {
        counts: a.counts.get(),
        candidates: 4,
        analytic_contract: ANALYTIC_CONTRACT,
    })
}
fn absolute_range<'a>(x: &I<'a>) -> Checked<I<'a>> {
    let b = x.b()?;
    let upper = std::cmp::max(-b.lo.clone(), b.hi.clone());
    let lower = if x.contains_zero()? {
        BigInt::from(0)
    } else {
        std::cmp::min(
            if b.lo.sign() == Sign::Minus {
                -b.lo.clone()
            } else {
                b.lo.clone()
            },
            if b.hi.sign() == Sign::Minus {
                -b.hi.clone()
            } else {
                b.hi.clone()
            },
        )
    };
    Ok(x.a.bounds(lower, upper))
}

const SNAPSHOT_HEAD: &str = "94a23a58443d1cbed9f7d32b4ce7f8056fb55c70";
const RAW_SHA256: &str = "4af01d026bde3a523d1713772df1383c2ef57b1b901ef59b37cf222c916beef1";
const PARAMETER_WORDS: [u64; 6] = [
    4607182418800017408,
    4607182418800017408,
    4591870180066957722,
    4607182418800017408,
    4596373779694328218,
    4604480259023595110,
];
// Freeze original measured SI limits, not a rounded decimal reinterpretation.
const REFERENCE_LIMIT_WORDS: [u64; 2] = [
    6.169219048378782e-5_f64.to_bits(),
    6.383583965470133e-5_f64.to_bits(),
];
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ReceiptSide {
    Left,
    Right,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum PhaseOrder {
    NormalizedCosSin,
    NormalizedSinCos,
}
#[derive(Clone, Copy, Debug)]
struct Observation {
    parameter_words: [u64; 6],
    original_cells: usize,
    active_cells: usize,
    full_horizon_steps: usize,
    cell: usize,
    start_word: u64,
    duration_word: u64,
    time_word: u64,
    theta_word: u64,
    depth_word: u64,
    turn_words: [u64; 2],
    side: ReceiptSide,
    phases: PhaseOrder,
}
static OBSERVATION: Observation = Observation {
    parameter_words: PARAMETER_WORDS,
    original_cells: 32,
    active_cells: 16,
    full_horizon_steps: 65_536,
    cell: 63,
    start_word: (63.0_f64 / 65_536.0).to_bits(),
    duration_word: (1.0_f64 / 65_536.0).to_bits(),
    time_word: (1.0_f64 / 1024.0).to_bits(),
    theta_word: 1.0_f64.to_bits(),
    depth_word: 1.0_f64.to_bits(),
    turn_words: [0.125_f64.to_bits(), 0],
    side: ReceiptSide::Left,
    phases: PhaseOrder::NormalizedCosSin,
};
fn check_observation(o: &Observation) -> Checked<()> {
    if o.parameter_words != PARAMETER_WORDS
        || o.original_cells != 32
        || o.active_cells != 16
        || o.full_horizon_steps != 65_536
        || o.cell != 63
        || o.side != ReceiptSide::Left
        || o.phases != PhaseOrder::NormalizedCosSin
        || o.theta_word != 1.0_f64.to_bits()
        || o.depth_word != 1.0_f64.to_bits()
        || o.turn_words != [0.125_f64.to_bits(), 0]
    {
        return Err(Refusal::Admission("original point/phase/input binding"));
    }
    let time = decode_word(o.time_word)?;
    let start = decode_word(o.start_word)?;
    let dt = decode_word(o.duration_word)?;
    if time != BigRational::new(1.into(), 1024.into())
        || dt != BigRational::new(1.into(), 65_536.into())
        || start != &dt * BigInt::from(o.cell)
        || start + dt != time
    {
        return Err(Refusal::Admission("receipt time and side"));
    }
    Ok(())
}
/// Checks parameter/load words and the fixed observation. Initial rest and zero
/// bulk/kinematic sources remain premises, not dynamic checks by this token.
pub(crate) struct ParameterLoadBinding {
    observation: &'static Observation,
}
pub(crate) fn bind_parameter_load_words(
    parameters: super::Parameters,
    cells: [[super::Traction; 3]; 32],
) -> Checked<ParameterLoadBinding> {
    check_observation(&OBSERVATION)?;
    if parameters.values().map(f64::to_bits) != OBSERVATION.parameter_words {
        return Err(Refusal::Admission("source parameter words"));
    }
    for (cell, loads) in cells.iter().enumerate() {
        let mut expected = [super::Traction::ZERO; 3];
        if cell < 16 {
            expected[0] = super::Traction {
                normal: [0.01, 0.02],
                shear: [[0.002, -0.001], [0.0, 0.0]],
            };
            expected[2] = super::Traction {
                normal: [0.0, 0.0],
                shear: [[-0.002, 0.0], [0.001, 0.0]],
            };
        }
        for (load, expected) in loads.iter().zip(expected) {
            if load.normal.map(f64::to_bits) != expected.normal.map(f64::to_bits)
                || load.shear.map(|s| s.map(f64::to_bits))
                    != expected.shear.map(|s| s.map(f64::to_bits))
            {
                return Err(Refusal::Admission("original constant-cell load words"));
            }
        }
    }
    Ok(ParameterLoadBinding {
        observation: &OBSERVATION,
    })
}
#[derive(Clone, Copy)]
struct StoredReadout {
    pressure_word: u64,
    normal_word: u64,
}
impl StoredReadout {
    fn words(&self) -> [u64; 2] {
        [self.pressure_word, self.normal_word]
    }
}
struct Snapshot<'a> {
    degree: usize,
    formulation: &'static str,
    words: &'a [u64],
    readout: StoredReadout,
    observation: &'a Observation,
}
fn stored_candidate<'a>(a: &'a Arithmetic, s: &Snapshot) -> Checked<[I<'a>; 2]> {
    check_observation(s.observation)?;
    for word in s.words {
        a.word(*word).b()?;
    }
    let n = s.degree;
    let size = 2 * n + 1;
    if ![20, 22].contains(&n) || s.words.len() != 18 * size {
        return Err(Refusal::Admission("snapshot shape"));
    }
    let h = a.word(PARAMETER_WORDS[0]);
    let rho = a.word(PARAMETER_WORDS[1]);
    let mu = a.word(PARAMETER_WORDS[2]);
    let mut pressure = a.i(0);
    let mut normal = a.i(0);
    for mode in 0..3 {
        let base = mode * 6 * size;
        // Preserve the candidate's rounded binary64 square, unlike exact q² in
        // the contour reference. The source constructor fixes this operation.
        let wave = super::WAVES[mode].map(|j| f64::from(j) * f64::from_bits(PARAMETER_WORDS[5]));
        let square = a.word((wave[0] * wave[0] + wave[1] * wave[1]).to_bits());
        square.positive()?;
        for phase in 0..2 {
            let coefficient = |i: usize| {
                a.word(s.words[base + phase * size + i])
                    + (a.word(s.words[base + 2 * size + phase * size + i]) * 3
                        + a.word(s.words[base + 4 * size + phase * size + i]))
                        / 262_144
            };
            let rate = |i: usize| a.word(s.words[base + 4 * size + phase * size + i]);
            if mode != 0 {
                for i in 0..n {
                    for offset in [
                        phase * size,
                        2 * size + phase * size,
                        4 * size + phase * size,
                    ] {
                        if decode_word(s.words[base + offset + i])?
                            != BigRational::from_integer(BigInt::from(0))
                        {
                            return Err(Refusal::Admission(
                                "pressure-free stored mode has poloidal data",
                            ));
                        }
                    }
                }
                continue;
            }
            let coefficients: Vec<_> = (0..n).map(coefficient).collect();
            let rates: Vec<_> = (0..n).map(rate).collect();
            let [p, tzz] = endpoint_output(&h, &rho, &mu, &square, &coefficients, &rates)?;
            normal = normal + tzz;
            pressure = pressure + p;
        }
    }
    pressure.b()?;
    normal.b()?;
    Ok([pressure, normal])
}
fn endpoint_output<'a>(
    h: &I<'a>,
    rho: &I<'a>,
    mu: &I<'a>,
    square: &I<'a>,
    coefficients: &[I<'a>],
    rates: &[I<'a>],
) -> Checked<[I<'a>; 2]> {
    if coefficients.len() < 2 || rates.len() != coefficients.len() {
        return Err(Refusal::Admission("endpoint coefficient/rate shape"));
    }
    let wr = &coefficients[0] * 2 + &coefficients[1];
    let mut wrrr = &coefficients[1] * 6;
    for (i, c) in coefficients.iter().enumerate().skip(2) {
        wrrr = wrrr + c * (i * (i + 1)) as i64;
    }
    let wrt = &rates[0] * 2 + &rates[1];
    let p = mu / h * (wrrr / (square * h.square()) - &wr) - rho / (square * h) * wrt;
    let tzz = mu / h * wr * 2 - &p;
    p.b()?;
    tzz.b()?;
    Ok([p, tzz])
}
// Immutable final-cell words extracted from original-mass01.log.
// Log SHA256 4af01d026bde3a523d1713772df1383c2ef57b1b901ef59b37cf222c916beef1.
// Source HEAD 94a23a58443d1cbed9f7d32b4ce7f8056fb55c70; receipt cell63, theta1, left side.
const SNAPSHOTS: [Snapshot<'static>; 4] = [
    Snapshot {
        degree: 20,
        formulation: "InvertedState",
        words: &[
            // mode0 source:
            0x3ed3c5ad03c407cb,
            0x3f1308c8248ee7ec,
            0x3f3938814c677b93,
            0x3f3e535263371884,
            0x3f440ec2c905920b,
            0x3f4438f1be36374e,
            0x3f47bf6c5371d693,
            0x3f4595ee906ffc90,
            0x3f47712595cdc822,
            0x3f4385ee0e09a51d,
            0x3f43e4d991537341,
            0x3f3e32cf15f1975d,
            0x3f3d0b3d185ac85b,
            0x3f338cd355aa3054,
            0x3f31d7bf4a81b566,
            0x3f23cedfd1a32d1f,
            0x3f2188a46417cb34,
            0x3f09b6213b21d4ac,
            0x3f086e8db48ffdbf,
            0x3ec69eb419e5de4f,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x3e237b13ebbced46,
            0x3ee3c5ad03c407cb,
            0x3f2308c8248ee7ec,
            0x3f4938814c677b93,
            0x3f4e535263371884,
            0x3f540ec2c905920b,
            0x3f5438f1be36374e,
            0x3f57bf6c5371d693,
            0x3f5595ee906ffc90,
            0x3f57712595cdc822,
            0x3f5385ee0e09a51d,
            0x3f53e4d991537341,
            0x3f4e32cf15f1975d,
            0x3f4d0b3d185ac85b,
            0x3f438cd355aa3054,
            0x3f41d7bf4a81b566,
            0x3f33cedfd1a32d1f,
            0x3f3188a46417cb34,
            0x3f19b6213b21d4ac,
            0x3f186e8db48ffdbf,
            0x3ed69eb419e5de4f,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x3e337b13ebbced46,
            // mode0 rates:
            0x3f7405bdb25d837a,
            0x3fa15744fc8f74d8,
            0x3fc885909486d478,
            0x3fc88ddc07e9fe30,
            0x3fd0d30ce2c6adb8,
            0x3fc96a540f6ce6e0,
            0x3fcd4dec00fa0a10,
            0x3fbdc88353db5ae0,
            0x3fbac40aa32eb640,
            0xbf97ca82cda08200,
            0xbfaf74f1a0dc4f80,
            0xbfc585e8c7514ea0,
            0xbfcaa7df7c94dda0,
            0xbfd135afd3a0edb0,
            0xbfd25f94210c9110,
            0xbfd3056a9558a7b0,
            0xbfd19f42342d19e0,
            0xbfd01a9c0bf46d10,
            0xbfc66c1aa0ad95a0,
            0xbfc2f06f2ec45140,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x3ed3e05f6eb388f8,
            0x3f8405bdb25d837a,
            0x3fb15744fc8f74d8,
            0x3fd885909486d478,
            0x3fd88ddc07e9fe30,
            0x3fe0d30ce2c6adb8,
            0x3fd96a540f6ce6e0,
            0x3fdd4dec00fa0a10,
            0x3fcdc88353db5ae0,
            0x3fcac40aa32eb640,
            0xbfa7ca82cda08200,
            0xbfbf74f1a0dc4f80,
            0xbfd585e8c7514ea0,
            0xbfdaa7df7c94dda0,
            0xbfe135afd3a0edb0,
            0xbfe25f94210c9110,
            0xbfe3056a9558a7b0,
            0xbfe19f42342d19e0,
            0xbfe01a9c0bf46d10,
            0xbfd66c1aa0ad95a0,
            0xbfd2f06f2ec45140,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x3ee3e05f6eb388f8,
            0x3f740573ad500da1,
            0x3fa142ffe717d940,
            0x3fc86bf5f07578f0,
            0x3fc86b89bf29d528,
            0x3fd0bc64d374ae40,
            0x3fc93a2d0626dbe0,
            0x3fcd1339abdcaf20,
            0x3fbd663f61d80640,
            0x3fba521ff54d1fc0,
            0xbf98b988d3a94800,
            0xbfaffc696128d080,
            0xbfc57b3847097d60,
            0xbfcaa05a307f20c0,
            0xbfd1163b1dac2e70,
            0xbfd24582b34473b0,
            0xbfd2cfd25391d190,
            0xbfd178c2eacd5120,
            0xbfcfbcce3f644520,
            0xbfc62ec0f1060730,
            0xbfc29b13b72983b0,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x3ed415c3b0887064,
            0x3f840573ad500da1,
            0x3fb142ffe717d940,
            0x3fd86bf5f07578f0,
            0x3fd86b89bf29d528,
            0x3fe0bc64d374ae40,
            0x3fd93a2d0626dbe0,
            0x3fdd1339abdcaf20,
            0x3fcd663f61d80640,
            0x3fca521ff54d1fc0,
            0xbfa8b988d3a94800,
            0xbfbffc696128d080,
            0xbfd57b3847097d60,
            0xbfdaa05a307f20c0,
            0xbfe1163b1dac2e70,
            0xbfe24582b34473b0,
            0xbfe2cfd25391d190,
            0xbfe178c2eacd5120,
            0xbfdfbcce3f644520,
            0xbfd62ec0f1060730,
            0xbfd29b13b72983b0,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x3ee415c3b0887064,
            // mode1 source:
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            // mode1 rates:
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            // mode2 source:
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x3f24b1102cd91844,
            0x3f3e7f2493ba8619,
            0x3f48897713b97333,
            0x3f50480dc5dddc2f,
            0x3f537f5949e24740,
            0x3f55bf1a2ce16aa5,
            0x3f570bfcf3e72560,
            0x3f5744b9a516e115,
            0x3f56b0f43862194b,
            0x3f5520623ce85d8b,
            0x3f532dbc2baf11e1,
            0x3f507195151738c9,
            0x3f4bd0c718c6d903,
            0x3f45896b87be5fd9,
            0x3f40e50507abaece,
            0x3f365cce4dc6726c,
            0x3f3041340ddeff3d,
            0x3f1f3fc62b2f79f2,
            0x3f15cc44b396413a,
            0x3eed835b3628fdf3,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            // mode2 rates:
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x3fb4450ff141fa80,
            0x3fcd4eeda10174d0,
            0x3fd6a78949aff448,
            0x3fdc3730fdc6d490,
            0x3fdeb880392a9650,
            0x3fddf479cc7be2b0,
            0x3fd9e91d69369a70,
            0x3fd32712970a9570,
            0x3fc44e3cdfd8b980,
            0x3f53ebd15323c000,
            0xbfc4dfc8298b0f40,
            0xbfd4204002111440,
            0xbfdc532da7050720,
            0xbfe149557aeca210,
            0xbfe2c56fc8b9e660,
            0xbfe39ba081633b20,
            0xbfe1b617a29c99a8,
            0xbfe0d579364f2fb0,
            0xbfd65a2d3fd885b0,
            0xbfd3f60d92943db0,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x3fb430613655d608,
            0x3fcd2fed8a6e3b68,
            0x3fd68db4f9021138,
            0x3fdc13b1af228b10,
            0x3fde8b9736f1eb20,
            0x3fddc17d62e14340,
            0x3fd9b065b0aa7d70,
            0x3fd2f10d529985a0,
            0x3fc3e4ab620891c0,
            0xbf506b807e1d8000,
            0xbfc516ee6b5e6380,
            0xbfd41c4528f25440,
            0xbfdc441287384f00,
            0xbfe12c8e3baccb40,
            0xbfe2a7956d6d20a0,
            0xbfe3678218c3d5b0,
            0xbfe18c82b77e65b0,
            0xbfe099977cdea810,
            0xbfd6193ba3c2f820,
            0xbfd3a04446e1c470,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
        ],
        readout: StoredReadout {
            pressure_word: 0x3fbc8e4afa8aa612,
            normal_word: 0xbfbc8b0a74fd8a51,
        },
        observation: &OBSERVATION,
    },
    Snapshot {
        degree: 20,
        formulation: "OriginalRate",
        words: &[
            // mode0 source:
            0x3ed3c5ad03c407b6,
            0x3f1308c8248ee77b,
            0x3f3938814c677b64,
            0x3f3e535263371931,
            0x3f440ec2c9059213,
            0x3f4438f1be3636db,
            0x3f47bf6c5371d6c3,
            0x3f4595ee906ffca0,
            0x3f47712595cdc7cd,
            0x3f4385ee0e09a4e4,
            0x3f43e4d99153731c,
            0x3f3e32cf15f19790,
            0x3f3d0b3d185ac8b8,
            0x3f338cd355aa30eb,
            0x3f31d7bf4a81b58a,
            0x3f23cedfd1a32d65,
            0x3f2188a46417ca9a,
            0x3f09b6213b21d11b,
            0x3f086e8db48ffe27,
            0x3ec69eb419e5d2d6,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x3e237b13ebbced1c,
            0x3ee3c5ad03c407b6,
            0x3f2308c8248ee77b,
            0x3f4938814c677b64,
            0x3f4e535263371931,
            0x3f540ec2c9059213,
            0x3f5438f1be3636db,
            0x3f57bf6c5371d6c3,
            0x3f5595ee906ffca0,
            0x3f57712595cdc7cd,
            0x3f5385ee0e09a4e4,
            0x3f53e4d99153731c,
            0x3f4e32cf15f19790,
            0x3f4d0b3d185ac8b8,
            0x3f438cd355aa30eb,
            0x3f41d7bf4a81b58a,
            0x3f33cedfd1a32d65,
            0x3f3188a46417ca9a,
            0x3f19b6213b21d11b,
            0x3f186e8db48ffe27,
            0x3ed69eb419e5d2d6,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x3e337b13ebbced1c,
            // mode0 rates:
            0x3f7405bdb25d837b,
            0x3fa15744fc8f7515,
            0x3fc885909486d4cb,
            0x3fc88ddc07e9fecf,
            0x3fd0d30ce2c6ae0b,
            0x3fc96a540f6ce7ca,
            0x3fcd4dec00fa0acb,
            0x3fbdc88353db5cd8,
            0x3fbac40aa32eb86d,
            0xbf97ca82cda07909,
            0xbfaf74f1a0dc4b42,
            0xbfc585e8c7514d9e,
            0xbfcaa7df7c94dc9d,
            0xbfd135afd3a0ed39,
            0xbfd25f94210c907a,
            0xbfd3056a9558a716,
            0xbfd19f42342d1957,
            0xbfd01a9c0bf46c77,
            0xbfc66c1aa0ad94f0,
            0xbfc2f06f2ec450be,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x3ed3e05f6eb388e3,
            0x3f8405bdb25d837b,
            0x3fb15744fc8f7515,
            0x3fd885909486d4cb,
            0x3fd88ddc07e9fecf,
            0x3fe0d30ce2c6ae0b,
            0x3fd96a540f6ce7ca,
            0x3fdd4dec00fa0acb,
            0x3fcdc88353db5cd8,
            0x3fcac40aa32eb86d,
            0xbfa7ca82cda07909,
            0xbfbf74f1a0dc4b42,
            0xbfd585e8c7514d9e,
            0xbfdaa7df7c94dc9d,
            0xbfe135afd3a0ed39,
            0xbfe25f94210c907a,
            0xbfe3056a9558a716,
            0xbfe19f42342d1957,
            0xbfe01a9c0bf46c77,
            0xbfd66c1aa0ad94f0,
            0xbfd2f06f2ec450be,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x3ee3e05f6eb388e3,
            0x3f740573ad500d9c,
            0x3fa142ffe717d81a,
            0x3fc86bf5f0757787,
            0x3fc86b89bf29d354,
            0x3fd0bc64d374ad15,
            0x3fc93a2d0626d93d,
            0x3fcd1339abdcabc6,
            0x3fbd663f61d7ff03,
            0x3fba521ff54d17e9,
            0xbf98b988d3a96ac7,
            0xbfaffc696128e10b,
            0xbfc57b38470981f6,
            0xbfcaa05a307f2526,
            0xbfd1163b1dac30b6,
            0xbfd24582b3447595,
            0xbfd2cfd25391d3b9,
            0xbfd178c2eacd52a2,
            0xbfcfbcce3f644830,
            0xbfc62ec0f10608f1,
            0xbfc29b13b729858f,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x3ed415c3b088704e,
            0x3f840573ad500d9c,
            0x3fb142ffe717d81a,
            0x3fd86bf5f0757787,
            0x3fd86b89bf29d354,
            0x3fe0bc64d374ad15,
            0x3fd93a2d0626d93d,
            0x3fdd1339abdcabc6,
            0x3fcd663f61d7ff03,
            0x3fca521ff54d17e9,
            0xbfa8b988d3a96ac7,
            0xbfbffc696128e10b,
            0xbfd57b38470981f6,
            0xbfdaa05a307f2526,
            0xbfe1163b1dac30b6,
            0xbfe24582b3447595,
            0xbfe2cfd25391d3b9,
            0xbfe178c2eacd52a2,
            0xbfdfbcce3f644830,
            0xbfd62ec0f10608f1,
            0xbfd29b13b729858f,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x3ee415c3b088704e,
            // mode1 source:
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            // mode1 rates:
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            // mode2 source:
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x3f24b1102cd917ec,
            0x3f3e7f2493ba86fe,
            0x3f48897713b972f9,
            0x3f50480dc5dddbbb,
            0x3f537f5949e24783,
            0x3f55bf1a2ce16ab2,
            0x3f570bfcf3e724ed,
            0x3f5744b9a516e04e,
            0x3f56b0f438621987,
            0x3f5520623ce85db9,
            0x3f532dbc2baf11a2,
            0x3f507195151738db,
            0x3f4bd0c718c6d9af,
            0x3f45896b87be6018,
            0x3f40e50507abadf7,
            0x3f365cce4dc672c7,
            0x3f3041340ddeff63,
            0x3f1f3fc62b2f7ca8,
            0x3f15cc44b396405f,
            0x3eed835b3628f811,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            // mode2 rates:
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x3fb4450ff141fb0f,
            0x3fcd4eeda10175b3,
            0x3fd6a78949aff517,
            0x3fdc3730fdc6d5b5,
            0x3fdeb880392a97a6,
            0x3fddf479cc7be462,
            0x3fd9e91d69369c38,
            0x3fd32712970a9768,
            0x3fc44e3cdfd8be26,
            0x3f53ebd15326115c,
            0xbfc4dfc8298b0a59,
            0xbfd42040021111bf,
            0xbfdc532da70504aa,
            0xbfe149557aeca124,
            0xbfe2c56fc8b9e4f6,
            0xbfe39ba081633a7b,
            0xbfe1b617a29c9896,
            0xbfe0d579364f2f22,
            0xbfd65a2d3fd8845c,
            0xbfd3f60d92943cf7,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x3fb430613655d41a,
            0x3fcd2fed8a6e3882,
            0x3fd68db4f9020ee4,
            0x3fdc13b1af2287e1,
            0x3fde8b9736f1e721,
            0x3fddc17d62e13e55,
            0x3fd9b065b0aa77e5,
            0x3fd2f10d52997f79,
            0x3fc3e4ab6208849f,
            0xbf506b807e251155,
            0xbfc516ee6b5e7253,
            0xbfd41c4528f25c27,
            0xbfdc441287385610,
            0xbfe12c8e3baccf6e,
            0xbfe2a7956d6d23b3,
            0xbfe3678218c3d9bd,
            0xbfe18c82b77e6841,
            0xbfe099977cdeab60,
            0xbfd6193ba3c2fb21,
            0xbfd3a04446e1c822,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
        ],
        readout: StoredReadout {
            pressure_word: 0x3fbc8e4afa8aa95e,
            normal_word: 0xbfbc8b0a74fd8d9e,
        },
        observation: &OBSERVATION,
    },
    Snapshot {
        degree: 22,
        formulation: "InvertedState",
        words: &[
            // mode0 source:
            0x3ed3c5082a218842,
            0x3f12fbb3eaf791b9,
            0x3f3927ad432ff345,
            0x3f3e3d36e8e650ff,
            0x3f43fe94a8d8fc29,
            0x3f442844e0ae07aa,
            0x3f47a4f9b4559a84,
            0x3f457f44581bbbc9,
            0x3f47474f6ae3db32,
            0x3f43666774ee7a11,
            0x3f43a2a42efd27d1,
            0x3f3dd32a0df2155c,
            0x3f3c3b4907096df7,
            0x3f32f08cc6bc4560,
            0x3f309d1eadcb3b8d,
            0x3f21c85d64087051,
            0x3f1c40fd94491c94,
            0x3ef9d3f1b5633491,
            0x3ef219379e291278,
            0xbf007347d78c33b9,
            0xbeecc3baeca39878,
            0xbf0247d20e387846,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x3e237b854f6be15d,
            0x3ee3c5082a218842,
            0x3f22fbb3eaf791b9,
            0x3f4927ad432ff345,
            0x3f4e3d36e8e650ff,
            0x3f53fe94a8d8fc29,
            0x3f542844e0ae07aa,
            0x3f57a4f9b4559a84,
            0x3f557f44581bbbc9,
            0x3f57474f6ae3db32,
            0x3f53666774ee7a11,
            0x3f53a2a42efd27d1,
            0x3f4dd32a0df2155c,
            0x3f4c3b4907096df7,
            0x3f42f08cc6bc4560,
            0x3f409d1eadcb3b8d,
            0x3f31c85d64087051,
            0x3f2c40fd94491c94,
            0x3f09d3f1b5633491,
            0x3f0219379e291278,
            0xbf107347d78c33b9,
            0xbefcc3baeca39878,
            0xbf1247d20e387846,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x3e337b854f6be15d,
            // mode0 rates:
            0x3f7404de378e2afb,
            0x3fa2075b01afe868,
            0x3fc960634963d7e0,
            0x3fc9c430a1a72ee0,
            0x3fd195508de78700,
            0x3fcb568599c06cd0,
            0x3fcf6f79d4860160,
            0x3fc1877884c9a5e0,
            0x3fc005451ecc0fc0,
            0x3f666a37d37c7000,
            0xbfa3c16d6c64b600,
            0xbfc19d29206d7880,
            0xbfc7e1cfd773c7a0,
            0xbfce2eb11e5d3b40,
            0xbfd17e5531a69d20,
            0xbfd1089e4676cd40,
            0xbfd20ffd18f46970,
            0xbfcdc480c7a0aae0,
            0xbfccc908c17b0ae0,
            0xbfc4930f3c09f380,
            0xbfc01c076cd86550,
            0xbfb4681a4b1aa9a0,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x3ed3dfb966d25f33,
            0x3f8404de378e2afb,
            0x3fb2075b01afe868,
            0x3fd960634963d7e0,
            0x3fd9c430a1a72ee0,
            0x3fe195508de78700,
            0x3fdb568599c06cd0,
            0x3fdf6f79d4860160,
            0x3fd1877884c9a5e0,
            0x3fd005451ecc0fc0,
            0x3f766a37d37c7000,
            0xbfb3c16d6c64b600,
            0xbfd19d29206d7880,
            0xbfd7e1cfd773c7a0,
            0xbfde2eb11e5d3b40,
            0xbfe17e5531a69d20,
            0xbfe1089e4676cd40,
            0xbfe20ffd18f46970,
            0xbfddc480c7a0aae0,
            0xbfdcc908c17b0ae0,
            0xbfd4930f3c09f380,
            0xbfd01c076cd86550,
            0xbfc4681a4b1aa9a0,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x3ee3dfb966d25f33,
            0x3f7404a103420378,
            0x3fa1ef3861ed4d10,
            0x3fc94206c6df9eb0,
            0x3fc99afb73149fc0,
            0x3fd17a895bf7cd88,
            0x3fcb1b53810b4c40,
            0x3fcf29d282e8b0e0,
            0x3fc1473a7481eaa0,
            0x3fbf8079a76348c0,
            0x3f54b7d0ba56a000,
            0xbfa472198b5d8b80,
            0xbfc1a5d69e475dc0,
            0xbfc7de2a51db5f60,
            0xbfcdffd2c8eef8e0,
            0xbfd15fabf4a35180,
            0xbfd0d5ced1e3a3d0,
            0xbfd1da6192e59440,
            0xbfcd3d18b8f30860,
            0xbfcc51e2894fbca0,
            0xbfc40eb2621f79c0,
            0xbfbf91bc1f4d47e0,
            0xbfb3bc1852731c00,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x3ed4151b65cb74c5,
            0x3f8404a103420378,
            0x3fb1ef3861ed4d10,
            0x3fd94206c6df9eb0,
            0x3fd99afb73149fc0,
            0x3fe17a895bf7cd88,
            0x3fdb1b53810b4c40,
            0x3fdf29d282e8b0e0,
            0x3fd1473a7481eaa0,
            0x3fcf8079a76348c0,
            0x3f64b7d0ba56a000,
            0xbfb472198b5d8b80,
            0xbfd1a5d69e475dc0,
            0xbfd7de2a51db5f60,
            0xbfddffd2c8eef8e0,
            0xbfe15fabf4a35180,
            0xbfe0d5ced1e3a3d0,
            0xbfe1da6192e59440,
            0xbfdd3d18b8f30860,
            0xbfdc51e2894fbca0,
            0xbfd40eb2621f79c0,
            0xbfcf91bc1f4d47e0,
            0xbfc3bc1852731c00,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x3ee4151b65cb74c5,
            // mode1 source:
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            // mode1 rates:
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            // mode2 source:
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x3f24a3e3aa67a6f6,
            0x3f3e6b85b8d128f7,
            0x3f4878a10c2643f1,
            0x3f503cf44c78deaf,
            0x3f536f3bec7cd169,
            0x3f55ae373c7539cb,
            0x3f56f1c70209ad76,
            0x3f572d780ec4696d,
            0x3f56879dc0082d3a,
            0x3f54ff8db1e1102d,
            0x3f52ec48724e47fc,
            0x3f503f48e903426e,
            0x3f4b025bcc3ccb54,
            0x3f44e4cca21cd96e,
            0x3f3f54d4f4e424f6,
            0x3f343d5808dcd491,
            0x3f299d921a1c58da,
            0x3f11f6522a123c9f,
            0x3ef7612ad15a4687,
            0xbf0d21e2f8179d43,
            0xbf0163e5fecae2d1,
            0xbf11e8f0fcc37cd7,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            // mode2 rates:
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x3fb4f926975a2140,
            0x3fce5d6f0d702060,
            0x3fd787ad72ce3f18,
            0x3fdd74b29a24d790,
            0x3fe0238acb39ac50,
            0x3fdfeb2ed0964660,
            0x3fdc1a4ea99d4020,
            0x3fd5d70fe5456380,
            0x3fc9c1d20d14e200,
            0x3faba19ea7747b00,
            0xbfbd8e3dcef7ce00,
            0xbfd02ca82c30dc60,
            0xbfd961c250f8fd80,
            0xbfde5333db0065e0,
            0xbfe1c6827f3ae960,
            0xbfe1a6c76f0c2a30,
            0xbfe1ff0e3c1c51f0,
            0xbfdf70020bd0f620,
            0xbfdc53c836672c40,
            0xbfd613308cc89860,
            0xbfcf7107df63abc0,
            0xbfc63377c809a820,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x3fb4e07f74004500,
            0x3fce3874bffdaf50,
            0x3fd768f15345c120,
            0x3fdd4a1e3d99f570,
            0x3fe008d235ec9c98,
            0x3fdface30ca31770,
            0x3fdbd62bf7b47b60,
            0x3fd591a840da9b00,
            0x3fc93ec619a901c0,
            0x3fa9eaa8ba84b100,
            0xbfbe294720136080,
            0xbfd03bfe86015f20,
            0xbfd9579843793200,
            0xbfde29387c43ece0,
            0xbfe1a4a026d8c720,
            0xbfe174e5a19081a0,
            0xbfe1c6ce268e4170,
            0xbfdee75ee27b2a00,
            0xbfdbd91ca0d039c0,
            0xbfd58bce758249e0,
            0xbfcec74bddc85c00,
            0xbfc58241e769d700,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
        ],
        readout: StoredReadout {
            pressure_word: 0x3fada39a47e86a04,
            normal_word: 0xbfad9d1cc68318ab,
        },
        observation: &OBSERVATION,
    },
    Snapshot {
        degree: 22,
        formulation: "OriginalRate",
        words: &[
            // mode0 source:
            0x3ed3c5082a218815,
            0x3f12fbb3eaf791a2,
            0x3f3927ad432ff33b,
            0x3f3e3d36e8e6518e,
            0x3f43fe94a8d8fc4d,
            0x3f442844e0ae076a,
            0x3f47a4f9b4559a25,
            0x3f457f44581bbb68,
            0x3f47474f6ae3db01,
            0x3f43666774ee79fb,
            0x3f43a2a42efd27da,
            0x3f3dd32a0df21572,
            0x3f3c3b4907096dc3,
            0x3f32f08cc6bc44d1,
            0x3f309d1eadcb3c4e,
            0x3f21c85d64087151,
            0x3f1c40fd94491d42,
            0x3ef9d3f1b5633634,
            0x3ef219379e2916a2,
            0xbf007347d78c3342,
            0xbeecc3baeca39e46,
            0xbf0247d20e3877aa,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x3e237b854f6be111,
            0x3ee3c5082a218815,
            0x3f22fbb3eaf791a2,
            0x3f4927ad432ff33b,
            0x3f4e3d36e8e6518e,
            0x3f53fe94a8d8fc4d,
            0x3f542844e0ae076a,
            0x3f57a4f9b4559a25,
            0x3f557f44581bbb68,
            0x3f57474f6ae3db01,
            0x3f53666774ee79fb,
            0x3f53a2a42efd27da,
            0x3f4dd32a0df21572,
            0x3f4c3b4907096dc3,
            0x3f42f08cc6bc44d1,
            0x3f409d1eadcb3c4e,
            0x3f31c85d64087151,
            0x3f2c40fd94491d42,
            0x3f09d3f1b5633634,
            0x3f0219379e2916a2,
            0xbf107347d78c3342,
            0xbefcc3baeca39e46,
            0xbf1247d20e3877aa,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x3e337b854f6be111,
            // mode0 rates:
            0x3f7404de378e2af9,
            0x3fa2075b01afe8ca,
            0x3fc960634963d84f,
            0x3fc9c430a1a72f9b,
            0x3fd195508de78756,
            0x3fcb568599c06db3,
            0x3fcf6f79d486025e,
            0x3fc1877884c9a784,
            0x3fc005451ecc1110,
            0x3f666a37d37ce990,
            0xbfa3c16d6c64b11d,
            0xbfc19d29206d7690,
            0xbfc7e1cfd773c698,
            0xbfce2eb11e5d3911,
            0xbfd17e5531a69ce2,
            0xbfd1089e4676cc8a,
            0xbfd20ffd18f4694c,
            0xbfcdc480c7a0a9b9,
            0xbfccc908c17b0a9d,
            0xbfc4930f3c09f296,
            0xbfc01c076cd86519,
            0xbfb4681a4b1aa89e,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x3ed3dfb966d25f0d,
            0x3f8404de378e2af9,
            0x3fb2075b01afe8ca,
            0x3fd960634963d84f,
            0x3fd9c430a1a72f9b,
            0x3fe195508de78756,
            0x3fdb568599c06db3,
            0x3fdf6f79d486025e,
            0x3fd1877884c9a784,
            0x3fd005451ecc1110,
            0x3f766a37d37ce990,
            0xbfb3c16d6c64b11d,
            0xbfd19d29206d7690,
            0xbfd7e1cfd773c698,
            0xbfde2eb11e5d3911,
            0xbfe17e5531a69ce2,
            0xbfe1089e4676cc8a,
            0xbfe20ffd18f4694c,
            0xbfddc480c7a0a9b9,
            0xbfdcc908c17b0a9d,
            0xbfd4930f3c09f296,
            0xbfd01c076cd86519,
            0xbfc4681a4b1aa89e,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x3ee3dfb966d25f0d,
            0x3f7404a103420373,
            0x3fa1ef3861ed4c2a,
            0x3fc94206c6df9d84,
            0x3fc99afb73149e61,
            0x3fd17a895bf7cc7c,
            0x3fcb1b53810b49fe,
            0x3fcf29d282e8ae2a,
            0x3fc1473a7481e7a0,
            0x3fbf8079a76341e1,
            0x3f54b7d0ba54fd62,
            0xbfa472198b5d9cc0,
            0xbfc1a5d69e47614c,
            0xbfc7de2a51db63e8,
            0xbfcdffd2c8eefc84,
            0xbfd15fabf4a353e2,
            0xbfd0d5ced1e3a5a3,
            0xbfd1da6192e5968e,
            0xbfcd3d18b8f30c02,
            0xbfcc51e2894fc010,
            0xbfc40eb2621f7cb9,
            0xbfbf91bc1f4d4b8d,
            0xbfb3bc1852731fc9,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x3ed4151b65cb7498,
            0x3f8404a103420373,
            0x3fb1ef3861ed4c2a,
            0x3fd94206c6df9d84,
            0x3fd99afb73149e61,
            0x3fe17a895bf7cc7c,
            0x3fdb1b53810b49fe,
            0x3fdf29d282e8ae2a,
            0x3fd1473a7481e7a0,
            0x3fcf8079a76341e1,
            0x3f64b7d0ba54fd62,
            0xbfb472198b5d9cc0,
            0xbfd1a5d69e47614c,
            0xbfd7de2a51db63e8,
            0xbfddffd2c8eefc84,
            0xbfe15fabf4a353e2,
            0xbfe0d5ced1e3a5a3,
            0xbfe1da6192e5968e,
            0xbfdd3d18b8f30c02,
            0xbfdc51e2894fc010,
            0xbfd40eb2621f7cb9,
            0xbfcf91bc1f4d4b8d,
            0xbfc3bc1852731fc9,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x3ee4151b65cb7498,
            // mode1 source:
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            // mode1 rates:
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            // mode2 source:
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x3f24a3e3aa67a6ce,
            0x3f3e6b85b8d128fc,
            0x3f4878a10c264434,
            0x3f503cf44c78ddcb,
            0x3f536f3bec7cd1b2,
            0x3f55ae373c753999,
            0x3f56f1c70209ad18,
            0x3f572d780ec46964,
            0x3f56879dc0082cf7,
            0x3f54ff8db1e110b4,
            0x3f52ec48724e47e8,
            0x3f503f48e9034264,
            0x3f4b025bcc3ccabc,
            0x3f44e4cca21cd89d,
            0x3f3f54d4f4e4249d,
            0x3f343d5808dcd4ff,
            0x3f299d921a1c5854,
            0x3f11f6522a123e56,
            0x3ef7612ad15a5766,
            0xbf0d21e2f8179c61,
            0xbf0163e5fecae0e5,
            0xbf11e8f0fcc37cb4,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            // mode2 rates:
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x3fb4f926975a225b,
            0x3fce5d6f0d7021df,
            0x3fd787ad72ce4080,
            0x3fdd74b29a24d984,
            0x3fe0238acb39ad73,
            0x3fdfeb2ed09648f7,
            0x3fdc1a4ea99d4352,
            0x3fd5d70fe54566cf,
            0x3fc9c1d20d14e9fa,
            0x3faba19ea774989d,
            0xbfbd8e3dcef7ba3c,
            0xbfd02ca82c30d815,
            0xbfd961c250f8f83d,
            0xbfde5333db00612b,
            0xbfe1c6827f3ae6d3,
            0xbfe1a6c76f0c2841,
            0xbfe1ff0e3c1c4fbe,
            0xbfdf70020bd0f2ac,
            0xbfdc53c836672917,
            0xbfd613308cc895b5,
            0xbfcf7107df63a841,
            0xbfc63377c809a567,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x3fb4e07f7400425a,
            0x3fce3874bffdab5a,
            0x3fd768f15345bde7,
            0x3fdd4a1e3d99f0d6,
            0x3fe008d235ec99bb,
            0x3fdface30ca31063,
            0x3fdbd62bf7b47396,
            0x3fd591a840da91cd,
            0x3fc93ec619a8ef4f,
            0x3fa9eaa8ba845a53,
            0xbfbe2947201389a4,
            0xbfd03bfe86016a9f,
            0xbfd9579843793c51,
            0xbfde29387c43f8bd,
            0xbfe1a4a026d8cc3c,
            0xbfe174e5a190879a,
            0xbfe1c6ce268e4628,
            0xbfdee75ee27b34c2,
            0xbfdbd91ca0d041bb,
            0xbfd58bce7582527d,
            0xbfcec74bddc86552,
            0xbfc58241e769e0c1,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
        ],
        readout: StoredReadout {
            pressure_word: 0x3fada39a47e87076,
            normal_word: 0xbfad9d1cc6831f1d,
        },
        observation: &OBSERVATION,
    },
];

#[cfg(test)]
mod tests {
    use super::*;
    fn contains(x: &I<'_>, r: BigRational) {
        let b = x.b().unwrap();
        let scale = BigInt::from(1) << BITS;
        assert!(
            BigRational::new(b.lo.clone(), scale.clone()) <= r
                && r <= BigRational::new(b.hi.clone(), scale)
        );
    }
    #[test]
    fn pressure_enclosure_word_subnormal_and_admission_controls() {
        let a = Arithmetic::new();
        assert_eq!(
            decode_word(1).unwrap(),
            BigRational::new(BigInt::from(1), BigInt::from(1) << 1074)
        );
        assert_eq!(a.word(1).positive(), Err(Refusal::UnderresolvedPositive));
        for word in [0.0_f64, -0.0, 0.1, -0.7, f64::MIN_POSITIVE, f64::MAX] {
            let exact = decode_word(word.to_bits()).unwrap();
            contains(&a.word(word.to_bits()), exact);
        }
        assert!(decode_word(f64::INFINITY.to_bits()).is_err());
        assert!(decode_word(f64::NAN.to_bits()).is_err());
        assert_eq!(
            (a.i(1) / a.bounds((-1).into(), BigInt::from(1)))
                .b()
                .unwrap_err(),
            Refusal::DivisionThroughZero
        );
    }
    #[test]
    fn pressure_enclosure_directed_arithmetic_matches_exact_rationals() {
        let a = Arithmetic::new();
        for n in [-17, -1, 0, 1, 29] {
            for d in [3, 11] {
                let x = a.frac(n, d);
                let y = a.frac(-7, 13);
                let xr = BigRational::new(n.into(), d.into());
                let yr = BigRational::new((-7).into(), 13.into());
                contains(&(&x + &y), &xr + &yr);
                contains(&(&x - &y), &xr - &yr);
                contains(&(&x * &y), &xr * &yr);
                contains(&(&x / &y), &xr / &yr);
                contains(&x.square(), &xr * &xr);
            }
        }
        assert_eq!(floor_div(&(-5).into(), &3.into()), BigInt::from(-2));
        assert_eq!(ceil_div(&(-5).into(), &3.into()), BigInt::from(-1));
        let restricted = Arithmetic {
            counts: Cell::new(Counts::default()),
            operation_limit: 1,
            bit_limit: MAX_BITS,
        };
        let _ = restricted.i(1);
        assert_eq!(restricted.i(2).b().unwrap_err(), Refusal::Operations);
        let restricted = Arithmetic {
            counts: Cell::new(Counts::default()),
            operation_limit: 100,
            bit_limit: 200,
        };
        assert_eq!(
            restricted.word(f64::MAX.to_bits()).b().unwrap_err(),
            Refusal::IntegerBits
        );
    }
    #[test]
    fn pressure_enclosure_transcendentals_have_bounded_remainders() {
        let a = Arithmetic::new();
        let pi = pi(&a);
        contains(&a.i(4).sqrt(), BigInt::from(2).into());
        contains(&a.i(0).exp(), BigInt::from(1).into());
        let squared = a.i(2).sqrt().square();
        contains(&squared, BigInt::from(2).into());
        let (sn, cs) = sincos(&(&pi / 4), &pi).unwrap();
        contains(&(a.i(2).sqrt() * &sn), BigInt::from(1).into());
        contains(&(a.i(2).sqrt() * cs), BigInt::from(1).into());
        let (s0, c0) = sincos(&a.i(0), &pi).unwrap();
        contains(&s0, BigInt::from(0).into());
        contains(&c0, BigInt::from(1).into());
        contains(
            &(a.frac(1, 7).exp() * (-a.frac(1, 7)).exp()),
            BigInt::from(1).into(),
        );
        for angle in [5, -5, 20, -20, 319, -319] {
            let (sn, cs) = sincos(&a.i(angle), &pi).unwrap();
            contains(&(sn.square() + cs.square()), BigInt::from(1).into());
            let (periodic, _) = sincos(&(a.i(angle) + &pi * 2), &pi).unwrap();
            assert!((&sn - periodic).contains_zero().unwrap());
        }
        assert_eq!(a.i(-1).sqrt().b().unwrap_err(), Refusal::SquareRoot);
        assert_eq!(a.i(100_000).exp().b().unwrap_err(), Refusal::SeriesRange);
        assert!(a.counts.get().maximum_exponential_halvings <= MAX_HALVINGS);
    }
    #[test]
    fn pressure_enclosure_gauss_roots_weights_and_analytic_disks_are_separate_checks() {
        let a = Arithmetic::new();
        let rule = gauss(&a).unwrap();
        assert_eq!(rule.len(), 16);
        for degree in 0..32 {
            let sum = rule
                .iter()
                .fold(a.i(0), |sum, (x, w)| sum + w * x.pow(degree));
            let exact = if degree % 2 == 0 {
                BigRational::new(BigInt::from(2), ((degree + 1) as i64).into())
            } else {
                BigInt::from(0).into()
            };
            contains(&sum, exact);
        }
        let p = Inputs::frozen(&a).unwrap();
        let sector = sector(&p).unwrap();
        panel_error(&p, &sector, &a.i(2), &a.i(2), ContourChannel::Pressure).unwrap();
        assert_eq!(
            panel_error(&p, &sector, &a.i(2), &a.i(100), ContourChannel::Pressure).err(),
            Some(Refusal::Admission("panel disk width"))
        );
        assert!(a.counts.get().maximum_root_steps <= MAX_ROOT_STEPS);
    }
    #[test]
    fn pressure_enclosure_final_gauss_mirror_exhaustion_is_a_typed_refusal() {
        let a = Arithmetic::new();
        gauss(&a).unwrap();
        let limit = a.counts.get().last_root_mirror_operation;
        let bounded = Arithmetic {
            counts: Cell::new(Counts::default()),
            operation_limit: limit,
            bit_limit: MAX_BITS,
        };
        assert!(matches!(gauss(&bounded), Err(Refusal::Operations)));
        assert_eq!(bounded.counts.get().operations, limit);
        assert_eq!(bounded.counts.get().last_root_mirror_operation, limit);
    }
    #[test]
    fn pressure_enclosure_pencil_uses_rotated_shear_and_zero_data() {
        let a = Arithmetic::new();
        let mut p = Inputs::frozen(&a).unwrap();
        contains(
            &p.rotated.minus_j_realization,
            decode_word(0.002_f64.to_bits()).unwrap()
                - decode_word((-0.001_f64).to_bits()).unwrap(),
        );
        let s = C {
            r: a.i(16),
            i: a.i(100),
        };
        let (original, _, _) = transfer(&p, &s).unwrap();
        p.rotated.minus_j_realization =
            a.word(0.002_f64.to_bits()) + a.word((-0.001_f64).to_bits());
        let (wrong, _, _) = transfer(&p, &s).unwrap();
        assert!(
            (&original.r - &wrong.r).abs_upper().b().unwrap().hi
                > a.frac(1, 1_000_000).b().unwrap().hi
        );
        p.rotated.minus_j_realization = a.i(0);
        p.normal = a.i(0);
        let (zero, eta, _) = transfer(&p, &s).unwrap();
        contains(&zero.r, BigInt::from(0).into());
        contains(&zero.i, BigInt::from(0).into());
        contains(&eta.r, BigInt::from(0).into());
    }
    #[test]
    fn pressure_enclosure_nonunit_three_boundary_rows_cross_check_scaled_pencil() {
        let a = Arithmetic::new();
        let pi = pi(&a);
        let h = a.frac(3, 2);
        let rho = a.frac(7, 5);
        let mu = a.frac(2, 9);
        let q = a.frac(5, 4);
        let q2 = q.square();
        let k = &rho * a.frac(4, 3) + a.frac(2, 7) * &q2;
        let nu = &mu / &rho;
        let eq = (&q * &h).exp();
        let inv = a.i(1) / &eq;
        let p = Inputs {
            h: h.clone(),
            rho: rho.clone(),
            nu: nu.clone(),
            q: q.clone(),
            q2: q2.clone(),
            k: k.clone(),
            normal: a.frac(3, 100),
            rotated: RotatedLongitudinalShear {
                minus_j_realization: a.frac(7, 1000),
            },
            tanh: (&eq - &inv) / (&eq + &inv),
            sech: a.i(2) / (&eq + &inv),
        };
        // A clamped fourth-order IVP basis gives three physical boundary rows.
        // It does not use any entry of the scaled2x2 boundary matrix.
        let s = C {
            r: a.i(2),
            i: a.i(3),
        };
        let m = (C::real(q2.clone()) + &s / &nu).sqrt();
        let d = &s / &nu;
        let em = (&m * &h).exp(&pi).unwrap();
        let im = C::real(a.i(1)) / &em;
        let chm = (&em + &im) / 2;
        let shm = (&em - &im) / 2;
        let chq = (&eq + &inv) / 2;
        let shq = (&eq - &inv) / 2;
        let f = (&chm - C::real(chq.clone())) / &d;
        let g = (&shm / &m - C::real(&shq / &q)) / &d;
        let fp = (&m * &shm - C::real(&q * &shq)) / &d;
        let gp = f.clone();
        let fpp = (&m * &m * &chm - C::real(&q2 * &chq)) / &d;
        let gpp = fp.clone();
        let pf = &mu * &shq / &q;
        let pg = &mu * &chq / &q2;
        let matrix = [
            [
                (&fpp + &f * &q2) * &mu / &q,
                (&gpp + &g * &q2) * &mu / &q,
                C::real(a.i(0)),
            ],
            [
                &fp * &mu * 2 - C::real(pf.clone()),
                &gp * &mu * 2 - C::real(pg.clone()),
                C::real(k),
            ],
            [-&f, -&g, s.clone()],
        ];
        fn determinant<'a>(m: &[[C<'a>; 3]; 3]) -> C<'a> {
            &m[0][0] * (&m[1][1] * &m[2][2] - &m[1][2] * &m[2][1])
                - &m[0][1] * (&m[1][0] * &m[2][2] - &m[1][2] * &m[2][0])
                + &m[0][2] * (&m[1][0] * &m[2][1] - &m[1][1] * &m[2][0])
        }
        let det = determinant(&matrix);
        let rhs = [
            C::real(p.rotated.minus_j_realization.clone()),
            C::real(p.normal.clone()),
            C::real(a.i(0)),
        ];
        let solution: Vec<_> = (0..3)
            .map(|column| {
                let mut replaced = matrix.clone();
                for row in 0..3 {
                    replaced[row][column] = rhs[row].clone();
                }
                determinant(&replaced) / &det
            })
            .collect();
        let direct = &solution[0] * &pf + &solution[1] * &pg;
        let (scaled, eta, _) = transfer(&p, &s).unwrap();
        for difference in [
            &scaled.r - &direct.r,
            &scaled.i - &direct.i,
            &eta.r - &solution[2].r,
            &eta.i - &solution[2].i,
        ] {
            assert!(difference.contains_zero().unwrap());
            assert!(difference.width().unwrap() < a.frac(1, 1_000_000_000).b().unwrap().lo);
        }
    }
    #[test]
    fn pressure_enclosure_snapshot_source_rates_and_readout_remain_distinct() {
        let a = Arithmetic::new();
        assert_eq!(SNAPSHOTS.iter().map(|s| s.words.len()).sum::<usize>(), 3096);
        assert_eq!(
            PARAMETER_WORDS,
            super::super::parameters().values().map(f64::to_bits)
        );
        let transverse_dot = decode_word(0.7_f64.to_bits()).unwrap()
            * decode_word((-0.002_f64).to_bits()).unwrap()
            + decode_word(1.4_f64.to_bits()).unwrap() * decode_word(0.001_f64.to_bits()).unwrap();
        assert_eq!(transverse_dot, BigRational::from_integer(0.into()));
        let inputs = Inputs::frozen(&a).unwrap();
        let rounded_square = a.word((0.7_f64 * 0.7).to_bits());
        assert_ne!(inputs.q2.b().unwrap().lo, rounded_square.b().unwrap().lo);
        for s in &SNAPSHOTS {
            let candidate = stored_candidate(&a, s).unwrap();
            for (channel, x) in candidate.iter().enumerate() {
                let difference = a.word(s.readout.words()[channel]) - x;
                assert!(
                    difference.abs_upper().b().unwrap().hi
                        < a.frac(1, 10_000_000_000).b().unwrap().hi
                );
            }
        }
    }
    #[test]
    fn pressure_enclosure_nonunit_monomials_and_high_mode_have_hand_derivatives() {
        let a = Arithmetic::new();
        let h = a.frac(3, 2);
        let rho = a.frac(7, 5);
        let mu = a.frac(2, 9);
        let q2 = a.frac(25, 16);
        // r², r³ and r⁴ in this integrated basis. Hand derivatives are
        // (Wr,Wrrr,Wrt)=(m*A,m*(m-1)*(m-2)*A,m*At), with nonunit h,q.
        for (m, weights) in [(2_i64, [1, 0, 0]), (3, [1, 1, 0]), (4, [1, 2, 2])] {
            let coefficients = weights.map(|w| a.frac(7 * w, 10));
            let rates = weights.map(|w| a.frac(w, 5));
            let [p, t] = endpoint_output(&h, &rho, &mu, &q2, &coefficients, &rates).unwrap();
            let expected = BigRational::new(2.into(), 9.into())
                / BigRational::new(3.into(), 2.into())
                * (BigRational::new((m * (m - 1) * (m - 2) * 7).into(), 10.into())
                    / (BigRational::new(25.into(), 16.into())
                        * BigRational::new(9.into(), 4.into()))
                    - BigRational::new((m * 7).into(), 10.into()))
                - BigRational::new(7.into(), 5.into())
                    / (BigRational::new(25.into(), 16.into())
                        * BigRational::new(3.into(), 2.into()))
                    * BigRational::new(m.into(), 5.into());
            contains(&p, expected.clone());
            contains(
                &t,
                BigRational::new((2 * 2 * m * 7).into(), (9 * 3 * 10 / 2).into()) - expected,
            );
        }
        let coefficients: Vec<_> = (0..22)
            .map(|i| if i == 21 { a.frac(1, 100) } else { a.i(0) })
            .collect();
        let rates: Vec<_> = (0..22).map(|_| a.i(0)).collect();
        let [p, _] = endpoint_output(&h, &rho, &mu, &q2, &coefficients, &rates).unwrap();
        contains(&p, BigRational::new((256 * 21 * 22).into(), 607_500.into()));
        let zero: Vec<_> = (0..3).map(|_| a.i(0)).collect();
        for channel in endpoint_output(&h, &rho, &mu, &q2, &zero, &zero).unwrap() {
            contains(&channel, BigInt::from(0).into());
        }
    }
    #[test]
    fn pressure_enclosure_metadata_and_early_rate_corruption_are_observable() {
        check_observation(&OBSERVATION).unwrap();
        let changes: [fn(&mut Observation); 7] = [
            |o| o.cell = 62,
            |o| o.side = ReceiptSide::Right,
            |o| o.phases = PhaseOrder::NormalizedSinCos,
            |o| o.time_word = 0,
            |o| o.turn_words[0] = 0,
            |o| o.parameter_words[2] ^= 1,
            |o| o.duration_word ^= 1,
        ];
        for change in changes {
            let mut o = OBSERVATION;
            change(&mut o);
            assert!(check_observation(&o).is_err());
        }
        let a = Arithmetic::new();
        let original = &SNAPSHOTS[0];
        let mut words = original.words.to_vec();
        let size = 2 * original.degree + 1;
        let old = stored_candidate(&a, original).unwrap();
        words[2 * size + 1] = 1.0_f64.to_bits();
        // Leak-free borrowed snapshot exercises an early-stage rate; theta1
        // still integrates this rate with weight3/4, independent of carry.
        let changed_snapshot = Snapshot {
            degree: original.degree,
            formulation: original.formulation,
            words: &words,
            readout: original.readout,
            observation: original.observation,
        };
        let changed = stored_candidate(&a, &changed_snapshot).unwrap();
        assert!(
            (&old[0] - &changed[0]).abs_upper().b().unwrap().hi
                > a.frac(1, 1_000_000).b().unwrap().hi
        );
        assert_ne!(original.readout.pressure_word, original.readout.normal_word);
    }
    #[test]
    fn pressure_enclosure_frozen_work_and_storage_forecast() {
        assert_eq!(SNAPSHOTS.len(), 4);
        assert_eq!(SNAPSHOTS.iter().map(|s| s.words.len()).sum::<usize>(), 3096);
        assert_eq!(36 * 16, 576);
        assert_eq!(8 * MAX_ROOT_STEPS, 1024);
        assert_eq!(BITS, 192);
        assert_eq!(MAX_BITS, 4096);
        assert_eq!(MAX_OPERATIONS, 8_000_000);
        assert_eq!(SERIES_TERMS, 64);
        assert_eq!(MAX_HALVINGS, 16);
        assert_eq!(MAX_BYTES, 4_194_304);
        for s in &SNAPSHOTS {
            assert!(std::ptr::eq(s.observation, &OBSERVATION));
            assert!(matches!(s.formulation, "InvertedState" | "OriginalRate"));
        }
    }
    #[test]
    fn pressure_enclosure_output_and_resource_refusals_are_incomplete() {
        struct Failure;
        impl Write for Failure {
            fn write(&mut self, _: &[u8]) -> std::io::Result<usize> {
                Err(std::io::Error::other("injected"))
            }
            fn flush(&mut self) -> std::io::Result<()> {
                Ok(())
            }
        }
        let a = Arithmetic::new();
        let mut out = Output {
            a: &a,
            inner: Failure,
        };
        assert_eq!(out.line("header"), Err(Refusal::Output));
        assert_eq!(a.counts.get().bytes, 0);
        let mut c = a.counts.get();
        c.bytes = MAX_BYTES;
        a.counts.set(c);
        assert_eq!(out.line("header"), Err(Refusal::Resource("stream bytes")));
    }
}
