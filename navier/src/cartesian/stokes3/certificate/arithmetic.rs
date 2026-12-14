//! Fixed-width exact signed rationals for the terminal comparison.
//!
//! Every value is reduced, its denominator is positive, and zero is `0/1`
//! with a nonnegative sign, so structural equality is value equality.
//! Loops visit only the active limbs of their operands; nothing allocates.
//!
//! Width. A rational admitted as a comparison operand (box endpoint, ball
//! radius, tolerance, centre bound) has numerator and denominator below
//! `2^OPERAND_BITS = 2^256`. A finite binary64 word has numerator below
//! `2^1024` and denominator at most `2^1074`. Writing `(n, d)` for the bit
//! sizes of an unreduced numerator and denominator, the comparison forms:
//!
//! * `c - l`: `(1331, 1330)`; selecting the larger of two distances
//!   cross-multiplies to 2661 bits;
//! * its square: `(2662, 2660)`; the sum of two squares `(5323, 5320)`;
//!   of three `(7984, 7980)`;
//! * `tau - B` and `tau + B`: `(513, 512)`, squared `(1026, 1024)`;
//! * the final cross-multiplication: at most 9008 bits.
//!
//! The half diagonal stays below these sizes. `LIMBS = 160` gives 10240 bits,
//! so `Capacity` is unreachable from admitted operands and remains a checked
//! refusal for any other use.

use super::CertificateRefusal;
use crate::binary64::Finite;
use crate::cartesian::{ExactRational3, RationalTurn3};
use crate::reference::{NonZeroRegister, Register};
use std::cmp::Ordering;
use std::fmt;

/// 64-bit limbs per numerator and per denominator.
pub const CERTIFICATE_LIMBS: usize = 160;
/// Bit bound on the numerator and denominator of every admitted operand.
pub const OPERAND_BITS: u32 = 256;

const LIMBS: usize = CERTIFICATE_LIMBS;
type Limbs = [u64; LIMBS];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Capacity;

impl From<Capacity> for CertificateRefusal {
    fn from(_: Capacity) -> Self {
        CertificateRefusal::Capacity
    }
}

fn length(a: &Limbs) -> usize {
    let mut n = LIMBS;
    while n != 0 && a[n - 1] == 0 {
        n -= 1;
    }
    n
}

fn bits(a: &Limbs) -> u32 {
    match length(a) {
        0 => 0,
        n => (n as u32 - 1) * 64 + 64 - a[n - 1].leading_zeros(),
    }
}

fn is_zero(a: &Limbs) -> bool {
    length(a) == 0
}

fn is_one(a: &Limbs) -> bool {
    a[0] == 1 && length(a) == 1
}

fn from_u128(value: u128) -> Limbs {
    let mut limbs = [0; LIMBS];
    limbs[0] = value as u64;
    limbs[1] = (value >> 64) as u64;
    limbs
}

fn compare(a: &Limbs, b: &Limbs) -> Ordering {
    let mut index = length(a).max(length(b));
    while index != 0 {
        index -= 1;
        match a[index].cmp(&b[index]) {
            Ordering::Equal => {}
            other => return other,
        }
    }
    Ordering::Equal
}

fn add(a: &Limbs, b: &Limbs) -> Result<Limbs, Capacity> {
    let n = length(a).max(length(b));
    let mut sum = [0; LIMBS];
    let mut carry = false;
    let mut index = 0;
    while index < n {
        let (low, first) = a[index].overflowing_add(b[index]);
        let (low, second) = low.overflowing_add(u64::from(carry));
        sum[index] = low;
        carry = first || second;
        index += 1;
    }
    if carry {
        if n == LIMBS {
            return Err(Capacity);
        }
        sum[n] = 1;
    }
    Ok(sum)
}

/// Requires `a >= b`, or a discarded carry above `a` that restores it.
fn subtract_assign(a: &mut Limbs, b: &Limbs) {
    let n = length(a).max(length(b));
    let mut borrow = false;
    let mut index = 0;
    while index < n {
        let (low, first) = a[index].overflowing_sub(b[index]);
        let (low, second) = low.overflowing_sub(u64::from(borrow));
        a[index] = low;
        borrow = first || second;
        index += 1;
    }
}

fn subtract(a: &Limbs, b: &Limbs) -> Limbs {
    let mut difference = *a;
    subtract_assign(&mut difference, b);
    difference
}

fn multiply(a: &Limbs, b: &Limbs) -> Result<Limbs, Capacity> {
    let (la, lb) = (length(a), length(b));
    if la == 0 || lb == 0 {
        return Ok([0; LIMBS]);
    }
    // The product is at least 2^(64*(la+lb-2)).
    if la + lb > LIMBS + 1 {
        return Err(Capacity);
    }
    let mut wide = [0_u64; LIMBS + 1];
    let mut first = 0;
    while first < la {
        let mut carry = 0_u128;
        let mut second = 0;
        while second < lb {
            // A limb product plus a destination limb and a carry fits u128.
            let digit = u128::from(a[first]) * u128::from(b[second])
                + u128::from(wide[first + second])
                + carry;
            wide[first + second] = digit as u64;
            carry = digit >> 64;
            second += 1;
        }
        wide[first + lb] = carry as u64;
        first += 1;
    }
    if wide[LIMBS] != 0 {
        return Err(Capacity);
    }
    let mut product = [0; LIMBS];
    product.copy_from_slice(&wide[..LIMBS]);
    Ok(product)
}

/// Requires a nonzero operand.
fn trailing_zeros(a: &Limbs) -> u32 {
    let mut index = 0;
    while a[index] == 0 {
        index += 1;
    }
    index as u32 * 64 + a[index].trailing_zeros()
}

fn shift_right(a: &mut Limbs, shift: u32) {
    let words = (shift / 64) as usize;
    let offset = shift % 64;
    let n = length(a);
    let mut index = 0;
    while index < n {
        let source = index + words;
        let low = if source < n { a[source] >> offset } else { 0 };
        let high = if offset != 0 && source + 1 < n {
            a[source + 1] << (64 - offset)
        } else {
            0
        };
        a[index] = low | high;
        index += 1;
    }
}

fn shift_left(a: &Limbs, shift: u32) -> Result<Limbs, Capacity> {
    if is_zero(a) {
        return Ok(*a);
    }
    if bits(a) + shift > (LIMBS as u32) * 64 {
        return Err(Capacity);
    }
    let register = Register::from_limbs(*a);
    let mut shifted = [0; LIMBS];
    let mut index = 0;
    while index < LIMBS {
        shifted[index] = register.shifted_limb(shift as usize, index);
        index += 1;
    }
    Ok(shifted)
}

/// Binary greatest common divisor of two nonzero operands.
fn gcd(mut a: Limbs, mut b: Limbs) -> Limbs {
    let za = trailing_zeros(&a);
    let zb = trailing_zeros(&b);
    shift_right(&mut a, za);
    shift_right(&mut b, zb);
    // Both operands stay odd; each step removes at least one bit.
    loop {
        match compare(&a, &b) {
            Ordering::Equal => break,
            Ordering::Greater => {
                subtract_assign(&mut a, &b);
                let z = trailing_zeros(&a);
                shift_right(&mut a, z);
            }
            Ordering::Less => {
                subtract_assign(&mut b, &a);
                let z = trailing_zeros(&b);
                shift_right(&mut b, z);
            }
        }
    }
    // The common power of two never exceeds either operand.
    shift_left(&a, za.min(zb)).unwrap_or(a)
}

/// Quotient of `a` by a nonzero divisor, discarding the remainder.
fn divide(a: &Limbs, divisor: &Limbs) -> Limbs {
    let window = (length(divisor) + 1).min(LIMBS);
    let mut quotient = [0; LIMBS];
    let mut remainder = [0; LIMBS];
    let mut bit = bits(a);
    while bit != 0 {
        bit -= 1;
        // The remainder is below the divisor, so doubling it fits the window
        // unless the divisor already fills every limb; the carry covers that.
        let mut carry = (a[(bit / 64) as usize] >> (bit % 64)) & 1;
        let mut index = 0;
        while index < window {
            let word = remainder[index];
            remainder[index] = (word << 1) | carry;
            carry = word >> 63;
            index += 1;
        }
        if carry != 0 || compare(&remainder, divisor) != Ordering::Less {
            subtract_assign(&mut remainder, divisor);
            quotient[(bit / 64) as usize] |= 1 << (bit % 64);
        }
    }
    quotient
}

/// Divides in place by a nonzero word and returns the remainder.
fn divide_word(a: &mut Limbs, divisor: u64) -> u64 {
    let mut remainder = 0_u128;
    let mut index = length(a);
    while index != 0 {
        index -= 1;
        let current = (remainder << 64) | u128::from(a[index]);
        a[index] = (current / u128::from(divisor)) as u64;
        remainder = current % u128::from(divisor);
    }
    remainder as u64
}

/// `floor(sqrt(a))`, bit-serial from the top: a candidate bit stays when its
/// square does not exceed `a`. A square beyond the register exceeds `a`.
fn isqrt(a: &Limbs) -> Limbs {
    let mut root = [0; LIMBS];
    let mut bit = bits(a).div_ceil(2);
    while bit != 0 {
        bit -= 1;
        let mut candidate = root;
        candidate[(bit / 64) as usize] |= 1 << (bit % 64);
        if multiply(&candidate, &candidate)
            .is_ok_and(|square| compare(&square, a) != Ordering::Greater)
        {
            root = candidate;
        }
    }
    root
}

/// `floor(sqrt(value))`.
pub(super) fn isqrt_floor(value: &Register<LIMBS>) -> Register<LIMBS> {
    Register::from_limbs(isqrt(value.limbs()))
}

/// A reduced exact rational with positive denominator; zero is `0/1`.
///
/// Derived equality is structural and therefore exact value equality.
#[derive(Clone, PartialEq, Eq)]
pub struct CertificateRational {
    negative: bool,
    numerator: Register<LIMBS>,
    denominator: NonZeroRegister<LIMBS>,
}

impl CertificateRational {
    /// Refuses a zero denominator and reduces.
    pub fn new(numerator: i128, denominator: u128) -> Result<Self, CertificateRefusal> {
        if denominator == 0 {
            return Err(CertificateRefusal::ZeroDenominator);
        }
        Ok(Self::reduce(
            numerator < 0,
            from_u128(numerator.unsigned_abs()),
            from_u128(denominator),
        ))
    }

    /// `(-1)^negative * numerator / denominator`, reduced.
    pub fn from_parts(
        negative: bool,
        numerator: &Register<LIMBS>,
        denominator: &NonZeroRegister<LIMBS>,
    ) -> Self {
        Self::reduce(
            negative,
            *numerator.limbs(),
            *denominator.register().limbs(),
        )
    }

    pub fn zero() -> Self {
        Self::integer(0)
    }

    pub(super) fn integer(value: i64) -> Self {
        let mut numerator = [0; LIMBS];
        numerator[0] = value.unsigned_abs();
        Self::reduce(value < 0, numerator, from_u128(1))
    }

    /// The exact dyadic value of a finite binary64 word; `None` for NaN and infinities.
    /// Both zeros denote zero.
    pub fn from_binary64(word: u64) -> Option<Self> {
        let finite = Finite::from_bits(word)?;
        let (significand, shift) = finite.magnitude().parts();
        let numerator = shift_left(&from_u128(u128::from(significand)), shift as u32).ok()?;
        let denominator = shift_left(&from_u128(1), 1074).ok()?;
        Some(Self::reduce(finite.is_negative(), numerator, denominator))
    }

    pub(super) fn exact(value: ExactRational3) -> Self {
        // `ExactRational3` keeps a positive denominator.
        Self::reduce(
            value.numerator() < 0,
            from_u128(value.numerator().unsigned_abs()),
            from_u128(value.denominator().unsigned_abs()),
        )
    }

    pub(super) fn turn(value: RationalTurn3) -> Self {
        Self::reduce(
            false,
            from_u128(u128::from(value.numerator())),
            from_u128(u128::from(value.denominator())),
        )
    }

    pub(super) fn turn_span(numerator: u32, denominator: u32) -> Self {
        Self::reduce(
            false,
            from_u128(u128::from(numerator)),
            from_u128(u128::from(denominator)),
        )
    }

    /// Precondition: `denominator` is nonzero.
    fn reduce(negative: bool, mut numerator: Limbs, mut denominator: Limbs) -> Self {
        if is_zero(&numerator) {
            denominator = from_u128(1);
        } else {
            let common = gcd(numerator, denominator);
            if !is_one(&common) {
                numerator = divide(&numerator, &common);
                denominator = divide(&denominator, &common);
            }
        }
        Self {
            negative: negative && !is_zero(&numerator),
            numerator: Register::from_limbs(numerator),
            denominator: NonZeroRegister::new(Register::from_limbs(denominator))
                .unwrap_or_else(|| unreachable!("denominators stay positive")),
        }
    }

    pub fn is_negative(&self) -> bool {
        self.negative
    }

    pub fn is_zero(&self) -> bool {
        self.numerator.is_zero()
    }

    /// Magnitude of the reduced numerator.
    pub fn numerator(&self) -> &Register<LIMBS> {
        &self.numerator
    }

    pub fn denominator(&self) -> &NonZeroRegister<LIMBS> {
        &self.denominator
    }

    /// Whether numerator and denominator are both below `2^limit`.
    pub fn fits(&self, limit: u32) -> bool {
        bits(self.numerator.limbs()) <= limit && bits(self.denominator.register().limbs()) <= limit
    }

    fn num(&self) -> &Limbs {
        self.numerator.limbs()
    }

    fn den(&self) -> &Limbs {
        self.denominator.register().limbs()
    }

    pub(super) fn negate(&self) -> Self {
        let mut value = self.clone();
        value.negative = !value.negative && !value.is_zero();
        value
    }

    pub(super) fn absolute(&self) -> Self {
        let mut value = self.clone();
        value.negative = false;
        value
    }

    pub(super) fn add(&self, other: &Self) -> Result<Self, Capacity> {
        let left = multiply(self.num(), other.den())?;
        let right = multiply(other.num(), self.den())?;
        let denominator = multiply(self.den(), other.den())?;
        let (negative, numerator) = if self.negative == other.negative {
            (self.negative, add(&left, &right)?)
        } else if compare(&left, &right) != Ordering::Less {
            (self.negative, subtract(&left, &right))
        } else {
            (other.negative, subtract(&right, &left))
        };
        Ok(Self::reduce(negative, numerator, denominator))
    }

    pub(super) fn subtract(&self, other: &Self) -> Result<Self, Capacity> {
        self.add(&other.negate())
    }

    pub(super) fn multiply(&self, other: &Self) -> Result<Self, Capacity> {
        let numerator = multiply(self.num(), other.num())?;
        let denominator = multiply(self.den(), other.den())?;
        Ok(Self::reduce(
            self.negative != other.negative,
            numerator,
            denominator,
        ))
    }

    pub(super) fn square(&self) -> Result<Self, Capacity> {
        self.multiply(self)
    }

    /// Exact half; the denominator doubles unless the numerator is even.
    pub(super) fn half(&self) -> Result<Self, Capacity> {
        let denominator = shift_left(self.den(), 1)?;
        Ok(Self::reduce(self.negative, *self.num(), denominator))
    }

    pub(super) fn compare(&self, other: &Self) -> Result<Ordering, Capacity> {
        match (self.negative, other.negative) {
            (false, true) => return Ok(Ordering::Greater),
            (true, false) => return Ok(Ordering::Less),
            _ => {}
        }
        let left = multiply(self.num(), other.den())?;
        let right = multiply(other.num(), self.den())?;
        let magnitude = compare(&left, &right);
        Ok(if self.negative {
            magnitude.reverse()
        } else {
            magnitude
        })
    }

    pub(super) fn max(&self, other: &Self) -> Result<Self, Capacity> {
        Ok(match self.compare(other)? {
            Ordering::Less => other.clone(),
            _ => self.clone(),
        })
    }

    /// Whether `T_n(x) <= bound` at `x = self`, where
    /// `T_n(x) = sum_(m < n) x^m/m! + x^n (n + 1)/(n! n)` bounds `e^x` above
    /// on `[0, 1]` (Mathlib `Real.exp_bound'`).
    ///
    /// With `x = p/q`, `c_m = n! n/m!` for `m < n` and `c_n = n + 1`, this is
    /// `(sum_m c_m p^m q^(n-m)) bound_d <= bound_n n! n q^n`, evaluated by
    /// homogeneous Horner on naturals: no division and no reduction. Writing
    /// `s` for the larger bit size of `p` and `q`, the left side has at most
    /// `n s + log2(3 n! n) + bits(bound_d)` bits and the right side
    /// `n s + log2(n! n) + bits(bound_n)`. Magnitudes alone are read, so a
    /// negative `self` or `bound` is a `NegativeOperand` and order zero a
    /// `TaylorOrder` refusal.
    pub(super) fn taylor_within(
        &self,
        order: u32,
        bound: &Self,
    ) -> Result<bool, CertificateRefusal> {
        if bound.negative {
            return Err(CertificateRefusal::NegativeOperand);
        }
        let (sum, scale) = self.taylor_terms(order)?;
        let left = multiply(&sum, bound.den())?;
        let right = multiply(bound.num(), &scale)?;
        Ok(compare(&left, &right) != Ordering::Greater)
    }

    /// `ceil(T_n(x) 2^shift)/2^shift` at `x = self`, the least multiple of
    /// `2^-shift` that [`Self::taylor_within`] admits as `bound`: one exact
    /// integer ceiling of `S 2^shift / (n! n q^n)`. Refusals as there.
    pub(super) fn taylor_ceiling(
        &self,
        order: u32,
        shift: u32,
    ) -> Result<Self, CertificateRefusal> {
        let (sum, scale) = self.taylor_terms(order)?;
        Ok(Self::ceiling_quotient(&sum, &scale, shift)?)
    }

    /// `(S, n! n q^n)` with `S = sum_m c_m p^m q^(n-m)`, so that
    /// `T_n(p/q) = S/(n! n q^n)`.
    fn taylor_terms(&self, order: u32) -> Result<(Limbs, Limbs), CertificateRefusal> {
        if self.negative {
            return Err(CertificateRefusal::NegativeOperand);
        }
        if order == 0 {
            return Err(CertificateRefusal::TaylorOrder);
        }
        let n = u128::from(order);
        let (p, q) = (self.num(), self.den());
        let mut coefficient = from_u128(n * n);
        let mut sum = from_u128(n + 1);
        let mut power = from_u128(1);
        let mut m = order;
        while m != 0 {
            m -= 1;
            // With `coefficient = c_m`, this gives `power = q^(n-m)` and
            // `sum = sum_(j >= m) c_j p^(j-m) q^(n-j)`.
            power = multiply(&power, q)?;
            sum = add(&multiply(&sum, p)?, &multiply(&coefficient, &power)?)?;
            if m != 0 {
                coefficient = multiply(&coefficient, &from_u128(u128::from(m)))?;
            }
        }
        // Now `coefficient = c_0 = n! n` and `power = q^n`.
        Ok((sum, multiply(&coefficient, &power)?))
    }

    /// `ceil(a 2^shift/d)/2^shift` for a nonzero `d`.
    fn ceiling_quotient(a: &Limbs, d: &Limbs, shift: u32) -> Result<Self, Capacity> {
        let scaled = shift_left(a, shift)?;
        let mut quotient = divide(&scaled, d);
        if multiply(&quotient, d)? != scaled {
            quotient = add(&quotient, &from_u128(1))?;
        }
        Ok(Self::reduce(
            false,
            quotient,
            shift_left(&from_u128(1), shift)?,
        ))
    }

    /// `sum_(m < n) x^m/m!` at `x = self`, a lower bound of `e^x` for `x >= 0`,
    /// by Horner: `1 + x/1 (1 + x/2 (... (1 + x/(n-1))))`. A negative `self`
    /// is a `NegativeOperand` and order zero a `TaylorOrder` refusal.
    pub(super) fn taylor_lower(&self, order: u32) -> Result<Self, CertificateRefusal> {
        if self.negative {
            return Err(CertificateRefusal::NegativeOperand);
        }
        if order == 0 {
            return Err(CertificateRefusal::TaylorOrder);
        }
        let one = Self::integer(1);
        let mut sum = one.clone();
        let mut m = order;
        while m > 1 {
            m -= 1;
            let step = Self::reduce(false, from_u128(1), from_u128(u128::from(m)));
            sum = one.add(&sum.multiply(self)?.multiply(&step)?)?;
        }
        Ok(sum)
    }

    /// `s = floor(sqrt(n d 4^k))/(d 2^k)` for `self = n/d >= 0` and
    /// `k = bits`, so that `s^2 <= self < (s + 1/(d 2^k))^2`. A negative
    /// value is refused.
    pub(super) fn sqrt_lower(&self, bits: u32) -> Result<Self, CertificateRefusal> {
        if self.negative {
            return Err(CertificateRefusal::NegativeOperand);
        }
        let scaled = shift_left(&multiply(self.num(), self.den())?, 2 * bits)?;
        let root = isqrt_floor(&Register::from_limbs(scaled));
        Ok(Self::reduce(
            false,
            *root.limbs(),
            shift_left(self.den(), bits)?,
        ))
    }

    /// `s = ceil(sqrt(n d 4^k))/(d 2^k)` for `self = n/d >= 0` and
    /// `k = bits`, so that `(s - 1/(d 2^k))^2 < self <= s^2`: the dual of
    /// [`Self::sqrt_lower`]. A negative value is refused.
    pub(super) fn sqrt_upper(&self, bits: u32) -> Result<Self, CertificateRefusal> {
        if self.negative {
            return Err(CertificateRefusal::NegativeOperand);
        }
        let scaled = shift_left(&multiply(self.num(), self.den())?, 2 * bits)?;
        let mut root = *isqrt_floor(&Register::from_limbs(scaled)).limbs();
        if multiply(&root, &root)? != scaled {
            root = add(&root, &from_u128(1))?;
        }
        Ok(Self::reduce(false, root, shift_left(self.den(), bits)?))
    }

    /// `1/self`; `None` for zero.
    pub(super) fn reciprocal(&self) -> Option<Self> {
        (!self.is_zero()).then(|| Self::reduce(self.negative, *self.den(), *self.num()))
    }

    /// Bit sizes of the reduced numerator and denominator.
    pub(super) fn bit_sizes(&self) -> (u32, u32) {
        (bits(self.num()), bits(self.den()))
    }

    /// `ceil(self 2^shift)/2^shift`, the least multiple of `2^-shift` at or
    /// above `self`. Requires `self >= 0`; a negative value is refused.
    pub(super) fn dyadic_ceiling(&self, shift: u32) -> Result<Self, CertificateRefusal> {
        if self.negative {
            return Err(CertificateRefusal::NegativeOperand);
        }
        Ok(Self::ceiling_quotient(self.num(), self.den(), shift)?)
    }

    /// `floor(sqrt(self) 2^precision)/2^precision`, the greatest multiple of
    /// `2^-precision` whose square is at most `self`. Refuses a negative value.
    ///
    /// Unlike [`Self::sqrt_lower`], which roots at the operand's own
    /// denominator and is tighter, the result is dyadic, so sums of such roots
    /// keep the denominator `2^precision`.
    pub(super) fn sqrt_lower_dyadic(&self, precision: u32) -> Result<Self, CertificateRefusal> {
        let scaled = self.scaled_square(precision, false)?;
        let root = isqrt_floor(&Register::from_limbs(scaled));
        Ok(Self::reduce(
            false,
            *root.limbs(),
            shift_left(&from_u128(1), precision)?,
        ))
    }

    /// `ceil(sqrt(self) 2^precision)/2^precision`, the least multiple of
    /// `2^-precision` whose square is at least `self`; the dual of
    /// [`Self::sqrt_lower_dyadic`]. Refuses a negative value.
    ///
    /// With `y = self 4^precision`, an integer `s` satisfies `s^2 >= y` iff
    /// `s^2 >= ceil(y)`, so the root of the ceiling is the ceiling of the root.
    /// Unlike [`Self::sqrt_upper`], which roots at the operand's own
    /// denominator and is tighter, the result is dyadic, so sums of such roots
    /// keep the denominator `2^precision`.
    pub(super) fn sqrt_upper_dyadic(&self, precision: u32) -> Result<Self, CertificateRefusal> {
        let scaled = self.scaled_square(precision, true)?;
        let mut root = *isqrt_floor(&Register::from_limbs(scaled)).limbs();
        if multiply(&root, &root)? != scaled {
            root = add(&root, &from_u128(1))?;
        }
        Ok(Self::reduce(
            false,
            root,
            shift_left(&from_u128(1), precision)?,
        ))
    }

    /// `floor` or `ceil` of `self 4^precision` for `self >= 0`.
    fn scaled_square(&self, precision: u32, ceiling: bool) -> Result<Limbs, CertificateRefusal> {
        if self.negative {
            return Err(CertificateRefusal::NegativeOperand);
        }
        // Keeps `2 * precision` from overflowing `u32`; a larger shift would
        // exceed the register anyway.
        if precision > LIMBS as u32 * 32 {
            return Err(CertificateRefusal::Capacity);
        }
        let shift = 2 * precision;
        let scaled = shift_left(self.num(), shift)?;
        let quotient = divide(&scaled, self.den());
        if ceiling && multiply(&quotient, self.den())? != scaled {
            return Ok(add(&quotient, &from_u128(1))?);
        }
        Ok(quotient)
    }

    /// Sign, numerator and denominator magnitudes when both fit 128 bits.
    pub(super) fn narrow_parts(&self) -> Option<(bool, u128, u128)> {
        fn narrow(a: &Limbs) -> Option<u128> {
            if length(a) <= 2 {
                Some(u128::from(a[0]) | u128::from(a[1]) << 64)
            } else {
                None
            }
        }
        Some((self.negative, narrow(self.num())?, narrow(self.den())?))
    }

    /// `(negative, q, -k, sticky)` with `q = floor(|self| 2^k)`, `sticky` set
    /// when the floor is inexact, and `k` chosen so that `q` has `width` or
    /// `width + 1` bits for nonzero `self`. Requires `1 <= width <= 126`.
    pub(super) fn binary_window(&self, width: u32) -> Result<(bool, u128, i64, bool), Capacity> {
        if self.is_zero() {
            return Ok((false, 0, 0, false));
        }
        let shift = i64::from(width) + i64::from(bits(self.den())) - i64::from(bits(self.num()));
        let (scaled, divisor) = if shift >= 0 {
            (shift_left(self.num(), shift as u32)?, *self.den())
        } else {
            (
                *self.num(),
                shift_left(self.den(), shift.unsigned_abs() as u32)?,
            )
        };
        let quotient = divide(&scaled, &divisor);
        let sticky = multiply(&quotient, &divisor)? != scaled;
        let q = u128::from(quotient[0]) | u128::from(quotient[1]) << 64;
        Ok((self.negative, q, -shift, sticky))
    }

    /// The exact value `(-1)^negative magnitude 2^exponent`.
    pub(super) fn from_dyadic(
        negative: bool,
        magnitude: u128,
        exponent: i32,
    ) -> Result<Self, Capacity> {
        let shift = exponent.unsigned_abs();
        let (numerator, denominator) = if exponent >= 0 {
            (shift_left(&from_u128(magnitude), shift)?, from_u128(1))
        } else {
            (from_u128(magnitude), shift_left(&from_u128(1), shift)?)
        };
        Ok(Self::reduce(negative, numerator, denominator))
    }

    /// Parses a nonempty unsigned run of ASCII digits and an exact power of ten.
    pub(super) fn decimal(
        negative: bool,
        digits: impl Iterator<Item = u8>,
        fraction_digits: usize,
    ) -> Result<Self, Capacity> {
        let mut numerator = [0; LIMBS];
        for digit in digits {
            let (scaled, high) = Register::from_limbs(numerator).mul_word(10);
            if high != 0 {
                return Err(Capacity);
            }
            numerator = add(scaled.limbs(), &from_u128(u128::from(digit - b'0')))?;
        }
        let mut denominator = from_u128(1);
        let mut index = 0;
        while index < fraction_digits {
            let (scaled, high) = Register::from_limbs(denominator).mul_word(10);
            if high != 0 {
                return Err(Capacity);
            }
            denominator = *scaled.limbs();
            index += 1;
        }
        Ok(Self::reduce(negative, numerator, denominator))
    }
}

fn write_natural(f: &mut fmt::Formatter<'_>, value: &Limbs) -> fmt::Result {
    const CHUNK: u64 = 10_000_000_000_000_000_000;
    // 10240 bits need at most 3083 decimal digits, 163 chunks of nineteen.
    let mut chunks = [0_u64; 164];
    let mut count = 0;
    let mut rest = *value;
    while !is_zero(&rest) {
        chunks[count] = divide_word(&mut rest, CHUNK);
        count += 1;
    }
    if count == 0 {
        return f.write_str("0");
    }
    count -= 1;
    write!(f, "{}", chunks[count])?;
    while count != 0 {
        count -= 1;
        write!(f, "{:019}", chunks[count])?;
    }
    Ok(())
}

/// Python `Fraction` spelling: `n` for integers, otherwise `n/d`.
impl fmt::Display for CertificateRational {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.negative {
            f.write_str("-")?;
        }
        write_natural(f, self.num())?;
        if !is_one(self.den()) {
            f.write_str("/")?;
            write_natural(f, self.den())?;
        }
        Ok(())
    }
}

impl fmt::Debug for CertificateRational {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "CertificateRational({self})")
    }
}
