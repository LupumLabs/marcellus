//! Exact univariate rational polynomials in local time `u in [0, 1]`.

use num_bigint::BigInt;
use num_integer::Integer;
use num_rational::BigRational;
use num_traits::{One, Signed, ToPrimitive, Zero};

/// Univariate polynomial with exact rational coefficients, stored ascending in degree.
///
/// Invariant: trailing zero coefficients are always stripped, so the zero
/// polynomial has `coeffs.is_empty()`.
#[derive(Clone, Debug)]
pub struct RatPoly {
    coeffs: Vec<BigRational>,
}

impl PartialEq for RatPoly {
    fn eq(&self, other: &Self) -> bool {
        self.coeffs.len() == other.coeffs.len()
            && self
                .coeffs
                .iter()
                .zip(other.coeffs.iter())
                .all(|(a, b)| eq_rational_safe(a, b))
    }
}

impl Eq for RatPoly {}

/// Why a raw `BigRational` failed canonical trust-boundary validation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RationalError {
    /// Denominator was zero (created via `BigRational::new_raw`).
    ZeroDenominator,
    /// Denominator was strictly negative (created via `BigRational::new_raw`).
    NegativeDenominator,
    /// Numerator and denominator were not coprime in lowest terms.
    Unreduced,
}

/// Validates that `r` is in canonical reduced form with strictly positive denominator.
pub fn validate_rational(r: &BigRational) -> Result<(), RationalError> {
    let den = r.denom();
    if den.is_zero() {
        return Err(RationalError::ZeroDenominator);
    }
    if den.is_negative() {
        return Err(RationalError::NegativeDenominator);
    }
    if den.is_one() {
        return Ok(());
    }
    let num_abs = r.numer().abs();
    if num_abs.gcd(den) != BigInt::one() {
        return Err(RationalError::Unreduced);
    }
    Ok(())
}

/// Counts logical 64-bit limb words occupied by `r` (at least 2).
pub fn rational_words(r: &BigRational) -> u64 {
    let n_bits = r.numer().bits();
    let d_bits = r.denom().bits();
    let n_words = n_bits.div_ceil(64).max(1);
    let d_words = d_bits.div_ceil(64).max(1);
    n_words.saturating_add(d_words)
}

/// Conservative `O(w^2)` work bound for validating `r` via binary GCD.
pub fn rational_gcd_work(r: &BigRational) -> u64 {
    let w = rational_words(r);
    w.saturating_mul(w)
}

/// Structural equality for validated canonical rationals (positive coprime denominators).
pub fn eq_canonical_rational(a: &BigRational, b: &BigRational) -> bool {
    a.numer() == b.numer() && a.denom() == b.denom()
}

/// Non-recursive, panic-free structural equality for arbitrary (possibly raw/malformed) rationals.
///
/// Compares `(numer, denom)` directly in `O(1)` stack depth without dividing by
/// zero or invoking `num-rational`'s recursive comparator. Raw input `Eq`
/// implementations use structural equality so canonical rationals (such as
/// `1/1`) never compare equal to unreduced or negative-denominator raw forms
/// (such as `2/2` or `-1/-1`) that trust-boundary validation rejects.
pub fn eq_rational_safe(a: &BigRational, b: &BigRational) -> bool {
    eq_canonical_rational(a, b)
}

/// Non-recursive total ordering for validated canonical rationals (positive denominators).
///
/// Avoids `num_rational::Ratio::cmp`'s recursive continued-fraction reciprocal
/// comparison, which can exhaust the thread stack on rationals sharing a long
/// continued-fraction prefix.
pub fn cmp_canonical_rational(a: &BigRational, b: &BigRational) -> core::cmp::Ordering {
    use core::cmp::Ordering;
    if eq_canonical_rational(a, b) {
        return Ordering::Equal;
    }
    match a.numer().sign().cmp(&b.numer().sign()) {
        Ordering::Equal => (a.numer() * b.denom()).cmp(&(b.numer() * a.denom())),
        other => other,
    }
}

/// Failure when validating a raw input polynomial before exact arithmetic.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PolyInputError {
    /// Input polynomial degree exceeded the allowed cap.
    DegreeCap { degree: usize, max_degree: usize },
    /// Coefficient at `coeff_index` was not a valid canonical rational.
    InvalidRational {
        coeff_index: usize,
        error: RationalError,
    },
}

/// Failure when clearing rational denominators into integer `i128` coefficients.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ClearDenomError {
    /// Formal degree exceeded the kernel degree cap.
    DegreeCap { degree: usize, max_degree: usize },
    /// Coefficient was not a valid canonical positive-denominator rational.
    InvalidRational {
        coeff_index: usize,
        error: RationalError,
    },
    /// A cleared integer coefficient exceeded `i128` range.
    WidthCap { coeff_index: usize },
}

/// Returns `true` iff `r` is the canonical zero `0/1` (never stripping malformed `0/0` or `0/-1`).
fn is_canonical_zero(r: &BigRational) -> bool {
    r.numer().is_zero() && r.denom().is_one()
}

impl RatPoly {
    /// Zero polynomial.
    pub fn zero() -> Self {
        Self { coeffs: Vec::new() }
    }

    /// Constant polynomial `c`. Only canonical `0/1` collapses to the zero polynomial;
    /// malformed raw zeros such as `0/0` are preserved so validation can refuse them.
    pub fn constant(c: BigRational) -> Self {
        if is_canonical_zero(&c) {
            Self::zero()
        } else {
            Self { coeffs: vec![c] }
        }
    }

    /// Constructs a polynomial from ascending rational coefficients, stripping
    /// trailing canonical `0/1` coefficients only.
    pub fn from_coeffs(mut coeffs: Vec<BigRational>) -> Self {
        while coeffs.last().is_some_and(is_canonical_zero) {
            coeffs.pop();
        }
        Self { coeffs }
    }

    /// Ascending rational coefficients with no trailing zeros.
    pub fn coeffs(&self) -> &[BigRational] {
        &self.coeffs
    }

    /// Returns `true` iff this polynomial is identically zero.
    pub fn is_zero(&self) -> bool {
        self.coeffs.is_empty()
    }

    /// Formal degree (`0` for constants and the zero polynomial).
    pub fn degree(&self) -> usize {
        self.coeffs.len().saturating_sub(1)
    }

    /// Number of stored coefficients (`0` for the zero polynomial).
    pub fn len(&self) -> usize {
        self.coeffs.len()
    }

    /// Returns `true` when `coeffs` is empty.
    pub fn is_empty(&self) -> bool {
        self.coeffs.is_empty()
    }

    /// Counts raw 64-bit limb words across every coefficient without running GCD
    /// or rational arithmetic (safe to call before validation or metering).
    pub fn raw_words(&self) -> u64 {
        let mut words = 1u64;
        for c in &self.coeffs {
            words = words.saturating_add(rational_words(c));
        }
        words
    }

    /// Validates `self` incrementally under `charge_extra_words`: first checks the
    /// degree cap in `O(1)`, then for each coefficient charges extra limb words
    /// above the 2-word baseline before running GCD validation.
    pub fn validate_input_metered<E>(
        &self,
        max_degree: usize,
        mut charge_extra_words: impl FnMut(u64) -> Result<(), E>,
    ) -> Result<(), Result<E, PolyInputError>> {
        let degree = self.degree();
        if !self.is_zero() && degree > max_degree {
            return Err(Err(PolyInputError::DegreeCap { degree, max_degree }));
        }
        for (idx, c) in self.coeffs.iter().enumerate() {
            let extra = rational_gcd_work(c).saturating_sub(2);
            if extra > 0 {
                charge_extra_words(extra).map_err(Ok)?;
            }
            validate_rational(c).map_err(|error| {
                Err(PolyInputError::InvalidRational {
                    coeff_index: idx,
                    error,
                })
            })?;
        }
        Ok(())
    }

    /// Validates that `self` has degree `<= max_degree` and every coefficient is a
    /// canonical positive-denominator reduced rational, returning total limb words.
    pub fn validate_input(&self, max_degree: usize) -> Result<u64, PolyInputError> {
        let degree = self.degree();
        if !self.is_zero() && degree > max_degree {
            return Err(PolyInputError::DegreeCap { degree, max_degree });
        }
        let mut words = 1u64;
        for (idx, c) in self.coeffs.iter().enumerate() {
            validate_rational(c).map_err(|error| PolyInputError::InvalidRational {
                coeff_index: idx,
                error,
            })?;
            words = words.saturating_add(rational_words(c));
        }
        Ok(words)
    }

    pub(crate) fn check_finite_coeffs(&self) -> Result<(), RationalError> {
        for c in &self.coeffs {
            validate_rational(c)?;
        }
        Ok(())
    }

    /// Checked pointwise addition `self + rhs`; returns `Err` on any non-canonical
    /// or zero-denominator raw rational coefficient instead of panicking.
    pub fn try_add(&self, rhs: &Self) -> Result<Self, RationalError> {
        self.check_finite_coeffs()?;
        rhs.check_finite_coeffs()?;
        Ok(self.add(rhs))
    }

    /// Checked pointwise subtraction `self - rhs`; returns `Err` on any non-canonical
    /// or zero-denominator raw rational coefficient instead of panicking.
    pub fn try_sub(&self, rhs: &Self) -> Result<Self, RationalError> {
        self.check_finite_coeffs()?;
        rhs.check_finite_coeffs()?;
        Ok(self.sub(rhs))
    }

    /// Checked scalar multiplication `s * self`; returns `Err` on any non-canonical
    /// or zero-denominator raw rational input instead of panicking.
    pub fn try_scale(&self, s: &BigRational) -> Result<Self, RationalError> {
        validate_rational(s)?;
        self.check_finite_coeffs()?;
        Ok(self.scale(s))
    }

    /// Checked polynomial multiplication `self * rhs`; returns `Err` on any
    /// non-canonical or zero-denominator raw rational coefficient instead of panicking.
    pub fn try_mul(&self, rhs: &Self) -> Result<Self, RationalError> {
        self.check_finite_coeffs()?;
        rhs.check_finite_coeffs()?;
        Ok(self.mul(rhs))
    }

    /// Checked formal derivative `d/du self(u)`; returns `Err` on any non-canonical
    /// or zero-denominator raw rational coefficient instead of panicking.
    pub fn try_derivative(&self) -> Result<Self, RationalError> {
        self.check_finite_coeffs()?;
        Ok(self.derivative())
    }

    /// Checked exact Horner evaluation at `u`; returns `Err` on any non-canonical
    /// or zero-denominator raw rational input instead of panicking.
    pub fn try_eval(&self, u: &BigRational) -> Result<BigRational, RationalError> {
        validate_rational(u)?;
        self.check_finite_coeffs()?;
        Ok(self.eval(u))
    }

    /// Checked exact definite integral `integral_0^1 p(u) du`; returns `Err` on any
    /// non-canonical or zero-denominator raw rational coefficient instead of panicking.
    pub fn try_mean(&self) -> Result<BigRational, RationalError> {
        self.check_finite_coeffs()?;
        Ok(self.mean())
    }

    /// Pointwise addition `self + rhs` on validated canonical polynomials.
    pub(crate) fn add(&self, rhs: &Self) -> Self {
        let n = self.coeffs.len().max(rhs.coeffs.len());
        let mut out = Vec::with_capacity(n);
        for i in 0..n {
            let a = self
                .coeffs
                .get(i)
                .cloned()
                .unwrap_or_else(BigRational::zero);
            let b = rhs.coeffs.get(i).cloned().unwrap_or_else(BigRational::zero);
            out.push(a + b);
        }
        Self::from_coeffs(out)
    }

    /// Pointwise subtraction `self - rhs` on validated canonical polynomials.
    pub(crate) fn sub(&self, rhs: &Self) -> Self {
        let n = self.coeffs.len().max(rhs.coeffs.len());
        let mut out = Vec::with_capacity(n);
        for i in 0..n {
            let a = self
                .coeffs
                .get(i)
                .cloned()
                .unwrap_or_else(BigRational::zero);
            let b = rhs.coeffs.get(i).cloned().unwrap_or_else(BigRational::zero);
            out.push(a - b);
        }
        Self::from_coeffs(out)
    }

    /// Scalar multiplication `s * self` on validated canonical inputs.
    pub(crate) fn scale(&self, s: &BigRational) -> Self {
        if s.is_zero() || self.is_zero() {
            return Self::zero();
        }
        Self::from_coeffs(self.coeffs.iter().map(|c| c * s).collect())
    }

    /// Polynomial multiplication `self * rhs` on validated canonical polynomials.
    pub(crate) fn mul(&self, rhs: &Self) -> Self {
        if self.is_zero() || rhs.is_zero() {
            return Self::zero();
        }
        let mut out = vec![BigRational::zero(); self.coeffs.len() + rhs.coeffs.len() - 1];
        for (i, a) in self.coeffs.iter().enumerate() {
            if a.is_zero() {
                continue;
            }
            for (j, b) in rhs.coeffs.iter().enumerate() {
                if !b.is_zero() {
                    out[i + j] = &out[i + j] + (a * b);
                }
            }
        }
        Self::from_coeffs(out)
    }

    /// Metered pointwise addition `self + rhs`, reserving quadratic operand-width
    /// work before each coefficient addition.
    pub(crate) fn add_metered<E>(
        &self,
        rhs: &Self,
        mut charge: impl FnMut(u64) -> Result<(), E>,
    ) -> Result<Self, E> {
        let n = self.coeffs.len().max(rhs.coeffs.len());
        let mut out = Vec::with_capacity(n);
        for i in 0..n {
            match (self.coeffs.get(i), rhs.coeffs.get(i)) {
                (Some(a), Some(b)) => {
                    let w = rational_words(a).saturating_add(rational_words(b));
                    charge(w.saturating_mul(w))?;
                    out.push(a + b);
                }
                (Some(a), None) => {
                    charge(rational_words(a))?;
                    out.push(a.clone());
                }
                (None, Some(b)) => {
                    charge(rational_words(b))?;
                    out.push(b.clone());
                }
                (None, None) => out.push(BigRational::zero()),
            }
        }
        Ok(Self::from_coeffs(out))
    }

    /// Metered pointwise subtraction `self - rhs`, reserving quadratic operand-width
    /// work before each coefficient subtraction.
    pub(crate) fn sub_metered<E>(
        &self,
        rhs: &Self,
        mut charge: impl FnMut(u64) -> Result<(), E>,
    ) -> Result<Self, E> {
        let n = self.coeffs.len().max(rhs.coeffs.len());
        let mut out = Vec::with_capacity(n);
        for i in 0..n {
            match (self.coeffs.get(i), rhs.coeffs.get(i)) {
                (Some(a), Some(b)) => {
                    let w = rational_words(a).saturating_add(rational_words(b));
                    charge(w.saturating_mul(w))?;
                    out.push(a - b);
                }
                (Some(a), None) => {
                    charge(rational_words(a))?;
                    out.push(a.clone());
                }
                (None, Some(b)) => {
                    charge(rational_words(b))?;
                    out.push(-b);
                }
                (None, None) => out.push(BigRational::zero()),
            }
        }
        Ok(Self::from_coeffs(out))
    }

    /// Metered scalar multiplication `s * self`, reserving quadratic operand-width
    /// work before each coefficient scaling.
    pub(crate) fn scale_metered<E>(
        &self,
        s: &BigRational,
        mut charge: impl FnMut(u64) -> Result<(), E>,
    ) -> Result<Self, E> {
        if s.is_zero() || self.is_zero() {
            return Ok(Self::zero());
        }
        let s_w = rational_words(s);
        let mut out = Vec::with_capacity(self.coeffs.len());
        for c in &self.coeffs {
            if c.is_zero() {
                out.push(BigRational::zero());
            } else {
                let w = rational_words(c).saturating_add(s_w);
                charge(w.saturating_mul(w))?;
                out.push(c * s);
            }
        }
        Ok(Self::from_coeffs(out))
    }

    /// Metered polynomial multiplication `self * rhs`, reserving quadratic work
    /// before every coefficient product and every evolving accumulator addition
    /// using the live intermediate denominator widths.
    pub(crate) fn mul_metered<E>(
        &self,
        rhs: &Self,
        mut charge: impl FnMut(u64) -> Result<(), E>,
    ) -> Result<Self, E> {
        if self.is_zero() || rhs.is_zero() {
            return Ok(Self::zero());
        }
        let mut out = vec![BigRational::zero(); self.coeffs.len() + rhs.coeffs.len() - 1];
        for (i, a) in self.coeffs.iter().enumerate() {
            if a.is_zero() {
                continue;
            }
            let a_w = rational_words(a);
            for (j, b) in rhs.coeffs.iter().enumerate() {
                if b.is_zero() {
                    continue;
                }
                let b_w = rational_words(b);
                let mul_w = a_w.saturating_add(b_w);
                charge(mul_w.saturating_mul(mul_w))?;
                let prod = a * b;
                let acc_w = rational_words(&out[i + j]);
                let prod_w = rational_words(&prod);
                let add_w = acc_w.saturating_add(prod_w);
                charge(add_w.saturating_mul(add_w))?;
                out[i + j] += prod;
            }
        }
        Ok(Self::from_coeffs(out))
    }

    /// Formal derivative `d/du self(u)` on a validated canonical polynomial.
    pub(crate) fn derivative(&self) -> Self {
        if self.coeffs.len() <= 1 {
            return Self::zero();
        }
        let mut out = Vec::with_capacity(self.coeffs.len() - 1);
        for (i, c) in self.coeffs.iter().enumerate().skip(1) {
            out.push(c * BigRational::from_integer(BigInt::from(i)));
        }
        Self::from_coeffs(out)
    }

    /// Metered formal derivative `d/du self(u)`, reserving quadratic operand-width
    /// work before each nonzero coefficient differentiation.
    pub(crate) fn derivative_metered<E>(
        &self,
        mut charge: impl FnMut(u64) -> Result<(), E>,
    ) -> Result<Self, E> {
        if self.coeffs.len() <= 1 {
            return Ok(Self::zero());
        }
        let mut out = Vec::with_capacity(self.coeffs.len() - 1);
        for (i, c) in self.coeffs.iter().enumerate().skip(1) {
            if c.is_zero() {
                out.push(BigRational::zero());
            } else {
                let w = rational_words(c).saturating_add(2);
                charge(w.saturating_mul(w))?;
                out.push(c * BigRational::from_integer(BigInt::from(i)));
            }
        }
        Ok(Self::from_coeffs(out))
    }

    /// Borrows the constant coefficient `p(0)` without cloning, or `None` for the zero polynomial.
    pub(crate) fn const_coeff(&self) -> Option<&BigRational> {
        self.coeffs.first()
    }

    /// Exact evaluation at `u = 0` in `O(1)` by reading the constant term directly
    /// without invoking Horner reductions over higher coefficients.
    pub(crate) fn eval_zero(&self) -> BigRational {
        self.coeffs
            .first()
            .cloned()
            .unwrap_or_else(BigRational::zero)
    }

    /// Metered evaluation at `u = 1` (`sum_i a_i`), reserving quadratic work
    /// using the live accumulator and coefficient widths before every addition.
    pub(crate) fn eval_one_metered<E>(
        &self,
        mut charge: impl FnMut(u64) -> Result<(), E>,
    ) -> Result<BigRational, E> {
        let mut acc = BigRational::zero();
        for c in &self.coeffs {
            if c.is_zero() {
                continue;
            }
            let w = rational_words(&acc).saturating_add(rational_words(c));
            charge(w.saturating_mul(w))?;
            acc += c;
        }
        Ok(acc)
    }

    /// Exact Horner evaluation at `u` on validated canonical inputs.
    pub(crate) fn eval(&self, u: &BigRational) -> BigRational {
        let mut acc = BigRational::zero();
        for c in self.coeffs.iter().rev() {
            acc = acc * u + c;
        }
        acc
    }

    /// Exact definite integral `integral_0^1 p(u) du = sum_n a_n / (n + 1)`
    /// on a validated canonical polynomial.
    pub(crate) fn mean(&self) -> BigRational {
        let mut acc = BigRational::zero();
        for (i, c) in self.coeffs.iter().enumerate() {
            acc += c / BigRational::from_integer(BigInt::from(i + 1));
        }
        acc
    }

    /// Metered definite integral `integral_0^1 p(u) du = sum_n a_n / (n + 1)`,
    /// reserving quadratic work before every division and growing-accumulator addition.
    pub(crate) fn mean_metered<E>(
        &self,
        mut charge: impl FnMut(u64) -> Result<(), E>,
    ) -> Result<BigRational, E> {
        let mut acc = BigRational::zero();
        for (i, c) in self.coeffs.iter().enumerate() {
            if c.is_zero() {
                continue;
            }
            let div_w = rational_words(c).saturating_add(2);
            charge(div_w.saturating_mul(div_w))?;
            let term = c / BigRational::from_integer(BigInt::from(i + 1));
            let add_w = rational_words(&acc).saturating_add(rational_words(&term));
            charge(add_w.saturating_mul(add_w))?;
            acc += term;
        }
        Ok(acc)
    }

    /// Clears denominators by the positive LCM and removes any common positive
    /// integer content, returning ascending `i128` coefficients representing a
    /// strictly positive rational multiple of `self`.
    ///
    /// Because the multiplier is strictly positive, the sign of the returned
    /// integer polynomial at every real `u` equals the sign of `self(u)`.
    pub fn to_primitive_i128(&self, max_degree: usize) -> Result<Vec<i128>, ClearDenomError> {
        match self
            .to_primitive_i128_metered(max_degree, |_| Ok::<(), core::convert::Infallible>(()))
        {
            Ok(v) => Ok(v),
            Err(Err(e)) => Err(e),
            Err(Ok(never)) => match never {},
        }
    }

    /// Metered variant of [`Self::to_primitive_i128`] that charges intermediate
    /// LCM and scaling limb work through `charge_words` and aborts early as soon
    /// as the partial LCM guarantees every nonzero primitive coefficient exceeds
    /// `i128`.
    pub fn to_primitive_i128_metered<B, F>(
        &self,
        max_degree: usize,
        mut charge_words: F,
    ) -> Result<Vec<i128>, Result<B, ClearDenomError>>
    where
        F: FnMut(u64) -> Result<(), B>,
    {
        if self.is_zero() {
            return Ok(Vec::new());
        }
        let degree = self.degree();
        if degree > max_degree {
            return Err(Err(ClearDenomError::DegreeCap { degree, max_degree }));
        }
        let mut first_nonzero: Option<usize> = None;
        let mut max_den_bits: u64 = 0;
        let mut gcd_num = BigInt::zero();
        for (idx, c) in self.coeffs.iter().enumerate() {
            // Reserve quadratic GCD validation work BEFORE invoking `validate_rational`.
            charge_words(rational_gcd_work(c)).map_err(Ok)?;
            validate_rational(c).map_err(|error| {
                Err(ClearDenomError::InvalidRational {
                    coeff_index: idx,
                    error,
                })
            })?;
            if !c.numer().is_zero() {
                if first_nonzero.is_none() {
                    first_nonzero = Some(idx);
                }
                max_den_bits = max_den_bits.max(c.denom().bits());
                if gcd_num.is_one() {
                    // Numerator content is already 1; short-circuit without
                    // invoking Stein's binary GCD on wide numerators.
                    continue;
                }
                let num_words = c.numer().bits().div_ceil(64).max(1);
                if gcd_num.is_zero() {
                    charge_words(num_words).map_err(Ok)?;
                    gcd_num = c.numer().abs();
                } else if c.numer().bits() == 1 {
                    // Nonzero integer with bit length 1 has |n| == 1.
                    gcd_num = BigInt::one();
                } else {
                    let gcd_words = gcd_num.bits().div_ceil(64).max(1);
                    // Stein's binary GCD in num-bigint is quadratic in the
                    // wider operand even when the other operand is narrow.
                    let sum_w = num_words.saturating_add(gcd_words);
                    charge_words(sum_w.saturating_mul(sum_w)).map_err(Ok)?;
                    let mag = c.numer().abs();
                    gcd_num = gcd_num.gcd(&mag);
                }
            }
        }
        let Some(first_nz) = first_nonzero else {
            return Ok(Vec::new());
        };

        // For canonical reduced a_k/b_k, gcd_k(a_k * (L / b_k)) == gcd_k(|a_k|),
        // because every prime factor p^e || L appears with multiplicity 0 in L/b_j
        // and multiplicity 0 in a_j for the index j achieving v_p(b_j) = e.
        // Thus c_k = (a_k / gcd_num) * (L / b_k).
        // First reject quotients guaranteed to exceed |i128::MIN| = 2^127 by bit
        // length before dividing, reserve conservative division limb work, and
        // cache each reduced i128 numerator to avoid repeating the division later.
        let gcd_is_one = gcd_num.is_one();
        let gcd_bits = gcd_num.bits();
        let gcd_words = gcd_bits.div_ceil(64).max(1);
        let mut reduced_nums = vec![0i128; self.coeffs.len()];
        for (idx, c) in self.coeffs.iter().enumerate() {
            if !c.numer().is_zero() {
                let num_bits = c.numer().bits();
                if num_bits > gcd_bits.saturating_add(128) {
                    return Err(Err(ClearDenomError::WidthCap { coeff_index: idx }));
                }
                if gcd_is_one {
                    let Some(val) = c.numer().to_i128() else {
                        return Err(Err(ClearDenomError::WidthCap { coeff_index: idx }));
                    };
                    reduced_nums[idx] = val;
                } else {
                    let num_words = num_bits.div_ceil(64).max(1);
                    let sum_w = num_words.saturating_add(gcd_words);
                    charge_words(sum_w.saturating_mul(sum_w)).map_err(Ok)?;
                    let reduced = c.numer() / &gcd_num;
                    let Some(val) = reduced.to_i128() else {
                        return Err(Err(ClearDenomError::WidthCap { coeff_index: idx }));
                    };
                    reduced_nums[idx] = val;
                }
            }
        }

        // Compute denominator LCM while metering quadratic Stein GCD/LCM work
        // and initializing from the first nontrivial denominator (avoiding
        // `lcm(1, wide)`). Abort as soon as L / max_j(b_j) > 2^128 guarantees
        // WidthCap for every nonzero term.
        let lcm_bit_cap = max_den_bits.saturating_add(128);
        let mut lcm_acc: Option<BigInt> = None;
        for c in &self.coeffs {
            if c.numer().is_zero() || c.denom().is_one() {
                continue;
            }
            let den_words = c.denom().bits().div_ceil(64).max(1);
            match lcm_acc {
                None => {
                    charge_words(den_words).map_err(Ok)?;
                    lcm_acc = Some(c.denom().clone());
                }
                Some(ref mut cur) => {
                    let lcm_words = cur.bits().div_ceil(64).max(1);
                    let sum_w = lcm_words.saturating_add(den_words);
                    charge_words(sum_w.saturating_mul(sum_w)).map_err(Ok)?;
                    *cur = cur.lcm(c.denom());
                    if cur.bits() > lcm_bit_cap {
                        return Err(Err(ClearDenomError::WidthCap {
                            coeff_index: first_nz,
                        }));
                    }
                }
            }
        }
        let lcm = lcm_acc.unwrap_or_else(BigInt::one);

        let lcm_bits = lcm.bits();
        let lcm_words = lcm_bits.div_ceil(64).max(1);
        let mut out = Vec::with_capacity(self.coeffs.len());
        for (idx, c) in self.coeffs.iter().enumerate() {
            if c.numer().is_zero() {
                out.push(0i128);
                continue;
            }
            let den_bits = c.denom().bits();
            // Since |reduced_nums[idx]| >= 1, lcm / denom > 2^127 guarantees overflow.
            if lcm_bits > den_bits.saturating_add(128) {
                return Err(Err(ClearDenomError::WidthCap { coeff_index: idx }));
            }
            let primitive = if c.denom().is_one() {
                let mul_w = lcm_words.saturating_add(2);
                charge_words(mul_w.saturating_mul(mul_w)).map_err(Ok)?;
                BigInt::from(reduced_nums[idx]) * &lcm
            } else {
                let den_words = den_bits.div_ceil(64).max(1);
                let sum_w = lcm_words.saturating_add(den_words);
                let factor_words = lcm_words.saturating_sub(den_words).saturating_add(2);
                let div_and_mul_work = sum_w
                    .saturating_mul(sum_w)
                    .saturating_add(2u64.saturating_mul(factor_words));
                charge_words(div_and_mul_work).map_err(Ok)?;
                let factor = &lcm / c.denom();
                BigInt::from(reduced_nums[idx]) * factor
            };
            let v = primitive
                .to_i128()
                .ok_or(Err(ClearDenomError::WidthCap { coeff_index: idx }))?;
            out.push(v);
        }
        Ok(out)
    }
}

/// Pair of rational polynomials `(p_1(u), p_2(u))` in `R^2`.
pub type PolyPair = [RatPoly; 2];

/// Constructs a reduced `BigRational` from signed `i64` numerator and denominator.
///
/// Returns `Err(RationalError::ZeroDenominator)` when `den == 0`.
pub fn try_rat(num: i64, den: i64) -> Result<BigRational, RationalError> {
    if den == 0 {
        return Err(RationalError::ZeroDenominator);
    }
    Ok(BigRational::new(BigInt::from(num), BigInt::from(den)))
}

/// Constructs a reduced `BigRational` from signed `i128` numerator and denominator.
///
/// Returns `Err(RationalError::ZeroDenominator)` when `den == 0`.
pub fn try_rat128(num: i128, den: i128) -> Result<BigRational, RationalError> {
    if den == 0 {
        return Err(RationalError::ZeroDenominator);
    }
    Ok(BigRational::new(BigInt::from(num), BigInt::from(den)))
}

/// Internal helper to construct a reduced `BigRational` from nonzero `i64` denominator.
pub(crate) fn rat(num: i64, den: i64) -> BigRational {
    BigRational::new(BigInt::from(num), BigInt::from(den))
}

/// Internal helper to construct a reduced `BigRational` from nonzero `i128` denominator.
pub(crate) fn rat128(num: i128, den: i128) -> BigRational {
    BigRational::new(BigInt::from(num), BigInt::from(den))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn mean_derivative_and_clear_denom_match_exact_identities() {
        // p(u) = 1/3 + 1/2 u - 5/6 u^2
        let p = RatPoly::from_coeffs(vec![rat(1, 3), rat(1, 2), rat(-5, 6)]);
        // integral_0^1 p = 1/3 + 1/4 - 5/18 = (12 + 9 - 10)/36 = 11/36
        assert_eq!(p.mean(), rat(11, 36));
        // p'(u) = 1/2 - 5/3 u
        assert_eq!(
            p.derivative(),
            RatPoly::from_coeffs(vec![rat(1, 2), rat(-5, 3)])
        );
        // primitive integer multiple: 6 * p(u) = 2 + 3u - 5u^2
        assert_eq!(p.to_primitive_i128(32).unwrap(), vec![2, 3, -5]);
        assert_eq!(p.eval(&rat(1, 1)), rat(0, 1));
    }
}
