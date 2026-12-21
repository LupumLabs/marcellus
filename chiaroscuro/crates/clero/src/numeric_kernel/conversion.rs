use std::cmp::Ordering;
use std::num::NonZeroU128;

use scuro::Decimal;

use super::{Binary64Scalar, NumericFailure};
use crate::PreparedScalarFormat;

/// Exact conversion error as a fraction of one source-binade ULP.
///
/// The denominator is non-zero and the reduced fraction lies in `0..=1/2`.
/// The ULP is the binary spacing at the exact value's exponent before rounding;
/// this remains unambiguous when rounding crosses a binade boundary.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct BinaryRoundingError {
    numerator: u128,
    denominator: NonZeroU128,
}

impl BinaryRoundingError {
    pub const ZERO: Self = Self {
        numerator: 0,
        denominator: NonZeroU128::MIN,
    };

    pub(crate) fn new(numerator: u128, denominator: u128) -> Option<Self> {
        let denominator = NonZeroU128::new(denominator)?;
        if numerator > denominator.get() || numerator > denominator.get() - numerator {
            return None;
        }
        if numerator == 0 {
            return Some(Self::ZERO);
        }
        let divisor = greatest_common_divisor(numerator, denominator.get());
        Some(Self {
            numerator: numerator / divisor,
            denominator: NonZeroU128::new(denominator.get() / divisor)?,
        })
    }

    #[must_use]
    pub const fn numerator(self) -> u128 {
        self.numerator
    }

    #[must_use]
    pub const fn denominator(self) -> NonZeroU128 {
        self.denominator
    }

    #[must_use]
    pub const fn is_exact(self) -> bool {
        self.numerator == 0
    }
}

impl Default for BinaryRoundingError {
    fn default() -> Self {
        Self::ZERO
    }
}

impl PartialOrd for BinaryRoundingError {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for BinaryRoundingError {
    fn cmp(&self, other: &Self) -> Ordering {
        compare_fractions(
            self.numerator,
            self.denominator.get(),
            other.numerator,
            other.denominator.get(),
        )
    }
}

const fn greatest_common_divisor(mut left: u128, mut right: u128) -> u128 {
    while right != 0 {
        let remainder = left % right;
        left = right;
        right = remainder;
    }
    left
}

fn compare_fractions(
    mut left_numerator: u128,
    mut left_denominator: u128,
    mut right_numerator: u128,
    mut right_denominator: u128,
) -> Ordering {
    let mut reverse = false;
    loop {
        let quotient_order =
            (left_numerator / left_denominator).cmp(&(right_numerator / right_denominator));
        if quotient_order != Ordering::Equal {
            return if reverse {
                quotient_order.reverse()
            } else {
                quotient_order
            };
        }

        let left_remainder = left_numerator % left_denominator;
        let right_remainder = right_numerator % right_denominator;
        match (left_remainder == 0, right_remainder == 0) {
            (true, true) => return Ordering::Equal,
            (true, false) => {
                return if reverse {
                    Ordering::Greater
                } else {
                    Ordering::Less
                };
            }
            (false, true) => {
                return if reverse {
                    Ordering::Less
                } else {
                    Ordering::Greater
                };
            }
            (false, false) => {}
        }

        (left_numerator, left_denominator) = (left_denominator, left_remainder);
        (right_numerator, right_denominator) = (right_denominator, right_remainder);
        reverse = !reverse;
    }
}

pub(crate) fn decimal_rounding_error(
    value: Decimal,
    format: PreparedScalarFormat,
) -> Result<BinaryRoundingError, NumericFailure> {
    match format {
        PreparedScalarFormat::Binary32 => decimal_to_binary32(value).map(|(_, error)| error),
        PreparedScalarFormat::Binary64 => decimal_to_binary64(value).map(|(_, error)| error),
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct BinaryComponents {
    negative: bool,
    exponent: i32,
    significand: u64,
    rounding_error: BinaryRoundingError,
}

/// Converts the exact decimal ratio `numerator / denominator` (`denominator > 0`)
/// directly to a finite [`Binary64Scalar`] using one nearest-even rounding step.
pub(crate) fn decimal_ratio_to_binary64(
    numerator: Decimal,
    denominator: Decimal,
) -> Option<Binary64Scalar> {
    if denominator <= Decimal::ZERO {
        return None;
    }
    let num = SignedWide::from_scaled_decimal(numerator);
    let den = SignedWide::from_scaled_decimal(denominator);
    signed_wide_ratio_to_binary64(num, den)
}

/// Computes `(curr_num / curr_den) - (prev_num / prev_den)` using exact wide
/// cross-products (`(curr_num * prev_den - prev_num * curr_den) / (curr_den * prev_den)`)
/// with a single final nearest-even rounding to [`Binary64Scalar`], avoiding
/// catastrophic cancellation when the two individual `binary64` ratios coincide.
pub(crate) fn decimal_ratio_diff_to_binary64(
    curr_num: Decimal,
    curr_den: Decimal,
    prev_num: Decimal,
    prev_den: Decimal,
) -> Option<Binary64Scalar> {
    if curr_den <= Decimal::ZERO || prev_den <= Decimal::ZERO {
        return None;
    }
    signed_wide_ratio_diff_to_binary64(
        SignedWide::from_scaled_decimal(curr_num),
        SignedWide::from_scaled_decimal(curr_den),
        SignedWide::from_scaled_decimal(prev_num),
        SignedWide::from_scaled_decimal(prev_den),
    )
}

/// Computes `(curr_num / curr_den) - (prev_num / prev_den)` for `10^28`-scaled
/// exact wide integers with a single final nearest-even rounding to
/// [`Binary64Scalar`].
pub(crate) fn signed_wide_ratio_diff_to_binary64(
    curr_num: SignedWide,
    curr_den: SignedWide,
    prev_num: SignedWide,
    prev_den: SignedWide,
) -> Option<Binary64Scalar> {
    if !curr_den.is_positive() || !prev_den.is_positive() {
        return None;
    }
    let cross_num = curr_num.mul(&prev_den).sub(&prev_num.mul(&curr_den));
    let cross_den = curr_den.mul(&prev_den);
    signed_wide_ratio_to_binary64(cross_num, cross_den)
}

/// Exact signed wide integer for single-rounding rational-to-binary64 arithmetic.
///
/// Supports products of two `10^28`-scaled `Decimal` values (`< 2^381` bits)
/// and normalization shifts up to `763` bits inside a 1024-bit magnitude.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct SignedWide {
    negative: bool,
    mag: U1024,
}

impl SignedWide {
    pub(crate) const ZERO: Self = Self {
        negative: false,
        mag: U1024::ZERO,
    };

    pub(crate) fn from_usize(value: usize) -> Self {
        Self {
            negative: false,
            mag: U1024::from_u128(value as u128),
        }
    }

    pub(crate) fn from_scaled_decimal(value: Decimal) -> Self {
        if value.is_zero() {
            return Self::ZERO;
        }
        let mut mag = U1024::from_u128(value.mantissa().unsigned_abs());
        let shift = 28_u32.saturating_sub(value.scale());
        if shift > 0 {
            mag.mul_pow10(shift);
        }
        Self {
            negative: value.is_sign_negative(),
            mag,
        }
    }

    pub(crate) const fn is_zero(&self) -> bool {
        self.mag.is_zero()
    }

    pub(crate) const fn is_positive(&self) -> bool {
        !self.negative && !self.mag.is_zero()
    }

    pub(crate) const fn is_negative(&self) -> bool {
        self.negative && !self.mag.is_zero()
    }

    /// Converts a `10^28`-scaled exact integer back into a `Decimal` when it is
    /// representable without rounding or overflow.
    pub(crate) fn to_exact_decimal(self) -> Option<Decimal> {
        if self.is_zero() {
            return Some(Decimal::ZERO);
        }
        let mut mag = self.mag;
        let mut scale = 28_u32;
        while scale > 0 {
            let (quot, rem) = mag.div_rem_u64(10);
            if rem != 0 {
                break;
            }
            mag = quot;
            scale -= 1;
        }
        if (mag.0[1] >> 32) != 0 || mag.0[2..].iter().any(|&limb| limb != 0) {
            return None;
        }
        #[allow(clippy::cast_possible_truncation)]
        let lo = mag.0[0] as u32;
        #[allow(clippy::cast_possible_truncation)]
        let mid = (mag.0[0] >> 32) as u32;
        #[allow(clippy::cast_possible_truncation)]
        let hi = mag.0[1] as u32;
        Some(Decimal::from_parts(lo, mid, hi, self.negative, scale))
    }

    pub(crate) const fn abs(self) -> Self {
        Self {
            negative: false,
            mag: self.mag,
        }
    }

    pub(crate) fn add(&self, rhs: &Self) -> Self {
        if self.is_zero() {
            return *rhs;
        }
        if rhs.is_zero() {
            return *self;
        }
        if self.negative == rhs.negative {
            let mut mag = self.mag;
            mag.add_assign(&rhs.mag);
            Self {
                negative: self.negative,
                mag,
            }
        } else {
            match self.mag.cmp(&rhs.mag) {
                Ordering::Equal => Self::ZERO,
                Ordering::Greater => {
                    let mut mag = self.mag;
                    mag.sub_assign(&rhs.mag);
                    Self {
                        negative: self.negative,
                        mag,
                    }
                }
                Ordering::Less => {
                    let mut mag = rhs.mag;
                    mag.sub_assign(&self.mag);
                    Self {
                        negative: rhs.negative,
                        mag,
                    }
                }
            }
        }
    }

    pub(crate) fn sub(&self, rhs: &Self) -> Self {
        let negated = if rhs.is_zero() {
            Self::ZERO
        } else {
            Self {
                negative: !rhs.negative,
                mag: rhs.mag,
            }
        };
        self.add(&negated)
    }

    pub(crate) fn mul(&self, rhs: &Self) -> Self {
        if self.is_zero() || rhs.is_zero() {
            return Self::ZERO;
        }
        Self {
            negative: self.negative ^ rhs.negative,
            mag: self.mag.mul(&rhs.mag),
        }
    }
}

/// Converts the exact rational `numerator / denominator` (`denominator > 0`)
/// directly to a finite [`Binary64Scalar`] with one nearest-even rounding step.
pub(crate) fn signed_wide_ratio_to_binary64(
    numerator: SignedWide,
    denominator: SignedWide,
) -> Option<Binary64Scalar> {
    if !denominator.is_positive() {
        return None;
    }
    if numerator.is_zero() {
        return Some(Binary64Scalar::ZERO);
    }

    let num = numerator.mag;
    let den = denominator.mag;
    let mut exponent = u1024_floor_binary_exponent(&num, &den)?;
    let (norm_num, norm_den) = if exponent >= 0 {
        let shift = u32::try_from(exponent).ok()?;
        (num, den.shl(shift)?)
    } else {
        (num.shl(exponent.unsigned_abs())?, den)
    };

    let mut remainder = norm_num;
    remainder.sub_assign(&norm_den);
    let mut significand = 1_u64 << 52;
    for bit in (0_u32..52).rev() {
        remainder = remainder.shl(1)?;
        if remainder >= norm_den {
            remainder.sub_assign(&norm_den);
            significand |= 1_u64 << bit;
        }
    }

    let twice_rem = remainder.shl(1)?;
    let round_up = match twice_rem.cmp(&norm_den) {
        Ordering::Greater => true,
        Ordering::Equal => (significand & 1) == 1,
        Ordering::Less => false,
    };
    if round_up {
        significand = significand.checked_add(1)?;
        if significand == (1_u64 << 53) {
            significand >>= 1;
            exponent = exponent.checked_add(1)?;
        }
    }

    let biased_exponent = u64::try_from(exponent.checked_add(1023)?)
        .ok()
        .filter(|exp| (1..=2046).contains(exp))?;
    let fraction = significand & ((1_u64 << 52) - 1);
    let sign = u64::from(numerator.negative) << 63;
    Binary64Scalar::try_new(f64::from_bits(sign | (biased_exponent << 52) | fraction))
}

/// Fixed 1024-bit unsigned integer (little-endian 64-bit limbs) for exact
/// rational and cross-product normalization.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct U1024([u64; 16]);

impl U1024 {
    const ZERO: Self = Self([0; 16]);

    #[allow(clippy::cast_possible_truncation)]
    const fn from_u128(value: u128) -> Self {
        let mut limbs = [0; 16];
        limbs[0] = value as u64;
        limbs[1] = (value >> 64) as u64;
        Self(limbs)
    }

    const fn is_zero(&self) -> bool {
        let mut idx = 0;
        while idx < 16 {
            if self.0[idx] != 0 {
                return false;
            }
            idx += 1;
        }
        true
    }

    fn bit_len(&self) -> u32 {
        for idx in (0..16).rev() {
            if self.0[idx] != 0 {
                #[allow(clippy::cast_possible_truncation)]
                return (idx as u32) * 64 + (64 - self.0[idx].leading_zeros());
            }
        }
        0
    }

    fn mul_pow10(&mut self, power: u32) {
        for _ in 0..power {
            let mut carry = 0_u128;
            for limb in &mut self.0 {
                let prod = u128::from(*limb) * 10 + carry;
                #[allow(clippy::cast_possible_truncation)]
                {
                    *limb = prod as u64;
                }
                carry = prod >> 64;
            }
            debug_assert_eq!(carry, 0);
        }
    }

    fn add_assign(&mut self, rhs: &Self) {
        let mut carry = 0_u64;
        for idx in 0..16 {
            let (s1, c1) = self.0[idx].overflowing_add(rhs.0[idx]);
            let (s2, c2) = s1.overflowing_add(carry);
            self.0[idx] = s2;
            carry = u64::from(c1 || c2);
        }
        debug_assert_eq!(carry, 0);
    }

    fn mul(&self, rhs: &Self) -> Self {
        let mut out = Self::ZERO;
        for i in 0..16 {
            if self.0[i] == 0 {
                continue;
            }
            let mut carry = 0_u128;
            for j in 0..(16 - i) {
                let prod =
                    u128::from(self.0[i]) * u128::from(rhs.0[j]) + u128::from(out.0[i + j]) + carry;
                #[allow(clippy::cast_possible_truncation)]
                {
                    out.0[i + j] = prod as u64;
                }
                carry = prod >> 64;
            }
            debug_assert_eq!(carry, 0);
        }
        out
    }

    fn shl(&self, bits: u32) -> Option<Self> {
        if bits == 0 || self.is_zero() {
            return Some(*self);
        }
        if self.bit_len().checked_add(bits)? > 1024 {
            return None;
        }
        let word_shift = usize::try_from(bits / 64).ok()?;
        let bit_shift = bits % 64;
        let mut out = Self::ZERO;
        for (idx, &limb) in self.0.iter().enumerate() {
            if limb == 0 {
                continue;
            }
            let target = idx + word_shift;
            out.0[target] |= limb << bit_shift;
            if bit_shift != 0 && target + 1 < 16 {
                out.0[target + 1] |= limb >> (64 - bit_shift);
            }
        }
        Some(out)
    }

    fn sub_assign(&mut self, rhs: &Self) {
        let mut borrow = 0_u64;
        for idx in 0..16 {
            let (diff1, b1) = self.0[idx].overflowing_sub(rhs.0[idx]);
            let (diff2, b2) = diff1.overflowing_sub(borrow);
            self.0[idx] = diff2;
            borrow = u64::from(b1 || b2);
        }
        debug_assert_eq!(borrow, 0);
    }

    fn div_rem_u64(&self, divisor: u64) -> (Self, u64) {
        let mut quotient = [0_u64; 16];
        let mut remainder: u128 = 0;
        let d = u128::from(divisor);
        for idx in (0..16).rev() {
            let cur = (remainder << 64) | u128::from(self.0[idx]);
            #[allow(clippy::cast_possible_truncation)]
            {
                quotient[idx] = (cur / d) as u64;
            }
            remainder = cur % d;
        }
        #[allow(clippy::cast_possible_truncation)]
        (Self(quotient), remainder as u64)
    }
}

impl Ord for U1024 {
    fn cmp(&self, other: &Self) -> Ordering {
        for idx in (0..16).rev() {
            let ord = self.0[idx].cmp(&other.0[idx]);
            if ord != Ordering::Equal {
                return ord;
            }
        }
        Ordering::Equal
    }
}

impl PartialOrd for U1024 {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

fn u1024_floor_binary_exponent(numerator: &U1024, denominator: &U1024) -> Option<i32> {
    if numerator.is_zero() || denominator.is_zero() {
        return None;
    }
    let num_exp = i32::try_from(numerator.bit_len().checked_sub(1)?).ok()?;
    let den_exp = i32::try_from(denominator.bit_len().checked_sub(1)?).ok()?;
    let mut exponent = num_exp.checked_sub(den_exp)?;
    let below = if exponent >= 0 {
        *numerator < denominator.shl(u32::try_from(exponent).ok()?)?
    } else {
        numerator.shl(exponent.unsigned_abs())? < *denominator
    };
    if below {
        exponent = exponent.checked_sub(1)?;
    }
    Some(exponent)
}

pub(super) fn decimal_to_binary32(
    value: Decimal,
) -> Result<(f32, BinaryRoundingError), NumericFailure> {
    if value.is_zero() {
        return Ok((0.0, BinaryRoundingError::ZERO));
    }
    let components = binary_components(value, 24).ok_or(NumericFailure::DecimalConversion)?;
    let biased_exponent = u32::try_from(components.exponent + 127)
        .ok()
        .filter(|exponent| (1..=254).contains(exponent))
        .ok_or(NumericFailure::DecimalConversion)?;
    let fraction = u32::try_from(components.significand & ((1_u64 << 23) - 1))
        .map_err(|_| NumericFailure::DecimalConversion)?;
    let sign = u32::from(components.negative) << 31;
    Ok((
        f32::from_bits(sign | (biased_exponent << 23) | fraction),
        components.rounding_error,
    ))
}

pub(super) fn decimal_to_binary64(
    value: Decimal,
) -> Result<(f64, BinaryRoundingError), NumericFailure> {
    if value.is_zero() {
        return Ok((0.0, BinaryRoundingError::ZERO));
    }
    let components = binary_components(value, 53).ok_or(NumericFailure::DecimalConversion)?;
    let biased_exponent = u64::try_from(components.exponent + 1023)
        .ok()
        .filter(|exponent| (1..=2046).contains(exponent))
        .ok_or(NumericFailure::DecimalConversion)?;
    let fraction = components.significand & ((1_u64 << 52) - 1);
    let sign = u64::from(components.negative) << 63;
    Ok((
        f64::from_bits(sign | (biased_exponent << 52) | fraction),
        components.rounding_error,
    ))
}

fn binary_components(value: Decimal, precision: u32) -> Option<BinaryComponents> {
    // Decimal's 96-bit coefficient and scale at most 28 keep the normalized
    // rational and each doubled remainder inside u128.
    let numerator = value.mantissa().unsigned_abs();
    let denominator = 10_u128.checked_pow(value.scale())?;
    let mut exponent = floor_binary_exponent(numerator, denominator)?;
    let (normalized_numerator, normalized_denominator) = if exponent >= 0 {
        (
            numerator,
            denominator.checked_shl(u32::try_from(exponent).ok()?)?,
        )
    } else {
        (numerator.checked_shl(exponent.unsigned_abs())?, denominator)
    };
    if normalized_numerator < normalized_denominator
        || normalized_numerator >= normalized_denominator.checked_mul(2)?
    {
        return None;
    }

    let mut remainder = normalized_numerator - normalized_denominator;
    let mut significand = 1_u64.checked_shl(precision.checked_sub(1)?)?;
    for bit in (0..precision - 1).rev() {
        remainder = remainder.checked_mul(2)?;
        if remainder >= normalized_denominator {
            remainder -= normalized_denominator;
            significand |= 1_u64.checked_shl(bit)?;
        }
    }

    let half_comparison = remainder.cmp(&(normalized_denominator - remainder));
    let round_up = half_comparison.is_gt() || (half_comparison.is_eq() && significand & 1 == 1);
    let rounding_error = BinaryRoundingError::new(
        if round_up {
            normalized_denominator - remainder
        } else {
            remainder
        },
        normalized_denominator,
    )?;
    if round_up {
        significand = significand.checked_add(1)?;
        if significand == 1_u64.checked_shl(precision)? {
            significand >>= 1;
            exponent = exponent.checked_add(1)?;
        }
    }

    Some(BinaryComponents {
        negative: value.is_sign_negative(),
        exponent,
        significand,
        rounding_error,
    })
}

fn floor_binary_exponent(numerator: u128, denominator: u128) -> Option<i32> {
    if numerator == 0 || denominator == 0 {
        return None;
    }
    let numerator_exponent = i32::try_from(u128::BITS - 1 - numerator.leading_zeros()).ok()?;
    let denominator_exponent = i32::try_from(u128::BITS - 1 - denominator.leading_zeros()).ok()?;
    let mut exponent = numerator_exponent.checked_sub(denominator_exponent)?;
    let below_candidate = if exponent >= 0 {
        numerator < denominator.checked_shl(u32::try_from(exponent).ok()?)?
    } else {
        numerator.checked_shl(exponent.unsigned_abs())? < denominator
    };
    if below_candidate {
        exponent = exponent.checked_sub(1)?;
    }
    Some(exponent)
}

#[cfg(test)]
mod tests {
    use proptest::prelude::*;

    use super::*;

    #[test]
    fn rounding_errors_are_reduced_and_bounded_by_half_an_ulp() {
        assert_eq!(
            BinaryRoundingError::new(20, 100),
            Some(BinaryRoundingError {
                numerator: 1,
                denominator: NonZeroU128::new(5).unwrap(),
            })
        );
        assert_eq!(
            BinaryRoundingError::new(0, 100),
            Some(BinaryRoundingError::ZERO)
        );
        assert_eq!(BinaryRoundingError::new(51, 100), None);
        assert_eq!(BinaryRoundingError::new(101, 100), None);
        assert_eq!(BinaryRoundingError::new(0, 0), None);

        let large_denominator = 10_u128.pow(28);
        assert!(
            BinaryRoundingError::new(large_denominator / 2 - 1, large_denominator).unwrap()
                < BinaryRoundingError::new(large_denominator / 2, large_denominator).unwrap()
        );
    }

    proptest! {
        #[test]
        fn continued_fraction_order_matches_bounded_cross_products(
            left_denominator in 1_u64..=u64::MAX,
            right_denominator in 1_u64..=u64::MAX,
            left_seed in any::<u64>(),
            right_seed in any::<u64>(),
        ) {
            let left_numerator = left_seed % (left_denominator / 2 + 1);
            let right_numerator = right_seed % (right_denominator / 2 + 1);
            let left = BinaryRoundingError::new(
                u128::from(left_numerator),
                u128::from(left_denominator),
            ).unwrap();
            let right = BinaryRoundingError::new(
                u128::from(right_numerator),
                u128::from(right_denominator),
            ).unwrap();
            let expected = (u128::from(left_numerator) * u128::from(right_denominator))
                .cmp(&(u128::from(right_numerator) * u128::from(left_denominator)));

            prop_assert_eq!(left.cmp(&right), expected);
        }
    }

    #[test]
    fn decimal_ratio_to_binary64_avoids_decimal_underflow_and_overflow() {
        let tiny_a = Decimal::new(1, 20);
        let tiny_b = Decimal::new(2, 20);
        let huge = Decimal::from(10_000_000_000_i64);

        let ratio_a = decimal_ratio_to_binary64(tiny_a, huge).unwrap().get();
        let ratio_b = decimal_ratio_to_binary64(tiny_b, huge).unwrap().get();
        assert!((ratio_a - 1e-30).abs() <= 1e-44);
        assert!((ratio_b - 2e-30).abs() <= 1e-44);
        assert!(ratio_a > 0.0 && ratio_a < ratio_b);

        let neg_tiny = decimal_ratio_to_binary64(-tiny_a, huge).unwrap().get();
        assert!((neg_tiny + 1e-30).abs() <= 1e-44);

        let large_ratio = decimal_ratio_to_binary64(Decimal::MAX, Decimal::new(1, 28))
            .unwrap()
            .get();
        assert!(large_ratio.is_finite());
        assert!(large_ratio > 7.9e56 && large_ratio < 8.0e56);

        assert_eq!(
            decimal_ratio_to_binary64(Decimal::ZERO, Decimal::ONE),
            Some(Binary64Scalar::ZERO)
        );
        assert_eq!(decimal_ratio_to_binary64(Decimal::ONE, Decimal::ZERO), None);
        assert_eq!(decimal_ratio_to_binary64(Decimal::ONE, -Decimal::ONE), None);

        // Ratio diff avoids cancellation when individual binary64 ratios coincide at 0.1.
        let rev = Decimal::from(100_000_000_000_000_000_i64);
        let op_prev = Decimal::from(10_000_000_000_000_000_i64);
        let op_curr = Decimal::from(10_000_000_000_000_001_i64);
        let diff = decimal_ratio_diff_to_binary64(op_curr, rev, op_prev, rev)
            .unwrap()
            .get();
        assert!((diff - 1e-17).abs() <= 1e-31);
    }
}
