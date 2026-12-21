use std::cmp::Ordering;

use scuro::{Currency, Decimal, Money, NonNegativeMoney, OutstandingShares, ShareQuantity};
use serde::de::Error as _;
use serde::{Deserialize, Deserializer, Serialize, Serializer};

pub(crate) fn serialize<S>(value: &Decimal, serializer: S) -> Result<S::Ok, S::Error>
where
    S: Serializer,
{
    rust_decimal::serde::str::serialize(value, serializer)
}

pub(crate) fn deserialize<'de, D>(deserializer: D) -> Result<Decimal, D::Error>
where
    D: Deserializer<'de>,
{
    let raw = String::deserialize(deserializer)?;
    Decimal::from_str_exact(&raw)
        .map_err(|err| D::Error::custom(format!("invalid exact decimal: {err}")))
}

pub(crate) mod money {
    use super::{Currency, Decimal, Deserialize, Deserializer, Money, Serialize, Serializer};

    pub(crate) fn serialize<S>(value: &Money, serializer: S) -> Result<S::Ok, S::Error>
    where
        S: Serializer,
    {
        value.serialize(serializer)
    }

    pub(crate) fn deserialize<'de, D>(deserializer: D) -> Result<Money, D::Error>
    where
        D: Deserializer<'de>,
    {
        #[derive(Deserialize)]
        #[serde(deny_unknown_fields)]
        struct ExactMoney {
            #[serde(with = "super")]
            amount: Decimal,
            currency: Currency,
        }
        let raw = ExactMoney::deserialize(deserializer)?;
        Ok(Money::new(raw.amount, raw.currency))
    }
}

pub(crate) mod non_negative_money {
    use serde::de::Error as _;

    use super::{Deserializer, NonNegativeMoney, Serialize, Serializer};

    pub(crate) fn serialize<S>(value: &NonNegativeMoney, serializer: S) -> Result<S::Ok, S::Error>
    where
        S: Serializer,
    {
        value.serialize(serializer)
    }

    pub(crate) fn deserialize<'de, D>(deserializer: D) -> Result<NonNegativeMoney, D::Error>
    where
        D: Deserializer<'de>,
    {
        let money = super::money::deserialize(deserializer)?;
        NonNegativeMoney::try_from(money).map_err(D::Error::custom)
    }
}

pub(crate) mod outstanding_shares {
    use serde::de::Error as _;

    use super::{Deserializer, OutstandingShares, Serialize, Serializer, ShareQuantity};

    pub(crate) fn serialize<S>(value: &OutstandingShares, serializer: S) -> Result<S::Ok, S::Error>
    where
        S: Serializer,
    {
        value.serialize(serializer)
    }

    pub(crate) fn deserialize<'de, D>(deserializer: D) -> Result<OutstandingShares, D::Error>
    where
        D: Deserializer<'de>,
    {
        let amount = super::deserialize(deserializer)?;
        let quantity = ShareQuantity::new(amount).map_err(D::Error::custom)?;
        Ok(OutstandingShares::new(quantity))
    }
}

/// Failure classification for exact 512-bit decimal summation.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum WideSumError {
    /// Result exceeds `Decimal::MAX` in magnitude.
    Overflow,
    /// Magnitude lies within `Decimal::MAX` but exact representation requires
    /// more fractional precision than 96-bit `Decimal` can hold without rounding.
    Inexact,
}

fn fits_u96(mag: &U512) -> bool {
    (mag.0[1] >> 32) == 0 && mag.0[2..].iter().all(|&limb| limb == 0)
}

fn is_u96_max(mag: &U512) -> bool {
    mag.0[0] == u64::MAX
        && mag.0[1] == u64::from(u32::MAX)
        && mag.0[2..].iter().all(|&limb| limb == 0)
}

fn u512_to_decimal_unchecked_fit(mag: &U512, negative: bool, scale: u32) -> Decimal {
    #[allow(clippy::cast_possible_truncation)]
    let lo = mag.0[0] as u32;
    #[allow(clippy::cast_possible_truncation)]
    let mid = (mag.0[0] >> 32) as u32;
    #[allow(clippy::cast_possible_truncation)]
    let hi = mag.0[1] as u32;
    Decimal::from_parts(lo, mid, hi, negative, scale)
}

fn accumulate_u512(values: impl IntoIterator<Item = Decimal>) -> (bool, U512, u32) {
    let mut pos = U512::ZERO;
    let mut neg = U512::ZERO;
    for value in values {
        if value.is_zero() {
            continue;
        }
        let mut mag = U512::from_u128(value.mantissa().unsigned_abs());
        mag.mul_pow10(28_u32.saturating_sub(value.scale()));
        if value.is_sign_negative() {
            neg.add_assign(&mag);
        } else {
            pos.add_assign(&mag);
        }
    }
    let (negative, mut mag) = match pos.cmp(&neg) {
        Ordering::Equal => return (false, U512::ZERO, 0),
        Ordering::Greater => {
            pos.sub_assign(&neg);
            (false, pos)
        }
        Ordering::Less => {
            neg.sub_assign(&pos);
            (true, neg)
        }
    };
    let mut scale = 28_u32;
    while scale > 0 {
        let (quot, rem) = mag.div_rem_u64(10);
        if rem != 0 {
            break;
        }
        mag = quot;
        scale -= 1;
    }
    (negative, mag, scale)
}

/// Zero-allocation exact sum of `Decimal` values using 512-bit signed
/// accumulation at scale `28`, distinguishing [`WideSumError::Overflow`]
/// (magnitude `> Decimal::MAX`) from [`WideSumError::Inexact`] (in-range
/// magnitude requiring excess fractional precision).
pub(crate) fn exact_sum_decimals_iter(
    values: impl IntoIterator<Item = Decimal>,
) -> Result<Decimal, WideSumError> {
    let (negative, mag, scale) = accumulate_u512(values);
    if mag == U512::ZERO {
        return Ok(Decimal::ZERO);
    }
    if fits_u96(&mag) {
        return Ok(u512_to_decimal_unchecked_fit(&mag, negative, scale));
    }
    let mut int_mag = mag;
    let mut has_fraction = false;
    for _ in 0..scale {
        let (q, r) = int_mag.div_rem_u64(10);
        if r != 0 {
            has_fraction = true;
        }
        int_mag = q;
    }
    if !fits_u96(&int_mag) || (is_u96_max(&int_mag) && has_fraction) {
        Err(WideSumError::Overflow)
    } else {
        Err(WideSumError::Inexact)
    }
}

/// Exact sum of a slice of `Decimal` values using 512-bit signed accumulation
/// at scale `28`, returning `Some(exact)` whenever the final sum fits in
/// `Decimal` without rounding or overflow even if intermediate partial sums
/// would overflow `Decimal`.
pub(crate) fn exact_sum_decimals(values: &[Decimal]) -> Option<Decimal> {
    exact_sum_decimals_iter(values.iter().copied()).ok()
}

/// Converts `(q + rem / divisor) / 10^scale` (`0 <= rem < divisor`, `divisor > 0`)
/// to `Decimal` using a single nearest-even decimal rounding step, failing with
/// `None` whenever the true magnitude strictly exceeds `Decimal::MAX`.
fn u512_quotient_to_rounded_decimal(
    negative: bool,
    mut q: U512,
    rem: u64,
    divisor: u64,
    mut scale: u32,
) -> Option<Decimal> {
    if q == U512::ZERO && rem == 0 {
        return Some(Decimal::ZERO);
    }
    if fits_u96(&q) {
        if scale == 0 && is_u96_max(&q) && rem != 0 {
            return None;
        }
        let twice_rem = u128::from(rem) * 2;
        let div = u128::from(divisor);
        let round_up = twice_rem > div || (twice_rem == div && (q.0[0] & 1) == 1);
        if round_up {
            q.add_assign(&U512::from_u128(1));
            if !fits_u96(&q) {
                if scale == 0 {
                    return None;
                }
                let (mut next_q, digit) = q.div_rem_u64(10);
                if digit > 5 || (digit == 5 && (next_q.0[0] & 1) == 1) {
                    next_q.add_assign(&U512::from_u128(1));
                }
                q = next_q;
                scale -= 1;
            }
        }
    } else {
        let mut last_digit = 0_u64;
        let mut sticky = rem != 0;
        while !fits_u96(&q) {
            if scale == 0 {
                return None;
            }
            let (next_q, digit) = q.div_rem_u64(10);
            if last_digit != 0 {
                sticky = true;
            }
            last_digit = digit;
            q = next_q;
            scale -= 1;
        }
        // Reject true magnitude overflow (e.g., Decimal::MAX + 0.1) even when
        // the discarded fraction would round down toward Decimal::MAX.
        if scale == 0 && is_u96_max(&q) && (last_digit != 0 || sticky) {
            return None;
        }
        let round_up = last_digit > 5 || (last_digit == 5 && (sticky || (q.0[0] & 1) == 1));
        if round_up {
            q.add_assign(&U512::from_u128(1));
            if !fits_u96(&q) {
                if scale == 0 {
                    return None;
                }
                let (mut next_q, digit) = q.div_rem_u64(10);
                if digit > 5 || (digit == 5 && (next_q.0[0] & 1) == 1) {
                    next_q.add_assign(&U512::from_u128(1));
                }
                q = next_q;
                scale -= 1;
            }
        }
    }
    while scale > 0 {
        let (next_q, digit) = q.div_rem_u64(10);
        if digit != 0 {
            break;
        }
        q = next_q;
        scale -= 1;
    }
    Some(u512_to_decimal_unchecked_fit(&q, negative, scale))
}

/// Valuation sum using 512-bit signed accumulation with a single final
/// nearest-even decimal rounding when exact precision exceeds 96 bits,
/// returning `None` whenever true magnitude exceeds `Decimal::MAX`.
pub(crate) fn rounded_sum_decimals_iter(
    values: impl IntoIterator<Item = Decimal>,
) -> Option<Decimal> {
    let (negative, mag, scale) = accumulate_u512(values);
    u512_quotient_to_rounded_decimal(negative, mag, 0, 1, scale)
}

/// Exact-accumulation arithmetic mean divided in 512-bit wide arithmetic
/// before narrowing to `Decimal`, preventing spurious overflow when the
/// intermediate sum exceeds `Decimal::MAX` while the true mean fits.
pub(crate) fn rounded_mean_decimals_iter(
    values: impl IntoIterator<Item = Decimal>,
) -> Option<Decimal> {
    let mut pos = U512::ZERO;
    let mut neg = U512::ZERO;
    let mut count = 0_u64;
    for value in values {
        count = count.checked_add(1)?;
        if value.is_zero() {
            continue;
        }
        let mut mag = U512::from_u128(value.mantissa().unsigned_abs());
        mag.mul_pow10(28_u32.saturating_sub(value.scale()));
        if value.is_sign_negative() {
            neg.add_assign(&mag);
        } else {
            pos.add_assign(&mag);
        }
    }
    if count == 0 {
        return Some(Decimal::ZERO);
    }
    let (negative, mag) = match pos.cmp(&neg) {
        Ordering::Equal => return Some(Decimal::ZERO),
        Ordering::Greater => {
            pos.sub_assign(&neg);
            (false, pos)
        }
        Ordering::Less => {
            neg.sub_assign(&pos);
            (true, neg)
        }
    };
    let (q, rem) = mag.div_rem_u64(count);
    u512_quotient_to_rounded_decimal(negative, q, rem, count, 28)
}

/// Exact test for `lower <= numerator / denominator <= upper` when
/// `denominator > 0`, using 512-bit cross-multiplied integers so division
/// never rounds across band boundaries or overflows `Decimal`.
pub(crate) fn decimal_ratio_in_band(
    numerator: Decimal,
    denominator: Decimal,
    lower: Decimal,
    upper: Decimal,
) -> bool {
    if denominator <= Decimal::ZERO {
        return false;
    }
    cmp_product_to_scaled_decimal(lower, denominator, numerator) != Ordering::Greater
        && cmp_product_to_scaled_decimal(upper, denominator, numerator) != Ordering::Less
}

/// Exact comparison of `bound * denominator` against `numerator` where
/// `denominator > 0`, both scaled by `10^56`.
fn cmp_product_to_scaled_decimal(
    bound: Decimal,
    denominator: Decimal,
    numerator: Decimal,
) -> Ordering {
    let lhs_neg = bound.is_sign_negative() && !bound.is_zero();
    let rhs_neg = numerator.is_sign_negative() && !numerator.is_zero();

    match (lhs_neg, rhs_neg) {
        (true, false) => Ordering::Less,
        (false, true) => Ordering::Greater,
        (false, false) => {
            let lhs = scaled_product_mag(bound, denominator);
            let rhs = scaled_single_mag(numerator);
            lhs.cmp(&rhs)
        }
        (true, true) => {
            let lhs = scaled_product_mag(bound, denominator);
            let rhs = scaled_single_mag(numerator);
            rhs.cmp(&lhs)
        }
    }
}

/// Computes `|a.mantissa()| * |b.mantissa()| * 10^(56 - a.scale() - b.scale())`.
fn scaled_product_mag(a: Decimal, b: Decimal) -> U512 {
    if a.is_zero() || b.is_zero() {
        return U512::ZERO;
    }
    let mut mag = U512::from_u128(a.mantissa().unsigned_abs())
        .mul(&U512::from_u128(b.mantissa().unsigned_abs()));
    let pow10 = 56_u32.saturating_sub(a.scale() + b.scale());
    mag.mul_pow10(pow10);
    mag
}

/// Computes `|x.mantissa()| * 10^(56 - x.scale())`.
fn scaled_single_mag(x: Decimal) -> U512 {
    if x.is_zero() {
        return U512::ZERO;
    }
    let mut mag = U512::from_u128(x.mantissa().unsigned_abs());
    let pow10 = 56_u32.saturating_sub(x.scale());
    mag.mul_pow10(pow10);
    mag
}

/// Minimal 512-bit unsigned integer (little-endian 64-bit limbs) sufficient for
/// products of two 96-bit `Decimal` mantissas scaled by up to `10^56` (`< 2^380`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct U512([u64; 8]);

impl U512 {
    const ZERO: Self = Self([0; 8]);

    #[allow(clippy::cast_possible_truncation)]
    const fn from_u128(value: u128) -> Self {
        Self([value as u64, (value >> 64) as u64, 0, 0, 0, 0, 0, 0])
    }

    fn mul(&self, rhs: &Self) -> Self {
        let mut out = [0_u64; 8];
        for i in 0..8 {
            if self.0[i] == 0 {
                continue;
            }
            let mut carry: u128 = 0;
            for j in 0..(8 - i) {
                let prod =
                    u128::from(self.0[i]) * u128::from(rhs.0[j]) + u128::from(out[i + j]) + carry;
                #[allow(clippy::cast_possible_truncation)]
                {
                    out[i + j] = prod as u64;
                }
                carry = prod >> 64;
            }
            debug_assert_eq!(carry, 0);
        }
        Self(out)
    }

    fn mul_u64(&mut self, factor: u64) {
        let mut carry: u128 = 0;
        let f = u128::from(factor);
        for limb in &mut self.0 {
            let prod = u128::from(*limb) * f + carry;
            #[allow(clippy::cast_possible_truncation)]
            {
                *limb = prod as u64;
            }
            carry = prod >> 64;
        }
        debug_assert_eq!(carry, 0);
    }

    fn mul_pow10(&mut self, mut exponent: u32) {
        while exponent >= 19 {
            self.mul_u64(10_000_000_000_000_000_000);
            exponent -= 19;
        }
        if exponent > 0 {
            self.mul_u64(10_u64.pow(exponent));
        }
    }

    fn add_assign(&mut self, rhs: &Self) {
        let mut carry = 0_u64;
        for idx in 0..8 {
            let (s1, c1) = self.0[idx].overflowing_add(rhs.0[idx]);
            let (s2, c2) = s1.overflowing_add(carry);
            self.0[idx] = s2;
            carry = u64::from(c1 || c2);
        }
        debug_assert_eq!(carry, 0);
    }

    fn sub_assign(&mut self, rhs: &Self) {
        let mut borrow = 0_u64;
        for idx in 0..8 {
            let (d1, b1) = self.0[idx].overflowing_sub(rhs.0[idx]);
            let (d2, b2) = d1.overflowing_sub(borrow);
            self.0[idx] = d2;
            borrow = u64::from(b1 || b2);
        }
        debug_assert_eq!(borrow, 0);
    }

    fn div_rem_u64(&self, divisor: u64) -> (Self, u64) {
        let mut quotient = [0_u64; 8];
        let mut remainder: u128 = 0;
        let d = u128::from(divisor);
        for idx in (0..8).rev() {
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

impl Ord for U512 {
    fn cmp(&self, other: &Self) -> Ordering {
        for idx in (0..8).rev() {
            let ord = self.0[idx].cmp(&other.0[idx]);
            if ord != Ordering::Equal {
                return ord;
            }
        }
        Ordering::Equal
    }
}

impl PartialOrd for U512 {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}
