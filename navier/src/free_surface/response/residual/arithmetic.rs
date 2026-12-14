//! Fixed-capacity signed integers for the denominator-cleared residual charge.
use crate::reference::Register;
use std::cmp::Ordering;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::free_surface::response) struct Capacity;

pub(in crate::free_surface::response) fn natural<const N: usize>(
    value: u64,
) -> Result<Register<N>, Capacity> {
    let mut limbs = [0; N];
    if N == 0 {
        if value != 0 {
            return Err(Capacity);
        }
    } else {
        limbs[0] = value;
    }
    Ok(Register::from_limbs(limbs))
}

pub(in crate::free_surface::response) fn compare<const N: usize>(
    left: &Register<N>,
    right: &Register<N>,
) -> Ordering {
    let mut i = N;
    while i != 0 {
        i -= 1;
        if left.limbs()[i] < right.limbs()[i] {
            return Ordering::Less;
        }
        if left.limbs()[i] > right.limbs()[i] {
            return Ordering::Greater;
        }
    }
    Ordering::Equal
}

pub(in crate::free_surface::response) fn widen<const N: usize, const O: usize>(
    value: &Register<N>,
) -> Result<Register<O>, Capacity> {
    let mut limbs = [0; O];
    let mut i = 0;
    while i < N {
        if i < O {
            limbs[i] = value.limbs()[i];
        } else if value.limbs()[i] != 0 {
            return Err(Capacity);
        }
        i += 1;
    }
    Ok(Register::from_limbs(limbs))
}

pub(in crate::free_surface::response) fn add<const N: usize>(
    left: &Register<N>,
    right: &Register<N>,
) -> Result<Register<N>, Capacity> {
    let mut value = left.clone();
    if value.overflowing_add(right) {
        Err(Capacity)
    } else {
        Ok(value)
    }
}

fn subtract<const N: usize>(
    left: &Register<N>,
    right: &Register<N>,
) -> Result<Register<N>, Capacity> {
    let mut limbs = [0; N];
    let mut borrow = false;
    let mut i = 0;
    while i < N {
        let (value, first) = left.limbs()[i].overflowing_sub(right.limbs()[i]);
        let (value, second) = value.overflowing_sub(u64::from(borrow));
        limbs[i] = value;
        borrow = first || second;
        i += 1;
    }
    if borrow {
        Err(Capacity)
    } else {
        Ok(Register::from_limbs(limbs))
    }
}

pub(in crate::free_surface::response) fn mul_word<const N: usize>(
    value: &Register<N>,
    factor: u64,
) -> Result<Register<N>, Capacity> {
    let (value, carry) = value.mul_word(factor);
    if carry == 0 { Ok(value) } else { Err(Capacity) }
}

/// At most160 limbs per operand; the full320-limb product precedes narrowing.
/// A digit product plus destination and carry is at most2^128-1.
pub(in crate::free_surface::response) fn multiply<
    const L: usize,
    const R: usize,
    const O: usize,
>(
    left: &Register<L>,
    right: &Register<R>,
) -> Result<Register<O>, Capacity> {
    if L > 160 || R > 160 || O > 160 {
        return Err(Capacity);
    }
    let mut nl = L;
    while nl != 0 && left.limbs()[nl - 1] == 0 {
        nl -= 1;
    }
    let mut nr = R;
    while nr != 0 && right.limbs()[nr - 1] == 0 {
        nr -= 1;
    }
    if nl == 0 || nr == 0 {
        return Ok(Register::ZERO);
    }
    let mut wide = [0_u64; 320];
    let mut i = 0;
    while i < nl {
        let mut carry = 0_u128;
        let mut j = 0;
        while j < nr {
            let digit = u128::from(left.limbs()[i]) * u128::from(right.limbs()[j])
                + u128::from(wide[i + j])
                + carry;
            wide[i + j] = digit as u64;
            carry = digit >> 64;
            j += 1;
        }
        wide[i + nr] = carry as u64;
        i += 1;
    }
    let mut limbs = [0; O];
    let mut i = 0;
    while i < 320 {
        if i < O {
            limbs[i] = wide[i];
        } else if wide[i] != 0 {
            return Err(Capacity);
        }
        i += 1;
    }
    Ok(Register::from_limbs(limbs))
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(in crate::free_surface::response) struct Integer<const N: usize> {
    pub(in crate::free_surface::response) negative: bool,
    pub(in crate::free_surface::response) magnitude: Register<N>,
}
impl<const N: usize> Integer<N> {
    pub(in crate::free_surface::response) const ZERO: Self = Self {
        negative: false,
        magnitude: Register::ZERO,
    };
    pub(in crate::free_surface::response) fn signed(
        magnitude: Register<N>,
        negative: bool,
    ) -> Self {
        let zero = magnitude.is_zero();
        Self {
            magnitude,
            negative: negative && !zero,
        }
    }
    pub(in crate::free_surface::response) fn negate(&self) -> Self {
        Self::signed(self.magnitude.clone(), !self.negative)
    }
    pub(in crate::free_surface::response) fn add(&self, other: &Self) -> Result<Self, Capacity> {
        if self.negative == other.negative {
            Ok(Self::signed(
                add(&self.magnitude, &other.magnitude)?,
                self.negative,
            ))
        } else if compare(&self.magnitude, &other.magnitude) != Ordering::Less {
            Ok(Self::signed(
                subtract(&self.magnitude, &other.magnitude)?,
                self.negative,
            ))
        } else {
            Ok(Self::signed(
                subtract(&other.magnitude, &self.magnitude)?,
                other.negative,
            ))
        }
    }
    pub(in crate::free_surface::response) fn subtract(
        &self,
        other: &Self,
    ) -> Result<Self, Capacity> {
        self.add(&other.negate())
    }
    pub(in crate::free_surface::response) fn scale_word(
        &self,
        factor: u64,
    ) -> Result<Self, Capacity> {
        Ok(Self::signed(
            mul_word(&self.magnitude, factor)?,
            self.negative,
        ))
    }
    pub(in crate::free_surface::response) fn scale<const R: usize, const O: usize>(
        &self,
        factor: &Register<R>,
    ) -> Result<Integer<O>, Capacity> {
        Ok(Integer::signed(
            multiply(&self.magnitude, factor)?,
            self.negative,
        ))
    }
    pub(in crate::free_surface::response) fn multiply<const R: usize, const O: usize>(
        &self,
        other: &Integer<R>,
    ) -> Result<Integer<O>, Capacity> {
        Ok(Integer::signed(
            multiply(&self.magnitude, &other.magnitude)?,
            self.negative != other.negative,
        ))
    }
    pub(in crate::free_surface::response) fn widen<const O: usize>(
        &self,
    ) -> Result<Integer<O>, Capacity> {
        Ok(Integer::signed(widen(&self.magnitude)?, self.negative))
    }
}
