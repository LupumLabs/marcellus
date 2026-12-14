use super::*;
use crate::free_surface::response::residual::arithmetic::{self as integers, Integer};

pub(super) type Small = Integer<16>;
pub(super) type Large = Integer<CHARGE_LIMBS>;
pub(super) type Nat = Register<CHARGE_LIMBS>;
pub(super) type Calc<T> = Result<T, ChargeRefusal>;

pub(super) struct Context {
    pub stage: ChargeStage,
    pub stats: ChargeStatistics,
}

impl Context {
    pub fn new() -> Self {
        Self {
            stage: ChargeStage::Admission,
            stats: ChargeStatistics::default(),
        }
    }
    fn charge(&mut self, limbs: usize) -> Calc<()> {
        self.stats.arithmetic_operations = self
            .stats
            .arithmetic_operations
            .checked_add(1)
            .ok_or(ChargeRefusal::WorkCapacity)?;
        self.stats.limb_work = self
            .stats
            .limb_work
            .checked_add(limbs as u64)
            .ok_or(ChargeRefusal::WorkCapacity)?;
        Ok(())
    }
    pub fn note<const N: usize>(&mut self, value: &Register<N>) -> Calc<()> {
        self.charge(N)?;
        if let Some(bit) = value.highest_bit() {
            let bits = (bit.limb() * 64 + bit.bit() as usize + 1) as u32;
            if bits > self.stats.maximum_intermediate_bits {
                self.stats.maximum_intermediate_bits = bits;
            }
        }
        Ok(())
    }
    pub fn natural<const N: usize>(&mut self, word: u64) -> Calc<Register<N>> {
        let value =
            integers::natural(word).map_err(|_| ChargeRefusal::ArithmeticCapacity(self.stage))?;
        self.note(&value)?;
        Ok(value)
    }
    pub fn shift<const N: usize>(
        &mut self,
        value: &Register<N>,
        shift: usize,
    ) -> Calc<Register<N>> {
        if let Some(bit) = value.highest_bit()
            && bit.limb() * 64 + bit.bit() as usize + shift >= N * 64
        {
            return Err(ChargeRefusal::ArithmeticCapacity(self.stage));
        }
        let mut limbs = [0; N];
        let mut i = 0;
        while i < N {
            limbs[i] = value.shifted_limb(shift, i);
            i += 1;
        }
        let out = Register::from_limbs(limbs);
        self.note(&out)?;
        Ok(out)
    }
    pub fn add<const N: usize>(&mut self, a: &Integer<N>, b: &Integer<N>) -> Calc<Integer<N>> {
        let value = a
            .add(b)
            .map_err(|_| ChargeRefusal::ArithmeticCapacity(self.stage))?;
        self.note(&value.magnitude)?;
        Ok(value)
    }
    pub fn subtract<const N: usize>(&mut self, a: &Integer<N>, b: &Integer<N>) -> Calc<Integer<N>> {
        let value = a
            .subtract(b)
            .map_err(|_| ChargeRefusal::ArithmeticCapacity(self.stage))?;
        self.note(&value.magnitude)?;
        Ok(value)
    }
    pub fn scale<const N: usize>(&mut self, a: &Integer<N>, word: u64) -> Calc<Integer<N>> {
        let value = a
            .scale_word(word)
            .map_err(|_| ChargeRefusal::ArithmeticCapacity(self.stage))?;
        self.note(&value.magnitude)?;
        Ok(value)
    }
    pub fn signed_scale<const N: usize>(&mut self, a: &Integer<N>, word: i64) -> Calc<Integer<N>> {
        let value = self.scale(a, word.unsigned_abs())?;
        Ok(if word < 0 { value.negate() } else { value })
    }
    pub fn mul<const L: usize, const R: usize, const O: usize>(
        &mut self,
        a: &Integer<L>,
        b: &Integer<R>,
    ) -> Calc<Integer<O>> {
        let value = a
            .multiply(b)
            .map_err(|_| ChargeRefusal::ArithmeticCapacity(self.stage))?;
        self.charge(L * R * 3 + 640)?;
        self.note(&value.magnitude)?;
        Ok(value)
    }
    pub fn mul_nat<const L: usize, const R: usize, const O: usize>(
        &mut self,
        a: &Register<L>,
        b: &Register<R>,
    ) -> Calc<Register<O>> {
        let value =
            integers::multiply(a, b).map_err(|_| ChargeRefusal::ArithmeticCapacity(self.stage))?;
        self.charge(L * R * 3 + 640)?;
        self.note(&value)?;
        Ok(value)
    }
    pub fn word_nat<const N: usize>(&mut self, a: &Register<N>, word: u64) -> Calc<Register<N>> {
        let value = integers::mul_word(a, word)
            .map_err(|_| ChargeRefusal::ArithmeticCapacity(self.stage))?;
        self.note(&value)?;
        Ok(value)
    }
    pub fn widen<const N: usize>(&mut self, a: &Integer<N>) -> Calc<Large> {
        let value = a
            .widen()
            .map_err(|_| ChargeRefusal::ArithmeticCapacity(self.stage))?;
        self.note(&value.magnitude)?;
        Ok(value)
    }
    pub fn small_register(&mut self, a: &Nat) -> Calc<Register<16>> {
        let value =
            integers::widen(a).map_err(|_| ChargeRefusal::ArithmeticCapacity(self.stage))?;
        self.note(&value)?;
        Ok(value)
    }
    pub fn divide_word<const N: usize>(
        &mut self,
        a: &Integer<N>,
        divisor: u64,
    ) -> Calc<Integer<N>> {
        if divisor == 0 {
            return Err(ChargeRefusal::ArithmeticInvariant(self.stage));
        }
        let mut limbs = [0; N];
        let mut remainder = 0_u128;
        let mut i = N;
        while i != 0 {
            i -= 1;
            let dividend = (remainder << 64) | u128::from(a.magnitude.limbs()[i]);
            limbs[i] = (dividend / u128::from(divisor)) as u64;
            remainder = dividend % u128::from(divisor);
        }
        if remainder != 0 {
            return Err(ChargeRefusal::ArithmeticInvariant(self.stage));
        }
        let value = Integer::signed(Register::from_limbs(limbs), a.negative);
        self.note(&value.magnitude)?;
        Ok(value)
    }
    pub fn positive_ratio(&mut self, numerator: Nat, denominator: Nat) -> Calc<ExactChargeRatio> {
        self.note(&numerator)?;
        self.note(&denominator)?;
        let denominator = NonZeroRegister::new(denominator)
            .ok_or(ChargeRefusal::ArithmeticInvariant(self.stage))?;
        Ok(ExactChargeRatio {
            numerator,
            denominator,
        })
    }
}

pub(super) fn parts(word: u64) -> Calc<(u64, i32, bool)> {
    let exponent = ((word >> 52) & 2047) as i32;
    if exponent == 2047 {
        return Err(ChargeRefusal::Nonfinite);
    }
    let mut mantissa = word & ((1_u64 << 52) - 1);
    let mut power = -1074;
    if exponent != 0 {
        mantissa |= 1_u64 << 52;
        power = exponent - 1075;
    }
    if mantissa != 0 {
        while mantissa & 1 == 0 {
            mantissa >>= 1;
            power += 1;
        }
    }
    Ok((mantissa, power, word >> 63 != 0))
}

pub(super) fn visit(word: u64, fractional: &mut u32, integer: &mut u32) -> Calc<()> {
    let (mantissa, power, _) = parts(word)?;
    if mantissa != 0 {
        if power < 0 && (-power) as u32 > *fractional {
            *fractional = (-power) as u32;
        }
        let mut bits = 0_i32;
        let mut m = mantissa;
        while m != 0 {
            bits += 1;
            m >>= 1;
        }
        let top = power + bits;
        if top > 0 && top as u32 > *integer {
            *integer = top as u32;
        }
    }
    Ok(())
}

pub(super) fn decoded(ctx: &mut Context, word: u64, fractional: u32) -> Calc<Small> {
    let (mantissa, power, negative) = parts(word)?;
    if mantissa == 0 {
        return Ok(Small::ZERO);
    }
    if power + (fractional as i32) < 0 {
        return Err(ChargeRefusal::InputCapacity);
    }
    let natural = ctx.natural::<16>(mantissa)?;
    let magnitude = ctx.shift(&natural, (power + fractional as i32) as usize)?;
    Ok(Small::signed(magnitude, negative))
}
