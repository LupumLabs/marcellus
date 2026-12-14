//! Bounded sparse integers in the reduced trigonometric ring.
//!
//! Terms are cx^i cy^j sx^e sy^f r^k t^l, e,f in {0,1}. One explicit scale
//! serves every coefficient: no per-term fractions or gcd search are used.

use super::{Check, CoefficientScale, Natural, Refusal, Signed, Signed128, Stage, arithmetic};
use std::cmp::Ordering;

pub(super) const MAX_TERMS: usize = 8192;
pub(super) const MAX_POWERS: [u8; 6] = [12, 12, 1, 1, 24, 12];
pub(super) const DEPTH_LCM: u64 = 26_771_144_400; // lcm(1,...,25)
const MAX_SCALE: [u8; 4] = [16, 32, 2, 2];

/// One exact signed numerator coefficient. Zero terms are never stored.
#[derive(Clone, Debug)]
pub struct ExactTerm {
    pub(super) powers: [u8; 6],
    pub(super) coefficient: Signed,
}

impl ExactTerm {
    pub const fn powers(&self) -> [u8; 6] {
        self.powers
    }
    pub fn negative(&self) -> bool {
        self.coefficient.is_negative()
    }
    pub fn magnitude(&self) -> &[u64; 64] {
        self.coefficient.magnitude().limbs()
    }
}

#[derive(Clone, Debug)]
pub(super) struct Polynomial {
    pub(super) terms: Vec<ExactTerm>,
    pub(super) scale: CoefficientScale,
}

pub(super) fn checked<T>(value: Result<T, arithmetic::Capacity>) -> Check<T> {
    match value {
        Ok(value) => Ok(value),
        Err(_) => Err(Refusal::ArithmeticCapacity(Stage::Polynomial)),
    }
}

pub(super) fn natural128(value: u128) -> Natural {
    let mut limbs = [0; arithmetic::LIMBS];
    limbs[0] = value as u64;
    limbs[1] = (value >> 64) as u64;
    Natural::from_limbs(limbs)
}

pub(super) fn signed128(value: Signed128) -> Signed {
    Signed::from_parts(value.negative, natural128(value.magnitude))
}

fn order(left: &[u8; 6], right: &[u8; 6]) -> Ordering {
    let mut i = 0;
    let mut result = Ordering::Equal;
    while i < 6 && matches!(result, Ordering::Equal) {
        if left[i] < right[i] {
            result = Ordering::Less;
        }
        if left[i] > right[i] {
            result = Ordering::Greater;
        }
        i += 1;
    }
    result
}

impl CoefficientScale {
    pub(super) const ONE: Self = Self { powers: [0; 4] };

    pub(super) fn common(self, other: Self) -> Self {
        let mut powers = [0; 4];
        let mut i = 0;
        while i < 4 {
            powers[i] = if self.powers[i] < other.powers[i] {
                other.powers[i]
            } else {
                self.powers[i]
            };
            i += 1;
        }
        Self { powers }
    }

    pub(super) fn product(self, other: Self) -> Check<Self> {
        let mut powers = [0; 4];
        let mut i = 0;
        let mut valid = true;
        while i < 4 {
            let power = self.powers[i] + other.powers[i];
            if power > MAX_SCALE[i] {
                valid = false;
            }
            powers[i] = power;
            i += 1;
        }
        if valid {
            Ok(Self { powers })
        } else {
            Err(Refusal::PolynomialBandwidth)
        }
    }

    pub(super) fn denominator(self, test_denominator: &Natural) -> Check<Natural> {
        let value = denominator_power(arithmetic::natural(1), 0, self.powers[0], test_denominator)?;
        let value = denominator_power(value, 1, self.powers[1], test_denominator)?;
        let value = denominator_power(value, 2, self.powers[2], test_denominator)?;
        denominator_power(value, 3, self.powers[3], test_denominator)
    }
}

fn scale_word(factor: usize) -> u64 {
    if factor == 0 {
        2
    } else if factor == 1 {
        100
    } else {
        DEPTH_LCM
    }
}

fn denominator_power(
    value: Natural,
    factor: usize,
    exponent: u8,
    test_denominator: &Natural,
) -> Check<Natural> {
    let mut result = Ok(value);
    let mut power = 0;
    while power < exponent {
        result = match result {
            Ok(value) => {
                if factor == 2 {
                    checked(arithmetic::multiply(&value, test_denominator))
                } else {
                    checked(arithmetic::mul_word(&value, scale_word(factor)))
                }
            }
            Err(error) => Err(error),
        };
        power += 1;
    }
    result
}

fn align_power(
    value: Signed,
    factor: usize,
    exponent: u8,
    test_denominator: &Natural,
) -> Check<Signed> {
    let mut result = Ok(value);
    let mut power = 0;
    while power < exponent {
        result = match result {
            Ok(value) => {
                if factor == 2 {
                    checked(value.scale(test_denominator))
                } else {
                    checked(value.scale_word(scale_word(factor)))
                }
            }
            Err(error) => Err(error),
        };
        power += 1;
    }
    result
}

fn align_coefficient(
    value: Signed,
    from: CoefficientScale,
    to: CoefficientScale,
    test_denominator: &Natural,
) -> Check<Signed> {
    let value = align_power(value, 0, to.powers[0] - from.powers[0], test_denominator)?;
    let value = align_power(value, 1, to.powers[1] - from.powers[1], test_denominator)?;
    let value = align_power(value, 2, to.powers[2] - from.powers[2], test_denominator)?;
    align_power(value, 3, to.powers[3] - from.powers[3], test_denominator)
}

fn locate(terms: &[ExactTerm], powers: &[u8; 6]) -> (usize, bool) {
    let mut low = 0;
    let mut high = terms.len();
    let mut found = false;
    while low < high && !found {
        let middle = low + (high - low) / 2;
        match order(&terms[middle].powers, powers) {
            Ordering::Less => low = middle + 1,
            Ordering::Greater => high = middle,
            Ordering::Equal => {
                low = middle;
                found = true;
            }
        }
    }
    (low, found)
}

fn without(terms: &[ExactTerm], removed: usize) -> Vec<ExactTerm> {
    let mut remaining = Vec::new();
    let mut i = 0;
    while i < terms.len() {
        if i != removed {
            remaining.push(terms[i].clone());
        }
        i += 1;
    }
    remaining
}

impl Polynomial {
    pub(super) fn zero() -> Self {
        Self {
            terms: Vec::new(),
            scale: CoefficientScale::ONE,
        }
    }

    pub(super) fn monomial(
        powers: [u8; 6],
        coefficient: Signed,
        scale: CoefficientScale,
    ) -> Check<Self> {
        let mut out = Self {
            terms: Vec::new(),
            scale,
        };
        out.insert(powers, coefficient)?;
        Ok(out)
    }

    pub(super) fn word(value: i64) -> Self {
        let magnitude = if value < 0 {
            (-(value as i128)) as u128
        } else {
            value as u128
        };
        let coefficient = signed128(Signed128 {
            negative: value < 0,
            magnitude,
        });
        let mut terms = Vec::new();
        if magnitude != 0 {
            terms.push(ExactTerm {
                powers: [0; 6],
                coefficient,
            });
        }
        Self {
            terms,
            scale: CoefficientScale::ONE,
        }
    }

    #[cfg(test)]
    pub(super) fn variable(axis: usize) -> Self {
        let mut powers = [0; 6];
        powers[axis] = 1;
        let terms = vec![ExactTerm {
            powers,
            coefficient: Signed::positive(arithmetic::natural(1)),
        }];
        Self {
            terms,
            scale: CoefficientScale::ONE,
        }
    }

    pub(super) fn insert(&mut self, powers: [u8; 6], coefficient: Signed) -> Check<()> {
        if coefficient.magnitude().is_zero() {
            return Ok(());
        }
        let mut axis = 0;
        let mut valid = true;
        while axis < 6 {
            if powers[axis] > MAX_POWERS[axis] {
                valid = false;
            }
            axis += 1;
        }
        if !valid {
            return Err(Refusal::PolynomialBandwidth);
        }
        let (position, found) = locate(&self.terms, &powers);
        if found {
            let sum = checked(self.terms[position].coefficient.add(&coefficient))?;
            if sum.magnitude().is_zero() {
                self.terms = without(&self.terms, position);
            } else {
                self.terms[position].coefficient = sum;
            }
            return Ok(());
        }
        if self.terms.len() == MAX_TERMS {
            return Err(Refusal::TermCapacity);
        }
        self.terms.insert(
            position,
            ExactTerm {
                powers,
                coefficient,
            },
        );
        Ok(())
    }

    pub(super) fn add(&self, other: &Self, test_denominator: &Natural) -> Check<Self> {
        let scale = self.scale.common(other.scale);
        let mut result = Ok(Self {
            terms: Vec::new(),
            scale,
        });
        let mut i = 0;
        while i < self.terms.len() {
            result = match result {
                Ok(out) => out.aligned_term(&self.terms[i], self.scale, test_denominator),
                Err(error) => Err(error),
            };
            i += 1;
        }
        i = 0;
        while i < other.terms.len() {
            result = match result {
                Ok(out) => out.aligned_term(&other.terms[i], other.scale, test_denominator),
                Err(error) => Err(error),
            };
            i += 1;
        }
        result
    }

    fn aligned_term(
        mut self,
        term: &ExactTerm,
        from: CoefficientScale,
        denominator: &Natural,
    ) -> Check<Self> {
        let value = align_coefficient(term.coefficient.clone(), from, self.scale, denominator)?;
        self.insert(term.powers, value)?;
        Ok(self)
    }

    pub(super) fn negate(&self) -> Self {
        let mut terms = Vec::new();
        let mut i = 0;
        while i < self.terms.len() {
            terms.push(ExactTerm {
                powers: self.terms[i].powers,
                coefficient: self.terms[i].coefficient.negate(),
            });
            i += 1;
        }
        Self {
            terms,
            scale: self.scale,
        }
    }

    pub(super) fn divided_by_two(&self) -> Check<Self> {
        let mut divisor = CoefficientScale::ONE;
        divisor.powers[0] = 1;
        let mut out = self.clone();
        out.scale = self.scale.product(divisor)?;
        Ok(out)
    }

    pub(super) fn times(&self, other: &Self) -> Check<Self> {
        let out = Self {
            terms: Vec::new(),
            scale: self.scale.product(other.scale)?,
        };
        let pairs = self.terms.len() * other.terms.len();
        let mut result = Ok(out);
        let mut pair = 0;
        while pair < pairs {
            result = match result {
                Ok(out) => out.product_term(
                    &self.terms[pair / other.terms.len()],
                    &other.terms[pair % other.terms.len()],
                ),
                Err(error) => Err(error),
            };
            pair += 1;
        }
        result
    }

    fn product_term(mut self, left: &ExactTerm, right: &ExactTerm) -> Check<Self> {
        let mut powers = [0; 6];
        let mut axis = 0;
        while axis < 6 {
            powers[axis] = left.powers[axis] + right.powers[axis];
            axis += 1;
        }
        let coefficient = checked(left.coefficient.multiply(&right.coefficient))?;
        let reduce_x = powers[2] == 2;
        let reduce_y = powers[3] == 2;
        if reduce_x {
            powers[2] = 0;
        }
        if reduce_y {
            powers[3] = 0;
        }
        self.insert(powers, coefficient.clone())?;
        if reduce_x {
            let mut x = powers;
            x[0] += 2;
            self.insert(x, coefficient.negate())?;
        }
        if reduce_y {
            let mut y = powers;
            y[1] += 2;
            self.insert(y, coefficient.negate())?;
        }
        if reduce_x && reduce_y {
            powers[0] += 2;
            powers[1] += 2;
            self.insert(powers, coefficient)?;
        }
        Ok(self)
    }

    pub(super) fn scale_word(&self, value: u64) -> Check<Self> {
        self.transform(TermOperation::Scale(value))
    }
    /// axis 0=x, 1=y, 2=r, 3=absolute t.
    pub(super) fn partial(&self, axis: usize) -> Check<Self> {
        self.transform(TermOperation::Partial(axis))
    }
    pub(super) fn at_depth(&self, top: bool) -> Check<Self> {
        self.transform(TermOperation::Depth(top))
    }
    pub(super) fn at_time_zero(&self) -> Check<Self> {
        self.transform(TermOperation::TimeZero)
    }
    pub(super) fn primitive_to_top(&self) -> Check<Self> {
        self.transform(TermOperation::Primitive)
    }

    fn transform(&self, operation: TermOperation) -> Check<Self> {
        let scale = if matches!(operation, TermOperation::Primitive) {
            self.scale.product(CoefficientScale {
                powers: [0, 0, 0, 1],
            })?
        } else {
            self.scale
        };
        let mut result = Ok(Self {
            terms: Vec::new(),
            scale,
        });
        let mut i = 0;
        while i < self.terms.len() {
            result = match result {
                Ok(out) => out.transformed_term(&self.terms[i], operation),
                Err(error) => Err(error),
            };
            i += 1;
        }
        result
    }

    fn transformed_term(mut self, term: &ExactTerm, operation: TermOperation) -> Check<Self> {
        match operation {
            TermOperation::Scale(value) => {
                self.insert(term.powers, checked(term.coefficient.scale_word(value))?)?
            }
            TermOperation::Depth(top) => {
                if top || term.powers[4] == 0 {
                    let mut powers = term.powers;
                    powers[4] = 0;
                    self.insert(powers, term.coefficient.clone())?;
                }
            }
            TermOperation::TimeZero => {
                if term.powers[5] == 0 {
                    self.insert(term.powers, term.coefficient.clone())?;
                }
            }
            TermOperation::Primitive => {
                let power = u64::from(term.powers[4]) + 1;
                if power > 25 || !DEPTH_LCM.is_multiple_of(power) {
                    return Err(Refusal::PolynomialBandwidth);
                }
                let value = checked(term.coefficient.scale_word(DEPTH_LCM / power))?;
                let mut powers = term.powers;
                powers[4] = 0;
                self.insert(powers, value.clone())?;
                powers[4] = power as u8;
                self.insert(powers, value.negate())?;
            }
            TermOperation::Partial(axis) => self.partial_term(term, axis)?,
        }
        Ok(self)
    }

    fn partial_term(&mut self, term: &ExactTerm, axis: usize) -> Check<()> {
        if axis < 2 {
            let n = term.powers[axis];
            let parity = axis + 2;
            if term.powers[parity] == 0 {
                if n != 0 {
                    let mut powers = term.powers;
                    powers[axis] -= 1;
                    powers[parity] = 1;
                    self.insert(
                        powers,
                        checked(term.coefficient.scale_word(u64::from(n)))?.negate(),
                    )?;
                }
            } else {
                if n != 0 {
                    let mut powers = term.powers;
                    powers[axis] -= 1;
                    powers[parity] = 0;
                    self.insert(
                        powers,
                        checked(term.coefficient.scale_word(u64::from(n)))?.negate(),
                    )?;
                }
                let mut powers = term.powers;
                powers[axis] += 1;
                powers[parity] = 0;
                self.insert(
                    powers,
                    checked(term.coefficient.scale_word(u64::from(n) + 1))?,
                )?;
            }
        } else {
            let position = axis + 2;
            let n = term.powers[position];
            if n != 0 {
                let mut powers = term.powers;
                powers[position] -= 1;
                self.insert(powers, checked(term.coefficient.scale_word(u64::from(n)))?)?;
            }
        }
        Ok(())
    }
}

#[derive(Clone, Copy)]
enum TermOperation {
    Scale(u64),
    Partial(usize),
    Depth(bool),
    TimeZero,
    Primitive,
}
