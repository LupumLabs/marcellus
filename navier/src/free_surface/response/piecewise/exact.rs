use super::*;
use crate::free_surface::response::residual::arithmetic::{
    Capacity, Integer, mul_word, multiply, natural,
};
use crate::reference::{NonZeroRegister, Register};

const LIMBS: usize = 160;
const POWERS: usize = PIECEWISE_MAX_DEGREE + 2;
const WORD_SCALE: usize = 1074;
const PRIMITIVE_LCM: u64 = 2520; // lcm(1,...,9)
const MOMENT_LCM: u64 = 232_792_560; // lcm(1,...,19)

// Every finite word's 2^1074-chart integer is <2^2098. Chord+bubble expansion
// gives |c_i|<2^2100. Primitive coefficients include a width<=2^32, lcm<2^12,
// and at most 15*9 summed terms, hence <2^2152 with denominator<2^1118.
// Degree<=9, falling factors<=9!<2^19 and local/width powers give evaluation
// numerator<2^2463, denominator<2^1406. A full product moment sums <=1500 terms
// of two coefficients and a width*lcm<2^60: numerator<2^4375, denominator
// <2^2296. These bounds also cover every partial sum, product and shift before
// cancellation, including subnormals/minimum widths. All fit 10240 bits; checks
// remain defensive rather than rejecting a smaller physical input domain.

/// Conservative fixed source-work allowance for any complete exact query.
/// Credits cover a scalar step or a walk over at most 160 limbs, not individual
/// limb operations. At most 1500 coefficient products receive 2048 credits each
/// (including the bounded 160-by-160 multiply); at most 240 dense constructions
/// receive 1024 each. The remainder covers decode, Horner, scales and sums.
/// Zeros do not reduce debit. This is not a mechanised or wall-time cost bound.
pub const PIECEWISE_QUERY_WORK: u64 = 1 << 22;

/// Source live storage: two input packets, three dense polynomials, result and
/// 64 KiB for bounded arithmetic/capture temporaries. Primitives only borrow.
/// No heap allocation is used. Compiler/ABI stack and RSS are not bounded here.
pub const PIECEWISE_WORKSPACE_BYTES: usize = 2 * std::mem::size_of::<PiecewiseField>()
    + 3 * std::mem::size_of::<Dense>()
    + std::mem::size_of::<PiecewiseRatio>()
    + 64 * 1024;
const _: () = assert!(PIECEWISE_WORKSPACE_BYTES <= 192 * 1024);

/// Exact signed rational result. Zero has a nonnegative sign; fractions need
/// not be reduced. Numerators/denominators are bounded, with no f64 evaluation.
/// This result has no authority to install a physical state.
#[derive(Debug)]
pub struct PiecewiseRatio {
    value: Integer<LIMBS>,
    denominator: NonZeroRegister<LIMBS>,
}

impl PiecewiseRatio {
    pub const fn is_negative(&self) -> bool {
        self.value.negative
    }
    pub const fn numerator(&self) -> &Register<LIMBS> {
        &self.value.magnitude
    }
    pub const fn denominator(&self) -> &NonZeroRegister<LIMBS> {
        &self.denominator
    }
}

impl From<Capacity> for PiecewiseRefusal {
    fn from(_: Capacity) -> Self {
        Self::ArithmeticCapacity
    }
}

#[derive(Debug)]
struct Dense {
    coefficients: [Integer<LIMBS>; POWERS],
    degree: usize,
    denominator: NonZeroRegister<LIMBS>,
}

#[derive(Clone, Copy)]
enum Source<'a> {
    Field(&'a PiecewiseField),
    Primitive(&'a PiecewiseField),
}

impl<'a> Source<'a> {
    fn field(self) -> &'a PiecewiseField {
        match self {
            Self::Field(f) | Self::Primitive(f) => f,
        }
    }
    fn denominator(self) -> Result<NonZeroRegister<LIMBS>, Capacity> {
        let (factor, shift) = match self {
            Self::Field(_) => (1, WORD_SCALE),
            Self::Primitive(_) => (PRIMITIVE_LCM, WORD_SCALE + 32),
        };
        NonZeroRegister::new(shifted(&natural(factor)?, shift)?).ok_or(Capacity)
    }
    fn dense(self, element: usize, budget: &mut Budget) -> Result<Dense, PiecewiseRefusal> {
        charge(budget, 0)?;
        match self {
            Self::Field(field) => Ok(field_dense(field, element)?),
            Self::Primitive(field) => {
                let mut coefficients = std::array::from_fn(|_| Integer::ZERO);
                let mut prefix = Integer::ZERO;
                for e in 0..=element {
                    charge(budget, 0)?;
                    let local = field_dense(field, e)?;
                    let width = field.mesh.width_q32(e).ok_or(PiecewiseRefusal::Element)?;
                    for i in 0..=local.degree {
                        let factor = cleared_factor(width, PRIMITIVE_LCM, i + 1)?;
                        let term = local.coefficients[i].scale_word(factor)?;
                        if e == element {
                            coefficients[i + 1] = term;
                        } else {
                            prefix = prefix.add(&term)?;
                        }
                    }
                }
                coefficients[0] = prefix;
                Ok(Dense {
                    coefficients,
                    degree: field.degree + 1,
                    denominator: self.denominator()?,
                })
            }
        }
    }
}

fn shifted(value: &Register<LIMBS>, shift: usize) -> Result<Register<LIMBS>, Capacity> {
    if let Some(top) = value.highest_bit()
        && top.limb() * 64 + top.bit() as usize + shift >= LIMBS * 64
    {
        return Err(Capacity);
    }
    Ok(Register::from_limbs(std::array::from_fn(|i| {
        value.shifted_limb(shift, i)
    })))
}

fn shift_signed(value: &Integer<LIMBS>, shift: usize) -> Result<Integer<LIMBS>, Capacity> {
    Ok(Integer::signed(
        shifted(&value.magnitude, shift)?,
        value.negative,
    ))
}

// All admitted binary64 words, including subnormals, are integers over 2^1074.
// An ordinary mantissa contributes m*2^(exponent_field-1) to that chart.
fn decoded(word: u64) -> Result<Integer<LIMBS>, Capacity> {
    let exponent = ((word >> 52) & 2047) as usize;
    let fraction = word & ((1 << 52) - 1);
    let (mantissa, shift) = if exponent == 0 {
        (fraction, 0)
    } else {
        (fraction | (1 << 52), exponent - 1)
    };
    Ok(Integer::signed(
        shifted(&natural(mantissa)?, shift)?,
        word >> 63 != 0,
    ))
}

fn field_dense(field: &PiecewiseField, element: usize) -> Result<Dense, Capacity> {
    let mut coefficients = std::array::from_fn(|_| Integer::ZERO);
    coefficients[0] = decoded(field.nodes[element])?;
    coefficients[1] = decoded(field.nodes[element + 1])?.subtract(&coefficients[0])?;
    for j in 0..field.degree - 1 {
        let bubble = decoded(field.bubbles[element][j])?;
        coefficients[j + 1] = coefficients[j + 1].add(&bubble)?;
        coefficients[j + 2] = coefficients[j + 2].subtract(&bubble)?;
    }
    Ok(Dense {
        coefficients,
        degree: field.degree,
        denominator: Source::Field(field).denominator()?,
    })
}

fn checked_element(source: Source<'_>, element: usize) -> Result<u64, PiecewiseRefusal> {
    source
        .field()
        .mesh
        .width_q32(element)
        .ok_or(PiecewiseRefusal::Element)
}

fn falling(power: usize, order: usize) -> u64 {
    (0..order).map(|i| (power - i) as u64).product()
}

fn cleared_factor(width: u64, lcm: u64, divisor: usize) -> Result<u64, Capacity> {
    let divisor = divisor as u64;
    if divisor == 0 || !lcm.is_multiple_of(divisor) {
        return Err(Capacity);
    }
    width.checked_mul(lcm / divisor).ok_or(Capacity)
}

fn value(
    source: Source<'_>,
    element: usize,
    coordinate: PiecewiseCoordinate,
    order: usize,
    budget: &mut Budget,
) -> Result<PiecewiseRatio, PiecewiseRefusal> {
    let width = checked_element(source, element)?;
    if order >= POWERS {
        return Err(PiecewiseRefusal::Derivative);
    }
    charge(budget, PIECEWISE_QUERY_WORK)?;
    let local = source.dense(element, budget)?;
    let result = if order > local.degree {
        PiecewiseRatio {
            value: Integer::ZERO,
            denominator: local.denominator,
        }
    } else {
        let mut value =
            local.coefficients[local.degree].scale_word(falling(local.degree, order))?;
        for i in (order..local.degree).rev() {
            charge(budget, 0)?;
            value = value.scale_word(coordinate.0)?;
            let term = local.coefficients[i].scale_word(falling(i, order))?;
            value = value.add(&shift_signed(&term, 32 * (local.degree - i))?)?;
        }
        let numerator = shift_signed(&value, 32 * order)?;
        let mut denominator = shifted(local.denominator.register(), 32 * (local.degree - order))?;
        for _ in 0..order {
            denominator = mul_word(&denominator, width)?;
        }
        PiecewiseRatio {
            value: numerator,
            denominator: NonZeroRegister::new(denominator).ok_or(Capacity)?,
        }
    };
    charge(budget, 0)?;
    Ok(result)
}

fn moment_numerator(local: &Dense, width: u64, power: usize) -> Result<Integer<LIMBS>, Capacity> {
    let mut sum = Integer::ZERO;
    for (i, coefficient) in local.coefficients.iter().enumerate().take(local.degree + 1) {
        let factor = cleared_factor(width, MOMENT_LCM, i + power + 1)?;
        sum = sum.add(&coefficient.scale_word(factor)?)?;
    }
    Ok(sum)
}

fn moment(
    source: Source<'_>,
    element: usize,
    power: usize,
    budget: &mut Budget,
) -> Result<PiecewiseRatio, PiecewiseRefusal> {
    let width = checked_element(source, element)?;
    if power >= POWERS {
        return Err(PiecewiseRefusal::Moment);
    }
    charge(budget, PIECEWISE_QUERY_WORK)?;
    let local = source.dense(element, budget)?;
    let value = moment_numerator(&local, width, power)?;
    let denominator = NonZeroRegister::new(mul_word(
        local.denominator.register(),
        MOMENT_LCM * PIECEWISE_Q32,
    )?)
    .ok_or(Capacity)?;
    charge(budget, 0)?;
    Ok(PiecewiseRatio { value, denominator })
}

fn integral(source: Source<'_>, budget: &mut Budget) -> Result<PiecewiseRatio, PiecewiseRefusal> {
    charge(budget, PIECEWISE_QUERY_WORK)?;
    let mut value = Integer::ZERO;
    for e in 0..source.field().mesh.elements {
        let local = source.dense(e, budget)?;
        let width = checked_element(source, e)?;
        value = value.add(&moment_numerator(&local, width, 0)?)?;
    }
    let denominator = NonZeroRegister::new(mul_word(
        source.denominator()?.register(),
        MOMENT_LCM * PIECEWISE_Q32,
    )?)
    .ok_or(Capacity)?;
    charge(budget, 0)?;
    Ok(PiecewiseRatio { value, denominator })
}

fn product(
    left: Source<'_>,
    right: Source<'_>,
    budget: &mut Budget,
) -> Result<PiecewiseRatio, PiecewiseRefusal> {
    if left.field().mesh != right.field().mesh {
        return Err(PiecewiseRefusal::MeshMismatch);
    }
    charge(budget, PIECEWISE_QUERY_WORK)?;
    let mut value = Integer::ZERO;
    for e in 0..left.field().mesh.elements {
        let a = left.dense(e, budget)?;
        let b = right.dense(e, budget)?;
        let width = checked_element(left, e)?;
        for (i, a) in a.coefficients.iter().enumerate().take(a.degree + 1) {
            for (j, b) in b.coefficients.iter().enumerate().take(b.degree + 1) {
                charge(budget, 0)?;
                let magnitude = multiply::<LIMBS, LIMBS, LIMBS>(&a.magnitude, &b.magnitude)?;
                let term = Integer::signed(magnitude, a.negative != b.negative);
                let factor = cleared_factor(width, MOMENT_LCM, i + j + 1)?;
                value = value.add(&term.scale_word(factor)?)?;
            }
        }
    }
    let base = multiply::<LIMBS, LIMBS, LIMBS>(
        left.denominator()?.register(),
        right.denominator()?.register(),
    )?;
    let denominator =
        NonZeroRegister::new(mul_word(&base, MOMENT_LCM * PIECEWISE_Q32)?).ok_or(Capacity)?;
    charge(budget, 0)?;
    Ok(PiecewiseRatio { value, denominator })
}

impl PiecewiseField {
    /// Exact local value at r=a_e+H_e*s, in normalized depth (no SI h factor).
    pub fn value(
        &self,
        element: usize,
        s: PiecewiseCoordinate,
        budget: &mut Budget,
    ) -> Result<PiecewiseRatio, PiecewiseRefusal> {
        value(Source::Field(self), element, s, 0, budget)
    }
    /// Exact one-sided local derivative d^order/dr^order. Orders 0..9 are
    /// supported; orders above the actual degree give exact zero.
    pub fn derivative(
        &self,
        element: usize,
        s: PiecewiseCoordinate,
        order: usize,
        budget: &mut Budget,
    ) -> Result<PiecewiseRatio, PiecewiseRefusal> {
        value(Source::Field(self), element, s, order, budget)
    }
    /// Integral over one element of s^power*f(r) dr, for local powers 0..9.
    pub fn element_moment(
        &self,
        element: usize,
        power: usize,
        budget: &mut Budget,
    ) -> Result<PiecewiseRatio, PiecewiseRefusal> {
        moment(Source::Field(self), element, power, budget)
    }
    pub fn integral(&self, budget: &mut Budget) -> Result<PiecewiseRatio, PiecewiseRefusal> {
        integral(Source::Field(self), budget)
    }
    /// Exact integral f*g dr on the SAME admitted mesh. Degrees may differ.
    pub fn product_integral(
        &self,
        other: &Self,
        budget: &mut Budget,
    ) -> Result<PiecewiseRatio, PiecewiseRefusal> {
        product(Source::Field(self), Source::Field(other), budget)
    }
}

impl PiecewisePrimitive<'_> {
    pub fn value(
        &self,
        element: usize,
        s: PiecewiseCoordinate,
        budget: &mut Budget,
    ) -> Result<PiecewiseRatio, PiecewiseRefusal> {
        value(Source::Primitive(self.field), element, s, 0, budget)
    }
    /// One-sided derivative in normalized r, including the continuous first
    /// derivative. Higher derivatives can differ across joins. Orders 0..9.
    pub fn derivative(
        &self,
        element: usize,
        s: PiecewiseCoordinate,
        order: usize,
        budget: &mut Budget,
    ) -> Result<PiecewiseRatio, PiecewiseRefusal> {
        value(Source::Primitive(self.field), element, s, order, budget)
    }
    /// Integral s^power*W(r) dr on one element, for local powers 0..9.
    pub fn element_moment(
        &self,
        element: usize,
        power: usize,
        budget: &mut Budget,
    ) -> Result<PiecewiseRatio, PiecewiseRefusal> {
        moment(Source::Primitive(self.field), element, power, budget)
    }
    pub fn integral(&self, budget: &mut Budget) -> Result<PiecewiseRatio, PiecewiseRefusal> {
        integral(Source::Primitive(self.field), budget)
    }
    /// Exact integral W*Z dr on the SAME mesh; primitive degrees may differ.
    pub fn product_integral(
        &self,
        other: &Self,
        budget: &mut Budget,
    ) -> Result<PiecewiseRatio, PiecewiseRefusal> {
        product(
            Source::Primitive(self.field),
            Source::Primitive(other.field),
            budget,
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn checked_shift_refuses_capacity_without_truncation() {
        let full = Register::from_limbs([u64::MAX; LIMBS]);
        assert_eq!(shifted(&full, 1), Err(Capacity));
        assert_eq!(shifted(&full, 0), Ok(full));
        let one = natural::<LIMBS>(1).unwrap();
        assert!(shifted(&one, LIMBS * 64 - 1).is_ok());
        assert_eq!(shifted(&one, LIMBS * 64), Err(Capacity));
        assert_eq!(shifted(&Register::ZERO, LIMBS * 64), Ok(Register::ZERO));
        assert_eq!(cleared_factor(1, PRIMITIVE_LCM, 0), Err(Capacity));
        assert_eq!(cleared_factor(1, PRIMITIVE_LCM, 11), Err(Capacity));
        assert_eq!(cleared_factor(u64::MAX, PRIMITIVE_LCM, 1), Err(Capacity));
    }
}
