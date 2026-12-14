//! Exact endpoint accumulation for the two-component slope projection.
use super::{FootprintRefusal, Interval};
use crate::reference::{
    Register,
    encoding::{BinaryFormat, BinaryLattice, Sign},
    triple::{self, Term},
};

type Calc<T> = Result<T, FootprintRefusal>;

pub(super) fn variance([xx, xy, yy]: [Interval; 3], direction: [f64; 2]) -> Calc<Interval> {
    let [x, y] = direction;
    let (xy_lower, xy_upper) = if x.is_sign_negative() == y.is_sign_negative() {
        (xy.lower(), xy.upper())
    } else {
        (xy.upper(), xy.lower())
    };
    let direction = direction.map(f64::to_bits);
    Interval::from_bounds(
        endpoint(direction, [xx.lower(), xy_lower, yy.lower()], false)?,
        endpoint(direction, [xx.upper(), xy_upper, yy.upper()], true)?,
    )
}

fn endpoint([x, y]: [u64; 2], [xx, xy, yy]: [f64; 3], upward: bool) -> Calc<f64> {
    let product = |a, b, c: f64| Term {
        factors: [a, b, c.to_bits()],
        subtract: false,
    };
    let cross = product(x, y, xy);
    let terms = [product(x, x, xx), cross, cross, product(y, y, yy)];
    let sum = triple::evaluate(&terms).map_err(|_| FootprintRefusal::ArithmeticCapacity)?;
    // The true variance is nonnegative, even if the covariance box contains
    // matrices with a negative quadratic form.
    if sum.negative() {
        if upward {
            Err(FootprintRefusal::ArithmeticCapacity)
        } else {
            Ok(0.0)
        }
    } else {
        directed_word(sum.numerator(), upward)
    }
}

fn directed_word(magnitude: &Register<99>, upward: bool) -> Calc<f64> {
    let Some(top) = magnitude.highest_bit() else {
        return Ok(0.0);
    };
    // The smallest subnormal is 2^-1074, or 2^2148 units on the triple
    // product lattice. Above the first normal binade the binary64 lattice
    // spacing grows with the top bit.
    let subnormal_shift = 2148;
    let highest = 64 * top.limb() + top.bit() as usize;
    let scale = highest.saturating_sub(subnormal_shift + 52);
    let lattice = BinaryLattice::new(BinaryFormat::Binary64, scale as u16)
        .map_err(|_| FootprintRefusal::ArithmeticCapacity)?;

    let shift = subnormal_shift + scale;
    let digits = magnitude.limbs();
    let limb = shift / 64;
    let offset = shift % 64;
    let mut count = digits[limb] >> offset;
    if offset != 0 {
        count |= digits[limb + 1] << (64 - offset);
    }
    if upward
        && (digits[limb].trailing_zeros() < offset as u32
            || digits[..limb].iter().any(|&digit| digit != 0))
    {
        count += 1;
    }
    let point = lattice
        .point(count)
        .map_err(|_| FootprintRefusal::ArithmeticCapacity)?;
    Ok(f64::from_bits(point.encode(Sign::Positive).to_bits()))
}
