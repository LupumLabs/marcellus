//! The binary64 word nearest to an exact rational on a dyadic floor: the
//! one rounding of the shift builder (shift.rs), by restoring division on
//! the charge kernel's registers. No floating operation is used.
use crate::free_surface::response::piecewise_flow::charge::arithmetic::{
    Calc, Context, Large, Nat,
};
use crate::free_surface::response::piecewise_flow::charge::{ChargeRefusal, ChargeStage};
use crate::free_surface::response::residual::arithmetic::compare;
use std::cmp::Ordering;

/// Significant bits of a binary64 word.
const SIGNIFICAND: i64 = 53;

/// Bits of `value`, zero for zero.
fn length(value: &Nat) -> i64 {
    match value.highest_bit() {
        Some(bit) => (bit.limb() * 64 + bit.bit() as usize + 1) as i64,
        None => 0,
    }
}

/// `value 2^shift`.
fn shifted(ctx: &mut Context, value: &Nat, shift: i64) -> Calc<Nat> {
    ctx.shift(value, shift as usize)
}

/// Whether `left >= right`.
fn at_least(left: &Nat, right: &Nat) -> bool {
    !matches!(compare(left, right), Ordering::Less)
}

/// `floor(log2(a / b))` for positive `a`, `b`.
fn exponent(ctx: &mut Context, a: &Nat, b: &Nat) -> Calc<i64> {
    let gap = length(a) - length(b);
    let above = if gap >= 0 {
        let scaled = shifted(ctx, b, gap)?;
        at_least(a, &scaled)
    } else {
        let scaled = shifted(ctx, a, -gap)?;
        at_least(&scaled, b)
    };
    Ok(if above { gap } else { gap - 1 })
}

/// `floor(remainder / divisor)` below `2^(top + 1)` and the remainder left,
/// by restoring division from bit `top` down.
fn quotient(ctx: &mut Context, remainder: Nat, divisor: &Nat, top: i64) -> Calc<(u64, Nat)> {
    let mut rest = remainder;
    let mut q = 0_u64;
    let mut i = top;
    while i >= 0 {
        let part = shifted(ctx, divisor, i)?;
        if at_least(&rest, &part) {
            let left = Large::signed(rest, false);
            rest = ctx.subtract(&left, &Large::signed(part, false))?.magnitude;
            q |= 1_u64 << i;
        }
        i -= 1;
    }
    Ok((q, rest))
}

/// The binary64 word of `(-1)^negative k 2^j`, `0 < k < 2^53`.
fn encoded(ctx: &Context, negative: bool, k: u64, j: i64) -> Calc<u64> {
    let width = 64 - i64::from(k.leading_zeros());
    let lift = SIGNIFICAND - width;
    let mantissa = k << lift;
    let biased = j - lift + 1075;
    if !(1..=2046).contains(&biased) {
        return Err(ChargeRefusal::ArithmeticCapacity(ctx.stage));
    }
    let sign = if negative { 1_u64 << 63 } else { 0 };
    Ok(sign | (biased as u64) << 52 | (mantissa & ((1_u64 << 52) - 1)))
}

/// The binary64 word nearest to `(-1)^negative a / b`, ties to even, among
/// the values `k 2^j` with `0 <= k < 2^53` and `j >= -floor`: every such
/// value with `floor <= 1022` is a normal binary64 word or zero, and the
/// word has at most `floor` fractional bits. A value that rounds to zero
/// gives `+0`. Refusals: a zero `b` (`ArithmeticInvariant`), a value at or
/// beyond `2^1024` and an intermediate beyond its register
/// (`ArithmeticCapacity`).
pub(super) fn nearest(
    ctx: &mut Context,
    negative: bool,
    a: &Nat,
    b: &Nat,
    floor: u32,
) -> Calc<u64> {
    if length(b) == 0 {
        return Err(ChargeRefusal::ArithmeticInvariant(ChargeStage::Combine));
    }
    if length(a) == 0 {
        return Ok(0);
    }
    let t = exponent(ctx, a, b)?;
    let mut j = (t - (SIGNIFICAND - 1)).max(-i64::from(floor));
    let (dividend, divisor) = if j >= 0 {
        (a.clone(), shifted(ctx, b, j)?)
    } else {
        (shifted(ctx, a, -j)?, b.clone())
    };
    let (mut k, rest) = quotient(ctx, dividend, &divisor, t - j)?;
    let twice = shifted(ctx, &rest, 1)?;
    let up = match compare(&twice, &divisor) {
        Ordering::Greater => true,
        Ordering::Equal => k & 1 == 1,
        Ordering::Less => false,
    };
    if up {
        k += 1;
    }
    if k == 1_u64 << SIGNIFICAND {
        k >>= 1;
        j += 1;
    }
    if k == 0 {
        return Ok(0);
    }
    encoded(ctx, negative, k, j)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// `numerator 2^shift`.
    fn nat(ctx: &mut Context, numerator: u64, shift: usize) -> Nat {
        let value = ctx.natural::<160>(numerator).unwrap();
        ctx.shift(&value, shift).unwrap()
    }

    fn word(numerator: (u64, usize), denominator: (u64, usize), floor: u32) -> Calc<u64> {
        let mut ctx = Context::new();
        let a = nat(&mut ctx, numerator.0, numerator.1);
        let b = nat(&mut ctx, denominator.0, denominator.1);
        nearest(&mut ctx, false, &a, &b, floor)
    }

    /// Correctly rounded binary64 quotients, the ties to even, the carry into
    /// the next binade, the floor and its ties, the sign and the refusals.
    #[test]
    fn nearest_is_round_to_nearest_even_on_the_floor() {
        assert_eq!(
            word((1, 0), (3, 0), 256).unwrap(),
            (1.0_f64 / 3.0).to_bits()
        );
        assert_eq!(
            word((2, 0), (7, 0), 256).unwrap(),
            (2.0_f64 / 7.0).to_bits()
        );
        assert_eq!(
            word((1 << 53 | 1, 0), (1, 53), 256).unwrap(),
            1.0_f64.to_bits()
        );
        let up = 1.0 + 2.0 * f64::EPSILON;
        assert_eq!(word((1 << 53 | 3, 0), (1, 53), 256).unwrap(), up.to_bits());
        assert_eq!(
            word(((1 << 54) - 1, 0), (1, 54), 256).unwrap(),
            1.0_f64.to_bits()
        );
        assert_eq!(word((1, 0), (3, 0), 4).unwrap(), 0.3125_f64.to_bits());
        assert_eq!(word((1, 0), (1, 6), 4).unwrap(), 0);
        assert_eq!(word((1, 0), (1, 5), 4).unwrap(), 0);
        assert_eq!(word((3, 0), (1, 5), 4).unwrap(), 0.125_f64.to_bits());
        assert_eq!(word((0, 0), (3, 0), 4).unwrap(), 0);
        let mut ctx = Context::new();
        let (a, b) = (nat(&mut ctx, 1, 0), nat(&mut ctx, 3, 0));
        let negative = nearest(&mut ctx, true, &a, &b, 256);
        assert_eq!(negative.unwrap(), (-1.0_f64 / 3.0).to_bits());
        assert!(matches!(
            word((1, 1024), (1, 0), 256),
            Err(ChargeRefusal::ArithmeticCapacity(_))
        ));
        assert!(matches!(
            word((1, 0), (0, 0), 256),
            Err(ChargeRefusal::ArithmeticInvariant(_))
        ));
    }
}
