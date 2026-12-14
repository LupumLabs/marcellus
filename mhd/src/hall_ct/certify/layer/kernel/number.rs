//! Exact arithmetic on signed integer multiples of powers of two.

#[derive(Clone, Copy, Debug)]
pub(crate) struct Number {
    pub(crate) coefficient: i128,
    pub(crate) exponent: i32,
}

/// Remove factors of two while the exponent can still grow.
pub(crate) fn normalize(mut x: Number) -> Number {
    if x.coefficient == 0 {
        x.exponent = 0;
        return x;
    }
    while x.exponent < i32::MAX {
        if x.coefficient % 2 != 0 {
            break;
        }
        x.coefficient /= 2;
        x.exponent += 1;
    }
    x
}

#[allow(clippy::question_mark)] // Keep Option control flow explicit for Charon/Aeneas.
pub(crate) fn mul(a: Number, b: Number) -> Option<Number> {
    let Some(coefficient) = a.coefficient.checked_mul(b.coefficient) else {
        return None;
    };
    let Some(exponent) = a.exponent.checked_add(b.exponent) else {
        return None;
    };
    Some(Number {
        coefficient,
        exponent,
    })
}

/// Align to the smaller exponent. If doubling overflows, the scaled
/// coefficient already lies beyond every possible opposing coefficient.
pub(crate) fn le(mut a: Number, mut b: Number) -> bool {
    if a.coefficient == 0 {
        return b.coefficient >= 0;
    }
    if b.coefficient == 0 {
        return a.coefficient <= 0;
    }
    loop {
        if a.exponent > b.exponent {
            let Some(c) = a.coefficient.checked_mul(2) else {
                return a.coefficient < 0;
            };
            a.coefficient = c;
            a.exponent -= 1;
        } else if b.exponent > a.exponent {
            let Some(c) = b.coefficient.checked_mul(2) else {
                return b.coefficient > 0;
            };
            b.coefficient = c;
            b.exponent -= 1;
        } else {
            return a.coefficient <= b.coefficient;
        }
    }
}
