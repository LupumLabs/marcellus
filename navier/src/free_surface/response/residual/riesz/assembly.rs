//! Pure-stiffness matrices and checked scalar factors for primitive witnesses.
use super::*;

pub(super) const C2: u64 = 2_520;
pub(super) const C4: u64 = 166_320;
const P2_OVER_33: u64 = 23_284_800;

/// Rows are output depth powers, columns are primitive depth powers.
pub(super) fn poloidal_matrix(component: usize, row: usize, column: usize) -> i64 {
    if component >= 3 || row >= 12 || column >= 8 {
        return 0;
    }
    let j = column as u64;
    let pair = (j + 1) * (j + 2);
    if component == 0 {
        if row == column { C4 as i64 } else { 0 }
    } else if component == 1 {
        if row == 0 {
            ((C4 / pair) * (j + 5)) as i64
        } else if row == 1 {
            -((C4 / (j + 1)) as i64)
        } else if row == column + 2 {
            -((2 * (C4 / pair)) as i64)
        } else {
            0
        }
    } else if row == 0 {
        (C4 / (pair * (j + 4))) as i64
    } else if row == 1 {
        -((C4 / (pair * (j + 3))) as i64)
    } else if row == column + 4 {
        (C4 / (pair * (j + 3) * (j + 4))) as i64
    } else {
        0
    }
}

pub(super) fn transverse_matrix(component: usize, row: usize, column: usize) -> i64 {
    if component >= 2 || row >= 10 || column >= 8 {
        return 0;
    }
    if component == 0 {
        if row == column { C2 as i64 } else { 0 }
    } else {
        let j = column as u64;
        let word = (C2 / ((j + 1) * (j + 2))) as i64;
        if row == 0 {
            word
        } else if row == column + 2 {
            -word
        } else {
            0
        }
    }
}

fn repeated<const N: usize>(
    mut accumulator: Register<N>,
    value: &Register<4>,
    count: u8,
) -> Calc<Register<N>> {
    if count > 19 {
        return Err(arithmetic::Capacity);
    }
    let mut i = 0;
    while i < count {
        accumulator = arithmetic::multiply(&accumulator, value)?;
        i += 1;
    }
    Ok(accumulator)
}

fn factor<const N: usize>(
    inputs: &super::super::assembly::Inputs,
    powers: [u8; 8],
    word: u64,
) -> Calc<Register<N>> {
    let mut value = arithmetic::natural(word)?;
    let mut i = 0;
    while i < 8 {
        value = repeated(value, &inputs.values[i], powers[i])?;
        i += 1;
    }
    Ok(value)
}

pub(super) fn channel_factors(
    inputs: &super::super::assembly::Inputs,
    m: u64,
    channel: usize,
) -> Calc<[Register<64>; 3]> {
    if (m != 1 && m != 4 && m != 5) || channel >= 2 {
        return Err(arithmetic::Capacity);
    }
    if channel == 0 {
        Ok([
            factor(inputs, [0, 0, 1, 0, 0, 0, 1, 9], P2_OVER_33)?,
            factor(inputs, [2, 0, 1, 0, 0, 2, 1, 5], m * P2_OVER_33)?,
            factor(inputs, [4, 0, 1, 0, 0, 4, 1, 1], m * m * P2_OVER_33)?,
        ])
    } else {
        Ok([
            factor(
                inputs,
                [0, 0, 1, 0, 0, 2, 1, 5],
                2 * m * super::super::assembly::P,
            )?,
            factor(
                inputs,
                [2, 0, 1, 0, 0, 4, 1, 1],
                2 * m * m * super::super::assembly::P,
            )?,
            Register::ZERO,
        ])
    }
}

fn matrix_term(value: &Integer<4>, word: i64) -> Calc<Small> {
    // Widen before multiplying by the matrix word: four limbs need not suffice.
    let value: Small = value.widen()?;
    let magnitude = if word < 0 {
        (-word) as u64
    } else {
        word as u64
    };
    let value = value.scale_word(magnitude)?;
    Ok(if word < 0 { value.negate() } else { value })
}

fn matrix_dot(
    witness: &[Integer<4>; 48],
    channel: usize,
    component: usize,
    time: usize,
    depth: usize,
) -> Calc<Small> {
    let mut sum = Small::ZERO;
    let mut column = 0;
    while column < 8 {
        let word = if channel == 0 {
            poloidal_matrix(component, depth, column)
        } else {
            transverse_matrix(component, depth, column)
        };
        let term = matrix_term(&witness[channel * 24 + time * 8 + column], word)?;
        sum = sum.add(&term)?;
        column += 1;
    }
    Ok(sum)
}

/// One current G coefficient; neither a full G array nor a c array is retained.
pub(super) fn stiffness_coefficient(
    witness: &[Integer<4>; 48],
    factors: &[Register<64>; 3],
    channel: usize,
    time: usize,
    depth: usize,
) -> Calc<Small> {
    let count = if channel == 0 { 3 } else { 2 };
    let mut result = Small::ZERO;
    let mut component = 0;
    while component < count {
        let dot = matrix_dot(witness, channel, component, time, depth)?;
        let term = dot.scale(&factors[component])?;
        result = result.add(&term)?;
        component += 1;
    }
    Ok(result)
}

pub(super) fn mixed_pair(
    current: &Small,
    witness: &Integer<4>,
    channel: usize,
    coefficient: usize,
    primitive: usize,
) -> Calc<Medium> {
    let width = if channel == 0 { 12 } else { 10 };
    let denominator = ((coefficient / width + primitive / 8 + 1)
        * (coefficient % width + primitive % 8 + 1)) as u64;
    let moment = super::super::assembly::MOMENT;
    if !moment.is_multiple_of(denominator) {
        return Err(arithmetic::Capacity);
    }
    // Rectangular pairs occur once, including off-diagonal signed products.
    current.multiply(witness)?.scale_word(moment / denominator)
}

pub(super) fn b_factor(
    inputs: &super::super::assembly::Inputs,
    m: u64,
    channel: usize,
) -> Calc<Register<128>> {
    if (m != 1 && m != 4 && m != 5) || channel >= 2 {
        return Err(arithmetic::Capacity);
    }
    let mut value = if channel == 0 {
        factor(inputs, [0, 0, 1, 0, 0, 0, 1, 13], 320 / m)?
    } else {
        factor(inputs, [2, 0, 1, 0, 0, 2, 1, 11], 320)?
    };
    // In particular 320*L*P^3 exceeds u64; never form that fixed product.
    value = arithmetic::mul_word(&value, super::super::assembly::L)?;
    value = arithmetic::mul_word(&value, super::super::assembly::P)?;
    value = arithmetic::mul_word(&value, super::super::assembly::P)?;
    if channel == 1 {
        value = arithmetic::mul_word(&value, super::super::assembly::P)?;
    }
    Ok(value)
}

pub(super) fn remainder_factor(
    inputs: &super::super::assembly::Inputs,
    m: u64,
    channel: usize,
) -> Calc<Register<64>> {
    if (m != 1 && m != 4 && m != 5) || channel >= 2 {
        return Err(arithmetic::Capacity);
    }
    if channel == 0 {
        factor(inputs, [0, 0, 0, 0, 0, 0, 0, 4], 340 / m)
    } else {
        let value = factor(inputs, [2, 0, 0, 0, 0, 0, 0, 6], 320 / m)?;
        let value = arithmetic::mul_word(&value, super::super::assembly::P)?;
        arithmetic::mul_word(&value, super::super::assembly::P)
    }
}
