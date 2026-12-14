//! Signed change of the exact integrated Gram form at a single endpoint.

use super::super::super::WAVES;
use super::super::transfer::{TransverseWords, VerticalEnstrophyTransferWords};
use super::{
    Calc, Capacity, Coordinate, Form, GRAM_BINARY_SHIFT, Gram, MAX_VERTICAL, MODES, PhysicalScale,
    accumulate_gram_row, gram_matrix, min_exponent, physical_scale, scaled_coefficient,
    wave_factor,
};

#[derive(Debug)]
pub(in super::super) struct Components {
    pub(in super::super) modes: [Form; MODES],
    pub(in super::super) total: Form,
    pub(in super::super) binary_exponent: i32,
}

fn row_coefficient_exponent(row: &[u64; MAX_VERTICAL], mut exponent: i32) -> Calc<i32> {
    let mut index = 0;
    while index < MAX_VERTICAL {
        exponent = min_exponent(row[index], exponent)?;
        index += 1;
    }
    Ok(exponent)
}

fn coefficient_exponent(source: &TransverseWords) -> Calc<i32> {
    let mut exponent = i32::MAX;
    let mut row = 0;
    while row < 2 * MODES {
        exponent = row_coefficient_exponent(&source[row / 2][row % 2], exponent)?;
        row += 1;
    }
    if exponent == i32::MAX {
        exponent = 0;
    }
    Ok(exponent)
}

fn endpoint_coordinates(
    row: &[u64; MAX_VERTICAL],
    order: usize,
    exponent: i32,
) -> Calc<[Coordinate; MAX_VERTICAL]> {
    let mut coefficients = [const { Coordinate::ZERO }; MAX_VERTICAL];
    let mut index = 0;
    while index < order {
        coefficients[index] = scaled_coefficient(row[index], exponent)?.widen()?;
        index += 1;
    }
    Ok(coefficients)
}

fn phase_form(row: &[u64; MAX_VERTICAL], order: usize, exponent: i32, gram: &Gram) -> Calc<Form> {
    let coefficients = endpoint_coordinates(row, order, exponent)?;
    let mut sum = Form::ZERO;
    let mut i = 0;
    while i < order {
        sum = accumulate_gram_row(sum, &coefficients[i], &coefficients, &gram[i], order)?;
        i += 1;
    }
    Ok(sum)
}

fn modal_change(
    words: &VerticalEnstrophyTransferWords,
    mode: usize,
    exponent: i32,
    gram: &Gram,
    physical: &PhysicalScale,
) -> Calc<Form> {
    let before = &words.source_transverse[mode];
    let after = &words.target_transverse[mode];
    let source_order = words.source_order[1];
    let target_order = words.target_order[1];
    let before_cosine = phase_form(&before[0], source_order, exponent, gram)?;
    let before_sine = phase_form(&before[1], source_order, exponent, gram)?;
    let after_cosine = phase_form(&after[0], target_order, exponent, gram)?;
    let after_sine = phase_form(&after[1], target_order, exponent, gram)?;
    let before = before_cosine.add(&before_sine)?;
    let after = after_cosine.add(&after_sine)?;
    let difference = after.subtract(&before)?;
    let weighted = difference.scale_word(wave_factor(WAVES[mode])?)?;
    weighted.scale(&physical.mantissa)
}

fn evaluate_at_exponent(words: &VerticalEnstrophyTransferWords, exponent: i32) -> Calc<Components> {
    let source_order = words.source_order[1];
    let target_order = words.target_order[1];
    if source_order == 0
        || source_order > MAX_VERTICAL
        || target_order == 0
        || target_order > MAX_VERTICAL
    {
        return Err(Capacity);
    }
    let order = if source_order < target_order {
        target_order
    } else {
        source_order
    };
    let gram = gram_matrix(order)?;
    let physical = physical_scale(words.parameters)?;
    let first = modal_change(words, 0, exponent, &gram, &physical)?;
    let second = modal_change(words, 1, exponent, &gram, &physical)?;
    let third = modal_change(words, 2, exponent, &gram, &physical)?;
    let total = first.add(&second)?.add(&third)?;
    Ok(Components {
        modes: [first, second, third],
        total,
        binary_exponent: 2 * exponent + physical.exponent - GRAM_BINARY_SHIFT - 1,
    })
}

pub(in super::super) fn evaluate(words: &VerticalEnstrophyTransferWords) -> Calc<Components> {
    // The target only copies current words or pads with +0, so the source
    // exponent suffices to represent both endpoints without rounding.
    let exponent = coefficient_exponent(&words.source_transverse)?;
    evaluate_at_exponent(words, exponent)
}
