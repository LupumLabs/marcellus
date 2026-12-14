use crate::LOCAL_VELOCITY_SCALE;

#[derive(Clone, Copy, Debug, Default)]
pub(super) struct ImpedanceGramWords {
    pub lower: i128,
    pub cross: i128,
    pub upper: i128,
}

pub(super) fn accumulate_current_balance(balance: i128, current: i64, head: bool) -> Option<i128> {
    if head {
        balance.checked_add(i128::from(current))
    } else {
        balance.checked_sub(i128::from(current))
    }
}

pub(super) fn accumulate_current_gram(
    gram: ImpedanceGramWords,
    lower: i64,
    upper: i64,
    ground: bool,
) -> Option<ImpedanceGramWords> {
    let lower = i128::from(lower);
    let upper = i128::from(upper);
    let resistance_twice = if ground { 1 } else { 2 };
    let (Some(lower_term), Some(cross_term), Some(upper_term)) = (
        (lower * lower).checked_mul(resistance_twice),
        (lower * upper).checked_mul(resistance_twice),
        (upper * upper).checked_mul(resistance_twice),
    ) else {
        return None;
    };
    let (Some(lower), Some(cross), Some(upper)) = (
        gram.lower.checked_add(lower_term),
        gram.cross.checked_add(cross_term),
        gram.upper.checked_add(upper_term),
    ) else {
        return None;
    };
    Some(ImpedanceGramWords {
        lower,
        cross,
        upper,
    })
}

pub(super) fn interpolate_goal_energy(gram: ImpedanceGramWords, fraction: u32) -> Option<u128> {
    let upper = fraction as i128;
    let scale = LOCAL_VELOCITY_SCALE as i128;
    if upper > scale {
        return None;
    }
    let lower = scale - upper;
    // Retain the sign of the cross term until the full quadratic form is known.
    let (Some(lower_term), Some(cross_term), Some(upper_term)) = (
        gram.lower.checked_mul(lower * lower),
        gram.cross.checked_mul(2 * lower * upper),
        gram.upper.checked_mul(upper * upper),
    ) else {
        return None;
    };
    // The explicit match keeps the source capture independent of `Try`.
    #[allow(clippy::question_mark)]
    let numerator = match lower_term.checked_add(cross_term) {
        Some(partial) => match partial.checked_add(upper_term) {
            Some(numerator) if numerator >= 0 => numerator as u128,
            _ => return None,
        },
        None => return None,
    };
    let denominator = (LOCAL_VELOCITY_SCALE as u128) * (LOCAL_VELOCITY_SCALE as u128);
    Some(if numerator == 0 {
        0
    } else {
        1 + (numerator - 1) / denominator
    })
}
