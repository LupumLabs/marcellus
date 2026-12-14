//! Bounded integer replay of one endpoint traction component.

pub(super) const MAX_TERMS: usize = 262_144;

pub(super) struct ReplayTerm {
    pub(super) key: usize,
    pub(super) coefficient: i128,
}

pub(super) struct ReplayGroup {
    pub(super) terms: usize,
    pub(super) lower: i128,
    pub(super) upper: i128,
}

fn add_term(sum: i128, key: usize, term: &ReplayTerm) -> Option<i128> {
    if term.key != key {
        return None;
    }
    sum.checked_add(term.coefficient)
}

fn sum_group(terms: &[ReplayTerm], key: usize, start: usize, end: usize) -> Option<i128> {
    let mut sum = Some(0);
    let mut index = start;
    while index < end {
        sum = match sum {
            Some(current) => add_term(current, key, &terms[index]),
            None => None,
        };
        index += 1;
    }
    sum
}

#[expect(
    clippy::question_mark,
    reason = "Explicit Option branches avoid Try trait externs in the pinned Aeneas capture."
)]
fn add_interval(
    total: (i128, i128),
    coefficient: i128,
    lower: i128,
    upper: i128,
) -> Option<(i128, i128)> {
    let Some(left) = coefficient.checked_mul(lower) else {
        return None;
    };
    let Some(right) = coefficient.checked_mul(upper) else {
        return None;
    };
    let (lower, upper) = if coefficient < 0 {
        (right, left)
    } else {
        (left, right)
    };
    let Some(lower) = total.0.checked_add(lower) else {
        return None;
    };
    let Some(upper) = total.1.checked_add(upper) else {
        return None;
    };
    Some((lower, upper))
}

#[expect(
    clippy::question_mark,
    reason = "Explicit Option branches avoid Try trait externs in the pinned Aeneas capture."
)]
fn add_group(
    terms: &[ReplayTerm],
    key: usize,
    group: &ReplayGroup,
    start: usize,
    total: (i128, i128),
) -> Option<(usize, (i128, i128))> {
    if group.terms == 0 || group.lower > group.upper {
        return None;
    }
    let Some(end) = start.checked_add(group.terms) else {
        return None;
    };
    if end > terms.len() {
        return None;
    }
    let Some(coefficient) = sum_group(terms, key, start, end) else {
        return None;
    };
    let Some(total) = add_interval(total, coefficient, group.lower, group.upper) else {
        return None;
    };
    Some((end, total))
}

/// Replay all endpoint terms in dense key order. Each group's interval has
/// a shared endpoint denominator. Coefficients share their own denominator.
/// The returned endpoints use the product of the two denominators.
#[expect(
    clippy::question_mark,
    reason = "Explicit Option branches avoid Try trait externs in the pinned Aeneas capture."
)]
pub(super) fn replay(terms: &[ReplayTerm], groups: &[ReplayGroup]) -> Option<(i128, i128)> {
    if terms.len() > MAX_TERMS || groups.len() > terms.len() {
        return None;
    }

    let mut current = Some((0, (0, 0)));
    let mut key = 0;
    while key < groups.len() {
        current = match current {
            Some((start, total)) => add_group(terms, key, &groups[key], start, total),
            None => None,
        };
        key += 1;
    }
    let Some((consumed, total)) = current else {
        return None;
    };
    if consumed != terms.len() {
        return None;
    }
    Some(total)
}

#[cfg(test)]
mod tests;
