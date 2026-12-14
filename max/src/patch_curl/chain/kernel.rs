use crate::ellipsoid_curl::Rational;

fn skip_equal(occurs: &[bool], mut index: usize, expected: bool) -> usize {
    while index < occurs.len() {
        if occurs[index] != expected {
            break;
        }
        index += 1;
    }
    index
}

pub(super) fn support_is_interval(occurs: &[bool]) -> bool {
    let first = skip_equal(occurs, 0, false);
    let end = skip_equal(occurs, first, true);
    skip_equal(occurs, end, false) == occurs.len()
}

// The caller passes a row or column of a checked matrix.
pub(super) fn checked_dot(
    left: &[Rational],
    offset: usize,
    stride: usize,
    right: &[Rational],
) -> Option<Rational> {
    let mut total = Rational::ZERO;
    let mut i = 0;
    while i < right.len() {
        let Some(term) = left[offset + i * stride].mul(right[i]) else {
            return None;
        };
        let Some(next) = total.add(term) else {
            return None;
        };
        total = next;
        i += 1;
    }
    Some(total)
}

// The Gram is square in field order. Keep one accumulator across patches.
pub(super) fn energy_from(
    mut total: Rational,
    gram: &[Rational],
    field: &[Rational],
) -> Option<Rational> {
    let width = field.len();
    let mut row = 0;
    while row < width {
        let Some(action) = checked_dot(gram, row * width, 1, field) else {
            return None;
        };
        let Some(term) = field[row].mul(action) else {
            return None;
        };
        let Some(next) = total.add(term) else {
            return None;
        };
        total = next;
        row += 1;
    }
    Some(total)
}

pub(super) fn balanced_column(
    action: Rational,
    work: Rational,
    signed_reaction: Rational,
) -> Option<bool> {
    let Some(force) = work.add(signed_reaction) else {
        return None;
    };
    Some(action.same(force))
}
