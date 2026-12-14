#[derive(Clone, Copy, Debug)]
/// The signed current and exact material coefficient of one ordered face.
pub struct Face {
    pub(super) tail: usize,
    pub(super) head: usize,
    pub(super) j: i64,
    pub(super) r: u64,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(super) struct Row {
    pub(super) charge: i128,
    pub(super) heat: u128,
}

pub(super) struct WitnessWords<'a> {
    pub(super) f: &'a [i64],
    pub(super) g: &'a [i64],
    pub(super) potential: &'a [i128],
}

pub(super) struct Terms {
    pub(super) delta: i128,
    pub(super) owner: u128,
    pub(super) gap: u128,
}

pub(super) enum FaceOutcome {
    Terms(Terms),
    GradientMismatch,
    ArithmeticLimit,
}

#[allow(clippy::question_mark)] // Keep Option's control flow explicit for extraction.
fn weighted_square(value: i128, resistance: u64) -> Option<u128> {
    let magnitude = if value < 0 {
        let Some(positive) = 0_i128.checked_sub(value) else {
            return None;
        };
        positive as u128
    } else {
        value as u128
    };
    let Some(square) = magnitude.checked_mul(magnitude) else {
        return None;
    };
    square.checked_mul(resistance as u128)
}

pub(super) fn face_terms(j: i64, f: i64, g: i64, r: u64, tail: i128, head: i128) -> FaceOutcome {
    let j = j as i128;
    let f = f as i128;
    let g = g as i128;
    let Some(drop) = head.checked_sub(tail) else {
        return FaceOutcome::ArithmeticLimit;
    };
    if drop != (r as i128) * g {
        return FaceOutcome::GradientMismatch;
    }
    let Some(owner) = weighted_square(2 * j - f - g, r) else {
        return FaceOutcome::ArithmeticLimit;
    };
    let Some(gap) = weighted_square(f - g, r) else {
        return FaceOutcome::ArithmeticLimit;
    };
    FaceOutcome::Terms(Terms {
        delta: f - j,
        owner,
        gap,
    })
}

#[allow(clippy::question_mark)] // Keep Option's control flow explicit for extraction.
pub(super) fn apply_terms(
    tail: Row,
    head: Row,
    gap: u128,
    terms: Terms,
) -> Option<(Row, Row, u128)> {
    let Some(tail_charge) = tail.charge.checked_sub(terms.delta) else {
        return None;
    };
    let Some(tail_heat) = tail.heat.checked_add(terms.owner) else {
        return None;
    };
    let Some(head_charge) = head.charge.checked_add(terms.delta) else {
        return None;
    };
    let Some(head_heat) = head.heat.checked_add(terms.owner) else {
        return None;
    };
    let Some(gap) = gap.checked_add(terms.gap) else {
        return None;
    };
    Some((
        Row {
            charge: tail_charge,
            heat: tail_heat,
        },
        Row {
            charge: head_charge,
            heat: head_heat,
        },
        gap,
    ))
}

pub(super) enum MidpointAccumulation {
    Complete(u128),
    GradientMismatch(usize),
    ArithmeticLimit(usize),
}

pub(super) fn accumulate(
    faces: &[Face],
    witness: WitnessWords<'_>,
    rows: &mut [Row],
) -> MidpointAccumulation {
    let mut index = 0;
    let mut gap = 0;
    while index < faces.len() {
        let face = faces[index];
        let terms = match face_terms(
            face.j,
            witness.f[index],
            witness.g[index],
            face.r,
            witness.potential[face.tail],
            witness.potential[face.head],
        ) {
            FaceOutcome::Terms(terms) => terms,
            FaceOutcome::GradientMismatch => return MidpointAccumulation::GradientMismatch(index),
            FaceOutcome::ArithmeticLimit => return MidpointAccumulation::ArithmeticLimit(index),
        };
        let Some((tail, head, next_gap)) =
            apply_terms(rows[face.tail], rows[face.head], gap, terms)
        else {
            return MidpointAccumulation::ArithmeticLimit(index);
        };
        rows[face.tail] = tail;
        rows[face.head] = head;
        gap = next_gap;
        index += 1;
    }
    MidpointAccumulation::Complete(gap)
}

const RADIX: u128 = 0x1_0000_0000_0000_0000;

fn wide_mul(a: u128, b: u128) -> (u128, u128) {
    let a_lo = a % RADIX;
    let a_hi = a / RADIX;
    let b_lo = b % RADIX;
    let b_hi = b / RADIX;
    let ll = a_lo * b_lo;
    let lh = a_lo * b_hi;
    let hl = a_hi * b_lo;
    let hh = a_hi * b_hi;
    let middle = ll / RADIX + lh % RADIX + hl % RADIX;
    let low = ll % RADIX + middle % RADIX * RADIX;
    let high = hh + lh / RADIX + hl / RADIX + middle / RADIX;
    (high, low)
}

fn upper_test(a: u128, b: u128, limit: u128) -> bool {
    let Some(remainder) = limit.checked_sub(a) else {
        return false;
    };
    let Some(margin) = remainder.checked_sub(b) else {
        return false;
    };
    // The floor of margin²/4 is the product of its two nearest halves.
    let half = margin / 2;
    let (left_high, left_low) = wide_mul(a, b);
    let (right_high, right_low) = wide_mul(half, margin - half);
    left_high < right_high || (left_high == right_high && left_low <= right_low)
}

pub(super) fn contains(q: u128, w: u128, lower: u128, upper: u128) -> bool {
    upper_test(q, w, upper) && (lower == 0 || upper_test(w, lower, q))
}
