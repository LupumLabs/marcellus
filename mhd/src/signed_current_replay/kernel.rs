use std::num::NonZeroU64;

/// An oriented face and its two equal-half heat slots.
///
/// Positions in the model's face slice identify faces. Both cells and both
/// owners may repeat, including on one face.
#[derive(Clone, Copy, Debug)]
pub struct ReplayFace {
    pub(super) tail: usize,
    pub(super) head: usize,
    pub(super) tail_owner: usize,
    pub(super) head_owner: usize,
    pub(super) resistance: u64,
}

impl ReplayFace {
    /// Describe one face with its positive resistance mantissa.
    pub const fn new(
        tail: usize,
        head: usize,
        tail_owner: usize,
        head_owner: usize,
        resistance: NonZeroU64,
    ) -> Self {
        Self {
            tail,
            head,
            tail_owner,
            head_owner,
            resistance: resistance.get(),
        }
    }
}

/// A closed owner heat interval in the bound checker's declared units.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct HeatInterval {
    pub(super) lower: u128,
    pub(super) upper: u128,
}

impl HeatInterval {
    /// Return the interval when its endpoints are ordered.
    pub const fn new(lower: u128, upper: u128) -> Option<Self> {
        if lower <= upper {
            Some(Self { lower, upper })
        } else {
            None
        }
    }

    /// Use one exact owner heat value.
    pub const fn exact(value: u128) -> Self {
        Self {
            lower: value,
            upper: value,
        }
    }

    /// Return the inclusive lower and upper heat mantissas.
    pub const fn bounds(self) -> (u128, u128) {
        (self.lower, self.upper)
    }
}

pub(super) enum Accumulation {
    Complete,
    FaceOverflow(usize),
    ChargeOverflow(usize),
    OwnerOverflow(usize),
}

fn slot_heat(current: i64, duration: u64, resistance: u64) -> Option<u128> {
    let current = current as i128;
    let square = (current * current) as u128;
    let coefficient = (duration as u128) * (resistance as u128);
    square.checked_mul(coefficient)
}

fn update_charge(rows: &mut [i128], cell: usize, current: i64, incoming: bool) -> bool {
    let old = rows[cell];
    let current = current as i128;
    let next = if incoming {
        old.checked_add(current)
    } else {
        old.checked_sub(current)
    };
    if let Some(next) = next {
        rows[cell] = next;
        true
    } else {
        false
    }
}

fn deposit(heats: &mut [u128], owner: usize, increment: u128) -> bool {
    if let Some(next) = heats[owner].checked_add(increment) {
        heats[owner] = next;
        true
    } else {
        false
    }
}

pub(super) fn accumulate_faces(
    faces: &[ReplayFace],
    currents: &[i64],
    duration: u64,
    rows: &mut [i128],
    heats: &mut [u128],
) -> Accumulation {
    let mut index = 0;
    while index < faces.len() {
        let face = faces[index];
        let current = currents[index];
        let Some(increment) = slot_heat(current, duration, face.resistance) else {
            return Accumulation::FaceOverflow(index);
        };
        if face.tail != face.head {
            if !update_charge(rows, face.tail, current, false) {
                return Accumulation::ChargeOverflow(face.tail);
            }
            if !update_charge(rows, face.head, current, true) {
                return Accumulation::ChargeOverflow(face.head);
            }
        }
        if !deposit(heats, face.tail_owner, increment) {
            return Accumulation::OwnerOverflow(face.tail_owner);
        }
        if !deposit(heats, face.head_owner, increment) {
            return Accumulation::OwnerOverflow(face.head_owner);
        }
        index += 1;
    }
    Accumulation::Complete
}

pub(super) fn first_unbalanced(rows: &[i128]) -> Option<usize> {
    let mut cell = 0;
    while cell < rows.len() {
        if rows[cell] != 0 {
            return Some(cell);
        }
        cell += 1;
    }
    None
}

pub(super) fn first_outside(heats: &[u128], bounds: &[HeatInterval]) -> Option<usize> {
    let mut owner = 0;
    while owner < heats.len() {
        let heat = heats[owner];
        let bound = bounds[owner];
        if heat < bound.lower || bound.upper < heat {
            return Some(owner);
        }
        owner += 1;
    }
    None
}

pub(super) const fn heat_exponent(current: i16, duration: i16, resistance: i16) -> i32 {
    2 * current as i32 + duration as i32 + resistance as i32 - 1
}
