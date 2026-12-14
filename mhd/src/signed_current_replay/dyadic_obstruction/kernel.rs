use std::num::NonZeroU64;

/// An oriented edge with positive resistance and a signed source current.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Edge {
    pub(super) tail: usize,
    pub(super) head: usize,
    pub(super) resistance: u64,
    pub(super) source: i64,
}

impl Edge {
    /// Construct an edge in the problem's vertex order and common integer units.
    pub const fn new(tail: usize, head: usize, resistance: NonZeroU64, source: i64) -> Self {
        Self {
            tail,
            head,
            resistance: resistance.get(),
            source,
        }
    }
}

/// A nonzero entry of the offered modular circulation, in edge order.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SupportedCurrent {
    pub(super) edge: usize,
    pub(super) residue: u32,
}

impl SupportedCurrent {
    /// Submit a residue in the chosen orientation. Replay checks that it lies in `1..modulus`.
    pub const fn new(edge: usize, residue: u32) -> Self {
        Self { edge, residue }
    }
}

pub(super) fn reduce_signed(value: i64, modulus: u32) -> u32 {
    let modulus = modulus as i64;
    let remainder = value % modulus;
    if remainder < 0 {
        (remainder + modulus) as u32
    } else {
        remainder as u32
    }
}

fn add_mod(left: u32, right: u32, modulus: u32) -> u32 {
    ((left as u64 + right as u64) % modulus as u64) as u32
}

fn sub_mod(left: u32, right: u32, modulus: u32) -> u32 {
    ((left as u64 + modulus as u64 - right as u64) % modulus as u64) as u32
}

fn mul_mod(left: u32, right: u32, modulus: u32) -> u32 {
    ((left as u64 * right as u64) % modulus as u64) as u32
}

fn weighted_current(resistance: u64, current: u32, modulus: u32) -> u32 {
    if current == 0 {
        0
    } else {
        mul_mod((resistance % modulus as u64) as u32, current, modulus)
    }
}

fn current_at(support: &[SupportedCurrent], edge: usize, next: usize) -> (u32, usize) {
    if next < support.len() {
        let entry = support[next];
        if entry.edge == edge {
            return (entry.residue, next + 1);
        }
    }
    (0, next)
}

pub(super) fn first_bad_drop(
    edges: &[Edge],
    support: &[SupportedCurrent],
    potential: &[u32],
    modulus: u32,
) -> Option<usize> {
    let mut index = 0;
    let mut next = 0;
    while index < edges.len() {
        let (current, remaining) = current_at(support, index, next);
        next = remaining;
        let edge = edges[index];
        let drop = sub_mod(potential[edge.head], potential[edge.tail], modulus);
        if weighted_current(edge.resistance, current, modulus) != drop {
            return Some(index);
        }
        index += 1;
    }
    None
}

pub(super) fn accumulate(
    edges: &[Edge],
    support: &[SupportedCurrent],
    modulus: u32,
    rows: &mut [u32],
) -> u32 {
    let mut detection = 0;
    let mut index = 0;
    while index < support.len() {
        let entry = support[index];
        let edge = edges[entry.edge];
        let current = entry.residue;
        rows[edge.tail] = sub_mod(rows[edge.tail], current, modulus);
        rows[edge.head] = add_mod(rows[edge.head], current, modulus);
        let weighted = weighted_current(edge.resistance, current, modulus);
        let source = reduce_signed(edge.source, modulus);
        detection = add_mod(detection, mul_mod(weighted, source, modulus), modulus);
        index += 1;
    }
    detection
}

pub(super) fn first_nonzero(rows: &[u32]) -> Option<usize> {
    let mut vertex = 0;
    while vertex < rows.len() {
        if rows[vertex] != 0 {
            return Some(vertex);
        }
        vertex += 1;
    }
    None
}
