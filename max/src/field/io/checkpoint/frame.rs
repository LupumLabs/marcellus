//! The finite tags and byte counts of a version 1 checkpoint.

use super::Ends;

pub(super) fn components([x, y, z]: [bool; 3]) -> u64 {
    x as u64 + 2 * y as u64 + 4 * z as u64
}

pub(super) fn electric(dimension: usize, mask: u64) -> Option<[bool; 3]> {
    match (dimension, mask) {
        (2, 0b011) => Some([true, true, false]),
        (2, 0b100) => Some([false, false, true]),
        (3, 0b111) => Some([true, true, true]),
        _ => None,
    }
}

pub(super) fn ends_word(ends: Ends) -> u64 {
    match ends {
        Ends::Periodic => 0,
        Ends::Conducting => 1,
        Ends::Open => 2,
    }
}

pub(super) fn ends(word: u64) -> Option<Ends> {
    match word {
        0 => Some(Ends::Periodic),
        1 => Some(Ends::Conducting),
        2 => Some(Ends::Open),
        _ => None,
    }
}

/// Raw bits. The solver checks the decoded number against the grid and media.
pub(super) enum StepWord {
    Fixed(u64),
    Cfl(u64),
}

pub(super) fn step_words(step: StepWord) -> (u64, u64) {
    match step {
        StepWord::Fixed(dt) => (0, dt),
        StepWord::Cfl(fraction) => (1, fraction),
    }
}

pub(super) fn step(kind: u64, value: u64) -> Option<StepWord> {
    match kind {
        0 => Some(StepWord::Fixed(value)),
        1 => Some(StepWord::Cfl(value)),
        _ => None,
    }
}

/// Narrow only after comparing the whole word to an addressable count.
pub(super) fn media_count(word: u64, cells: usize) -> Option<usize> {
    if word == 1 {
        Some(1)
    } else if word == cells as u64 {
        Some(cells)
    } else {
        None
    }
}

fn values([x, y, z]: [usize; 3]) -> u128 {
    x as u128 + y as u128 + z as u128
}

/// Nine fixed header words, three per axis, three per medium, and three checksums.
/// Widen before adding, even for lengths that no file can have.
pub(super) fn length_mismatch(
    dimension: usize,
    media: usize,
    edges: [usize; 3],
    faces: [usize; 3],
    found: u64,
) -> Option<u128> {
    let header = 9 + 3 * dimension as u128;
    let words = header + 3 * media as u128 + values(edges) + values(faces) + 3;
    let expected = 8 * words;
    if expected == found as u128 {
        None
    } else {
        Some(expected)
    }
}
