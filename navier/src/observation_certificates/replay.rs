//! Bounded integer arithmetic for stationary source and signed tail evidence.

pub(super) const MAX_STATES: usize = 128;
pub(super) const MAX_EDGES: usize = 8192;
pub(super) const MAX_ENTRY: usize = 128;
pub(super) const MAX_PERIOD: usize = 128;
pub(super) const MAX_GENERATORS: usize = 32;

/// One directed transition with its exact scaled weight.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Edge {
    pub source: usize,
    pub target: usize,
    pub weight: i128,
}

pub(super) struct Comparison {
    pub(super) lhs: i128,
    pub(super) rhs: i128,
}

#[expect(
    clippy::question_mark,
    reason = "Explicit Option branches avoid Try trait externs in the pinned Aeneas capture."
)]
fn add_product(sum: i128, left: i128, right: i128) -> Option<i128> {
    let Some(product) = left.checked_mul(right) else {
        return None;
    };
    sum.checked_add(product)
}

#[expect(
    clippy::question_mark,
    reason = "Explicit Option branches avoid Try trait externs in the pinned Aeneas capture."
)]
fn add_weighted(sum: i128, mass: i128, left: i128, right: i128) -> Option<i128> {
    let Some(weighted) = mass.checked_mul(left) else {
        return None;
    };
    add_product(sum, weighted, right)
}

fn forward_step(sum: i128, edge: &Edge, source: usize, values: &[i128]) -> Option<i128> {
    if edge.source != source || edge.target >= values.len() {
        return None;
    }
    add_product(sum, edge.weight, values[edge.target])
}

/// Fold one complete outgoing row supplied by the checked sparse law.
pub(super) fn fold_forward(edges: &[Edge], source: usize, values: &[i128]) -> Option<i128> {
    if edges.len() > MAX_EDGES || values.len() > MAX_STATES || source >= values.len() {
        return None;
    }
    let mut sum = Some(0);
    let mut index = 0;
    while index < edges.len() {
        sum = match sum {
            Some(current) => forward_step(current, &edges[index], source, values),
            None => None,
        };
        index += 1;
    }
    sum
}

fn incoming_step(
    sum: i128,
    edges: &[Edge],
    index: usize,
    target: usize,
    masses: &[i128],
    values: &[i128],
) -> Option<i128> {
    if index >= edges.len() {
        return None;
    }
    let edge = &edges[index];
    if edge.target != target || edge.source >= masses.len() {
        return None;
    }
    add_weighted(sum, masses[edge.source], edge.weight, values[edge.source])
}

/// Fold the incoming indices of one destination using the original edges.
pub(super) fn fold_weighted_adjoint(
    edges: &[Edge],
    incoming: &[usize],
    target: usize,
    masses: &[i128],
    values: &[i128],
) -> Option<i128> {
    if edges.len() > MAX_EDGES
        || incoming.len() > edges.len()
        || masses.len() > MAX_STATES
        || masses.len() != values.len()
        || target >= values.len()
    {
        return None;
    }
    let mut sum = Some(0);
    let mut index = 0;
    while index < incoming.len() {
        sum = match sum {
            Some(current) => incoming_step(current, edges, incoming[index], target, masses, values),
            None => None,
        };
        index += 1;
    }
    sum
}

/// Fold the weighted pairing over vectors in the same state order.
pub(super) fn fold_pairing(masses: &[i128], left: &[i128], right: &[i128]) -> Option<i128> {
    if masses.len() > MAX_STATES || masses.len() != left.len() || masses.len() != right.len() {
        return None;
    }
    let mut sum = Some(0);
    let mut index = 0;
    while index < masses.len() {
        sum = match sum {
            Some(current) => add_weighted(current, masses[index], left[index], right[index]),
            None => None,
        };
        index += 1;
    }
    sum
}

fn all_comparisons(comparisons: &[Comparison]) -> bool {
    let mut accepted = true;
    let mut index = 0;
    while index < comparisons.len() {
        let comparison = &comparisons[index];
        accepted &= comparison.lhs <= comparison.rhs;
        index += 1;
    }
    accepted
}

/// Check one comparison per earlier horizon and per residue-generator pair.
pub(super) fn check_signs(
    prefix: &[Comparison],
    residues: &[Comparison],
    entry: usize,
    period: usize,
    generators: usize,
) -> bool {
    if entry > MAX_ENTRY
        || period == 0
        || period > MAX_PERIOD
        || generators == 0
        || generators > MAX_GENERATORS
    {
        return false;
    }
    let prefix_count = if entry == 0 { 0 } else { entry - 1 };
    let residue_count = period * generators;
    if prefix.len() != prefix_count || residues.len() != residue_count {
        return false;
    }
    let prefix_passes = all_comparisons(prefix);
    let residues_pass = all_comparisons(residues);
    prefix_passes && residues_pass
}

#[cfg(test)]
mod tests;
