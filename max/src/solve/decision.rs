//! A single row can refuse a trial. Only a complete measurement can admit one.

use std::ops::Neg;

use super::Node;

fn cell_end(end: Node, other: Node) -> Option<(usize, Node)> {
    match end {
        Node::Cell(cell) => Some((cell, other)),
        Node::Electrode(_) => None,
    }
}

/// The rows that receive this face, with their opposite endpoints.
pub(super) fn cell_ends(tail: Node, head: Node) -> [Option<(usize, Node)>; 2] {
    [cell_end(tail, head), cell_end(head, tail)]
}

/// A row contains only faces incident to the cell. Positive current enters the head.
pub(super) fn inflow<T: Neg<Output = T>>(head: Node, cell: usize, current: T) -> T {
    if matches!(head, Node::Cell(c) if c == cell) {
        current
    } else {
        -current
    }
}

/// Every last trial and every trial after an accounting error needs the full residual.
pub(super) fn may_probe(
    iteration: usize,
    budget: usize,
    accounting_failed: bool,
    predicted_excess: bool,
) -> bool {
    iteration < budget && !accounting_failed && predicted_excess
}

/// Which exact residuals exceed tolerance. A free row takes precedence
/// because only free rows can drive the next search direction.
#[derive(Clone, Copy, Default)]
pub(super) enum Excess {
    #[default]
    None,
    PinsOnly,
    Free,
}

impl Excess {
    pub(super) fn include(self, pinned: bool, exceeds: bool) -> Self {
        if !exceeds {
            self
        } else if !pinned || matches!(self, Self::Free) {
            Self::Free
        } else {
            Self::PinsOnly
        }
    }

    pub(super) fn within_tolerance(self) -> bool {
        matches!(self, Self::None)
    }
}
