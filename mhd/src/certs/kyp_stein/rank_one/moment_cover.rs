//! Exact exclusion of the nine degree-two moment tests at the rational ceiling.
//!
//! A proof supplies directions and positive weights. Replay derives every box,
//! forms products before taking expectations and checks a strict matrix bound
//! on the closed box. Acceptance excludes the relaxation even without a trace cut.
//! The three outer regions leave the middle rectangle for a separate local proof.

mod bernstein;
mod kernel;
mod layout;

pub use kernel::{Axis, Cell, GRID, Region, Span, bisect, root};
use thiserror::Error;

/// The two pencils at each endpoint, in the report's order.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Pencil {
    /// Block 14 at speed one.
    Lower14,
    /// Block 23 at speed one.
    Lower23,
    /// Block 14 at speed rho.
    Upper14,
    /// Block 23 at speed rho.
    Upper23,
}

/// A nonnegative scalar consequence of the nine tests and two signs.
/// Tensor directions are row-major, with the second pencil varying fastest.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Test {
    /// Negative first compatibility product.
    MinusG1,
    /// Second compatibility product.
    G2,
    /// Contraction of a pencil tensored with itself.
    Square(Pencil, [i16; 9]),
    /// Lower block 14 tensored with lower block 23.
    Mixed([i16; 9]),
    /// Contraction of a pencil multiplied by Y.
    WithY(Pencil, [i16; 3]),
}

/// Common denominator of every multiplier.
pub const SCALE: u128 = 10u128.pow(24);

/// One term of a proposed dual certificate.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Row {
    /// Numerator over [`SCALE`]. Replay requires strict positivity.
    pub weight: u128,
    /// Signed scalar or matrix contraction.
    pub test: Test,
}

/// One preorder instruction. The lower child comes first.
#[derive(Clone, Copy, Debug)]
pub enum Node<'a> {
    /// Bisect the current box.
    Split(Axis),
    /// Exclude the entire box with these multipliers.
    Leaf(&'a [Row]),
}

/// Failure gives no evidence of feasibility. Indices start at zero.
#[derive(Clone, Copy, Debug, Eq, Error, PartialEq)]
pub enum CoverError {
    /// Fixed work budget.
    #[error("cover exceeds 1023 nodes")]
    NodeLimit,
    /// A subtree is missing.
    #[error("missing node {0}")]
    Missing(usize),
    /// A split failed to shrink both children.
    #[error("invalid split at node {0}")]
    InvalidSplit(usize),
    /// Extra instructions remain after the root.
    #[error("unused subtree at node {0}")]
    Trailing(usize),
    /// No rows or more than 32 rows.
    #[error("expected 1 to 32 rows at node {0}")]
    RowCount(usize),
    /// A multiplier or contraction direction vanishes.
    #[error("zero term at node {node}, row {row}")]
    ZeroTerm {
        /// Leaf index.
        node: usize,
        /// Row index within that leaf.
        row: usize,
    },
    /// A shifted Bernstein matrix failed Sylvester's criterion.
    #[error("nonpositive pivot {pivot} in coefficient ({rho}, {t}) at node {node}")]
    Inconclusive {
        /// Leaf index.
        node: usize,
        /// Speed Bernstein index.
        rho: usize,
        /// Transverse Bernstein index.
        t: usize,
        /// Leading principal minor index.
        pivot: usize,
    },
}

/// Certify the selected closed region at C = 229268907503 / 10⁹.
/// The subtracted margin is 10⁻⁵ on the slice, 10⁻⁷ on the pilot and
/// 10⁻⁸ on each outer region. No floating point or solver status enters replay.
pub fn verify_region(region: Region, nodes: &[Node<'_>]) -> Result<(), CoverError> {
    let margin = SCALE
        / match region {
            Region::Slice => 100_000,
            Region::Pilot => 10_000_000,
            _ => 100_000_000,
        };
    verify_cover(root(region), nodes, margin)
}

fn verify_cover(cell: Cell, nodes: &[Node<'_>], margin: u128) -> Result<(), CoverError> {
    if nodes.len() > 1023 {
        return Err(CoverError::NodeLimit);
    }
    let mut pending = vec![cell];
    for (index, node) in nodes.iter().enumerate() {
        let cell = pending.pop().ok_or(CoverError::Trailing(index))?;
        match *node {
            Node::Split(axis) => {
                let (left, right) = bisect(cell, axis).ok_or(CoverError::InvalidSplit(index))?;
                pending.extend([right, left]);
            }
            Node::Leaf(rows) => {
                if !(1..=32).contains(&rows.len()) {
                    return Err(CoverError::RowCount(index));
                }
                for (row, term) in rows.iter().enumerate() {
                    let zero = match term.test {
                        Test::Square(_, v) | Test::Mixed(v) => v == [0; 9],
                        Test::WithY(_, v) => v == [0; 3],
                        _ => false,
                    };
                    if term.weight == 0 || zero {
                        return Err(CoverError::ZeroTerm { node: index, row });
                    }
                }
                bernstein::verify(cell, rows, margin, index)?;
            }
        }
    }
    if pending.is_empty() {
        Ok(())
    } else {
        Err(CoverError::Missing(nodes.len()))
    }
}

#[cfg(test)]
mod tests;

#[cfg(test)]
mod fixture;
