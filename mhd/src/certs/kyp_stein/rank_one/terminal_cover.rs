//! Exact, bounded replay of rank-one terminal exclusions through cost 220.
//!
//! Instructions contain cuts and test choices only. Replay derives each
//! child from its parent and recomputes every sign over the entire cell.
//! [`verify_cell_at`] and [`verify_global_at`] take an inclusive [`CostCap`]
//! and couple both blocks. [`verify_cell`] and [`verify_global`] retain the
//! original independent tests and smaller search domain at cost 200.

mod kernel;

pub use kernel::{
    Axis, CAP_SEARCH, Cell, CostCap, CoverError, Endpoint, Node, SEARCH, Span, verify_cell,
    verify_cell_at, verify_global, verify_global_at,
};

impl core::fmt::Display for CoverError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::InvalidRoot => f.write_str("reversed interval or ratio outside [1, 1.4]"),
            Self::NodeLimit => f.write_str("cover exceeds 1,048,575 nodes"),
            Self::DepthLimit(i) => write!(f, "cut at node {i} exceeds the depth limit of 48"),
            Self::Missing(i) => write!(f, "missing subtree at node {i}"),
            Self::InvalidCut(i) => write!(f, "cut at node {i} is not strictly interior"),
            Self::Inconclusive(i) => write!(f, "node {i} leaves its cell unresolved"),
            Self::Trailing(i) => write!(f, "unused instructions starting at node {i}"),
        }
    }
}

impl std::error::Error for CoverError {}

#[cfg(test)]
mod tests;
