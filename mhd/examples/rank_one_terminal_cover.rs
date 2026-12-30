//! Discover the cost-220 cover and print its independent Lean certificate.
//!
//! Run with `cargo run --release --features cert --example rank_one_terminal_cover`. Only a tree accepted
//! by the extracted Rust verifier reaches stdout. Lean checks every emitted
//! midpoint partition and every leaf again using unbounded arithmetic.

use mhd::certs::kyp_stein::rank_one::terminal_cover::{
    Axis, CAP_SEARCH, Cell, CostCap, CoverError, Endpoint, Node, Span, verify_cell_at,
    verify_global_at,
};
use std::io::{self, Write};
use thiserror::Error;

const CAP: CostCap = CostCap::new(220).unwrap();
const NODE_LIMIT: usize = 1_048_575;
const DEPTH_LIMIT: u8 = 48;

// Empirical sensitivity weights on the common grid. Order breaks ties.
const AXES: [(Axis, u32); 7] = [
    (Axis::A, 8),
    (Axis::B, 9),
    (Axis::Ratio, 48),
    (Axis::X, 18),
    (Axis::Z, 150),
    (Axis::V, 11),
    (Axis::T, 20),
];

// The fixed dual is unnecessary for this tree. Both replays use only these signs.
const TESTS: [Node; 5] = [
    Node::Block14(Endpoint::Lower),
    Node::Block23(Endpoint::Lower),
    Node::Block14(Endpoint::Upper),
    Node::Block23(Endpoint::Upper),
    Node::Budget,
];

#[derive(Debug, Error)]
enum SearchError {
    #[error("node budget exhausted")]
    Nodes,
    #[error("unresolved cell at depth {depth}: {cell:?}")]
    Unresolved { depth: u8, cell: Cell },
    #[error("global replay failed: {0}")]
    Replay(#[from] CoverError),
}

fn coordinate(cell: &mut Cell, axis: Axis) -> &mut Span {
    match axis {
        Axis::A => &mut cell.a,
        Axis::B => &mut cell.b,
        Axis::Ratio => &mut cell.rho,
        Axis::X => &mut cell.x,
        Axis::Z => &mut cell.z,
        Axis::V => &mut cell.v,
        Axis::T => &mut cell.t,
    }
}

#[derive(Clone, Copy)]
struct Split {
    node: Node,
    low: Cell,
    high: Cell,
    width: u32,
}

fn bisect(cell: Cell, axis: Axis) -> Option<Split> {
    let mut low = cell;
    let mut high = cell;
    let span = coordinate(&mut low, axis);
    let width = span.hi.abs_diff(span.lo);
    if width < 2 {
        return None;
    }
    // Round toward the lower endpoint, including on negative spans.
    let cut = span.lo + (width / 2) as i16;
    span.hi = cut;
    coordinate(&mut high, axis).lo = cut;
    Some(Split {
        node: Node::Split(axis, cut),
        low,
        high,
        width: u32::from(width),
    })
}

fn leaf(cell: Cell) -> Option<Node> {
    TESTS
        .into_iter()
        .find(|node| verify_cell_at(CAP, cell, std::slice::from_ref(node)).is_ok())
}

fn choose(cell: Cell) -> Option<Split> {
    // Reward immediate exclusions without starving a much wider axis.
    AXES.iter()
        .rev()
        .filter_map(|&(axis, weight)| {
            let split = bisect(cell, axis)?;
            let closed = u8::from(leaf(split.low).is_some()) + u8::from(leaf(split.high).is_some());
            Some((split.width * weight * (1 + 6 * u32::from(closed)), split))
        })
        .max_by_key(|&(score, _)| score)
        .map(|(_, split)| split)
}

fn search(nodes: &mut Vec<Node>, cell: Cell, depth: u8) -> Result<(), SearchError> {
    if nodes.len() == NODE_LIMIT {
        return Err(SearchError::Nodes);
    }
    if let Some(node) = leaf(cell) {
        nodes.push(node);
        return Ok(());
    }
    let unresolved = SearchError::Unresolved { depth, cell };
    if depth == DEPTH_LIMIT {
        return Err(unresolved);
    }
    let split = choose(cell).ok_or(unresolved)?;
    nodes.push(split.node);
    search(nodes, split.low, depth + 1)?;
    search(nodes, split.high, depth + 1)
}

fn discover() -> Result<Vec<Node>, SearchError> {
    let mut nodes = Vec::new();
    search(&mut nodes, CAP_SEARCH, 0)?;
    verify_global_at(CAP, &nodes)?;
    Ok(nodes)
}

// Each theorem checks at most this many instructions in a single kernel reduction.
const CHUNK: usize = 2047;

fn chunk_len(nodes: &[Node]) -> Option<usize> {
    let mut pending = 1;
    for (index, node) in nodes.iter().take(CHUNK).enumerate() {
        if matches!(node, Node::Split(..)) {
            pending += 1;
        } else {
            pending -= 1;
            if pending == 0 {
                return Some(index + 1);
            }
        }
    }
    None
}

fn digit(node: Node) -> u8 {
    match node {
        Node::Split(axis, _) => AXES.iter().position(|&(a, _)| a == axis).unwrap() as u8,
        _ => 7 + TESTS.iter().position(|&test| test == node).unwrap() as u8,
    }
}

fn write_box(out: &mut impl Write, cell: Cell) -> io::Result<()> {
    write!(out, "⟨")?;
    let mut cell = cell;
    for (i, (axis, _)) in AXES.into_iter().enumerate() {
        if i != 0 {
            write!(out, ", ")?;
        }
        let offset = match axis {
            Axis::V | Axis::T => 5000,
            _ => 0,
        };
        let span = coordinate(&mut cell, axis);
        write!(out, "⟨{}, {}⟩", span.lo + offset, span.hi + offset)?;
    }
    write!(out, "⟩")
}

fn declaration(out: &mut impl Write, start: usize, cell: Cell) -> io::Result<()> {
    if start == 0 {
        writeln!(
            out,
            "theorem root_covered : Covered {} root :=",
            CAP.value()
        )
    } else {
        write!(
            out,
            "private theorem part{start} : Covered {} ",
            CAP.value()
        )?;
        write_box(out, cell)?;
        writeln!(out, " :=")
    }
}

// Postorder declarations keep conversion local. The independent checker
// recomputes children from the parent, including across chunk boundaries.
fn emit(out: &mut impl Write, nodes: &[Node], start: usize, cell: Cell) -> io::Result<usize> {
    if let Some(n) = chunk_len(&nodes[start..]) {
        declaration(out, start, cell)?;
        // The low nibble is the next instruction. A leading one marks the end.
        write!(out, "  .chunk 0x1")?;
        for &node in nodes[start..start + n].iter().rev() {
            write!(out, "{:x}", digit(node))?;
        }
        writeln!(out, " (by decide +kernel)\n")?;
        return Ok(start + n);
    }
    let Node::Split(axis, _) = nodes[start] else {
        unreachable!("every leaf fits a chunk")
    };
    let split = bisect(cell, axis).expect("replayed interior cut");
    let left = start + 1;
    let right = emit(out, nodes, left, split.low)?;
    let end = emit(out, nodes, right, split.high)?;
    declaration(out, start, cell)?;
    writeln!(
        out,
        "  .split {} part{left} part{right}\n",
        digit(nodes[start])
    )?;
    Ok(end)
}

fn certificate(out: &mut impl Write, nodes: &[Node]) -> io::Result<()> {
    writeln!(
        out,
        "-- Generated by cargo run --release --features cert --example rank_one_terminal_cover"
    )?;
    writeln!(out, "import Mhd.Frontiers.RankOneKypReplay\n")?;
    writeln!(out, "namespace Mhd.RankOneKypReplay\n")?;
    // Release each reduction's working memory before starting the next.
    writeln!(out, "set_option Elab.async false")?;
    writeln!(
        out,
        "set_option maxRecDepth 8192\nset_option maxHeartbeats 4000000\n"
    )?;
    let end = emit(out, nodes, 0, CAP_SEARCH)?;
    assert_eq!(end, nodes.len());
    writeln!(out, "end Mhd.RankOneKypReplay")
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let nodes = discover()?;
    eprintln!(
        "Global replay accepted {} nodes, {} leaves",
        nodes.len(),
        nodes.len().div_ceil(2)
    );
    let mut out = io::BufWriter::new(io::stdout().lock());
    certificate(&mut out, &nodes)?;
    out.flush()?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn negative_odd_midpoint_preserves_the_shared_face() {
        let cell = Cell {
            t: Span { lo: -5, hi: -2 },
            ..CAP_SEARCH
        };
        let split = bisect(cell, Axis::T).unwrap();
        assert_eq!(split.node, Node::Split(Axis::T, -4));
        assert_eq!(split.low.t, Span { lo: -5, hi: -4 });
        assert_eq!(split.high.t, Span { lo: -4, hi: -2 });
        assert!(bisect(split.low, Axis::T).is_none());
    }

    #[test]
    fn depth_exhaustion_never_certifies_an_unresolved_cell() {
        let mut nodes = Vec::new();
        assert!(matches!(
            search(&mut nodes, CAP_SEARCH, DEPTH_LIMIT),
            Err(SearchError::Unresolved {
                cell: CAP_SEARCH,
                ..
            })
        ));
        assert!(nodes.is_empty());
    }

    #[test]
    fn chunk_boundaries_follow_complete_subtrees() {
        let split = Node::Split(Axis::A, 10000);
        let tree = [split, Node::Budget, split, TESTS[0], TESTS[1], Node::Open];
        assert_eq!(chunk_len(&tree[..4]), None);
        assert_eq!(chunk_len(&tree), Some(5));
        assert_eq!(chunk_len(&tree[1..]), Some(1));
        assert_eq!(chunk_len(&tree[2..]), Some(3));
    }

    #[test]
    fn global_cover_reproduces_the_certificate_and_requires_every_leaf() {
        let mut nodes = discover().unwrap();
        assert_eq!(verify_global_at(CAP, &nodes), Ok(()));
        let mut proof = Vec::new();
        certificate(&mut proof, &nodes).unwrap();
        // The published Rust package omits the Lean project.
        let project = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("proofs");
        if project.try_exists().unwrap() {
            let file = project.join("Mhd/Frontiers/RankOneKypCoverData.lean");
            let committed = std::fs::read(file).unwrap();
            assert!(
                proof == committed,
                "generated terminal cover differs from RankOneKypCoverData.lean"
            );
        }

        let last = nodes.len() - 1;
        nodes[last] = Node::Open;
        assert_eq!(
            verify_global_at(CAP, &nodes),
            Err(CoverError::Inconclusive(last))
        );
        nodes.pop();
        assert_eq!(
            verify_global_at(CAP, &nodes),
            Err(CoverError::Missing(last))
        );
    }
}
