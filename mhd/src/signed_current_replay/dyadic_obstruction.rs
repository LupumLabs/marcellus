//! Bounded replay of an obstruction to exact binary-grid correction.
//!
//! The caller supplies a frozen oriented graph and signed source in common
//! integer units. Replay checks a sparse modular circulation and a dense
//! potential against those operands.

mod kernel;

use std::{error::Error, fmt, num::NonZeroU32};

pub use kernel::{Edge, SupportedCurrent};

/// An odd modulus of at least three. Composite moduli are allowed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OddModulus(u32);

impl OddModulus {
    /// Admit the modulus when it is odd and at least three.
    pub const fn new(modulus: u32) -> Option<Self> {
        if modulus >= 3 && modulus % 2 == 1 {
            Some(Self(modulus))
        } else {
            None
        }
    }

    /// The modulus used for each equation and the detection product.
    pub const fn get(self) -> u32 {
        self.0
    }

    /// Encode a signed value as its canonical residue.
    pub fn residue(self, value: i64) -> u32 {
        kernel::reduce_signed(value, self.0)
    }
}

/// Work and scratch limits for admission and each replay.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Limits {
    /// Maximum authoritative edge count.
    pub edges: usize,
    /// Maximum declared vertex count, including isolated vertices.
    pub vertices: usize,
    /// Maximum number of nonzero circulation entries.
    pub support: usize,
}

/// A table bounded by the caller.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Dimension {
    /// Authoritative edges.
    Edges,
    /// Vertex potentials and divergence rows.
    Vertices,
    /// Nonzero circulation entries.
    Support,
}

impl fmt::Display for Dimension {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Edges => "edges",
            Self::Vertices => "vertices",
            Self::Support => "support entries",
        })
    }
}

/// A failed admission or invalid obstruction witness.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ObstructionError {
    /// The declared or supplied size exceeds its cap.
    LimitExceeded {
        /// Table limited by the caller.
        dimension: Dimension,
        /// Declared or supplied size.
        count: usize,
        /// Configured maximum.
        limit: usize,
    },
    /// An edge names an undeclared endpoint.
    InvalidEndpoint {
        /// Index in the authoritative edge order.
        edge: usize,
        /// Undeclared vertex index.
        vertex: usize,
    },
    /// The dense potential must supply one value per vertex.
    PotentialCount {
        /// Declared vertex count.
        expected: usize,
        /// Number of potentials supplied.
        actual: usize,
    },
    /// The potential at this vertex is at least the modulus.
    InvalidPotentialResidue(usize),
    /// A support entry names an edge outside the authoritative layout.
    InvalidSupportEdge {
        /// Position in the sparse support.
        entry: usize,
        /// Undeclared edge index.
        edge: usize,
    },
    /// This support entry duplicates or precedes the previous edge index.
    UnorderedSupport(usize),
    /// The residue at this support entry is zero or is at least the modulus.
    InvalidSupportResidue(usize),
    /// At this edge the weighted current differs from the oriented potential drop.
    DropMismatch(usize),
    /// The divergence scratch could not be allocated.
    Allocation,
    /// The circulation has nonzero modular divergence.
    Unbalanced {
        /// First vertex with nonzero divergence.
        vertex: usize,
        /// Canonical residue of the signed inflow.
        residue: u32,
    },
}

impl fmt::Display for ObstructionError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::LimitExceeded {
                dimension,
                count,
                limit,
            } => write!(
                f,
                "{count} {dimension} exceed the obstruction limit of {limit}"
            ),
            Self::InvalidEndpoint { edge, vertex } => {
                write!(f, "edge {edge} names invalid vertex {vertex}")
            }
            Self::PotentialCount { expected, actual } => {
                write!(f, "expected {expected} potentials, got {actual}")
            }
            Self::InvalidPotentialResidue(vertex) => {
                write!(f, "potential at vertex {vertex} has a noncanonical residue")
            }
            Self::InvalidSupportEdge { entry, edge } => {
                write!(f, "support entry {entry} names invalid edge {edge}")
            }
            Self::UnorderedSupport(entry) => {
                write!(f, "support entry {entry} does not increase the edge index")
            }
            Self::InvalidSupportResidue(entry) => {
                write!(
                    f,
                    "support entry {entry} must have a nonzero canonical residue"
                )
            }
            Self::DropMismatch(edge) => write!(f, "modular potential drop differs at edge {edge}"),
            Self::Allocation => f.write_str("could not reserve modular divergence rows"),
            Self::Unbalanced { vertex, residue } => {
                write!(f, "vertex {vertex} has nonzero modular inflow {residue}")
            }
        }
    }
}

impl Error for ObstructionError {}

fn check_limit(dimension: Dimension, count: usize, limit: usize) -> Result<(), ObstructionError> {
    if count > limit {
        return Err(ObstructionError::LimitExceeded {
            dimension,
            count,
            limit,
        });
    }
    Ok(())
}

/// An obstruction problem borrowing the authoritative oriented edges and source.
#[derive(Clone, Copy)]
pub struct Problem<'a> {
    edges: &'a [Edge],
    vertices: usize,
    support_limit: usize,
}

impl fmt::Debug for Problem<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Problem")
            .field("edge_count", &self.edges.len())
            .field("vertex_count", &self.vertices)
            .field("support_limit", &self.support_limit)
            .finish()
    }
}

impl<'a> Problem<'a> {
    /// Admit positive material and a signed source given in common integer units.
    ///
    /// The caller binds the slice to the intended problem. Admission checks
    /// dimension limits and endpoint indices. Loops and parallel edges are allowed.
    pub fn new(
        edges: &'a [Edge],
        vertices: usize,
        limits: Limits,
    ) -> Result<Self, ObstructionError> {
        check_limit(Dimension::Edges, edges.len(), limits.edges)?;
        check_limit(Dimension::Vertices, vertices, limits.vertices)?;
        for (edge, record) in edges.iter().enumerate() {
            for vertex in [record.tail, record.head] {
                if vertex >= vertices {
                    return Err(ObstructionError::InvalidEndpoint { edge, vertex });
                }
            }
        }
        Ok(Self {
            edges,
            vertices,
            support_limit: limits.support,
        })
    }

    /// The original edge and source records to which an obstruction applies.
    pub const fn edges(&self) -> &'a [Edge] {
        self.edges
    }

    /// The full vertex count of the admitted graph.
    pub const fn vertices(&self) -> usize {
        self.vertices
    }

    /// Check a sparse circulation and a dense potential in vertex order.
    ///
    /// The explicit support uses sorted edge indices and nonzero canonical
    /// residues. Every omitted current is zero. The scratch is one u32 per
    /// vertex, and replay uses a full edge scan and a sparse accumulation.
    /// `Ok(None)` means a valid circulation and potential with zero detection.
    /// That result leaves exact dyadic representability unresolved.
    pub fn verify(
        &self,
        modulus: OddModulus,
        support: &[SupportedCurrent],
        potential: &[u32],
    ) -> Result<Option<Obstruction<'a>>, ObstructionError> {
        check_limit(Dimension::Support, support.len(), self.support_limit)?;
        if potential.len() != self.vertices {
            return Err(ObstructionError::PotentialCount {
                expected: self.vertices,
                actual: potential.len(),
            });
        }
        let m = modulus.get();
        if let Some(vertex) = potential.iter().position(|&residue| residue >= m) {
            return Err(ObstructionError::InvalidPotentialResidue(vertex));
        }
        let mut previous = None;
        for (entry, current) in support.iter().enumerate() {
            if current.edge >= self.edges.len() {
                return Err(ObstructionError::InvalidSupportEdge {
                    entry,
                    edge: current.edge,
                });
            }
            if previous.is_some_and(|edge| edge >= current.edge) {
                return Err(ObstructionError::UnorderedSupport(entry));
            }
            if current.residue == 0 || current.residue >= m {
                return Err(ObstructionError::InvalidSupportResidue(entry));
            }
            previous = Some(current.edge);
        }

        if let Some(edge) = kernel::first_bad_drop(self.edges, support, potential, m) {
            return Err(ObstructionError::DropMismatch(edge));
        }
        let mut rows = Vec::new();
        rows.try_reserve_exact(self.vertices)
            .map_err(|_| ObstructionError::Allocation)?;
        rows.resize(self.vertices, 0);
        let detection = kernel::accumulate(self.edges, support, m, &mut rows);
        if let Some(vertex) = kernel::first_nonzero(&rows) {
            return Err(ObstructionError::Unbalanced {
                vertex,
                residue: rows[vertex],
            });
        }
        Ok(NonZeroU32::new(detection).map(|detection| Obstruction {
            problem: *self,
            modulus,
            detection,
        }))
    }
}

/// Evidence excluding every dyadic grid for the admitted source's exact correction.
#[derive(Clone, Copy, Debug)]
pub struct Obstruction<'a> {
    problem: Problem<'a>,
    modulus: OddModulus,
    detection: NonZeroU32,
}

impl<'a> Obstruction<'a> {
    /// The graph and signed source bound to this verdict.
    pub const fn problem(&self) -> Problem<'a> {
        self.problem
    }

    /// The modulus at which the two equations and source pairing were checked.
    pub const fn modulus(&self) -> OddModulus {
        self.modulus
    }

    /// The nonzero canonical residue of the weighted signed source pairing.
    pub const fn detection(&self) -> NonZeroU32 {
        self.detection
    }
}

#[cfg(test)]
mod tests;
