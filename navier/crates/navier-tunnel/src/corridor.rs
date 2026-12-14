use core::fmt;

use crate::domain::FaceConnection;
use crate::{Domain, Face};

use stencil::admits_interior;

mod stencil;

/// Why an ordered path did not certify a two-terminal corridor.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CorridorError {
    TooShort,
    TooLong { maximum: usize, actual: usize },
    InactiveCell { cell: [usize; 3] },
    RepeatedCell { cell: [usize; 3] },
    MissingSharedFace { from: [usize; 3], to: [usize; 3] },
    InteriorOpening { cell: [usize; 3] },
    InteriorContact { cell: [usize; 3] },
}

impl fmt::Display for CorridorError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::TooShort => write!(f, "a corridor needs at least two cells"),
            Self::TooLong { maximum, actual } => {
                write!(
                    f,
                    "corridor has {actual} cells, with at most {maximum} available"
                )
            }
            Self::InactiveCell { cell } => write!(f, "corridor cell {cell:?} is inactive"),
            Self::RepeatedCell { cell } => write!(f, "corridor repeats cell {cell:?}"),
            Self::MissingSharedFace { from, to } => {
                write!(f, "corridor cells {from:?} and {to:?} have no shared face")
            }
            Self::InteriorOpening { cell } => {
                write!(f, "corridor interior {cell:?} is on an opening")
            }
            Self::InteriorContact { cell } => {
                write!(
                    f,
                    "corridor interior {cell:?} has an additional shared face"
                )
            }
        }
    }
}

impl std::error::Error for CorridorError {}

/// An ordered chain of unit edges inside one particular domain.
///
/// Its interior cells have exactly the two chain edges and carry no inlet
/// forcing or outlet grounding. The terminals can have other contacts and
/// boundary terms. When the original interior rows balance, the chain contributes
/// `(u_start - u_finish) / edge_length` at the start and its negative at the
/// finish. Certification itself checks only the geometry.
#[derive(Clone, Copy)]
pub struct Corridor<'a> {
    domain: &'a Domain,
    vertices: &'a [[usize; 3]],
    reversed: bool,
}

impl fmt::Debug for Corridor<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Corridor")
            .field("dimensions", &self.domain.grid().dimensions())
            .field("endpoints", &self.endpoints())
            .field("edge_length", &self.edge_length())
            .finish()
    }
}

impl<'a> Corridor<'a> {
    pub fn domain(&self) -> &'a Domain {
        self.domain
    }

    /// Terminals in order from start to finish.
    pub fn endpoints(&self) -> [[usize; 3]; 2] {
        let first = self.vertices[0];
        let last = self.vertices[self.edge_length()];
        if self.reversed {
            [last, first]
        } else {
            [first, last]
        }
    }

    /// Number of unit edges in the chain.
    pub fn edge_length(&self) -> usize {
        self.vertices.len() - 1
    }

    /// The certified cells in orientation order, including both terminals.
    pub fn cells(&self) -> impl DoubleEndedIterator<Item = [usize; 3]> + ExactSizeIterator + '_ {
        (0..self.vertices.len()).map(|i| {
            let index = if self.reversed {
                self.edge_length() - i
            } else {
                i
            };
            self.vertices[index]
        })
    }

    /// Reorient the same chain. Its length and domain are unchanged.
    #[must_use]
    pub fn reversed(self) -> Self {
        Self {
            reversed: !self.reversed,
            ..self
        }
    }
}

/// Admit a simple path with unforced, ungrounded, degree-two interiors.
///
/// Cells must be active in `domain` and supplied in face-adjacent order,
/// including both terminals. Validation scans at most six faces per path
/// edge and may scan the examined prefix once on a missing face. It uses
/// constant temporary space.
pub fn certify_corridor<'a>(
    domain: &'a Domain,
    vertices: &'a [[usize; 3]],
) -> Result<Corridor<'a>, CorridorError> {
    let [start, _, ..] = vertices else {
        return Err(CorridorError::TooShort);
    };
    let count = domain.grid().cell_count();
    let nx = domain.grid().dimensions()[0];
    if vertices.len() > count {
        return Err(CorridorError::TooLong {
            maximum: count,
            actual: vertices.len(),
        });
    }

    let mut cell = *start;
    let start_index = active_index(domain, cell)?;
    let mut index = start_index;
    let mut toward_start: Option<Face> = None;
    for (position, &next) in vertices.iter().enumerate().skip(1) {
        let next_index = active_index(domain, next)?;
        let toward_finish = Face::ALL
            .into_iter()
            .find(|&face| {
                matches!(domain.face_connection(index, face), FaceConnection::Shared(q) if q == next_index)
            })
            .ok_or_else(|| {
                // A missing face can still name a previously visited vertex.
                // Scan once here to preserve the repeated-cell diagnostic.
                if vertices[..position].contains(&next) {
                    CorridorError::RepeatedCell { cell: next }
                } else {
                    CorridorError::MissingSharedFace { from: cell, to: next }
                }
            })?;

        // The prefix through cell is distinct and every strict interior
        // already has just its two reciprocal path faces. Reaching one of
        // those interiors via a shared face must return to the predecessor.
        if next_index == start_index || toward_start == Some(toward_finish) {
            return Err(CorridorError::RepeatedCell { cell: next });
        }

        if let Some(back) = toward_start
            && !admits_interior(domain.stencils[index], back.bit(), toward_finish.bit())
        {
            return Err(if cell[0] == 0 || cell[0] == nx - 1 {
                CorridorError::InteriorOpening { cell }
            } else {
                CorridorError::InteriorContact { cell }
            });
        }

        cell = next;
        index = next_index;
        toward_start = Some(toward_finish.opposite());
    }

    Ok(Corridor {
        domain,
        vertices,
        reversed: false,
    })
}

fn active_index(domain: &Domain, cell: [usize; 3]) -> Result<usize, CorridorError> {
    domain
        .fluid_index(cell)
        .ok_or(CorridorError::InactiveCell { cell })
}
