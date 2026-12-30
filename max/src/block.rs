use std::{array::from_fn, fmt};

use crate::{Axis, Circuit, Error, Face, Limits, Node, error::zeros};

const AXES: [Axis; 3] = [Axis::X, Axis::Y, Axis::Z];

/// What a wall of a [`Block`] does to the current through it.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[non_exhaustive]
pub enum Wall {
    /// Lets none pass.
    Insulating,
    /// Is an electrode with this index, as in [`Node::Electrode`].
    Electrode(usize),
}

/// How a [`Block`] ends along one axis.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[non_exhaustive]
pub enum Span {
    /// The last cell meets the first. Takes at least two cells.
    Periodic,
    /// A wall where the axis starts, and one where it ends.
    Between(Wall, Wall),
}

/// A box of equal cells, with one corner at the origin, to make a [`Circuit`] of.
///
/// Cells count in lexicographic order, the last axis fastest. For a problem in two
/// dimensions give the third axis one cell between insulating walls.
///
/// ```
/// use max::{Block, Limits, PotentialInputs, SolveOptions, Span, Wall};
///
/// // Liquid metal flows along y through a magnetic field along z, between two
/// // electrodes 0.1 m apart in x. How much current do they collect?
/// let insulated = Span::Between(Wall::Insulating, Wall::Insulating);
/// let plates = Span::Between(Wall::Electrode(0), Wall::Electrode(1));
/// let duct = Block::new([0.1, 1.0, 0.1], [16, 1, 16], [plates, insulated, insulated])?;
/// let limits = Limits { cells: 256, electrodes: 2, faces: 1024 };
/// let duct = duct.circuit(|_| 1e6, limits)?;
/// // Fastest in the middle, 0.5 m/s on average.
/// let velocity = duct.on_faces(|[_, _, z]| [0.0, 300.0 * z * (0.1 - z), 0.0])?;
/// let induction = duct.on_faces(|_| [0.0, 0.0, 0.2])?;
/// let solved = duct.circuit().solve_potential(
///     PotentialInputs {
///         electrode_potential: &[0.0, 0.0],
///         velocity: &velocity,
///         magnetic_induction: &induction,
///         boundary_inflow: &[0.0; 256],
///     },
///     SolveOptions { tolerance_amperes: 1e-6, max_iterations: 1000 },
/// )?;
/// // Short-circuited, `sigma u B` over an area of 0.1 m².
/// let collected = solved.currents().electrode_supply()[0];
/// assert!((collected / 1e4 - 1.0).abs() < 0.01);
/// # Ok::<(), Box<dyn std::error::Error>>(())
/// ```
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct Block {
    /// Each finite and above zero.
    lengths: [f64; 3],
    /// Each at least one, or two if periodic. Their product fits a `usize`, and the
    /// spacings, areas and volume of a cell are normal numbers.
    cells: [usize; 3],
    spans: [Span; 3],
}

/// Why there is no such [`Block`], or why it makes no [`Circuit`] or samples.
#[derive(Debug, Clone, PartialEq)]
#[non_exhaustive]
pub enum BlockError {
    /// A length that is not finite or not above zero.
    Length {
        /// Of that length.
        axis: usize,
    },
    /// An axis without cells, or a periodic one with fewer than two.
    Cells {
        /// Of that count.
        axis: usize,
    },
    /// Cells so large, small or thin that a spacing, an area or the volume would leave
    /// the range in which `f64` keeps all its digits.
    Range,
    /// A conductivity that is negative or not finite.
    Conductivity {
        /// Of that conductivity.
        cell: [usize; 3],
    },
    /// A sample with a component that is not finite.
    Sample {
        /// Of the face in the circuit.
        face: usize,
    },
    /// What [`Circuit::new`] refuses, with a count above the limits first of all.
    Circuit(Error),
}

impl fmt::Display for BlockError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Length { axis } => {
                write!(f, "the length of axis {axis} must be finite and above zero")
            }
            Self::Cells { axis } => write!(f, "axis {axis} has too few cells"),
            Self::Range => f.write_str("the size of the cells leaves the range of f64"),
            Self::Conductivity { cell } => {
                write!(
                    f,
                    "the conductivity of cell {cell:?} is negative or not finite"
                )
            }
            Self::Sample { face } => write!(f, "the sample at face {face} is not finite"),
            Self::Circuit(_) => f.write_str("the block does not make a circuit"),
        }
    }
}

impl std::error::Error for BlockError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            Self::Circuit(error) => Some(error),
            _ => None,
        }
    }
}

impl From<Error> for BlockError {
    fn from(error: Error) -> Self {
        Self::Circuit(error)
    }
}

impl Block {
    /// A box with its `lengths` in metres, finite and above zero, and its `cells` along
    /// each axis, at least one, or two along a periodic one.
    ///
    /// # Errors
    ///
    /// [`BlockError::Length`], [`BlockError::Cells`], [`BlockError::Range`], or
    /// [`Error::Capacity`] if a `usize` cannot count the cells.
    pub fn new(lengths: [f64; 3], cells: [usize; 3], spans: [Span; 3]) -> Result<Self, BlockError> {
        for axis in 0..3 {
            if !(lengths[axis].is_finite() && lengths[axis] > 0.0) {
                return Err(BlockError::Length { axis });
            }
            let least = 1 + usize::from(spans[axis] == Span::Periodic);
            if cells[axis] < least {
                return Err(BlockError::Cells { axis });
            }
        }
        let count = cells.iter().try_fold(1_usize, |all, &n| all.checked_mul(n));
        count.ok_or(Error::Capacity)?;
        let block = Self {
            lengths,
            cells,
            spans,
        };
        let sizes = (0..3).flat_map(|axis| [block.spacing()[axis], block.area(axis)]);
        if sizes.chain([block.volume()]).all(f64::is_normal) {
            Ok(block)
        } else {
            Err(BlockError::Range)
        }
    }

    /// In metres.
    pub fn lengths(&self) -> [f64; 3] {
        self.lengths
    }

    /// Along each axis.
    pub fn cells(&self) -> [usize; 3] {
        self.cells
    }

    /// Along each axis.
    pub fn spans(&self) -> [Span; 3] {
        self.spans
    }

    /// The index of a cell in a [`Circuit`]. None if there is no such cell.
    pub fn cell(&self, index: [usize; 3]) -> Option<usize> {
        let [_, m, n] = self.cells;
        self.has(index)
            .then(|| (index[0] * m + index[1]) * n + index[2])
    }

    /// The position of the centre of a cell, in metres. None if there is no such cell.
    pub fn centre(&self, index: [usize; 3]) -> Option<[f64; 3]> {
        let centre = || from_fn(|b| self.along(b, index[b] as f64 + 0.5));
        self.has(index).then(centre)
    }

    fn has(&self, index: [usize; 3]) -> bool {
        (0..3).all(|b| index[b] < self.cells[b])
    }

    /// Makes a circuit of cells with a `conductivity` in S/m each.
    ///
    /// Neighbours are linked by half of each in series. A face beside a cell of zero
    /// conductivity is left out, so that no current enters it. An electrode lies half
    /// a cell from the centres beside it, and the circuit has as many as the highest
    /// index of a wall asks for.
    ///
    /// Faces are in order of their axis, and for each axis in order of the cell that
    /// they lead out of, or into from an electrode.
    ///
    /// The `limits` are checked before anything is sampled. So they have to admit the
    /// faces that are left out later, too.
    ///
    /// # Errors
    ///
    /// [`BlockError::Conductivity`] or [`BlockError::Circuit`].
    pub fn circuit(
        self,
        mut conductivity: impl FnMut([usize; 3]) -> f64,
        limits: Limits,
    ) -> Result<BlockCircuit, BlockError> {
        let count = self.cells.iter().product();
        let electrodes = self.electrodes().ok_or(Error::Capacity)?;
        let most_faces = self.most_faces().ok_or(Error::Capacity)?;
        if count > limits.cells || electrodes > limits.electrodes || most_faces > limits.faces {
            return Err(Error::Capacity.into());
        }

        let mut sigma = zeros(count, 0.0)?;
        for (index, sigma) in self.indices().zip(&mut sigma) {
            *sigma = conductivity(index);
            if !(sigma.is_finite() && *sigma >= 0.0) {
                return Err(BlockError::Conductivity { cell: index });
            }
        }
        let number = self.faces(&sigma).count();
        let mut faces = Vec::new();
        faces
            .try_reserve_exact(number)
            .map_err(|_| Error::Allocation)?;
        faces.extend(self.faces(&sigma));
        let circuit = Circuit::new(zeros(count, self.volume())?, electrodes, faces, limits)?;
        Ok(BlockCircuit {
            block: self,
            circuit,
        })
    }

    fn spacing(&self) -> [f64; 3] {
        from_fn(|b| self.lengths[b] / self.cells[b] as f64)
    }

    /// Of a face of a cell across `axis`.
    fn area(&self, axis: usize) -> f64 {
        let spacing = self.spacing();
        spacing[(axis + 1) % 3] * spacing[(axis + 2) % 3]
    }

    /// Of a cell.
    fn volume(&self) -> f64 {
        self.area(0) * self.spacing()[0]
    }

    /// The coordinate that many `cells` from the origin, exact at both ends.
    fn along(&self, axis: usize, cells: f64) -> f64 {
        cells / self.cells[axis] as f64 * self.lengths[axis]
    }

    /// One more than the highest index of a wall. None if that has no `usize`.
    fn electrodes(&self) -> Option<usize> {
        let walls = self.spans.iter().flat_map(|span| match *span {
            Span::Periodic => [Wall::Insulating; 2],
            Span::Between(start, end) => [start, end],
        });
        walls.into_iter().try_fold(0, |most, wall| match wall {
            Wall::Insulating => Some(most),
            Wall::Electrode(index) => Some(most.max(index.checked_add(1)?)),
        })
    }

    /// The faces if every cell conducts. None if they have no `usize`.
    fn most_faces(&self) -> Option<usize> {
        let count: usize = self.cells.iter().product();
        (0..3).try_fold(0_usize, |faces, axis| {
            let cells = self.cells[axis];
            let across = match self.spans[axis] {
                Span::Periodic => cells,
                Span::Between(start, end) => {
                    let walls = [start, end].into_iter();
                    let electrodes = walls.filter(|wall| *wall != Wall::Insulating).count();
                    (cells - 1).checked_add(electrodes)?
                }
            };
            faces.checked_add((count / cells).checked_mul(across)?)
        })
    }

    fn indices(&self) -> impl Iterator<Item = [usize; 3]> {
        let [l, m, n] = self.cells;
        (0..l).flat_map(move |i| (0..m).flat_map(move |j| (0..n).map(move |k| [i, j, k])))
    }

    /// The faces between cells of conductivity `sigma`.
    fn faces(&self, sigma: &[f64]) -> impl Iterator<Item = Face> {
        let spacing = self.spacing();
        (0..3).flat_map(move |axis| {
            let step = self.cells[axis + 1..].iter().product::<usize>();
            let last = self.cells[axis] - 1;
            let area = self.area(axis);
            let link = move |tail, head, distance, conductivity| Face {
                tail,
                head,
                axis: AXES[axis],
                distance,
                area,
                conductivity,
            };
            let electrode = move |wall| match wall {
                Wall::Insulating => None,
                Wall::Electrode(index) => Some(Node::Electrode(index)),
            };
            let half = 0.5 * spacing[axis];
            let cells = self.indices().enumerate();
            cells.flat_map(move |(cell, index)| {
                let own = sigma[cell];
                let (start, end) = match self.spans[axis] {
                    Span::Periodic => (None, None),
                    Span::Between(start, end) => (electrode(start), electrode(end)),
                };
                let below = start.filter(|_| index[axis] == 0);
                let below = below.map(|start| link(start, Node::Cell(cell), half, own));
                let above = if index[axis] < last {
                    Some(cell + step)
                } else if self.spans[axis] == Span::Periodic {
                    Some(cell - last * step)
                } else {
                    None
                };
                let above = match above {
                    Some(next) => {
                        let sigma = in_series(own, sigma[next]);
                        Some(link(
                            Node::Cell(cell),
                            Node::Cell(next),
                            spacing[axis],
                            sigma,
                        ))
                    }
                    None => end.map(|end| link(Node::Cell(cell), end, half, own)),
                };
                let faces = [below, above].into_iter().flatten();
                faces.filter(|face| face.conductivity > 0.0)
            })
        })
    }
}

/// The conductivity of equal lengths of both in series, exact if they are equal.
fn in_series(a: f64, b: f64) -> f64 {
    let (low, high) = (a.min(b), a.max(b));
    if low == 0.0 {
        return 0.0;
    }
    low / (0.5 + 0.5 * (low / high))
}

/// A [`Circuit`] that knows where in its [`Block`] each face is.
#[derive(Debug)]
pub struct BlockCircuit {
    block: Block,
    circuit: Circuit,
}

impl BlockCircuit {
    /// What it was made of.
    pub fn block(&self) -> &Block {
        &self.block
    }

    /// To solve for its potential.
    pub fn circuit(&self) -> &Circuit {
        &self.circuit
    }

    /// Without the positions.
    pub fn into_circuit(self) -> Circuit {
        self.circuit
    }

    /// Samples a field at the centre of every face, in the order of the circuit's
    /// faces. A periodic seam lies where its axis ends.
    ///
    /// # Errors
    ///
    /// [`BlockError::Sample`], or [`Error::Allocation`].
    pub fn on_faces(
        &self,
        mut field: impl FnMut([f64; 3]) -> [f64; 3],
    ) -> Result<Vec<[f64; 3]>, BlockError> {
        let faces = self.circuit.faces();
        let mut samples = zeros(faces.len(), [0.0; 3])?;
        for (number, (sample, face)) in samples.iter_mut().zip(faces).enumerate() {
            *sample = field(self.face_centre(face));
            if !sample.iter().all(|component| component.is_finite()) {
                return Err(BlockError::Sample { face: number });
            }
        }
        Ok(samples)
    }

    fn face_centre(&self, face: &Face) -> [f64; 3] {
        let (cell, side) = match (face.tail, face.head) {
            (Node::Cell(cell), _) => (cell, 1.0),
            (_, Node::Cell(cell)) => (cell, 0.0),
            _ => unreachable!("a circuit has no face between two electrodes"),
        };
        let [_, m, n] = self.block.cells;
        let index = [cell / (m * n), cell / n % m, cell % n];
        let across = face.axis as usize;
        from_fn(|axis| {
            let offset = if axis == across { side } else { 0.5 };
            self.block.along(axis, index[axis] as f64 + offset)
        })
    }
}
