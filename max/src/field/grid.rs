use std::{array::from_fn, collections::TryReserveError};

use super::{Axis, Domain, Ends, FieldError, Medium, yee};

mod boundary;

/// The three axes in order, as indices.
pub(super) const AXES: [usize; 3] = [0, 1, 2];

/// The two axes after `axis`, in cyclic order.
pub(super) fn after(axis: usize) -> [usize; 2] {
    [(axis + 1) % 3, (axis + 2) % 3]
}

/// [direction of difference, component] for the positive and negative curl terms.
pub(super) fn curl_axes(axis: usize) -> [[usize; 2]; 2] {
    let [p, q] = after(axis);
    [[p, q], [q, p]]
}

/// The most that a vector could address of the largest thing that a cell has.
const MOST_ENTRIES: usize = isize::MAX as usize / size_of::<Medium>();

/// A uniform grid of cells and how its fields lie in memory.
///
/// Index `i` counts from zero in the cells. An edge along `a` starts at the lower
/// corner of its cell and a face across `a` lies on the lower side of its cell.
/// Every block has one more entry on both sides of each axis. In two dimensions the
/// third axis has one cell of unit length, stride zero and no such entries.
#[derive(Debug, Clone, Copy, PartialEq)]
pub(super) struct Grid {
    pub(super) cells: [usize; 3],
    /// That of the third axis is one in two dimensions.
    pub(super) lengths: [f64; 3],
    pub(super) spacing: [f64; 3],
    pub(super) ends: [Ends; 3],
    /// Entries between neighbours along each axis.
    pub(super) stride: [usize; 3],
    /// Entries of a block.
    pub(super) len: usize,
    axes: usize,
}

/// The indices from `first` up to but not including `end`, along each axis.
#[derive(Debug, Clone, Copy)]
pub(super) struct Extent {
    first: [usize; 3],
    end: [usize; 3],
}

impl Extent {
    /// Whether an index is before the end. Those before the first are in walls.
    pub(super) fn reaches(&self, index: [usize; 3]) -> bool {
        (0..3).all(|b| index[b] < self.end[b])
    }

    /// How many indices there are, no more than entries in a block.
    #[cfg(feature = "field-io")]
    pub(super) fn count(&self) -> usize {
        (0..3).map(|b| self.end[b] - self.first[b]).product()
    }
}

impl Grid {
    pub(super) fn new<const D: usize>(
        domain: &Domain<D>,
        cells: [usize; D],
        limit: usize,
    ) -> Result<Self, FieldError> {
        const { assert!(D == 2 || D == 3, "a grid has 2 or 3 axes") }
        if let Some(axis) = cells.iter().position(|&n| n == 0) {
            return Err(FieldError::Cells {
                axis: Axis::ALL[axis],
            });
        }
        let admitted = |length: &f64| length.is_finite() && *length > 0.0;
        if let Some(axis) = domain.lengths.iter().position(|length| !admitted(length)) {
            return Err(FieldError::Length {
                axis: Axis::ALL[axis],
            });
        }
        let count = cells.iter().try_fold(1_usize, |all, &n| all.checked_mul(n));
        if count.is_none_or(|count| count > limit) {
            return Err(FieldError::Capacity { limit });
        }
        let mut stride = [0; 3];
        let mut len = 1_usize;
        for axis in (0..D).rev() {
            stride[axis] = len;
            // No axis has more cells than all together, which fit a `usize`.
            let padded = cells[axis].checked_add(2);
            let next = padded.and_then(|padded| len.checked_mul(padded));
            let addressable = next.filter(|&len| len <= MOST_ENTRIES);
            len = addressable.ok_or(FieldError::Capacity { limit })?;
        }
        let cells = from_fn(|b| cells.get(b).copied().unwrap_or(1));
        let lengths = from_fn(|b| domain.lengths.get(b).copied().unwrap_or(1.0));
        Ok(Self {
            cells,
            lengths,
            spacing: from_fn(|b| lengths[b] / cells[b] as f64),
            ends: from_fn(|b| domain.ends.get(b).copied().unwrap_or(Ends::Periodic)),
            stride,
            len,
            axes: D,
        })
    }

    /// The area of a face across `axis`, in m².
    pub(super) fn area(&self, axis: usize) -> f64 {
        let [p, q] = after(axis);
        self.spacing[p] * self.spacing[q]
    }

    /// Whether faces across `axis` can carry flux: not all are walls, and the electric
    /// field around them can vary.
    pub(super) fn carries_flux(&self, axis: usize) -> bool {
        let along = |a: usize| (self.ends[a], self.cells[a]);
        let [first, second] = after(axis).map(along);
        boundary::carries_flux(along(axis), first, second)
    }

    /// Only an opening can leave an uncancelled edge on the rim of a section.
    #[cfg(feature = "field-io")]
    pub(super) fn closes_flux(&self, axis: usize) -> bool {
        let [first, second] = after(axis).map(|b| self.ends[b]);
        boundary::closes_flux(first, second)
    }

    /// The spacings of the axes along which fields vary.
    pub(super) fn varying(&self) -> &[f64] {
        &self.spacing[..self.axes]
    }

    /// The entry of a cell index.
    pub(super) fn entry(&self, index: [usize; 3]) -> usize {
        yee::entry(index, self.stride)
    }

    /// The position so many `cells` from the start of an axis, in m. That of the end is
    /// the length to the bit, and none is beyond it.
    pub(super) fn position(&self, axis: usize, cells: f64) -> f64 {
        self.lengths[axis] * (cells / self.cells[axis] as f64)
    }

    /// The position of the centre of an edge along `axis`, in m.
    pub(super) fn edge_centre<const D: usize>(&self, axis: usize, index: [usize; 3]) -> [f64; D] {
        from_fn(|b| {
            let centre = if b == axis { 0.5 } else { 0.0 };
            self.position(b, index[b] as f64 + centre)
        })
    }

    /// In how many openings an edge along `axis` lies.
    pub(super) fn openings(&self, axis: usize, index: [usize; 3]) -> usize {
        let on = |&b: &usize| b != axis && boundary::opening(self.ends[b], self.cells[b], index[b]);
        AXES.iter().filter(|b| on(b)).count()
    }

    /// The axis along which neighbours are adjacent in memory.
    pub(super) fn inner(&self) -> usize {
        self.axes - 1
    }

    /// The index of the face on the upper side of a cell across `axis`.
    pub(super) fn next(&self, axis: usize, mut index: [usize; 3]) -> [usize; 3] {
        index[axis] = boundary::upper(self.ends[axis], self.cells[axis], index[axis]);
        index
    }

    /// Cells on either side of an edge or face. An opening has only one.
    pub(super) fn beside(&self, axis: usize, plane: usize) -> [Option<usize>; 2] {
        boundary::beside(self.ends[axis], self.cells[axis], plane)
    }

    /// Every cell.
    pub(super) fn all(&self) -> Extent {
        Extent {
            first: [0; 3],
            end: self.cells,
        }
    }

    /// Wall vertices still receive currents on edges normal to the wall.
    pub(super) fn vertices(&self) -> Extent {
        Extent {
            first: [0; 3],
            end: from_fn(|b| self.cells[b] + usize::from(self.ends[b] != Ends::Periodic)),
        }
    }

    /// The edges along `axis` but those in conducting walls.
    pub(super) fn edges(&self, axis: usize) -> Extent {
        self.between_walls(|b| b != axis)
    }

    /// The faces across `axis` but those that are conducting walls.
    pub(super) fn faces(&self, axis: usize) -> Extent {
        self.between_walls(|b| b == axis)
    }

    /// With what lies in the walls at the ends of the axes that are `on_walls`, if
    /// those are open.
    fn between_walls(&self, on_walls: impl Fn(usize) -> bool) -> Extent {
        let spans = from_fn(|b| boundary::span(self.ends[b], self.cells[b], on_walls(b)));
        Extent {
            first: spans.each_ref().map(|r| r.start),
            end: spans.map(|r| r.end),
        }
    }

    /// The index and length of every row along the inner axis, in lexicographic order.
    pub(super) fn rows(&self, extent: Extent) -> impl Iterator<Item = ([usize; 3], usize)> {
        let Extent { first, end } = extent;
        let inner = self.inner();
        let [slow, fast] = if inner == 2 { [0, 1] } else { [2, 0] };
        (first[slow]..end[slow]).flat_map(move |i| {
            (first[fast]..end[fast]).map(move |j| {
                let mut index = first;
                (index[slow], index[fast]) = (i, j);
                (index, end[inner] - first[inner])
            })
        })
    }

    /// Every index of an extent with its entry.
    pub(super) fn entries(&self, extent: Extent) -> impl Iterator<Item = ([usize; 3], usize)> {
        let inner = self.inner();
        self.rows(extent).flat_map(move |(first, len)| {
            let start = self.entry(first);
            (0..len).map(move |k| {
                let mut index = first;
                index[inner] += k;
                (index, start + k)
            })
        })
    }

    /// A block of zeros for each component that is `carried`, and none for others.
    pub(super) fn blocks(&self, carried: [bool; 3]) -> Result<[Vec<f64>; 3], TryReserveError> {
        let mut blocks = [const { Vec::new() }; 3];
        for axis in AXES.into_iter().filter(|&a| carried[a]) {
            blocks[axis].try_reserve_exact(self.len)?;
            blocks[axis].resize(self.len, 0.0);
        }
        Ok(blocks)
    }

    /// The axes across `axis` that end where they begin.
    fn wrapped(&self, axis: usize) -> impl Iterator<Item = usize> {
        (0..self.axes).filter(move |&b| b != axis && self.ends[b] == Ends::Periodic)
    }

    /// Repeats the first edges along `axis` behind the last.
    pub(super) fn wrap_edges(&self, axis: usize, block: &mut [f64]) {
        for b in self.wrapped(axis) {
            yee::wrap_edges(self.cells[b], self.stride[b]).fill(block);
        }
    }

    /// Repeats the last faces across `axis` before the first.
    pub(super) fn wrap_faces(&self, axis: usize, block: &mut [f64]) {
        for b in self.wrapped(axis) {
            yee::wrap_faces(self.cells[b], self.stride[b]).fill(block);
        }
    }
}
