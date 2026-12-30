//! Offsets in the padded edge and face blocks of a Yee grid.

use std::ops::Range;

/// Include one lower ghost plane. The absent axis of a plane has stride zero.
fn offset(i: usize, stride: usize) -> usize {
    i * stride + stride
}

pub(super) fn entry([i, j, k]: [usize; 3], [x, y, z]: [usize; 3]) -> usize {
    offset(i, x) + offset(j, y) + offset(k, z)
}

/// Edge rows on the low and high sides of a face row.
pub(super) fn ahead(
    start: usize,
    len: usize,
    stride: usize,
    carried: bool,
) -> Option<(Range<usize>, Range<usize>)> {
    if stride == 0 || !carried {
        return None;
    }
    let upper = start + stride;
    Some((start..start + len, upper..upper + len))
}

/// Copy one plane within each slab perpendicular to the periodic axis.
pub(super) struct Seam {
    slab: usize,
    source: Range<usize>,
    target: usize,
}

impl Seam {
    pub(super) fn fill(self, block: &mut [f64]) {
        for slab in block.chunks_exact_mut(self.slab) {
            slab.copy_within(self.source.clone(), self.target);
        }
    }
}

pub(super) fn wrap_edges(cells: usize, stride: usize) -> Seam {
    Seam {
        slab: (cells + 2) * stride,
        source: stride..2 * stride,
        target: (cells + 1) * stride,
    }
}

pub(super) fn wrap_faces(cells: usize, stride: usize) -> Seam {
    Seam {
        slab: (cells + 2) * stride,
        source: cells * stride..(cells + 1) * stride,
        target: 0,
    }
}

/// Face rows below and above an edge row. Each axis has a lower ghost.
pub(super) fn behind(
    start: usize,
    len: usize,
    stride: usize,
    carried: bool,
) -> Option<(Range<usize>, Range<usize>)> {
    if stride == 0 || !carried {
        return None;
    }
    let lower = start - stride;
    Some((lower..lower + len, start..start + len))
}
