use std::{
    array::from_fn,
    io::{self, ErrorKind, Write},
    iter::once,
};

use super::indices;
use crate::flow::{Cells, Layout, Velocity, probes::cell::centred};

/// Cells and spacing along three axes. A flow in two dimensions fills one flat
/// layer.
#[derive(Debug, Clone, Copy, PartialEq)]
pub(super) struct Grid {
    cells: [usize; 3],
    spacing: [f64; 3],
}

impl Grid {
    pub(super) fn of<const D: usize>(layout: &Layout<D>) -> Self {
        Self {
            cells: in_space(layout.cells(), 0),
            spacing: in_space(layout.spacing(), 1.0),
        }
    }
}

/// Writes VTK image data: the velocity at cell centres, then every named field.
///
/// The numbers follow the XML as raw little-endian blocks, each after its length
/// in bytes. [`ErrorKind::FileTooLarge`] if no file can hold them.
pub(super) fn write<const D: usize>(
    velocity: &Velocity<D>,
    fields: &[(&str, &Cells<D>)],
    out: &mut impl Write,
) -> io::Result<()> {
    let layout = velocity.layout();
    let count = layout.cells().iter().product::<usize>() as u64;
    let blocks = blocks(count, once(3).chain(fields.iter().map(|_| 1)));
    let blocks = blocks.ok_or(ErrorKind::FileTooLarge)?;
    let Grid { cells, spacing } = Grid::of(layout);
    let ([nx, ny, nz], [hx, hy, hz]) = (cells, spacing);
    let extent = format!("0 {nx} 0 {ny} 0 {nz}");
    write!(
        out,
        r#"<?xml version="1.0"?>
<VTKFile type="ImageData" version="1.0" byte_order="LittleEndian" header_type="UInt64">
  <ImageData WholeExtent="{extent}" Origin="0 0 0" Spacing="{hx:?} {hy:?} {hz:?}">
    <Piece Extent="{extent}">
      <CellData Vectors="velocity">
"#
    )?;
    let scalars = fields.iter().map(|&(name, _)| (name, 1));
    let arrays = once(("velocity", 3)).chain(scalars);
    for ((name, components), Block { offset, .. }) in arrays.zip(&blocks) {
        writeln!(
            out,
            r#"        <DataArray type="Float64" Name="{name}" NumberOfComponents="{components}" format="appended" offset="{offset}"/>"#
        )?;
    }
    write!(
        out,
        r#"      </CellData>
    </Piece>
  </ImageData>
  <AppendedData encoding="raw">
_"#
    )?;
    out.write_all(&blocks[0].length.to_le_bytes())?;
    // VTK counts the first axis fastest.
    for index in indices(layout.cells()) {
        let centred: [_; D] = from_fn(|axis| centred(velocity, axis, index));
        for value in in_space(centred, 0.0) {
            out.write_all(&value.to_le_bytes())?;
        }
    }
    for ((_, cells), block) in fields.iter().zip(&blocks[1..]) {
        out.write_all(&block.length.to_le_bytes())?;
        for index in indices(layout.cells()) {
            let value = cells.get(index).expect("the index is inside the grid");
            out.write_all(&value.to_le_bytes())?;
        }
    }
    write!(out, "\n  </AppendedData>\n</VTKFile>\n")
}

/// The first `D` of three entries, then `rest`.
fn in_space<const D: usize, T: Copy>(values: [T; D], rest: T) -> [T; 3] {
    from_fn(|axis| values.get(axis).copied().unwrap_or(rest))
}

/// Bytes before a block and in it, neither with its own length in front.
#[derive(Debug, PartialEq)]
struct Block {
    offset: u64,
    length: u64,
}

/// One block for each number of `components`. None if they end where no file can,
/// as systems and VTK keep positions in 64 bits with a sign.
fn blocks(cells: u64, components: impl Iterator<Item = u64>) -> Option<Vec<Block>> {
    let mut offset = 0_u64;
    let block = |components| {
        let length = cells
            .checked_mul(components)?
            .checked_mul(size_of::<f64>() as u64)?;
        let block = Block { offset, length };
        offset = offset
            .checked_add(size_of::<u64>() as u64)?
            .checked_add(length)?;
        i64::try_from(offset).ok().map(|_| block)
    };
    components.map(block).collect()
}

#[test]
fn blocks_follow_each_other_as_far_as_a_file_goes() {
    let block = |offset, length| Block { offset, length };
    let found = blocks(5, [3, 1, 1].into_iter()).unwrap();
    assert_eq!(found, [block(0, 120), block(128, 40), block(176, 40)]);
    // Each scalar takes 2^60 bytes with its length, and a file 2^63 less one.
    let cells = (1 << 57) - 1;
    assert_eq!(blocks(cells, [1; 7].into_iter()).unwrap().len(), 7);
    assert_eq!(blocks(cells, [1; 8].into_iter()), None);
    // The first product, the second, and the sum would each overflow.
    for (cells, components) in [(u64::MAX, 3), (1 << 61, 1), ((1 << 61) - 1, 1)] {
        assert_eq!(blocks(cells, [components].into_iter()), None);
    }
}
