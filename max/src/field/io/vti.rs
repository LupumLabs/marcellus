use std::io::{self, ErrorKind, Write};

use crate::field::{
    Maxwell,
    grid::{AXES, after},
};

/// Cells and spacing along three axes, as VTK takes them. In two dimensions the
/// third has no cells, which makes one flat layer.
#[derive(Debug, Clone, Copy, PartialEq)]
pub(super) struct Image {
    pub(super) cells: [usize; 3],
    spacing: [f64; 3],
}

impl Image {
    pub(super) fn of<const D: usize>(solver: &Maxwell<D>) -> Self {
        let mut cells = solver.setup.grid.cells;
        cells[D..].fill(0);
        Self {
            cells,
            spacing: solver.setup.grid.spacing,
        }
    }
}

/// Writes VTK image data: the fields at the cell centres, and the current density if
/// any cell conducts.
///
/// The numbers follow the XML as raw little-endian blocks, each after its length in
/// bytes. [`ErrorKind::FileTooLarge`] if no file can hold them.
pub(super) fn write<const D: usize>(solver: &Maxwell<D>, out: &mut impl Write) -> io::Result<()> {
    let conducts = solver.cells.conduct();
    let names = &["E", "B", "J"][..if conducts { 3 } else { 2 }];
    let grid = &solver.setup.grid;
    let count = grid.all().count() as u64;
    let length = block(count, names.len() as u64).ok_or(ErrorKind::FileTooLarge)?;

    let Image { cells, spacing } = Image::of(solver);
    let ([nx, ny, nz], [hx, hy, hz]) = (cells, spacing);
    write!(
        out,
        r#"<?xml version="1.0"?>
<VTKFile type="ImageData" version="1.0" byte_order="LittleEndian" header_type="UInt64">
  <ImageData WholeExtent="0 {nx} 0 {ny} 0 {nz}" Origin="0 0 0" Spacing="{hx:?} {hy:?} {hz:?}">
    <Piece Extent="0 {nx} 0 {ny} 0 {nz}">
      <CellData Vectors="E">
"#
    )?;
    for (at, name) in names.iter().enumerate() {
        let offset = at as u64 * (length + PREFIX);
        writeln!(
            out,
            r#"        <DataArray type="Float64" Name="{name}" NumberOfComponents="3" format="appended" offset="{offset}"/>"#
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
    for name in names {
        out.write_all(&length.to_le_bytes())?;
        // VTK counts the first axis fastest.
        let [nx, ny, nz] = grid.cells;
        for k in 0..nz {
            for j in 0..ny {
                for i in 0..nx {
                    let cell = [i, j, k];
                    let vector = match *name {
                        "E" => electric(solver, cell),
                        "B" => induction(solver, cell),
                        _ => {
                            let conductivity = solver.cells.at(grid, cell).conductivity();
                            electric(solver, cell).map(|field| conductivity * field)
                        }
                    };
                    for value in vector {
                        out.write_all(&value.to_le_bytes())?;
                    }
                }
            }
        }
    }
    write!(out, "\n  </AppendedData>\n</VTKFile>\n")
}

/// Bytes of the length in front of a block.
const PREFIX: u64 = size_of::<u64>() as u64;

/// The bytes of three numbers for every cell. None if so many blocks end where no file
/// can, as systems and VTK keep positions in 64 bits with a sign.
fn block(cells: u64, blocks: u64) -> Option<u64> {
    let length = cells.checked_mul(3 * size_of::<f64>() as u64)?;
    let end = length.checked_add(PREFIX)?.checked_mul(blocks)?;
    i64::try_from(end).ok().map(|_| length)
}

/// In V/m, the mean of the four edges along each axis around a cell.
fn electric<const D: usize>(solver: &Maxwell<D>, cell: [usize; 3]) -> [f64; 3] {
    AXES.map(|axis| {
        let [p, q] = after(axis);
        // Beyond the last cell lies what an axis ends in: the first edges again, zero
        // in a wall, or the edges in an opening. Where nothing varies it is the same.
        let edge = |i, j| {
            let mut at = cell;
            (at[p], at[q]) = (at[p] + i, at[q] + j);
            let field = solver.fields.electric(axis, solver.setup.grid.entry(at));
            field.unwrap_or(0.0)
        };
        0.25 * ((edge(0, 0) + edge(0, 1)) + (edge(1, 0) + edge(1, 1)))
    })
}

/// In T, the mean of the two faces of a cell across each axis, at the time of the
/// electric field.
fn induction<const D: usize>(solver: &Maxwell<D>, cell: [usize; 3]) -> [f64; 3] {
    let grid = &solver.setup.grid;
    AXES.map(|axis| {
        let [lower, upper] = [cell, grid.next(axis, cell)].map(|face| {
            let entry = grid.entry(face);
            let flux = solver
                .fields
                .centred_flux(grid, &solver.scheme, axis, entry);
            flux.unwrap_or(0.0)
        });
        0.5 * (lower + upper) / grid.area(axis)
    })
}

#[test]
fn blocks_end_where_a_file_can() {
    assert_eq!(block(5, 2), Some(120));
    // Each takes almost 2^62 bytes with its length, and a file 2^63 less one.
    let cells = ((1 << 62) - 32) / 24;
    assert_eq!(block(cells, 2), Some(24 * cells));
    assert_eq!(block(cells, 3), None);
    assert_eq!(block(u64::MAX, 1), None);
    assert_eq!(block(u64::MAX / 24, 1), None);
}
