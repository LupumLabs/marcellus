use fusion::mhd::Frame;
use hce::{WorkBudget, WorkMeter};
use std::fmt::Write;

pub fn magnetic(
    [nx, ny, nz]: [usize; 3],
    sample: impl Fn(usize, usize, usize) -> [f64; 3],
) -> Frame {
    let mut text = format!(
        r#"<?xml version="1.0"?>
<VTKFile type="ImageData" version="0.1" byte_order="LittleEndian">
<ImageData WholeExtent="0 {nx} 0 {ny} 0 {nz}" Origin="0 0 0" Spacing="1 1 1">
<Piece Extent="0 {nx} 0 {ny} 0 {nz}">
<CellData>
<DataArray type="Float64" Name="magnetic_field" NumberOfComponents="3" format="ascii">"#
    );
    for z in 0..nz {
        for y in 0..ny {
            for x in 0..nx {
                let [a, b, c] = sample(x, y, z);
                write!(text, "{a} {b} {c} ").unwrap();
            }
        }
    }
    text.push_str("</DataArray>\n</CellData>\n</Piece>\n</ImageData>\n</VTKFile>\n");
    Frame::decode(text.as_bytes(), &mut WorkMeter::new(WorkBudget::UNBOUNDED)).unwrap()
}
