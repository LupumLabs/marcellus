use super::array::Encoding;
use super::{
    Document, MAX_FIELDS, MAX_IMAGE_BYTES, MAX_VALUES, RecordError, attribute, identifier, number,
};
use crate::geom::Lattice;
use alloc::{string::String, vec::Vec};
use hce::{WorkMeter, WorkUsage};

/// One dense, x-fastest, cell-centered channel.
pub enum Samples<'a> {
    /// One real sample per cell.
    Scalar(&'a [f64]),
    /// One Cartesian vector per cell.
    Vector(&'a [[f64; 3]]),
}

struct Array {
    name: String,
    components: usize,
    values: Vec<f64>,
}

/// One complete VTI frame. The caller may drop the input bytes after decoding.
pub struct Frame {
    grid: Lattice,
    origin: [f64; 3],
    spacing: [f64; 3],
    fields: Vec<Array>,
}

impl Frame {
    /// Admits ASCII or inline binary, little-endian Float64 CellData.
    /// Charges one read word per eight bytes rounded up, one action per
    /// axis interval and decoded value, two rounds plus one per field.
    /// Work charged before a later error stays consumed.
    ///
    /// # Errors
    ///
    /// Rejects unsupported XML, incompatible shapes, invalid sample data or
    /// insufficient work. A rejected field discards every preceding field.
    pub fn decode(bytes: &[u8], meter: &mut WorkMeter) -> Result<Self, RecordError> {
        let mut doc = Document::new(bytes, MAX_IMAGE_BYTES, meter)?;
        let encoding = match doc.next()? {
            r#"<VTKFile type="ImageData" version="0.1" byte_order="LittleEndian">"# => {
                Encoding::Ascii
            }
            r#"<VTKFile type="ImageData" version="0.1" byte_order="LittleEndian" header_type="UInt32">"# => {
                Encoding::Binary
            }
            _ => return Err(RecordError::Syntax(doc.line)),
        };
        let mut line = doc.next()?;
        let extent = attribute(&mut line, "<ImageData WholeExtent=\"").ok_or(RecordError::Grid)?;
        let grid = lattice(extent).ok_or(RecordError::Grid)?;
        let origin = attribute(&mut line, " Origin=\"")
            .and_then(triple)
            .ok_or(RecordError::Grid)?;
        let spacing = attribute(&mut line, " Spacing=\"")
            .and_then(triple)
            .ok_or(RecordError::Grid)?;
        if line != ">" {
            return Err(RecordError::Grid);
        }
        meter.charge(WorkUsage {
            read_words: 0,
            rounds: 1,
            actions: grid.extents().into_iter().map(u64::from).sum(),
        })?;
        for ((x, h), n) in origin.into_iter().zip(spacing).zip(grid.extents()) {
            // Endpoints alone miss interior aliases when rounding alternates.
            let mut left = x;
            for i in 0..n {
                let center = x + h * (f64::from(i) + 0.5);
                let right = x + h * f64::from(i + 1);
                if !(left < center && center < right && right.is_finite()) {
                    return Err(RecordError::Grid);
                }
                left = right;
            }
        }
        let mut piece = doc.next()?;
        if attribute(&mut piece, "<Piece Extent=\"") != Some(extent) || piece != ">" {
            return Err(RecordError::Grid);
        }
        doc.expect("<CellData>")?;
        let mut fields = Vec::<Array>::new();
        let mut remaining = MAX_VALUES;
        loop {
            let mut line = doc.next()?;
            if line == "</CellData>" {
                break;
            }
            if fields.len() == MAX_FIELDS {
                return Err(RecordError::Fields);
            }
            let name = attribute(&mut line, "<DataArray type=\"Float64\" Name=\"")
                .filter(|s| identifier(s))
                .ok_or(RecordError::Fields)?;
            if fields.iter().any(|other| other.name == name) {
                return Err(RecordError::Fields);
            }
            let components = match attribute(&mut line, " NumberOfComponents=\"") {
                Some("1") => 1,
                Some("3") => 3,
                _ => return Err(RecordError::Fields),
            };
            if attribute(&mut line, " format=\"") != Some(encoding.spelling()) {
                return Err(RecordError::Syntax(doc.line));
            }
            let data = line
                .strip_prefix('>')
                .and_then(|text| text.strip_suffix("</DataArray>"))
                .ok_or(RecordError::Syntax(doc.line))?;
            let count = grid.cells() as usize * components;
            remaining = remaining.checked_sub(count).ok_or(RecordError::Values)?;
            meter.charge(WorkUsage {
                read_words: 0,
                rounds: 1,
                actions: count as u64,
            })?;
            let values = encoding.values(data, count, fields.len())?;
            fields.try_reserve(1).map_err(|_| RecordError::Allocation)?;
            let mut owned = String::new();
            owned
                .try_reserve_exact(name.len())
                .map_err(|_| RecordError::Allocation)?;
            owned.push_str(name);
            fields.push(Array {
                name: owned,
                components,
                values,
            });
        }
        doc.expect("</Piece>")?;
        doc.expect("</ImageData>")?;
        doc.finish()?;
        if fields.is_empty() {
            return Err(RecordError::Fields);
        }
        Ok(Self {
            grid,
            origin,
            spacing,
            fields,
        })
    }

    /// Cell extents and x-fastest layout.
    pub const fn grid(&self) -> Lattice {
        self.grid
    }

    /// Lower physical corner, half a spacing before the first sample.
    pub const fn origin(&self) -> [f64; 3] {
        self.origin
    }

    /// Physical cell widths.
    pub const fn spacing(&self) -> [f64; 3] {
        self.spacing
    }

    /// Borrows a unique, shape-checked channel by producer name.
    pub fn samples(&self, name: &str) -> Option<Samples<'_>> {
        let field = self.fields.iter().find(|a| a.name == name)?;
        Some(if field.components == 1 {
            Samples::Scalar(&field.values)
        } else {
            Samples::Vector(field.values.as_chunks::<3>().0)
        })
    }
}

fn lattice(extent: &str) -> Option<Lattice> {
    let mut words = extent.split_ascii_whitespace();
    let mut extents = [0; 3];
    for n in &mut extents {
        if words.next()? != "0" {
            return None;
        }
        *n = words.next()?.parse().ok()?;
    }
    if words.next().is_some() {
        return None;
    }
    Lattice::new(extents).ok()
}

fn triple(text: &str) -> Option<[f64; 3]> {
    let mut words = text.split_ascii_whitespace();
    let result = [
        number(words.next()?)?,
        number(words.next()?)?,
        number(words.next()?)?,
    ];
    words.next().is_none().then_some(result)
}
