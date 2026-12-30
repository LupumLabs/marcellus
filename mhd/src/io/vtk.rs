//! Zero-dependency VTK XML `ImageData` (`.vti`) and `Collection` (`.pvd`) exporters for ParaView.
//!
//! All solver fields in `mhd` use x-fastest cell ordering `site = x + nx * (y + ny * z)`, which
//! matches VTK `ImageData` `CellData` natively without transposing.

use std::{collections::HashSet, fmt, path::Path};

use super::{IoError, write_atomic};
use crate::{
    OwnedMhdState, PeriodicMhd3,
    hall_ct::{
        HallCtState, average_pair_exact, cell_centered_current_for_flux, cell_magnetic_for_flux,
        coupled::CoupledHallState,
    },
};

const MAX_FIELD_NAME_LEN: usize = 128;
const MAX_RELATIVE_PATH_LEN: usize = 1024;
/// Maximum cell extent per axis so both inclusive endpoint `n` and point count `n + 1` fit in
/// signed 32-bit VTK `ImageData` extents (`0..=i32::MAX - 1`).
const MAX_VTK_AXIS_EXTENT: usize = (i32::MAX - 1) as usize;
const BASE64_TABLE: &[u8; 64] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";

/// Data-array encoding inside a VTK XML `.vti` file.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum VtiEncoding {
    /// Human-readable space-separated shortest round-trip IEEE-754 decimals (`format="ascii"`).
    Ascii,
    /// Little-endian IEEE-754 `Float64` bytes prefixed by a 4-byte LE `u32` byte count and encoded
    /// as standard base64 (`format="binary"`, `header_type="UInt32"`).
    Base64Binary,
}

/// Validated uniform Cartesian grid metadata for VTK `ImageData` `CellData` exports.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct VtiGrid {
    extents: [usize; 3],
    spacing: [f64; 3],
    origin: [f64; 3],
    cell_count: usize,
}

impl VtiGrid {
    /// Construct a validated grid with `origin = [0.0; 3]`.
    pub fn new(extents: [usize; 3], spacing: [f64; 3]) -> Result<Self, IoError> {
        for (axis, &n) in extents.iter().enumerate() {
            if n == 0 {
                return Err(IoError::EmptyExtent { axis });
            }
            if n > MAX_VTK_AXIS_EXTENT {
                return Err(IoError::ExtentExceedsVtkLimit { axis, extent: n });
            }
        }
        for (axis, &h) in spacing.iter().enumerate() {
            if !(h.is_finite() && h > 0.0) {
                return Err(IoError::InvalidSpacing { axis });
            }
        }
        let cell_count = extents[0]
            .checked_mul(extents[1])
            .and_then(|xy| xy.checked_mul(extents[2]))
            .ok_or(IoError::CellCountOverflow)?;
        extents.iter().try_fold(1_i64, |points, &n| {
            points
                .checked_mul(n as i64 + 1)
                .ok_or(IoError::PointCountOverflow)
        })?;
        Self {
            extents,
            spacing,
            origin: [0.0; 3],
            cell_count,
        }
        .with_origin([0.0; 3])
    }

    /// Override the physical origin `[ox, oy, oz]` in meters.
    pub fn with_origin(mut self, origin: [f64; 3]) -> Result<Self, IoError> {
        for (axis, &o) in origin.iter().enumerate() {
            if !o.is_finite() {
                return Err(IoError::InvalidOrigin { axis });
            }
            // Readers can evaluate origin + n * spacing with or without contraction.
            let n = self.extents[axis] as f64;
            let h = self.spacing[axis];
            if !(o + n * h).is_finite() || !n.mul_add(h, o).is_finite() {
                return Err(IoError::NonFiniteEndpoint { axis });
            }
        }
        self.origin = origin;
        Ok(self)
    }

    /// Cell counts `[nx, ny, nz]`.
    pub const fn extents(self) -> [usize; 3] {
        self.extents
    }

    /// Cell edge lengths `[hx, hy, hz]` in meters.
    pub const fn spacing(self) -> [f64; 3] {
        self.spacing
    }

    /// Grid lower-corner physical origin `[ox, oy, oz]` in meters.
    pub const fn origin(self) -> [f64; 3] {
        self.origin
    }

    /// Total number of cells `nx * ny * nz`.
    pub const fn cell_count(self) -> usize {
        self.cell_count
    }
}

/// Borrowed cell-centered scalar or 3-vector `CellData` array for `.vti` export.
#[derive(Clone, Copy, Debug)]
#[non_exhaustive]
pub enum VtiField<'a> {
    /// One `f64` value per cell in x-fastest order.
    Scalar {
        /// VTK `DataArray` `Name` attribute.
        name: &'a str,
        /// Cell values (`values.len() == grid.cell_count()`).
        values: &'a [f64],
    },
    /// One `[f64; 3]` vector per cell in x-fastest order.
    Vector3 {
        /// VTK `DataArray` `Name` attribute.
        name: &'a str,
        /// Cell vectors (`values.len() == grid.cell_count()`).
        values: &'a [[f64; 3]],
    },
}

impl<'a> VtiField<'a> {
    const fn name(self) -> &'a str {
        match self {
            Self::Scalar { name, .. } | Self::Vector3 { name, .. } => name,
        }
    }
}

/// Encode `fields` on `grid` into a complete VTK XML `ImageData` (`.vti`) document.
pub fn encode_vti(
    grid: VtiGrid,
    fields: &[VtiField<'_>],
    encoding: VtiEncoding,
) -> Result<Vec<u8>, IoError> {
    encode_vti_with_limit(grid, fields, encoding, usize::MAX)
}

fn encode_vti_with_limit(
    grid: VtiGrid,
    fields: &[VtiField<'_>],
    encoding: VtiEncoding,
    max_bytes: usize,
) -> Result<Vec<u8>, IoError> {
    let cells = grid.cell_count();
    let mut seen_names = HashSet::new();
    seen_names
        .try_reserve(fields.len())
        .map_err(|_| IoError::Allocation)?;

    for &field in fields {
        let name = field.name();
        validate_field_name(name)?;
        if !seen_names.insert(name) {
            return Err(IoError::DuplicateFieldName {
                name: name.to_owned(),
            });
        }
        match field {
            VtiField::Scalar { values, .. } => {
                if values.len() != cells {
                    return Err(IoError::FieldLengthMismatch {
                        name: name.to_owned(),
                        expected: cells,
                        actual: values.len(),
                    });
                }
                for (index, &v) in values.iter().enumerate() {
                    if !v.is_finite() {
                        return Err(IoError::NonFiniteValue {
                            field: name.to_owned(),
                            index,
                        });
                    }
                }
                if encoding == VtiEncoding::Base64Binary {
                    check_binary_len(values.len(), 1)?;
                }
            }
            VtiField::Vector3 { values, .. } => {
                if values.len() != cells {
                    return Err(IoError::FieldLengthMismatch {
                        name: name.to_owned(),
                        expected: cells,
                        actual: values.len(),
                    });
                }
                for (site, row) in values.iter().enumerate() {
                    for (comp, &v) in row.iter().enumerate() {
                        if !v.is_finite() {
                            return Err(IoError::NonFiniteValue {
                                field: name.to_owned(),
                                index: site * 3 + comp,
                            });
                        }
                    }
                }
                if encoding == VtiEncoding::Base64Binary {
                    check_binary_len(values.len(), 3)?;
                }
            }
        }
    }

    let [nx, ny, nz] = grid.extents();
    let [ox, oy, oz] = grid.origin();
    let [hx, hy, hz] = grid.spacing();
    let mut out = FallibleBuf::with_limit(max_bytes);

    out.push_str("<?xml version=\"1.0\"?>\n")?;
    match encoding {
        VtiEncoding::Ascii => {
            out.push_str(
                "<VTKFile type=\"ImageData\" version=\"0.1\" byte_order=\"LittleEndian\">\n",
            )?;
        }
        VtiEncoding::Base64Binary => {
            out.push_str(
                "<VTKFile type=\"ImageData\" version=\"0.1\" byte_order=\"LittleEndian\" header_type=\"UInt32\">\n",
            )?;
        }
    }
    out.push_fmt(format_args!(
        "  <ImageData WholeExtent=\"0 {nx} 0 {ny} 0 {nz}\" Origin=\"{ox} {oy} {oz}\" Spacing=\"{hx} {hy} {hz}\">\n"
    ))?;
    out.push_fmt(format_args!(
        "    <Piece Extent=\"0 {nx} 0 {ny} 0 {nz}\">\n"
    ))?;
    out.push_str("      <CellData>\n")?;

    let format_str = match encoding {
        VtiEncoding::Ascii => "ascii",
        VtiEncoding::Base64Binary => "binary",
    };

    for &field in fields {
        let components = match field {
            VtiField::Scalar { .. } => 1,
            VtiField::Vector3 { .. } => 3,
        };
        out.push_str("        <DataArray type=\"Float64\" Name=\"")?;
        push_xml_escaped_attr(&mut out, field.name())?;
        out.push_fmt(format_args!(
            "\" NumberOfComponents=\"{components}\" format=\"{format_str}\">"
        ))?;
        match (field, encoding) {
            (VtiField::Scalar { values, .. }, VtiEncoding::Ascii) => {
                for (i, &v) in values.iter().enumerate() {
                    if i > 0 {
                        out.push_byte(b' ')?;
                    }
                    out.push_fmt(format_args!("{v}"))?;
                }
            }
            (VtiField::Vector3 { values, .. }, VtiEncoding::Ascii) => {
                for (i, row) in values.iter().enumerate() {
                    if i > 0 {
                        out.push_byte(b' ')?;
                    }
                    out.push_fmt(format_args!("{} {} {}", row[0], row[1], row[2]))?;
                }
            }
            (VtiField::Scalar { values, .. }, VtiEncoding::Base64Binary) => {
                let raw_bytes = check_binary_len(values.len(), 1)?;
                encode_f64_base64_with_u32_header(raw_bytes, values.iter().copied(), &mut out)?;
            }
            (VtiField::Vector3 { values, .. }, VtiEncoding::Base64Binary) => {
                let raw_bytes = check_binary_len(values.len(), 3)?;
                encode_f64_base64_with_u32_header(
                    raw_bytes,
                    values.iter().flat_map(|row| row.iter().copied()),
                    &mut out,
                )?;
            }
        }
        out.push_str("</DataArray>\n")?;
    }

    out.push_str("      </CellData>\n")?;
    out.push_str("    </Piece>\n")?;
    out.push_str("  </ImageData>\n")?;
    out.push_str("</VTKFile>\n")?;
    Ok(out.into_bytes())
}

/// Encode `fields` on `grid` and write the `.vti` document atomically to `path`.
pub fn write_vti(
    path: &Path,
    grid: VtiGrid,
    fields: &[VtiField<'_>],
    encoding: VtiEncoding,
) -> Result<(), IoError> {
    let bytes = encode_vti(grid, fields, encoding)?;
    write_atomic(path, &bytes)
}

/// Monotone ParaView `.pvd` time-series index linking timestamps to relative `.vti` paths.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct PvdSeries {
    entries: Vec<(f64, String)>,
}

impl PvdSeries {
    /// Create an empty `.pvd` series.
    pub const fn new() -> Self {
        Self {
            entries: Vec::new(),
        }
    }

    /// Append a dataset entry, enforcing finite non-decreasing timesteps and
    /// safe relative paths without traversal, control characters, or invalid XML 1.0 characters.
    /// Equal times share a frame with parts numbered in insertion order. Both signed zeros
    /// are stored as positive zero. Use strictly increasing times for separate frames.
    pub fn push(&mut self, timestep: f64, relative_file: impl AsRef<str>) -> Result<(), IoError> {
        if !timestep.is_finite() {
            return Err(IoError::InvalidTimestep);
        }
        // Readers can select a timestep by its literal XML attribute.
        let timestep = if timestep == 0.0 { 0.0 } else { timestep };
        if let Some(&(previous, _)) = self.entries.last()
            && timestep < previous
        {
            return Err(IoError::NonMonotoneTimestep {
                previous,
                next: timestep,
            });
        }
        let path = relative_file.as_ref();
        validate_relative_pvd_path(path)?;
        let mut owned = String::new();
        owned
            .try_reserve_exact(path.len())
            .map_err(|_| IoError::Allocation)?;
        owned.push_str(path);
        self.entries
            .try_reserve(1)
            .map_err(|_| IoError::Allocation)?;
        self.entries.push((timestep, owned));
        Ok(())
    }

    /// Recorded `(timestep, relative_file)` entries in insertion order.
    pub fn entries(&self) -> impl ExactSizeIterator<Item = (f64, &str)> {
        self.entries
            .iter()
            .map(|(time, path)| (*time, path.as_str()))
    }

    /// Number of dataset entries. Each part of a frame counts separately.
    pub const fn len(&self) -> usize {
        self.entries.len()
    }

    /// True when no dataset entries have been added.
    pub const fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// Encode this collection as a VTK XML `.pvd` document.
    pub fn encode(&self) -> Result<Vec<u8>, IoError> {
        self.encode_with_limit(usize::MAX)
    }

    fn encode_with_limit(&self, max_bytes: usize) -> Result<Vec<u8>, IoError> {
        let mut out = FallibleBuf::with_limit(max_bytes);
        out.push_str("<?xml version=\"1.0\"?>\n")?;
        out.push_str(
            "<VTKFile type=\"Collection\" version=\"0.1\" byte_order=\"LittleEndian\">\n",
        )?;
        out.push_str("  <Collection>\n")?;
        // Readers may sort by file name when two parts have the same index.
        for frame in self.entries.chunk_by(|a, b| a.0 == b.0) {
            for (part, (timestep, file)) in frame.iter().enumerate() {
                out.push_fmt(format_args!(
                    "    <DataSet timestep=\"{timestep}\" group=\"\" part=\"{part}\" file=\""
                ))?;
                push_xml_escaped_attr(&mut out, file)?;
                out.push_str("\"/>\n")?;
            }
        }
        out.push_str("  </Collection>\n")?;
        out.push_str("</VTKFile>\n")?;
        Ok(out.into_bytes())
    }

    /// Encode and atomically write this `.pvd` collection to `path`.
    pub fn write(&self, path: &Path) -> Result<(), IoError> {
        let bytes = self.encode()?;
        write_atomic(path, &bytes)
    }
}

// Every solver exports at least one vector. Refuse unencodable grids before staging fields.
fn solver_grid(
    extents: [usize; 3],
    spacing: [f64; 3],
    encoding: VtiEncoding,
) -> Result<VtiGrid, IoError> {
    let grid = VtiGrid::new(extents, spacing)?;
    if encoding == VtiEncoding::Base64Binary {
        check_binary_len(grid.cell_count(), 3)?;
    }
    Ok(grid)
}

/// Export a quasi-static [`PeriodicMhd3`] field snapshot atomically to `path`.
///
/// Exported `CellData` arrays:
/// - `velocity`: cell-centered velocity vector in m/s (averaged across opposite faces)
/// - `pressure`: kinematic pressure `p / rho` in m^2/s^2
/// - `ohmic_heat` (when `Some`): allocated cell Ohmic energy in J
pub fn write_periodic_mhd_vti(
    path: &Path,
    model: &PeriodicMhd3,
    velocity: &[f64],
    pressure: &[f64],
    cell_ohmic_heat: Option<&[f64]>,
    encoding: VtiEncoding,
) -> Result<(), IoError> {
    let grid3 = model.grid();
    let vti_grid = solver_grid(grid3.shape(), grid3.spacing(), encoding)?;
    let cells = grid3.cells();
    let faces = grid3.face_count();
    if velocity.len() != faces {
        return Err(IoError::FieldLengthMismatch {
            name: "velocity".to_owned(),
            expected: faces,
            actual: velocity.len(),
        });
    }
    if pressure.len() != cells {
        return Err(IoError::FieldLengthMismatch {
            name: "pressure".to_owned(),
            expected: cells,
            actual: pressure.len(),
        });
    }
    if let Some(heat) = cell_ohmic_heat
        && heat.len() != cells
    {
        return Err(IoError::FieldLengthMismatch {
            name: "ohmic_heat".to_owned(),
            expected: cells,
            actual: heat.len(),
        });
    }
    for (index, &v) in velocity.iter().enumerate() {
        if !v.is_finite() {
            return Err(IoError::NonFiniteValue {
                field: "velocity".to_owned(),
                index,
            });
        }
    }

    let mut cell_velocity = Vec::new();
    cell_velocity
        .try_reserve_exact(cells)
        .map_err(|_| IoError::Allocation)?;
    cell_velocity.resize(cells, [0.0; 3]);
    // Each positive face is the lower face of its head. Grid3 orders each block by tail.
    for (lower, face) in grid3.faces().enumerate() {
        let cell = face.head();
        let axis = face.axis().index();
        let upper = axis * cells + cell;
        cell_velocity[cell][axis] =
            average_pair_exact(velocity[lower], velocity[upper]).map_err(|_| {
                IoError::NonFiniteValue {
                    field: "velocity".to_owned(),
                    index: cell * 3 + axis,
                }
            })?;
    }

    if let Some(heat) = cell_ohmic_heat {
        let fields = [
            VtiField::Vector3 {
                name: "velocity",
                values: &cell_velocity,
            },
            VtiField::Scalar {
                name: "pressure",
                values: pressure,
            },
            VtiField::Scalar {
                name: "ohmic_heat",
                values: heat,
            },
        ];
        write_vti(path, vti_grid, &fields, encoding)
    } else {
        let fields = [
            VtiField::Vector3 {
                name: "velocity",
                values: &cell_velocity,
            },
            VtiField::Scalar {
                name: "pressure",
                values: pressure,
            },
        ];
        write_vti(path, vti_grid, &fields, encoding)
    }
}

/// Export an [`OwnedMhdState`] (`velocity` in m/s, kinematic `pressure` in m^2/s^2, and optional
/// `ohmic_heat` in J) atomically to `path`.
pub fn write_owned_mhd_vti(
    path: &Path,
    state: &OwnedMhdState,
    cell_ohmic_heat: Option<&[f64]>,
    encoding: VtiEncoding,
) -> Result<(), IoError> {
    write_periodic_mhd_vti(
        path,
        state.model(),
        state.velocity(),
        state.pressure(),
        cell_ohmic_heat,
        encoding,
    )
}

/// Export a [`HallCtState`] atomically to `path`.
///
/// Exported `CellData` arrays (all collocated at cell centers):
/// - `magnetic_field` (`B` in T) and `magnetic_field_magnitude` (`|B|` in T)
/// - `current_density` (`curl(B)` under normalized `mu = 1`, averaged over the four parallel
///   primal edges bounding each cell) and `current_density_magnitude` (`|J|`)
pub fn write_hall_ct_vti(
    path: &Path,
    state: &HallCtState,
    encoding: VtiEncoding,
) -> Result<(), IoError> {
    let grid = solver_grid(state.model().extents(), state.model().spacing(), encoding)?;
    let view = cell_magnetic_for_flux(state.model(), state.flux())?;
    let cell_j = cell_centered_current_for_flux(state.model(), state.flux(), 1.0)?;
    let fields = [
        VtiField::Vector3 {
            name: "magnetic_field",
            values: &view.vectors,
        },
        VtiField::Scalar {
            name: "magnetic_field_magnitude",
            values: &view.magnitudes,
        },
        VtiField::Vector3 {
            name: "current_density",
            values: &cell_j.vectors,
        },
        VtiField::Scalar {
            name: "current_density_magnitude",
            values: &cell_j.magnitudes,
        },
    ];
    write_vti(path, grid, &fields, encoding)
}

/// Export a [`CoupledHallState`] atomically to `path`.
///
/// Exported `CellData` arrays (all collocated at cell centers):
/// - `velocity` (m/s, averaged across opposite faces)
/// - `pressure` (physical pressure in Pa)
/// - `magnetic_field` (`B` in T) and `magnetic_field_magnitude` (`|B|` in T)
/// - `current_density` (physical `J = curl(B) / mu` in A/m^2, averaged over the four parallel
///   primal edges bounding each cell) and `current_density_magnitude` (`|J|` in A/m^2)
pub fn write_coupled_hall_vti(
    path: &Path,
    state: &CoupledHallState,
    encoding: VtiEncoding,
) -> Result<(), IoError> {
    let model = state.model();
    let grid = solver_grid(model.extents(), model.spacing(), encoding)?;
    let induction = model.induction();
    let sites = model.site_count();
    let velocity = state.velocity();
    let mut cell_velocity = Vec::new();
    cell_velocity
        .try_reserve_exact(sites)
        .map_err(|_| IoError::Allocation)?;
    for (site, row) in velocity.iter().enumerate() {
        let plus = induction.plus(site);
        let mut avg = [0.0_f64; 3];
        for a in 0..3 {
            avg[a] = average_pair_exact(row[a], velocity[plus[a]][a]).map_err(|_| {
                IoError::NonFiniteValue {
                    field: "velocity".to_owned(),
                    index: site * 3 + a,
                }
            })?;
        }
        cell_velocity.push(avg);
    }

    let view = cell_magnetic_for_flux(induction, state.flux())?;
    let cell_j = cell_centered_current_for_flux(induction, state.flux(), model.permeability())?;
    let fields = [
        VtiField::Vector3 {
            name: "velocity",
            values: &cell_velocity,
        },
        VtiField::Scalar {
            name: "pressure",
            values: state.pressure(),
        },
        VtiField::Vector3 {
            name: "magnetic_field",
            values: &view.vectors,
        },
        VtiField::Scalar {
            name: "magnetic_field_magnitude",
            values: &view.magnitudes,
        },
        VtiField::Vector3 {
            name: "current_density",
            values: &cell_j.vectors,
        },
        VtiField::Scalar {
            name: "current_density_magnitude",
            values: &cell_j.magnitudes,
        },
    ];
    write_vti(path, grid, &fields, encoding)
}

/// Fallible byte sink that enforces `max_bytes` and `try_reserve` on every append or formatted
/// write so large ASCII or escaped XML documents never panic on capacity overflow or OOM.
struct FallibleBuf {
    bytes: Vec<u8>,
    max_bytes: usize,
}

impl FallibleBuf {
    const fn with_limit(max_bytes: usize) -> Self {
        Self {
            bytes: Vec::new(),
            max_bytes,
        }
    }

    fn reserve_extra(&mut self, extra: usize) -> Result<(), IoError> {
        let next = self
            .bytes
            .len()
            .checked_add(extra)
            .ok_or(IoError::Allocation)?;
        if next > self.max_bytes {
            return Err(IoError::Allocation);
        }
        self.bytes
            .try_reserve(extra)
            .map_err(|_| IoError::Allocation)
    }

    fn push_byte(&mut self, byte: u8) -> Result<(), IoError> {
        self.reserve_extra(1)?;
        self.bytes.push(byte);
        Ok(())
    }

    fn push_str(&mut self, s: &str) -> Result<(), IoError> {
        self.reserve_extra(s.len())?;
        self.bytes.extend_from_slice(s.as_bytes());
        Ok(())
    }

    fn push_fmt(&mut self, args: fmt::Arguments<'_>) -> Result<(), IoError> {
        struct Adapter<'a> {
            buf: &'a mut FallibleBuf,
            err: Option<IoError>,
        }
        impl fmt::Write for Adapter<'_> {
            fn write_str(&mut self, s: &str) -> fmt::Result {
                if let Err(err) = self.buf.push_str(s) {
                    self.err = Some(err);
                    return Err(fmt::Error);
                }
                Ok(())
            }
        }
        let mut adapter = Adapter {
            buf: self,
            err: None,
        };
        if fmt::write(&mut adapter, args).is_err() {
            return Err(adapter.err.unwrap_or(IoError::Allocation));
        }
        Ok(())
    }

    fn into_bytes(self) -> Vec<u8> {
        self.bytes
    }
}

fn validate_field_name(name: &str) -> Result<(), IoError> {
    if name.is_empty()
        || name.len() > MAX_FIELD_NAME_LEN
        || !name
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'-' | b'.'))
    {
        return Err(IoError::InvalidFieldName {
            name: name[..name.floor_char_boundary(MAX_FIELD_NAME_LEN)].to_owned(),
        });
    }
    Ok(())
}

fn is_valid_pvd_char(ch: char) -> bool {
    let cp = ch as u32;
    !ch.is_control()
        && ch != '\\'
        && matches!(cp, 0x20..=0xD7FF | 0xE000..=0xFFFD | 0x10000..=0x10FFFF)
}

fn validate_relative_pvd_path(path: &str) -> Result<(), IoError> {
    if path.is_empty()
        || path.len() > MAX_RELATIVE_PATH_LEN
        || path.starts_with('/')
        || path.ends_with('/')
        || !path.chars().all(is_valid_pvd_char)
    {
        return Err(IoError::InvalidRelativePath {
            path: path[..path.floor_char_boundary(MAX_RELATIVE_PATH_LEN)].to_owned(),
        });
    }
    for (idx, segment) in path.split('/').enumerate() {
        if segment.is_empty() || segment == "." || segment == ".." {
            return Err(IoError::InvalidRelativePath {
                path: path[..path.floor_char_boundary(MAX_RELATIVE_PATH_LEN)].to_owned(),
            });
        }
        // Reject Windows drive-letter prefixes such as `C:foo`.
        if idx == 0 && segment.contains(':') {
            return Err(IoError::InvalidRelativePath {
                path: path[..path.floor_char_boundary(MAX_RELATIVE_PATH_LEN)].to_owned(),
            });
        }
    }
    Ok(())
}

fn push_xml_escaped_attr(out: &mut FallibleBuf, input: &str) -> Result<(), IoError> {
    for ch in input.chars() {
        match ch {
            '&' => out.push_str("&amp;")?,
            '<' => out.push_str("&lt;")?,
            '>' => out.push_str("&gt;")?,
            '"' => out.push_str("&quot;")?,
            '\'' => out.push_str("&apos;")?,
            _ => {
                let mut tmp = [0u8; 4];
                out.push_str(ch.encode_utf8(&mut tmp))?;
            }
        }
    }
    Ok(())
}

fn check_binary_len(cells: usize, components: usize) -> Result<u32, IoError> {
    let total_f64 = cells
        .checked_mul(components)
        .ok_or(IoError::BinaryPayloadTooLarge { bytes: usize::MAX })?;
    let raw_bytes = total_f64
        .checked_mul(8)
        .ok_or(IoError::BinaryPayloadTooLarge { bytes: usize::MAX })?;
    u32::try_from(raw_bytes).map_err(|_| IoError::BinaryPayloadTooLarge { bytes: raw_bytes })
}

fn encode_f64_base64_with_u32_header(
    raw_bytes: u32,
    values: impl Iterator<Item = f64>,
    out: &mut FallibleBuf,
) -> Result<(), IoError> {
    let total_raw = (raw_bytes as usize)
        .checked_add(4)
        .ok_or(IoError::Allocation)?;
    let b64_len = total_raw
        .div_ceil(3)
        .checked_mul(4)
        .ok_or(IoError::Allocation)?;
    out.reserve_extra(b64_len)?;

    let mut chunk = [0u8; 3];
    let mut len = 0usize;
    for b in raw_bytes.to_le_bytes() {
        chunk[len] = b;
        len += 1;
        if len == 3 {
            emit_base64_triplet(chunk, out)?;
            len = 0;
        }
    }
    for v in values {
        for b in v.to_le_bytes() {
            chunk[len] = b;
            len += 1;
            if len == 3 {
                emit_base64_triplet(chunk, out)?;
                len = 0;
            }
        }
    }
    if len == 1 {
        let b0 = chunk[0];
        out.push_byte(BASE64_TABLE[(b0 >> 2) as usize])?;
        out.push_byte(BASE64_TABLE[((b0 & 0x03) << 4) as usize])?;
        out.push_byte(b'=')?;
        out.push_byte(b'=')?;
    } else if len == 2 {
        let (b0, b1) = (chunk[0], chunk[1]);
        out.push_byte(BASE64_TABLE[(b0 >> 2) as usize])?;
        out.push_byte(BASE64_TABLE[(((b0 & 0x03) << 4) | (b1 >> 4)) as usize])?;
        out.push_byte(BASE64_TABLE[((b1 & 0x0f) << 2) as usize])?;
        out.push_byte(b'=')?;
    }
    Ok(())
}

fn emit_base64_triplet(chunk: [u8; 3], out: &mut FallibleBuf) -> Result<(), IoError> {
    let n = ((chunk[0] as u32) << 16) | ((chunk[1] as u32) << 8) | (chunk[2] as u32);
    out.push_byte(BASE64_TABLE[((n >> 18) & 0x3f) as usize])?;
    out.push_byte(BASE64_TABLE[((n >> 12) & 0x3f) as usize])?;
    out.push_byte(BASE64_TABLE[((n >> 6) & 0x3f) as usize])?;
    out.push_byte(BASE64_TABLE[(n & 0x3f) as usize])
}

#[cfg(test)]
mod tests {
    use crate::io::tests::temp_test_dir;
    use std::{fs, sync::Arc};

    use super::*;
    use crate::{
        Axis3, Grid3, GridLimits,
        hall_ct::{
            HallCtGridLimits, HallCtSpec,
            coupled::{CoupledHallSpec, CoupledHallState},
        },
    };

    fn decode_base64(input: &str) -> Vec<u8> {
        let val = |c: u8| -> u8 {
            match c {
                b'A'..=b'Z' => c - b'A',
                b'a'..=b'z' => c - b'a' + 26,
                b'0'..=b'9' => c - b'0' + 52,
                b'+' => 62,
                b'/' => 63,
                _ => panic!("invalid base64 byte {c}"),
            }
        };
        let bytes = input.as_bytes();
        assert_eq!(bytes.len() % 4, 0);
        let mut out = Vec::with_capacity((bytes.len() / 4) * 3);
        for chunk in bytes.as_chunks::<4>().0 {
            let a = val(chunk[0]);
            let b = val(chunk[1]);
            out.push((a << 2) | (b >> 4));
            if chunk[2] != b'=' {
                let c = val(chunk[2]);
                out.push((b << 4) | (c >> 2));
                if chunk[3] != b'=' {
                    let d = val(chunk[3]);
                    out.push((c << 6) | d);
                }
            }
        }
        out
    }

    fn parse_ascii_array(xml: &str, name: &str) -> Vec<f64> {
        let needle = format!("Name=\"{name}\"");
        let line = xml
            .lines()
            .find(|l| l.contains(&needle))
            .unwrap_or_else(|| panic!("missing DataArray {name}"));
        let start = line.find("format=\"ascii\">").unwrap() + "format=\"ascii\">".len();
        let end = line.find("</DataArray>").unwrap();
        line[start..end]
            .split_whitespace()
            .map(|tok| tok.parse::<f64>().unwrap())
            .collect()
    }

    #[test]
    fn encode_vti_round_trips_ascii_and_base64_binary_payloads() {
        let grid = VtiGrid::new([2, 2, 1], [0.5, 0.25, 1.0])
            .unwrap()
            .with_origin([-1.0, 0.0, 2.0])
            .unwrap();
        let p = [1.25, -2.5, 0.0, 42.125];
        let v = [
            [1.0, 2.0, 3.0],
            [-4.0, 5.5, -6.25],
            [0.0, 0.0, 0.0],
            [f64::from_bits(1), -1e-20, 1e20],
        ];
        let fields = [
            VtiField::Scalar {
                name: "pressure",
                values: &p,
            },
            VtiField::Vector3 {
                name: "velocity",
                values: &v,
            },
        ];

        // ASCII checks
        let ascii_xml =
            String::from_utf8(encode_vti(grid, &fields, VtiEncoding::Ascii).unwrap()).unwrap();
        assert!(ascii_xml.contains(r#"WholeExtent="0 2 0 2 0 1""#));
        assert!(ascii_xml.contains(r#"Origin="-1 0 2""#));
        assert!(ascii_xml.contains(r#"Spacing="0.5 0.25 1""#));
        assert!(ascii_xml.contains(
            r#"<DataArray type="Float64" Name="pressure" NumberOfComponents="1" format="ascii">1.25 -2.5 0 42.125</DataArray>"#
        ));

        // Base64Binary checks: verify exact 4-byte LE u32 length header and bit-exact Float64 words.
        let bin_xml =
            String::from_utf8(encode_vti(grid, &fields, VtiEncoding::Base64Binary).unwrap())
                .unwrap();
        assert!(bin_xml.contains(r#"header_type="UInt32""#));
        let arrays: Vec<&str> = bin_xml
            .lines()
            .filter_map(|line| {
                let start = line.find("format=\"binary\">")?;
                let rest = &line[start + "format=\"binary\">".len()..];
                let end = rest.find("</DataArray>")?;
                Some(&rest[..end])
            })
            .collect();
        assert_eq!(arrays.len(), 2);

        let p_raw = decode_base64(arrays[0]);
        assert_eq!(
            u32::from_le_bytes(p_raw[..4].try_into().unwrap()) as usize,
            p.len() * 8
        );
        for (i, &expected) in p.iter().enumerate() {
            let got = f64::from_le_bytes(p_raw[4 + 8 * i..4 + 8 * (i + 1)].try_into().unwrap());
            assert_eq!(got.to_bits(), expected.to_bits());
        }

        let v_raw = decode_base64(arrays[1]);
        assert_eq!(
            u32::from_le_bytes(v_raw[..4].try_into().unwrap()) as usize,
            v.len() * 24
        );
        for (i, expected) in v.iter().flat_map(|r| r.iter().copied()).enumerate() {
            let got = f64::from_le_bytes(v_raw[4 + 8 * i..4 + 8 * (i + 1)].try_into().unwrap());
            assert_eq!(got.to_bits(), expected.to_bits());
        }
    }

    #[test]
    fn physical_bounds_must_survive_scaling_and_translation() {
        assert!(matches!(
            VtiGrid::new([1, 2, 1], [1.0, 1e308, 1.0]),
            Err(IoError::NonFiniteEndpoint { axis: 1 })
        ));
        let grid = VtiGrid::new([1, 1, 2], [1.0, 1.0, f64::MAX / 2.0]).unwrap();
        assert!(matches!(
            grid.with_origin([0.0, 0.0, 1e308]),
            Err(IoError::NonFiniteEndpoint { axis: 2 })
        ));
        assert!(grid.with_origin([0.0, 0.0, -f64::MAX]).is_ok());
    }

    #[test]
    fn solver_grid_checks_vector_payload_before_allocating_fields() {
        let last = u32::MAX as usize / size_of::<[f64; 3]>();
        let grid = |n, encoding| solver_grid([n, 1, 1], [1.0; 3], encoding);
        assert!(grid(last, VtiEncoding::Base64Binary).is_ok());
        assert!(matches!(
            grid(last + 1, VtiEncoding::Base64Binary),
            Err(IoError::BinaryPayloadTooLarge { .. })
        ));
        assert!(grid(last + 1, VtiEncoding::Ascii).is_ok());
    }

    #[test]
    #[cfg(target_pointer_width = "64")]
    fn grid_rejects_point_index_overflow_even_when_cell_count_fits() {
        assert!(matches!(
            VtiGrid::new([MAX_VTK_AXIS_EXTENT, MAX_VTK_AXIS_EXTENT, 2], [1.0; 3]),
            Err(IoError::PointCountOverflow)
        ));
    }

    #[test]
    fn equal_times_keep_both_datasets_in_insertion_order() {
        let mut series = PvdSeries::new();
        series.push(0.25, "z.vti").unwrap();
        series.push(0.25, "a.vti").unwrap();
        let xml = String::from_utf8(series.encode().unwrap()).unwrap();
        assert_eq!(xml.matches(r#"timestep="0.25""#).count(), 2);
        assert!(xml.find("z.vti").unwrap() < xml.find("a.vti").unwrap());
    }

    #[test]
    fn signed_zeros_share_one_frame_and_part_numbers_restart_at_the_next_time() {
        for zero in [-0.0_f64, 0.0] {
            let mut series = PvdSeries::new();
            assert!(series.is_empty());
            series.push(zero, "z.vti").unwrap();
            series.push(-zero, "a.vti").unwrap();
            assert_eq!(series.len(), 2);
            series.push(0.25, "next.vti").unwrap();
            assert_eq!(series.len(), 3);
            assert_eq!(series.len(), series.entries().len());
            assert!(!series.is_empty());
            assert!(series.entries().take(2).all(|(t, _)| t.to_bits() == 0));
            assert!(
                series
                    .entries()
                    .eq([(0.0, "z.vti"), (0.0, "a.vti"), (0.25, "next.vti")])
            );
            let xml = String::from_utf8(series.encode().unwrap()).unwrap();
            let datasets: Vec<_> = xml
                .lines()
                .map(str::trim)
                .filter(|line| line.starts_with("<DataSet "))
                .collect();
            assert_eq!(
                datasets,
                [
                    r#"<DataSet timestep="0" group="" part="0" file="z.vti"/>"#,
                    r#"<DataSet timestep="0" group="" part="1" file="a.vti"/>"#,
                    r#"<DataSet timestep="0.25" group="" part="0" file="next.vti"/>"#,
                ]
            );
        }
    }

    #[test]
    fn allocation_limits_apply_inside_formatted_values_and_escaped_paths() {
        let grid = VtiGrid::new([1; 3], [1.0; 3]).unwrap();
        let fields = [VtiField::Scalar {
            name: "p",
            values: &[-123.75],
        }];
        let xml =
            String::from_utf8(encode_vti(grid, &fields, VtiEncoding::Ascii).unwrap()).unwrap();
        let limit = xml.find("-123.75").unwrap() + 3;
        assert!(matches!(
            encode_vti_with_limit(grid, &fields, VtiEncoding::Ascii, limit),
            Err(IoError::Allocation)
        ));

        let mut series = PvdSeries::new();
        series.push(0.0, "a&b.vti").unwrap();
        let xml = String::from_utf8(series.encode().unwrap()).unwrap();
        let limit = xml.find("&amp;").unwrap() + 2;
        assert!(matches!(
            series.encode_with_limit(limit),
            Err(IoError::Allocation)
        ));
    }

    #[test]
    fn vti_and_pvd_reject_invalid_inputs_vtk_extents_xml_chars_and_capacity_limits() {
        assert!(matches!(
            VtiGrid::new([0, 2, 2], [1.0; 3]),
            Err(IoError::EmptyExtent { axis: 0 })
        ));
        assert!(matches!(
            VtiGrid::new([i32::MAX as usize, 1, 1], [1.0; 3]),
            Err(IoError::ExtentExceedsVtkLimit { axis: 0, .. })
        ));
        assert!(matches!(
            VtiGrid::new([1, (i32::MAX as usize) + 1, 1], [1.0; 3]),
            Err(IoError::ExtentExceedsVtkLimit { axis: 1, .. })
        ));
        assert!(VtiGrid::new([MAX_VTK_AXIS_EXTENT, 1, 1], [1.0; 3]).is_ok());

        assert!(matches!(
            VtiGrid::new([2, 2, 2], [1.0, 0.0, 1.0]),
            Err(IoError::InvalidSpacing { axis: 1 })
        ));
        assert!(matches!(
            VtiGrid::new([2, 2, 2], [1.0; 3])
                .unwrap()
                .with_origin([0.0, 0.0, f64::NAN]),
            Err(IoError::InvalidOrigin { axis: 2 })
        ));

        let grid = VtiGrid::new([2, 1, 1], [1.0; 3]).unwrap();
        assert!(matches!(
            encode_vti(
                grid,
                &[VtiField::Scalar {
                    name: "bad name",
                    values: &[0.0, 0.0]
                }],
                VtiEncoding::Ascii
            ),
            Err(IoError::InvalidFieldName { .. })
        ));
        assert!(matches!(
            encode_vti(
                grid,
                &[
                    VtiField::Scalar {
                        name: "p",
                        values: &[0.0, 0.0]
                    },
                    VtiField::Scalar {
                        name: "p",
                        values: &[1.0, 1.0]
                    }
                ],
                VtiEncoding::Ascii
            ),
            Err(IoError::DuplicateFieldName { .. })
        ));
        assert!(matches!(
            encode_vti(
                grid,
                &[VtiField::Scalar {
                    name: "p",
                    values: &[0.0, f64::INFINITY]
                }],
                VtiEncoding::Ascii
            ),
            Err(IoError::NonFiniteValue { index: 1, .. })
        ));
        assert!(matches!(
            encode_vti(
                grid,
                &[VtiField::Scalar {
                    name: "p",
                    values: &[0.0]
                }],
                VtiEncoding::Ascii
            ),
            Err(IoError::FieldLengthMismatch {
                expected: 2,
                actual: 1,
                ..
            })
        ));

        // Fallible sink propagates `IoError::Allocation` when ASCII or PVD growth hits a limit.
        assert!(matches!(
            encode_vti_with_limit(
                grid,
                &[VtiField::Scalar {
                    name: "p",
                    values: &[f64::from_bits(1), -f64::from_bits(1)]
                }],
                VtiEncoding::Ascii,
                64
            ),
            Err(IoError::Allocation)
        ));

        let mut pvd = PvdSeries::new();
        pvd.push(0.0, "frames/step_0000.vti").unwrap();
        pvd.push(0.5, "frames/step_0001.vti").unwrap();
        assert!(matches!(
            pvd.encode_with_limit(64),
            Err(IoError::Allocation)
        ));
        assert!(matches!(
            pvd.push(0.25, "frames/step_0002.vti"),
            Err(IoError::NonMonotoneTimestep { .. })
        ));
        assert!(matches!(
            pvd.push(f64::NAN, "a.vti"),
            Err(IoError::InvalidTimestep)
        ));
        for bad in [
            "",
            "/etc/passwd",
            "../escape.vti",
            "frames/../escape.vti",
            "frames\\win.vti",
            "C:drive.vti",
            "frames//dup.vti",
            "frames/./dot.vti",
            "bad\0nul.vti",
            "bad\u{0085}c1.vti",
            "bad\u{FFFE}xml.vti",
            "bad\u{FFFF}xml.vti",
        ] {
            assert!(
                matches!(pvd.push(1.0, bad), Err(IoError::InvalidRelativePath { .. })),
                "expected InvalidRelativePath for {bad:?}"
            );
        }
        let pvd_xml = String::from_utf8(pvd.encode().unwrap()).unwrap();
        assert!(pvd_xml.contains(r#"timestep="0" group="" part="0" file="frames/step_0000.vti""#));
        assert!(
            pvd_xml.contains(r#"timestep="0.5" group="" part="0" file="frames/step_0001.vti""#)
        );
    }

    fn current_samples(extents: [usize; 3], flux: Vec<[f64; 3]>) -> (Vec<f64>, Vec<f64>) {
        let dir = temp_test_dir("current");
        let limits = HallCtGridLimits { max_sites: 16 };
        let model =
            CoupledHallSpec::uniform(extents, [1.0; 3], [0.0; 3], 1.0, 1.0, 0.0, 0.0, 0.0, limits)
                .unwrap()
                .build(limits)
                .unwrap();
        let hall = HallCtState::new(Arc::clone(model.induction()), flux.clone(), 0.0, 0.0).unwrap();
        let coupled =
            CoupledHallState::new(model, vec![[0.0; 3]; flux.len()], flux, 0.0, 0.0, 0.0).unwrap();
        let file = dir.join("fields.vti");
        let read = || {
            let xml = fs::read_to_string(&file).unwrap();
            (
                parse_ascii_array(&xml, "current_density"),
                parse_ascii_array(&xml, "current_density_magnitude"),
            )
        };
        write_hall_ct_vti(&file, &hall, VtiEncoding::Ascii).unwrap();
        let samples = read();
        write_coupled_hall_vti(&file, &coupled, VtiEncoding::Ascii).unwrap();
        assert_eq!(samples, read());
        samples
    }

    #[test]
    fn four_edge_cancellation_recovers_small_transverse_curl() {
        let flux = (0..9)
            .map(|i| {
                [
                    [0.0, 1.0, -1.0][i / 3],
                    if i % 3 == 0 {
                        2.0_f64.powi(120)
                    } else {
                        2.0_f64.powi(60)
                    },
                    0.0,
                ]
            })
            .collect();
        let (j, mag) = current_samples([3, 3, 1], flux);
        assert_eq!(&j[..3], &[0.0, 0.0, -1.0]);
        assert_eq!(mag[0], 1.0);
    }

    #[test]
    fn overflowing_individual_edges_can_have_zero_cell_current() {
        let tall = 2.0_f64.powi(1023);
        let (j, mag) = current_samples([2, 1, 1], vec![[0.0, tall, 0.0], [0.0, -tall, 0.0]]);
        assert_eq!(j, [0.0; 6]);
        assert_eq!(mag, [0.0; 2]);
    }

    #[test]
    fn subnormal_current_norm_survives_component_rounding() {
        let d = f64::from_bits(1);
        let (j, mag) = current_samples([3, 1, 1], vec![[0.0; 3], [0.0, d, d], [0.0; 3]]);
        assert_eq!(&j[..3], &[0.0; 3]);
        assert_eq!(mag[0], d);
    }

    proptest::proptest! {
        #[test]
        fn pvd_refuses_traversal_without_publishing_a_frame(prefix in "[a-z]{1,20}", tail in ".{0,40}") {
            let mut series = PvdSeries::new();
            series.push(0.0, "a.vti").unwrap();
            let before = series.encode().unwrap();
            let path = format!("{prefix}/../{tail}");
            proptest::prop_assert!(series.push(1.0, path).is_err());
            proptest::prop_assert_eq!(series.encode().unwrap(), before);
        }

        #[test]
        fn binary_payload_preserves_finite_bits(bits in proptest::collection::vec(proptest::num::u64::ANY, 1..40)) {
            let values: Vec<_> = bits.into_iter().map(f64::from_bits).filter(|x| x.is_finite()).collect();
            proptest::prop_assume!(!values.is_empty());
            let grid = VtiGrid::new([values.len(), 1, 1], [1.0; 3]).unwrap();
            let fields = [VtiField::Scalar { name: "p", values: &values }];
            let xml = String::from_utf8(encode_vti(grid, &fields, VtiEncoding::Base64Binary).unwrap()).unwrap();
            let encoded = xml.split_once("format=\"binary\">").unwrap().1.split_once("</DataArray>").unwrap().0;
            let bytes = decode_base64(encoded);
            proptest::prop_assert_eq!(&bytes[..4], &((values.len() * 8) as u32).to_le_bytes());
            proptest::prop_assert_eq!(&bytes[4..], values.iter().flat_map(|v| v.to_le_bytes()).collect::<Vec<_>>());
        }
    }

    #[test]
    fn anisotropic_flux_wave_uses_face_area_derivative_spacing_and_permeability() {
        let dir = temp_test_dir("anisotropic");
        let file = dir.join("wave.vti");
        let limits = HallCtGridLimits { max_sites: 4 };
        let model = CoupledHallSpec::uniform(
            [4, 1, 1],
            [2.0, 3.0, 4.0],
            [0.0; 3],
            1.0,
            2.0,
            0.0,
            0.0,
            0.0,
            limits,
        )
        .unwrap()
        .build(limits)
        .unwrap();
        // Face areas 8 and 6 give By = s, Bz = 2s. The centered x derivative
        // of s at the seam is 1/2, before division by mu = 2.
        let flux = [0.0, 1.0, 0.0, -1.0].map(|s| [0.0, 8.0 * s, 12.0 * s]);
        let state =
            CoupledHallState::new(model, vec![[0.0; 3]; 4], flux.to_vec(), 0.0, 0.0, 0.0).unwrap();
        write_coupled_hall_vti(&file, &state, VtiEncoding::Ascii).unwrap();
        let xml = fs::read_to_string(file).unwrap();
        assert_eq!(
            parse_ascii_array(&xml, "current_density"),
            [
                0.0, -0.5, 0.25, 0.0, 0.0, 0.0, 0.0, 0.5, -0.25, 0.0, 0.0, 0.0
            ]
        );
    }

    #[test]
    fn hall_and_coupled_exporters_average_four_edges_and_apply_coupled_permeability() {
        let dir = temp_test_dir("hall-current");
        let h_limits = HallCtGridLimits { max_sites: 64 };

        // 1. Alternating y-flux on [2, 1, 1] (`by = [+0.5, -0.5]`, `spacing = [2, 2, 1]`):
        //    Primal z-edges carry opposing currents `+0.25` and `-0.25`. Every cell bounds both
        //    edges, so cell-centered `current_density` and its magnitude must vanish identically.
        let h_alt_model = HallCtSpec::uniform([2, 1, 1], [2.0, 2.0, 1.0], 0.0, 0.0, h_limits)
            .unwrap()
            .build(h_limits)
            .unwrap();
        let alt_flux = vec![[0.0, 0.5, 0.0], [0.0, -0.5, 0.0]];
        let h_alt_state =
            HallCtState::new(Arc::clone(&h_alt_model), alt_flux.clone(), 0.0, 1e-12).unwrap();
        let view_alt = h_alt_state.field_view().unwrap();
        assert_eq!(view_alt.edge_current_density[0][2].abs(), 0.25);
        assert_eq!(view_alt.edge_current_density[1][2].abs(), 0.25);

        let h_alt_path = dir.join("hall_alt.vti");
        write_hall_ct_vti(&h_alt_path, &h_alt_state, VtiEncoding::Ascii).unwrap();
        let h_alt_xml = fs::read_to_string(&h_alt_path).unwrap();
        assert_eq!(
            parse_ascii_array(&h_alt_xml, "current_density"),
            vec![0.0; 6]
        );
        assert_eq!(
            parse_ascii_array(&h_alt_xml, "current_density_magnitude"),
            vec![0.0; 2]
        );

        let c_alt_model = CoupledHallSpec::uniform(
            [2, 1, 1],
            [2.0, 2.0, 1.0],
            [0.0; 3],
            1.0,
            2.0,
            0.0,
            0.0,
            0.0,
            h_limits,
        )
        .unwrap()
        .build(h_limits)
        .unwrap();
        let c_alt_state = CoupledHallState::new(
            Arc::clone(&c_alt_model),
            vec![[0.0; 3]; 2],
            alt_flux,
            0.0,
            1e-12,
            1e-12,
        )
        .unwrap();
        let c_alt_path = dir.join("coupled_alt.vti");
        write_coupled_hall_vti(&c_alt_path, &c_alt_state, VtiEncoding::Ascii).unwrap();
        let c_alt_xml = fs::read_to_string(&c_alt_path).unwrap();
        assert_eq!(
            parse_ascii_array(&c_alt_xml, "current_density"),
            vec![0.0; 6]
        );
        assert_eq!(
            parse_ascii_array(&c_alt_xml, "current_density_magnitude"),
            vec![0.0; 2]
        );

        // 2. Nonuniform [4, 1, 1] wave `by = [0, 1, 0, -1]` (unit spacing):
        //    edge Jz = [1, 1, -1, -1] under mu = 1 -> cell-averaged Jz = [1, 0, -1, 0].
        //    With mu = 2 in CoupledHallState, physical J = curl(B) / mu must be [0.5, 0, -0.5, 0].
        let wave_flux = vec![
            [0.0, 0.0, 0.0],
            [0.0, 1.0, 0.0],
            [0.0, 0.0, 0.0],
            [0.0, -1.0, 0.0],
        ];
        let c_mu1_model = CoupledHallSpec::uniform(
            [4, 1, 1],
            [1.0; 3],
            [0.0; 3],
            1.0,
            1.0,
            0.0,
            0.0,
            0.0,
            h_limits,
        )
        .unwrap()
        .build(h_limits)
        .unwrap();
        let c_mu2_model = CoupledHallSpec::uniform(
            [4, 1, 1],
            [1.0; 3],
            [0.0; 3],
            1.0,
            2.0,
            0.0,
            0.0,
            0.0,
            h_limits,
        )
        .unwrap()
        .build(h_limits)
        .unwrap();
        let s_mu1 = CoupledHallState::new(
            c_mu1_model,
            vec![[0.0; 3]; 4],
            wave_flux.clone(),
            0.0,
            1e-12,
            1e-12,
        )
        .unwrap();
        let s_mu2 =
            CoupledHallState::new(c_mu2_model, vec![[0.0; 3]; 4], wave_flux, 0.0, 1e-12, 1e-12)
                .unwrap();
        let mu1_path = dir.join("coupled_mu1.vti");
        let mu2_path = dir.join("coupled_mu2.vti");
        write_coupled_hall_vti(&mu1_path, &s_mu1, VtiEncoding::Ascii).unwrap();
        write_coupled_hall_vti(&mu2_path, &s_mu2, VtiEncoding::Ascii).unwrap();
        let j_mu1 = parse_ascii_array(&fs::read_to_string(&mu1_path).unwrap(), "current_density");
        let j_mu2 = parse_ascii_array(&fs::read_to_string(&mu2_path).unwrap(), "current_density");
        let m_mu1 = parse_ascii_array(
            &fs::read_to_string(&mu1_path).unwrap(),
            "current_density_magnitude",
        );
        let m_mu2 = parse_ascii_array(
            &fs::read_to_string(&mu2_path).unwrap(),
            "current_density_magnitude",
        );
        // z-components at sites 0..4 are [1, 0, -1, 0] for mu=1 and [0.5, 0, -0.5, 0] for mu=2.
        assert_eq!(
            j_mu1,
            vec![0.0, 0.0, 1.0, 0.0, 0.0, 0.0, 0.0, 0.0, -1.0, 0.0, 0.0, 0.0]
        );
        assert_eq!(
            j_mu2,
            vec![0.0, 0.0, 0.5, 0.0, 0.0, 0.0, 0.0, 0.0, -0.5, 0.0, 0.0, 0.0]
        );
        assert_eq!(m_mu1, vec![1.0, 0.0, 1.0, 0.0]);
        assert_eq!(m_mu2, vec![0.5, 0.0, 0.5, 0.0]);
    }

    #[test]
    fn solver_exporters_write_atomic_vti_and_pvd() {
        let dir = temp_test_dir("solvers");

        // 1. PeriodicMhd3 / OwnedMhdState exporter (requires >= 3 cells per axis)
        let grid3 = Grid3::new(
            [3, 3, 3],
            [3.0, 3.0, 3.0],
            GridLimits {
                cells: 27,
                faces: 81,
            },
        )
        .unwrap();
        let model =
            Arc::new(PeriodicMhd3::new(grid3, 1.0, 0.5, &[2.0; 81], [0.0, 1.0, 0.0]).unwrap());
        let vel: Vec<f64> = model
            .grid()
            .faces()
            .map(|f| if f.axis() == Axis3::X { 1.5 } else { 0.0 })
            .collect();
        let owned = OwnedMhdState::new(Arc::clone(&model), vel, 0.0, 1e-12).unwrap();
        let p_path = dir.join("periodic.vti");
        write_owned_mhd_vti(&p_path, &owned, Some(&[0.1; 27]), VtiEncoding::Ascii).unwrap();
        let p_xml = fs::read_to_string(&p_path).unwrap();
        assert!(p_xml.contains(r#"Name="velocity""#));
        assert!(p_xml.contains(r#"Name="pressure""#));
        assert!(p_xml.contains(r#"Name="ohmic_heat""#));

        let ramp: Vec<_> = model
            .grid()
            .faces()
            .map(|f| {
                if f.axis() == Axis3::X {
                    2.0 * (f.tail() % 3) as f64
                } else {
                    0.0
                }
            })
            .collect();
        write_periodic_mhd_vti(&p_path, &model, &ramp, &[0.0; 27], None, VtiEncoding::Ascii)
            .unwrap();
        let p_xml = fs::read_to_string(&p_path).unwrap();
        assert_eq!(
            &parse_ascii_array(&p_xml, "velocity")[..9],
            &[2.0, 0.0, 0.0, 1.0, 0.0, 0.0, 3.0, 0.0, 0.0]
        );

        // 2. HallCtState & CoupledHallState exporters + PVD series
        let h_limits = HallCtGridLimits { max_sites: 64 };
        let h_model = HallCtSpec::uniform([2, 2, 1], [0.5; 3], 0.1, 0.01, h_limits)
            .unwrap()
            .build(h_limits)
            .unwrap();
        let h_state =
            HallCtState::new(Arc::clone(&h_model), vec![[0.0, 0.0, 0.25]; 4], 0.0, 1e-12).unwrap();
        let h_path = dir.join("hall_ct.vti");
        write_hall_ct_vti(&h_path, &h_state, VtiEncoding::Base64Binary).unwrap();
        let h_xml = fs::read_to_string(&h_path).unwrap();
        assert!(h_xml.contains(r#"Name="magnetic_field""#));
        assert!(h_xml.contains(r#"Name="current_density""#));

        let c_model = CoupledHallSpec::uniform(
            [2, 2, 1],
            [0.5; 3],
            [0.0, 0.0, 1.0],
            1.0,
            1.0,
            0.0,
            0.1,
            0.0,
            h_limits,
        )
        .unwrap()
        .build(h_limits)
        .unwrap();
        let c_state = CoupledHallState::new(
            Arc::clone(&c_model),
            vec![
                [1.0, -1.0, 0.0],
                [-1.0, 1.0, 0.0],
                [-1.0, 1.0, 0.0],
                [1.0, -1.0, 0.0],
            ],
            vec![[0.0, 0.0, 0.25]; 4],
            0.0,
            1e-12,
            1e-12,
        )
        .unwrap();
        let c_path = dir.join("coupled.vti");
        write_coupled_hall_vti(&c_path, &c_state, VtiEncoding::Base64Binary).unwrap();
        let c_xml = fs::read_to_string(&c_path).unwrap();
        assert!(c_xml.contains(r#"Name="velocity""#));
        assert!(c_xml.contains(r#"Name="pressure""#));
        assert!(c_xml.contains(r#"Name="magnetic_field""#));
        assert!(c_xml.contains(r#"Name="current_density""#));

        write_coupled_hall_vti(&c_path, &c_state, VtiEncoding::Ascii).unwrap();
        assert_eq!(
            parse_ascii_array(&fs::read_to_string(&c_path).unwrap(), "velocity"),
            [0.0; 12]
        );

        let mut series = PvdSeries::new();
        series.push(0.0, "periodic.vti").unwrap();
        series.push(0.5, "hall_ct.vti").unwrap();
        series.push(1.0, "coupled.vti").unwrap();
        let pvd_path = dir.join("series.pvd");
        series.write(&pvd_path).unwrap();

        // Verify no leftover `.tmp.` files remain after publication.
        let names: Vec<String> = fs::read_dir(&*dir)
            .unwrap()
            .map(|e| e.unwrap().file_name().to_string_lossy().into_owned())
            .collect();
        assert!(
            names.iter().all(|n| !n.contains(".tmp.")),
            "unexpected temp files left behind: {names:?}"
        );
    }
}
