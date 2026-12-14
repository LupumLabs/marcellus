use std::fmt;

use crate::{Axis, error::zeros};

mod rigid_motion;

pub use rigid_motion::{
    RigidMotionChart, RigidMotionError, RigidMotionProbe, RigidMotionRow, RigidMotionSample,
    RigidMotionTerm, RigidMotionTransfer,
};

const MAX_KNOTS: usize = 64;
const MAX_PAIRS: usize = 1 << 18;

/// Index of a positive-coordinate face or edge in a registered box mesh.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BoxIndex {
    /// Face normal or edge tangent, directed along the positive coordinate.
    pub axis: Axis,
    /// Lower knot indices along x, y, and z.
    ///
    /// For a face the normal index is its fixed plane. For an edge the two
    /// transverse indices are its fixed coordinates.
    pub knots: [usize; 3],
}

/// Refusal to construct or apply a registered box transfer.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BoxTransferError {
    /// The given conduction axis has fewer than two knots or is not increasing.
    ConductorKnots(Axis),
    /// The given field axis has fewer than two knots or is not increasing.
    FieldKnots(Axis),
    /// The two meshes must cover the same support along this axis.
    Support(Axis),
    /// The mesh or operation exceeds the coordinate or face-edge pair bounds.
    Capacity,
    /// The exact common coefficient denominator exceeds the supported range.
    Denominator,
    /// A table, registration, or output allocation failed.
    Allocation,
    /// The field-edge voltage or conduction-face current vector has the wrong length.
    Shape {
        /// Expected vector length.
        expected: usize,
        /// Supplied vector length.
        actual: usize,
    },
}

impl fmt::Display for BoxTransferError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::ConductorKnots(axis) => write!(
                f,
                "conduction {axis:?} requires at least two strictly increasing knots"
            ),
            Self::FieldKnots(axis) => write!(
                f,
                "field {axis:?} requires at least two strictly increasing knots"
            ),
            Self::Support(axis) => write!(f, "conduction and field {axis:?} endpoints must match"),
            Self::Capacity => write!(
                f,
                "box transfer supports at most {MAX_KNOTS} knots per axis and {MAX_PAIRS} face-edge pairs"
            ),
            Self::Denominator => {
                f.write_str("box transfer's common coefficient denominator exceeds 64 bits")
            }
            Self::Allocation => f.write_str("unable to allocate the box transfer tables or output"),
            Self::Shape { expected, actual } => write!(
                f,
                "box transfer requires {expected} input values but received {actual}"
            ),
        }
    }
}

impl std::error::Error for BoxTransferError {}

/// Exact volume transfer between Cartesian box partitions of the same support.
///
/// Conduction face currents are integrated fluxes oriented in the positive
/// coordinate direction. They reconstruct a field affine in each component's
/// own coordinate and constant across each transverse face. The field uses
/// positive-coordinate, unit-line-integral tensor edge functions.
///
/// The transfer returns volume voltage moments and their conjugate weak loads.
/// All coefficients share one positive integer denominator. Both actions
/// reuse the same three one-dimensional overlap tables without allocating a
/// three-dimensional coefficient matrix.
#[derive(Debug)]
pub struct BoxTransfer {
    faces: Vec<BoxIndex>,
    edges: Vec<BoxIndex>,
    measures: [AxisMeasures; 3],
    denominator: u64,
}

#[derive(Debug)]
struct AxisMeasures {
    field_knots: usize,
    normal: Vec<u64>,
    transverse: Vec<u64>,
}

impl BoxTransfer {
    /// Register two strictly increasing x, y, z knot grids in common ticks.
    ///
    /// Both meshes must have identical outer endpoints in each direction. A
    /// single physical length per tick is understood. At most 64 knots per
    /// axis and 262,144 face-edge pairs are admitted. The width-based common
    /// denominator is retained whenever it fits in a 64-bit unsigned integer.
    /// If it overflows and the two grids coincide on every axis, the transfer
    /// uses the exact incidence coefficients with common denominator eight.
    pub fn new(conductor: [&[u16]; 3], field: [&[u16]; 3]) -> Result<Self, BoxTransferError> {
        let [cx, cy, cz] = conductor;
        let [fx, fy, fz] = field;
        match Self::width_scaled(cx, cy, cz, fx, fy, fz) {
            Err(BoxTransferError::Denominator) => {
                if same_knots(cx, fx) && same_knots(cy, fy) && same_knots(cz, fz) {
                    // Denominator refusal follows all knot and pair bounds.
                    Self::matching_grid(cx.len(), cy.len(), cz.len())
                } else {
                    Err(BoxTransferError::Denominator)
                }
            }
            result => result,
        }
    }

    fn matching_grid(nx: usize, ny: usize, nz: usize) -> Result<Self, BoxTransferError> {
        const TICKS: [u16; MAX_KNOTS] = [
            0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23,
            24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45,
            46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63,
        ];
        // On a matching grid every interval average is one half at its
        // endpoint hats and zero at every other knot.
        let x = &TICKS[..nx];
        let y = &TICKS[..ny];
        let z = &TICKS[..nz];
        Self::width_scaled(x, y, z, x, y, z)
    }

    fn width_scaled(
        cx: &[u16],
        cy: &[u16],
        cz: &[u16],
        fx: &[u16],
        fy: &[u16],
        fz: &[u16],
    ) -> Result<Self, BoxTransferError> {
        let (cnx, fnx) = admit_axis(cx, fx, Axis::X)?;
        let (cny, fny) = admit_axis(cy, fy, Axis::Y)?;
        let (cnz, fnz) = admit_axis(cz, fz, Axis::Z)?;
        let conductor_sizes = [cnx, cny, cnz];
        let field_sizes = [fnx, fny, fnz];
        let face_count = entity_count(conductor_sizes, true);
        let edge_count = entity_count(field_sizes, false);
        let Some(pairs) = face_count.checked_mul(edge_count) else {
            return Err(BoxTransferError::Capacity);
        };
        if pairs > MAX_PAIRS {
            return Err(BoxTransferError::Capacity);
        }

        let (cxs, fxs, dx) = register_scale(cx, fx)?;
        let (cys, fys, dy) = register_scale(cy, fy)?;
        let (czs, fzs, dz) = register_scale(cz, fz)?;
        let Some(dxy) = dx.checked_mul(dy) else {
            return Err(BoxTransferError::Denominator);
        };
        let Some(denominator) = dxy.checked_mul(dz) else {
            return Err(BoxTransferError::Denominator);
        };
        let measures = [
            measures(cx, fx, cxs, fxs)?,
            measures(cy, fy, cys, fys)?,
            measures(cz, fz, czs, fzs)?,
        ];
        Ok(Self {
            faces: registrations(conductor_sizes, true, face_count)?,
            edges: registrations(field_sizes, false, edge_count)?,
            measures,
            denominator,
        })
    }

    /// Positive-coordinate conduction faces in X, Y, Z order and then
    /// lexicographic knot order.
    pub fn faces(&self) -> &[BoxIndex] {
        &self.faces
    }

    /// Positive-coordinate field edges in X, Y, Z order and then
    /// lexicographic knot order.
    pub fn edges(&self) -> &[BoxIndex] {
        &self.edges
    }

    /// Common positive denominator for every coefficient and returned numerator.
    ///
    /// For a `u64` input count per physical unit, widen both factors to
    /// `u128` before multiplying. Keep the resulting exact fraction.
    pub fn denominator(&self) -> u64 {
        self.denominator
    }

    /// Numerator of the coefficient of the given face and field edge.
    pub fn coefficient_numerator(&self, face: usize, edge: usize) -> Option<u64> {
        Some(weight(
            &self.measures,
            self.faces.get(face)?,
            self.edges.get(edge)?,
        ))
    }

    /// Face voltage numerators in face order, for edge voltages in edge order.
    /// Use [Self::denominator] and the input scale to form an exact fraction.
    pub fn voltage(&self, edge_voltages: &[i32]) -> Result<Vec<i128>, BoxTransferError> {
        self.apply(edge_voltages, false)
    }

    /// Weak-load numerators in edge order, for face currents in face order.
    /// Use [Self::denominator] and the input scale to form an exact fraction.
    /// The signed work pairing can require arithmetic wider than `i128`.
    pub fn weak_load(&self, face_currents: &[i32]) -> Result<Vec<i128>, BoxTransferError> {
        self.apply(face_currents, true)
    }

    fn apply(&self, input: &[i32], transpose: bool) -> Result<Vec<i128>, BoxTransferError> {
        let (expected, length) = if transpose {
            (self.faces.len(), self.edges.len())
        } else {
            (self.edges.len(), self.faces.len())
        };
        if input.len() != expected {
            return Err(BoxTransferError::Shape {
                expected,
                actual: input.len(),
            });
        }
        let mut output = transfer_zeros(length, 0)?;
        let mut index = 0;
        while index < length {
            output[index] = contract(
                &self.measures,
                &self.faces,
                &self.edges,
                input,
                index,
                transpose,
            );
            index += 1;
        }
        Ok(output)
    }
}

fn admit_axis(
    conductor: &[u16],
    field: &[u16],
    axis: Axis,
) -> Result<(usize, usize), BoxTransferError> {
    let c = validate(conductor, true, axis)?;
    let f = validate(field, false, axis)?;
    if conductor[0] != field[0] || conductor[c - 1] != field[f - 1] {
        return Err(BoxTransferError::Support(axis));
    }
    Ok((c, f))
}

fn transfer_zeros<T: Clone>(length: usize, value: T) -> Result<Vec<T>, BoxTransferError> {
    match zeros(length, value) {
        Ok(values) => Ok(values),
        Err(_) => Err(BoxTransferError::Allocation),
    }
}

fn validate(knots: &[u16], conductor: bool, axis: Axis) -> Result<usize, BoxTransferError> {
    let length = knots.len();
    if length > MAX_KNOTS {
        return Err(BoxTransferError::Capacity);
    }
    let error = if conductor {
        BoxTransferError::ConductorKnots(axis)
    } else {
        BoxTransferError::FieldKnots(axis)
    };
    if length < 2 {
        return Err(error);
    }
    let mut index = 1;
    while index < length {
        if knots[index - 1] >= knots[index] {
            return Err(error);
        }
        index += 1;
    }
    Ok(length)
}

fn entity_shape(knots: [usize; 3], a: usize, face: bool) -> [usize; 3] {
    let [nx, ny, nz] = knots;
    [
        if (a == 0) != face { nx - 1 } else { nx },
        if (a == 1) != face { ny - 1 } else { ny },
        if (a == 2) != face { nz - 1 } else { nz },
    ]
}

fn shape_count(knots: [usize; 3], a: usize, face: bool) -> usize {
    let [nx, ny, nz] = entity_shape(knots, a, face);
    nx * ny * nz
}

fn entity_count(knots: [usize; 3], face: bool) -> usize {
    shape_count(knots, 0, face) + shape_count(knots, 1, face) + shape_count(knots, 2, face)
}

fn append_registrations(entries: &mut Vec<BoxIndex>, knots: [usize; 3], axis: Axis, face: bool) {
    let [nx, ny, nz] = entity_shape(knots, axis_number(axis), face);
    let mut x = 0;
    while x < nx {
        let mut y = 0;
        while y < ny {
            let mut z = 0;
            while z < nz {
                entries.push(BoxIndex {
                    axis,
                    knots: [x, y, z],
                });
                z += 1;
            }
            y += 1;
        }
        x += 1;
    }
}

fn registrations(
    knots: [usize; 3],
    face: bool,
    count: usize,
) -> Result<Vec<BoxIndex>, BoxTransferError> {
    let mut entries = Vec::new();
    match entries.try_reserve_exact(count) {
        Ok(()) => {
            append_registrations(&mut entries, knots, Axis::X, face);
            append_registrations(&mut entries, knots, Axis::Y, face);
            append_registrations(&mut entries, knots, Axis::Z, face);
            Ok(entries)
        }
        Err(_) => Err(BoxTransferError::Allocation),
    }
}

fn gcd(mut a: u64, mut b: u64) -> u64 {
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a
}

fn common_width(knots: &[u16]) -> Option<u64> {
    let length = knots.len();
    let mut multiple = 1_u64;
    let mut index = 1;
    while index < length {
        let width = u64::from(knots[index] - knots[index - 1]);
        let divisor = gcd(multiple, width);
        multiple = (multiple / divisor).checked_mul(width)?;
        index += 1;
    }
    Some(multiple)
}

fn register_scale(conductor: &[u16], field: &[u16]) -> Result<(u64, u64, u64), BoxTransferError> {
    let Some(c) = common_width(conductor) else {
        return Err(BoxTransferError::Denominator);
    };
    let Some(f) = common_width(field) else {
        return Err(BoxTransferError::Denominator);
    };
    let Some(twice) = c.checked_mul(2) else {
        return Err(BoxTransferError::Denominator);
    };
    let Some(scale) = twice.checked_mul(f) else {
        return Err(BoxTransferError::Denominator);
    };
    Ok((c, f, scale))
}

fn same_knots(conductor: &[u16], field: &[u16]) -> bool {
    if conductor.len() != field.len() {
        return false;
    }
    let mut i = 0;
    while i < conductor.len() {
        if conductor[i] != field[i] {
            return false;
        }
        i += 1;
    }
    true
}

fn measures(
    conductor: &[u16],
    field: &[u16],
    c_multiple: u64,
    f_multiple: u64,
) -> Result<AxisMeasures, BoxTransferError> {
    let mut normal = transfer_zeros(conductor.len() * (field.len() - 1), 0)?;
    let mut transverse = transfer_zeros((conductor.len() - 1) * field.len(), 0)?;
    fill_axis(&mut normal, conductor, field, c_multiple, f_multiple, true);
    fill_axis(
        &mut transverse,
        field,
        conductor,
        f_multiple,
        c_multiple,
        false,
    );
    Ok(AxisMeasures {
        field_knots: field.len(),
        normal,
        transverse,
    })
}

// The normal table is hat-major. The transverse table is interval-major.
fn fill_axis(
    values: &mut [u64],
    knots: &[u16],
    intervals: &[u16],
    hat_multiple: u64,
    interval_multiple: u64,
    hat_major: bool,
) {
    let stride = if hat_major {
        intervals.len() - 1
    } else {
        knots.len()
    };
    let mut offset = 0;
    while offset < values.len() {
        let major = offset / stride;
        let minor = offset % stride;
        let (hat, interval) = if hat_major {
            (major, minor)
        } else {
            (minor, major)
        };
        let low = u64::from(intervals[interval]);
        let high = u64::from(intervals[interval + 1]);
        values[offset] = average_hat(
            knot_hat(knots, hat),
            low,
            high,
            hat_multiple,
            interval_multiple,
        );
        offset += 1;
    }
}

fn knot_hat(knots: &[u16], index: usize) -> [u64; 3] {
    let left = if index == 0 { index } else { index - 1 };
    let next = index + 1;
    let right = if next < knots.len() { next } else { index };
    [
        u64::from(knots[left]),
        u64::from(knots[index]),
        u64::from(knots[right]),
    ]
}

fn average_hat(
    hat: [u64; 3],
    low: u64,
    high: u64,
    hat_multiple: u64,
    interval_multiple: u64,
) -> u64 {
    hat_piece(
        hat[0],
        hat[1],
        low,
        high,
        true,
        hat_multiple,
        interval_multiple,
    ) + hat_piece(
        hat[1],
        hat[2],
        low,
        high,
        false,
        hat_multiple,
        interval_multiple,
    )
}

// The area of each clipped affine wing is its span times the mean of its
// endpoint values. The caller's multiples clear the two width denominators.
fn hat_piece(
    a: u64,
    b: u64,
    low: u64,
    high: u64,
    rising: bool,
    hat_multiple: u64,
    interval_multiple: u64,
) -> u64 {
    let start = if a > low { a } else { low };
    let end = if b < high { b } else { high };
    if start >= end {
        return 0;
    }
    let endpoints = if rising {
        (start - a) + (end - a)
    } else {
        (b - start) + (b - end)
    };
    (end - start) * endpoints * (hat_multiple / (b - a)) * (interval_multiple / (high - low))
}

fn axis_number(axis: Axis) -> usize {
    match axis {
        Axis::X => 0,
        Axis::Y => 1,
        Axis::Z => 2,
    }
}

fn weight(measures: &[AxisMeasures; 3], face: &BoxIndex, edge: &BoxIndex) -> u64 {
    let normal = axis_number(face.axis);
    if normal != axis_number(edge.axis) {
        return 0;
    }
    let mut coefficient = 1;
    let mut d = 0;
    while d < 3 {
        let c = face.knots[d];
        let f = edge.knots[d];
        let table = &measures[d];
        let factor = if d == normal {
            table.normal[c * (table.field_knots - 1) + f]
        } else {
            table.transverse[c * table.field_knots + f]
        };
        coefficient *= factor;
        d += 1;
    }
    coefficient
}

fn contract(
    measures: &[AxisMeasures; 3],
    faces: &[BoxIndex],
    edges: &[BoxIndex],
    input: &[i32],
    output: usize,
    transpose: bool,
) -> i128 {
    let mut index = 0;
    let mut total = 0;
    while index < input.len() {
        let numerator = if transpose {
            weight(measures, &faces[index], &edges[output])
        } else {
            weight(measures, &faces[output], &edges[index])
        };
        // A term has magnitude at most 2^95 and an admitted action uses at
        // most 2^18 terms. Every partial result fits in i128.
        total += (numerator as i128) * (input[index] as i128);
        index += 1;
    }
    total
}
