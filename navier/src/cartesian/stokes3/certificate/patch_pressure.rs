//! Outward operands for the discrete scaled-dual X-patch pressure margin.
//!
//! The retained slot-zero Q48 rows must enclose the real point and interval
//! weights of the same patch, as in XPatchPressure.TablesEnclose. This
//! producer reads those original rows and the native turn, length and inverse
//! spacing words. Its bounds are conditional on that table correspondence.

use super::super::{
    Axis3, Grid3, PatchOrientation3, PatchTraction3, PatchWeight3, PeriodicPatch3, PeriodicStokes3,
    PreparedRadauTransport3, Stokes3Budget, Stokes3Error,
};
use super::CertificateRefusal;
use super::dyadic::{Dyadic, Enclosure};
use crate::binary64::Finite;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Field {
    Endpoint,
    Reference,
    Dual,
}

#[derive(Debug, PartialEq, thiserror::Error)]
pub(super) enum Error {
    #[error("patch observation belongs to a different frame")]
    Frame,
    #[error("the pressure margin requires an X-normal patch")]
    Axis,
    #[error("{field:?} has {actual} cells, expected {expected}")]
    FieldLength {
        field: Field,
        actual: usize,
        expected: usize,
    },
    #[error("{axis:?} patch table has {actual} rows, expected {expected}")]
    TableLength {
        axis: Axis3,
        actual: usize,
        expected: usize,
    },
    #[error("nonfinite {field:?} pressure word at cell {cell}")]
    Nonfinite { field: Field, cell: usize },
    #[error("stored inverse spacing on {axis:?} must be positive and finite")]
    InverseSpacing { axis: Axis3 },
    #[error("{axis:?} patch table row {coordinate} has reversed Q48 endpoints")]
    Weight { axis: Axis3, coordinate: usize },
    #[error("cell {cell} is outside the retained periodic layout")]
    Layout { cell: usize },
    #[error(transparent)]
    Arithmetic(#[from] CertificateRefusal),
    #[error(transparent)]
    Work(#[from] Stokes3Error),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) struct Bounds {
    pub(super) defect_upper: Dyadic,
    pub(super) residual_upper: Dyadic,
    pub(super) gap_lower: Dyadic,
}

fn finite_point(word: Finite) -> Result<Enclosure, CertificateRefusal> {
    let (significand, shift) = word.magnitude().parts();
    let magnitude = i128::from(significand);
    let integer = if word.is_negative() {
        -magnitude
    } else {
        magnitude
    };
    // The binary64 decoder bounds shift by 2045 and the significand by 53 bits.
    Enclosure::integer(integer)?.shifted(shift as i32 - 1074)
}

fn positive_word(word: f64) -> Option<Finite> {
    let finite = Finite::from_bits(word.to_bits())?;
    (!finite.is_negative() && finite.magnitude().parts().0 != 0).then_some(finite)
}

struct Fields<'a> {
    endpoint: &'a [f64],
    reference: &'a [u64],
    dual: &'a [u64],
}

impl Fields<'_> {
    fn read(&self, cell: usize) -> Result<[Enclosure; 2], Error> {
        let point = |word, field| {
            let finite = Finite::from_bits(word).ok_or(Error::Nonfinite { field, cell })?;
            Ok::<_, Error>(finite_point(finite)?)
        };
        let endpoint = point(self.endpoint[cell].to_bits(), Field::Endpoint)?;
        let reference = point(self.reference[cell], Field::Reference)?;
        let dual = point(self.dual[cell], Field::Dual)?;
        Ok([endpoint.subtract(reference)?, dual])
    }
}

fn axis_coefficient(operator: &PeriodicStokes3, axis: Axis3) -> Result<Enclosure, Error> {
    let inverse = positive_word(operator.inverse_spacing[axis.index()])
        .ok_or(Error::InverseSpacing { axis })?;
    let inverse = finite_point(inverse)?;
    Ok(inverse.multiply(inverse)?)
}

fn laplacian_coefficients(
    prepared: &PreparedRadauTransport3<'_, '_>,
) -> Result<[Enclosure; 3], Error> {
    let operator = prepared.candidate().velocity().operator();
    Ok([
        axis_coefficient(operator, Axis3::X)?,
        axis_coefficient(operator, Axis3::Y)?,
        axis_coefficient(operator, Axis3::Z)?,
    ])
}

fn add_laplacian_term(
    sum: Enclosure,
    coefficient: Enclosure,
    center: Enclosure,
    back: Enclosure,
    front: Enclosure,
) -> Result<Enclosure, CertificateRefusal> {
    let difference = center.subtract(back)?.sum(center.subtract(front)?)?;
    sum.sum(coefficient.multiply(difference)?)
}

fn add_laplacian_axis(
    grid: &Grid3,
    fields: &Fields<'_>,
    cell: usize,
    axis: Axis3,
    coefficient: Enclosure,
    [center_residual, center_dual]: [Enclosure; 2],
    [residual, dual]: [Enclosure; 2],
) -> Result<[Enclosure; 2], Error> {
    let [back_residual, back_dual] = fields.read(
        grid.neighbor(cell, axis, false)
            .ok_or(Error::Layout { cell })?,
    )?;
    let [front_residual, front_dual] = fields.read(
        grid.neighbor(cell, axis, true)
            .ok_or(Error::Layout { cell })?,
    )?;
    let residual = add_laplacian_term(
        residual,
        coefficient,
        center_residual,
        back_residual,
        front_residual,
    )?;
    let dual = add_laplacian_term(dual, coefficient, center_dual, back_dual, front_dual)?;
    Ok([residual, dual])
}

fn laplacians(
    grid: &Grid3,
    [x, y, z]: [Enclosure; 3],
    fields: &Fields<'_>,
    cell: usize,
) -> Result<[Enclosure; 2], Error> {
    let center = fields.read(cell)?;
    let sums = add_laplacian_axis(
        grid,
        fields,
        cell,
        Axis3::X,
        x,
        center,
        [Enclosure::ZERO; 2],
    )?;
    let sums = add_laplacian_axis(grid, fields, cell, Axis3::Y, y, center, sums)?;
    add_laplacian_axis(grid, fields, cell, Axis3::Z, z, center, sums)
}

fn table_weight(row: PatchWeight3, axis: Axis3, coordinate: usize) -> Result<Enclosure, Error> {
    let lower = row.lower_q48();
    let upper = row.upper_q48();
    if lower > upper {
        return Err(Error::Weight { axis, coordinate });
    }
    Ok(Enclosure::integer(i128::from(lower))?
        .hull(Enclosure::integer(i128::from(upper))?)
        .shifted(-48)?)
}

fn add_square(sum: Enclosure, value: Enclosure) -> Result<Enclosure, CertificateRefusal> {
    let magnitude = Enclosure::point(value.magnitude_upper());
    sum.sum(magnitude.multiply(magnitude)?)
}

fn axis_gap(count: usize, coefficient: Enclosure) -> Result<Dyadic, CertificateRefusal> {
    let count = count as u128;
    let factor = Enclosure::from_narrow_ratio(16, count * count)?;
    Ok(coefficient.multiply(factor)?.lower())
}

fn chord_gap_lower(
    shape: [usize; 3],
    coefficients: [Enclosure; 3],
) -> Result<Dyadic, CertificateRefusal> {
    let [nx, ny, nz] = shape;
    let [cx, cy, cz] = coefficients;
    let gap = axis_gap(nx, cx)?
        .min(axis_gap(ny, cy)?)
        .min(axis_gap(nz, cz)?);
    if gap <= Dyadic::ZERO {
        return Err(CertificateRefusal::Capacity);
    }
    Ok(gap)
}

fn same_frame(
    prepared: &PreparedRadauTransport3<'_, '_>,
    observation: &PatchTraction3<'_, '_>,
) -> Result<(), Error> {
    if !std::ptr::eq(prepared.candidate(), observation.frame()) {
        return Err(Error::Frame);
    }
    Ok(())
}

struct PatchInputs<'a> {
    grid: &'a Grid3,
    cells: usize,
    shape: [usize; 3],
    patch: PeriodicPatch3,
    fields: Fields<'a>,
    tables: [&'a [[PatchWeight3; 2]]; 3],
}

fn check_field(field: Field, actual: usize, expected: usize) -> Result<(), Error> {
    if actual != expected {
        return Err(Error::FieldLength {
            field,
            actual,
            expected,
        });
    }
    Ok(())
}

fn check_table(axis: Axis3, actual: usize, expected: usize) -> Result<(), Error> {
    if actual != expected {
        return Err(Error::TableLength {
            axis,
            actual,
            expected,
        });
    }
    Ok(())
}

fn admit<'a>(
    prepared: &'a PreparedRadauTransport3<'_, '_>,
    observation: &'a PatchTraction3<'_, '_>,
    reference: &'a [u64],
    scaled_dual: &'a [u64],
) -> Result<PatchInputs<'a>, Error> {
    let patch = observation.patch();
    if patch.axis() != Axis3::X {
        return Err(Error::Axis);
    }

    let candidate = prepared.candidate();
    let operator = candidate.velocity().operator();
    let grid = operator.grid();
    let cells = grid.cells();
    let shape = grid.shape();
    let endpoint = candidate.pressure().as_slice();
    check_field(Field::Endpoint, endpoint.len(), cells)?;
    check_field(Field::Reference, reference.len(), cells)?;
    check_field(Field::Dual, scaled_dual.len(), cells)?;
    let tx = observation.axis_weights(Axis3::X);
    let ty = observation.axis_weights(Axis3::Y);
    let tz = observation.axis_weights(Axis3::Z);
    check_table(Axis3::X, tx.len(), shape[0])?;
    check_table(Axis3::Y, ty.len(), shape[1])?;
    check_table(Axis3::Z, tz.len(), shape[2])?;

    Ok(PatchInputs {
        grid,
        cells,
        shape,
        patch,
        fields: Fields {
            endpoint,
            reference,
            dual: scaled_dual,
        },
        tables: [tx, ty, tz],
    })
}

fn tangent_area(grid: &Grid3) -> Result<Enclosure, CertificateRefusal> {
    let [_, length_y, length_z] = grid.lengths();
    let y =
        positive_word(length_y).ok_or(CertificateRefusal::NonPositiveLength { axis: Axis3::Y })?;
    let z =
        positive_word(length_z).ok_or(CertificateRefusal::NonPositiveLength { axis: Axis3::Z })?;
    finite_point(y)?.multiply(finite_point(z)?)
}

fn mean_parts(patch: PeriodicPatch3, cells: usize) -> (i128, u128) {
    // rawWeight_sum gives this exact mean before the common length and pressure sign.
    let [span_y, span_z] = patch.spans();
    let numerator = i128::from(span_y.numerator()) * i128::from(span_z.numerator());
    let denominator =
        u128::from(span_y.denominator()) * u128::from(span_z.denominator()) * cells as u128;
    (numerator, denominator)
}

fn mean_interval(patch: PeriodicPatch3, cells: usize) -> Result<Enclosure, CertificateRefusal> {
    let (numerator, denominator) = mean_parts(patch, cells);
    Enclosure::from_narrow_ratio(numerator, denominator)
}

fn pressure_sign(centered: Enclosure, orientation: PatchOrientation3) -> Enclosure {
    match orientation {
        PatchOrientation3::Positive => centered.negate(),
        PatchOrientation3::Negative => centered,
    }
}

fn centered_row(
    inputs: &PatchInputs<'_>,
    area: Enclosure,
    mean: Enclosure,
    cell: usize,
) -> Result<Enclosure, Error> {
    let [x, y, z] = inputs
        .grid
        .coordinates(cell)
        .ok_or(Error::Layout { cell })?;
    let [tx, ty, tz] = inputs.tables;
    let wx = table_weight(tx[x][0], Axis3::X, x)?;
    let wy = table_weight(ty[y][0], Axis3::Y, y)?;
    let wz = table_weight(tz[z][0], Axis3::Z, z)?;
    let centered = wx.multiply(wy)?.multiply(wz)?.subtract(mean)?;
    let signed = pressure_sign(centered, inputs.patch.orientation());
    Ok(area.multiply(signed)?)
}

fn push_cell(
    inputs: &PatchInputs<'_>,
    coefficients: [Enclosure; 3],
    area: Enclosure,
    mean: Enclosure,
    cell: usize,
    [defect, residual]: [Enclosure; 2],
    budget: &mut Stokes3Budget,
) -> Result<[Enclosure; 2], Error> {
    budget.charge(2)?;
    let [lap_residual, lap_dual] = laplacians(inputs.grid, coefficients, &inputs.fields, cell)?;
    let dual_defect = centered_row(inputs, area, mean, cell)?.subtract(lap_dual)?;
    Ok([
        add_square(defect, dual_defect)?,
        add_square(residual, lap_residual)?,
    ])
}

fn squared_sums(
    inputs: &PatchInputs<'_>,
    coefficients: [Enclosure; 3],
    area: Enclosure,
    mean: Enclosure,
    budget: &mut Stokes3Budget,
) -> Result<[Enclosure; 2], Error> {
    let mut sums = [Enclosure::ZERO; 2];
    let mut cell = 0;
    let mut refused = None;
    while cell < inputs.cells {
        match push_cell(inputs, coefficients, area, mean, cell, sums, budget) {
            Ok(next) => {
                sums = next;
                cell += 1;
            }
            Err(error) => {
                refused = Some(error);
                cell = inputs.cells;
            }
        }
    }
    if let Some(error) = refused {
        return Err(error);
    }
    Ok(sums)
}

/// Enclose the squared dual defect and pressure residual in native cell order.
/// One setup credit and two credits per cell cover fixed arithmetic chunks.
/// Successful output also carries a positive lower chord gap. The radius
/// comparison consumes these operands separately.
///
/// The two supplied arrays denote finite binary64 pressure and scaled-dual
/// words in the candidate's native cell order. Slot-zero outward table
/// correspondence is required on the borrowed X patch.
pub(super) fn outward(
    prepared: &PreparedRadauTransport3<'_, '_>,
    observation: &PatchTraction3<'_, '_>,
    reference: &[u64],
    scaled_dual: &[u64],
    budget: &mut Stokes3Budget,
) -> Result<Bounds, Error> {
    same_frame(prepared, observation)?;
    let inputs = admit(prepared, observation, reference, scaled_dual)?;
    budget.charge(1)?;
    let coefficients = laplacian_coefficients(prepared)?;
    let area = tangent_area(inputs.grid)?;
    let mean = mean_interval(inputs.patch, inputs.cells)?;
    let gap_lower = chord_gap_lower(inputs.shape, coefficients)?;
    let [defect, residual] = squared_sums(&inputs, coefficients, area, mean, budget)?;

    Ok(Bounds {
        defect_upper: defect.upper(),
        residual_upper: residual.upper(),
        gap_lower,
    })
}

#[derive(Debug, PartialEq, thiserror::Error)]
pub(super) enum MarginError {
    #[error("the pressure radius must be finite and nonnegative")]
    Radius,
    #[error(transparent)]
    Pressure(#[from] Error),
}

fn radius_word(bits: u64) -> Option<Finite> {
    let radius = Finite::from_bits(bits)?;
    (!radius.is_negative()).then_some(radius)
}

fn compare_margin(bounds: Bounds, radius: Finite) -> Result<bool, CertificateRefusal> {
    let left_upper = Enclosure::point(bounds.defect_upper)
        .multiply(Enclosure::point(bounds.residual_upper))?
        .upper();
    let scaled_radius = Enclosure::point(bounds.gap_lower).multiply(finite_point(radius)?)?;
    let right_lower = scaled_radius.multiply(scaled_radius)?.lower();
    Ok(left_upper <= right_lower)
}

fn finish_margin(
    bounds: Bounds,
    radius: Finite,
    budget: &mut Stokes3Budget,
) -> Result<bool, Error> {
    // One cancellable chunk covers the fixed number of interval operations.
    budget.charge(1)?;
    Ok(compare_margin(bounds, radius)?)
}

/// Check the scaled-dual pressure margin for the supplied borrowed X patch.
/// Both binary64 zero encodings are admitted. Zero can pass only when the
/// outward product of the squared operands is zero. A false result means
/// the directed intervals did not establish the exact scalar inequality.
/// The frame and shape checks and the scan retain their own refusal order.
pub(super) fn within_margin(
    prepared: &PreparedRadauTransport3<'_, '_>,
    observation: &PatchTraction3<'_, '_>,
    reference: &[u64],
    scaled_dual: &[u64],
    radius_bits: u64,
    budget: &mut Stokes3Budget,
) -> Result<bool, MarginError> {
    let radius = radius_word(radius_bits).ok_or(MarginError::Radius)?;
    let bounds = outward(prepared, observation, reference, scaled_dual, budget)?;
    Ok(finish_margin(bounds, radius, budget)?)
}

#[cfg(test)]
mod tests;
