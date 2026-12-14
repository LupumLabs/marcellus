use crate::ellipsoid_curl::Rational;

use super::{
    PlanarWriteError, filled,
    geometry::{Cell, Geometry},
    kernel,
};

pub(super) type Columns = [Rational; 2];

pub(super) fn verify(
    geometry: &Geometry,
    radius: usize,
    excess: Rational,
    projected: &[Columns],
    correction: &[Columns],
) -> Result<Vec<Columns>, PlanarWriteError> {
    let mut detail = zero_columns(geometry.fine_edges.len())?;
    detail[geometry.split.median][0] = Rational::ONE;
    detail[geometry.split.tail][1] = Rational::ONE;
    detail[geometry.split.head][1] = Rational::ONE;
    let fine_image = mass_image(&geometry.fine, &detail)?;

    let coarse_image = mass_image(&geometry.coarse, projected)?;
    let load = projection_load(geometry, &fine_image, projected.len())?;
    check_projection(&coarse_image, &load)?;
    if let Some((cell, detail)) = first_curl(&geometry.coarse, projected)? {
        return Err(PlanarWriteError::GlobalCurl { cell, detail });
    }
    if let Some((cell, detail)) = first_curl(&geometry.coarse, correction)? {
        return Err(PlanarWriteError::CorrectionCurl { cell, detail });
    }
    check_release(&geometry.release, radius, correction)?;

    let error = correction_difference(projected, correction)?;
    let error_image = mass_image(&geometry.coarse, &error)?;
    let detail_energy = gram(&detail, &fine_image).ok_or(PlanarWriteError::Arithmetic)?;
    let projection_energy = gram(projected, &coarse_image).ok_or(PlanarWriteError::Arithmetic)?;
    let error_energy = gram(&error, &error_image).ok_or(PlanarWriteError::Arithmetic)?;
    let [left, off_diagonal, right] =
        gain_slack(excess, detail_energy, projection_energy, error_energy)?;
    match kernel::slack_psd(left, off_diagonal, right) {
        Some(true) => Ok(error_image),
        Some(false) => Err(PlanarWriteError::Budget),
        None => Err(PlanarWriteError::Arithmetic),
    }
}

fn projection_load(
    geometry: &Geometry,
    fine_image: &[Columns],
    coarse_edge_count: usize,
) -> Result<Vec<Columns>, PlanarWriteError> {
    let mut load = zero_columns(coarse_edge_count)?;
    let mut fine_edge = 0;
    loop {
        if fine_edge == geometry.injection.len() {
            return Ok(load);
        }
        scatter_injection(
            &mut load,
            geometry.injection[fine_edge],
            fine_image[fine_edge],
        )
        .ok_or(PlanarWriteError::Arithmetic)?;
        fine_edge += 1;
    }
}

fn check_projection(coarse_image: &[Columns], load: &[Columns]) -> Result<(), PlanarWriteError> {
    let mut edge = 0;
    loop {
        if edge == load.len() {
            return Ok(());
        }
        let [left, right] = coarse_image[edge];
        let [expected_left, expected_right] = load[edge];
        if !left.same(expected_left) {
            return Err(PlanarWriteError::ProjectionMismatch { edge, detail: 0 });
        }
        if !right.same(expected_right) {
            return Err(PlanarWriteError::ProjectionMismatch { edge, detail: 1 });
        }
        edge += 1;
    }
}

fn check_release(
    releases: &[usize],
    radius: usize,
    correction: &[Columns],
) -> Result<(), PlanarWriteError> {
    let mut edge = 0;
    loop {
        if edge == correction.len() {
            return Ok(());
        }
        let release = releases[edge];
        let [left, right] = correction[edge];
        if !kernel::row_allowed(radius, release, left, right) {
            return Err(PlanarWriteError::ExteriorWrite { edge });
        }
        edge += 1;
    }
}

fn correction_difference(
    projected: &[Columns],
    correction: &[Columns],
) -> Result<Vec<Columns>, PlanarWriteError> {
    let mut error = zero_columns(projected.len())?;
    let mut edge = 0;
    loop {
        if edge == error.len() {
            return Ok(error);
        }
        let [left, right] = correction[edge];
        let [left_image, right_image] = projected[edge];
        error[edge] = [
            left.sub(left_image).ok_or(PlanarWriteError::Arithmetic)?,
            right.sub(right_image).ok_or(PlanarWriteError::Arithmetic)?,
        ];
        edge += 1;
    }
}

fn gain_slack(
    excess: Rational,
    detail_energy: [Rational; 3],
    projection_energy: [Rational; 3],
    error_energy: [Rational; 3],
) -> Result<[Rational; 3], PlanarWriteError> {
    let mut slack = [Rational::ZERO; 3];
    let mut entry = 0;
    loop {
        if entry == slack.len() {
            return Ok(slack);
        }
        let schur = detail_energy[entry]
            .sub(projection_energy[entry])
            .ok_or(PlanarWriteError::Arithmetic)?;
        let budget = excess.mul(schur).ok_or(PlanarWriteError::Arithmetic)?;
        slack[entry] = budget
            .sub(error_energy[entry])
            .ok_or(PlanarWriteError::Arithmetic)?;
        entry += 1;
    }
}

fn zero_columns<const N: usize>(count: usize) -> Result<Vec<[Rational; N]>, PlanarWriteError> {
    filled(count, [Rational::ZERO; N]).ok_or(PlanarWriteError::Allocation)
}

fn accumulate<const N: usize>(
    out: &mut [Rational; N],
    input: [Rational; N],
    weight: Rational,
) -> Option<()> {
    let mut column = 0;
    while column < N {
        out[column] = out[column].add(weight.mul(input[column])?)?;
        column += 1;
    }
    Some(())
}

fn scatter_injection(
    load: &mut [Columns],
    row: [Option<(usize, i8)>; 2],
    image: Columns,
) -> Option<()> {
    let [first, second] = row;
    scatter_injection_entry(load, first, image)?;
    scatter_injection_entry(load, second, image)
}

fn scatter_injection_entry(
    load: &mut [Columns],
    entry: Option<(usize, i8)>,
    image: Columns,
) -> Option<()> {
    match entry {
        Some((edge, numerator)) => {
            let weight = Rational::from_word(i64::from(numerator), 2);
            accumulate(&mut load[edge], image, weight)
        }
        None => Some(()),
    }
}

pub(super) fn mass_image<const N: usize>(
    cells: &[Cell],
    values: &[[Rational; N]],
) -> Result<Vec<[Rational; N]>, PlanarWriteError> {
    let mut result = zero_columns(values.len())?;
    let mut index = 0;
    loop {
        if index == cells.len() {
            return Ok(result);
        }
        add_cell_mass(&mut result, &cells[index], values).ok_or(PlanarWriteError::Arithmetic)?;
        index += 1;
    }
}

fn add_cell_mass<const N: usize>(
    result: &mut [[Rational; N]],
    cell: &Cell,
    values: &[[Rational; N]],
) -> Option<()> {
    // Flatten the two local indices without changing the accumulation order.
    let mut entry = 0;
    while entry < 9 {
        let row = entry / 3;
        let column = entry % 3;
        let edge = cell.edges[row];
        let other = cell.edges[column];
        accumulate(&mut result[edge], values[other], cell.mass[row][column])?;
        entry += 1;
    }
    Some(())
}

pub(super) fn first_nonzero<const N: usize>(row: [Rational; N]) -> Option<usize> {
    let mut column = 0;
    loop {
        if column == N {
            return None;
        }
        if !row[column].same(Rational::ZERO) {
            return Some(column);
        }
        column += 1;
    }
}

pub(super) fn first_curl<const N: usize>(
    cells: &[Cell],
    values: &[[Rational; N]],
) -> Result<Option<(usize, usize)>, PlanarWriteError> {
    let mut index = 0;
    loop {
        if index == cells.len() {
            return Ok(None);
        }
        let curl = cell_curl(&cells[index], values).ok_or(PlanarWriteError::Arithmetic)?;
        if let Some(detail) = first_nonzero(curl) {
            return Ok(Some((index, detail)));
        }
        index += 1;
    }
}

fn cell_curl<const N: usize>(cell: &Cell, values: &[[Rational; N]]) -> Option<[Rational; N]> {
    let mut curl = [Rational::ZERO; N];
    let mut local = 0;
    while local < cell.edges.len() {
        let edge = cell.edges[local];
        let weight = Rational::from_word(i64::from(cell.signs[local]), 1);
        accumulate(&mut curl, values[edge], weight)?;
        local += 1;
    }
    Some(curl)
}

// Upper triangle of the symmetric two-detail energy form.
fn gram(values: &[Columns], image: &[Columns]) -> Option<[Rational; 3]> {
    let mut result = [Rational::ZERO; 3];
    let mut index = 0;
    while index < values.len() {
        let [left, right] = values[index];
        let [left_mass, right_mass] = image[index];
        result[0] = result[0].add(left.mul(left_mass)?)?;
        result[1] = result[1].add(left.mul(right_mass)?)?;
        result[2] = result[2].add(right.mul(right_mass)?)?;
        index += 1;
    }
    Some(result)
}
