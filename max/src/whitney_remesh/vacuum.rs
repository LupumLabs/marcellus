use crate::ellipsoid_curl::Rational;

use super::{
    annulus::{
        PlanarFineField,
        PlanarTimeEdgeError::{self, Allocation, Arithmetic},
        PlanarVacuumEndpoint,
        PlanarVacuumEndpoint::{After, Before},
        PlanarVacuumStep, mass_result,
    },
    filled,
    geometry::{Cell, Geometry},
    replay, reserve, word,
};

pub(super) fn verify(
    geometry: &Geometry,
    step: PlanarVacuumStep<'_>,
) -> Result<(), PlanarTimeEdgeError> {
    let PlanarVacuumStep {
        duration,
        before,
        after,
    } = step;
    if duration.numerator <= 0 {
        return Err(PlanarTimeEdgeError::NonPositiveDuration);
    }
    let edge_count = geometry.fine_edges.len();
    let cell_count = geometry.fine.len();
    check_shape(before, Before, edge_count, cell_count)?;
    check_shape(after, After, edge_count, cell_count)?;

    let half_duration = word(duration)
        .mul(Rational::from_word(1, 2))
        .ok_or(Arithmetic)?;

    let electric_change = electric_difference(before, after, edge_count)?;
    let electric_load = mass_result(replay::mass_image(&geometry.fine, &electric_change))?;
    let magnetic_load = magnetic_scatter(&geometry.fine, before, after, edge_count)?;
    check_ampere(&electric_load, &magnetic_load, half_duration)?;
    check_faraday(&geometry.fine, before, after, half_duration)
}

fn electric_difference(
    before: PlanarFineField<'_>,
    after: PlanarFineField<'_>,
    edge_count: usize,
) -> Result<Vec<[Rational; 1]>, PlanarTimeEdgeError> {
    let mut electric_change = reserve(edge_count).ok_or(Allocation)?;
    let mut edge = 0;
    loop {
        if edge == edge_count {
            return Ok(electric_change);
        }
        let start = before.electric[edge];
        let end = after.electric[edge];
        electric_change.push([word(end).sub(word(start)).ok_or(Arithmetic)?]);
        edge += 1;
    }
}

fn magnetic_scatter(
    cells: &[Cell],
    before: PlanarFineField<'_>,
    after: PlanarFineField<'_>,
    edge_count: usize,
) -> Result<Vec<Rational>, PlanarTimeEdgeError> {
    let mut magnetic_load = filled(edge_count, Rational::ZERO).ok_or(Allocation)?;
    let mut index = 0;
    loop {
        if index == cells.len() {
            return Ok(magnetic_load);
        }
        add_cell_magnetic_load(
            &mut magnetic_load,
            &cells[index],
            word(before.magnetic[index]),
            word(after.magnetic[index]),
        )
        .ok_or(Arithmetic)?;
        index += 1;
    }
}

fn check_ampere(
    electric_load: &[[Rational; 1]],
    magnetic_load: &[Rational],
    half_duration: Rational,
) -> Result<(), PlanarTimeEdgeError> {
    let mut edge = 0;
    loop {
        if edge == magnetic_load.len() {
            return Ok(());
        }
        let [actual] = electric_load[edge];
        let expected = magnetic_load[edge].mul(half_duration).ok_or(Arithmetic)?;
        if !actual.same(expected) {
            return Err(PlanarTimeEdgeError::Ampere { edge });
        }
        edge += 1;
    }
}

fn check_faraday(
    cells: &[Cell],
    before: PlanarFineField<'_>,
    after: PlanarFineField<'_>,
    half_duration: Rational,
) -> Result<(), PlanarTimeEdgeError> {
    let mut index = 0;
    loop {
        if index == cells.len() {
            return Ok(());
        }
        let curl_sum = cell_curl_sum(&cells[index], before, after).ok_or(Arithmetic)?;
        // Faraday compares the drop in magnetic flux to the integrated electric curl.
        let drop = word(before.magnetic[index])
            .sub(word(after.magnetic[index]))
            .ok_or(Arithmetic)?;
        let expected = curl_sum.mul(half_duration).ok_or(Arithmetic)?;
        if !drop.same(expected) {
            return Err(PlanarTimeEdgeError::Faraday { cell: index });
        }
        index += 1;
    }
}

fn check_shape(
    field: PlanarFineField<'_>,
    endpoint: PlanarVacuumEndpoint,
    edge_count: usize,
    cell_count: usize,
) -> Result<(), PlanarTimeEdgeError> {
    if field.electric.len() != edge_count {
        return Err(PlanarTimeEdgeError::ElectricShape { endpoint });
    }
    if field.magnetic.len() != cell_count {
        return Err(PlanarTimeEdgeError::MagneticShape { endpoint });
    }
    Ok(())
}

fn add_cell_magnetic_load(
    load: &mut [Rational],
    cell: &Cell,
    start: Rational,
    end: Rational,
) -> Option<()> {
    let inverse_area = cell.area.positive_reciprocal()?;
    let scale = cell.magnetic_weight.mul(inverse_area)?;
    let weighted_sum = start.add(end)?.mul(scale)?;
    let mut local = 0;
    while local < cell.edges.len() {
        let edge = cell.edges[local];
        load[edge] = add_signed(load[edge], cell.signs[local], weighted_sum)?;
        local += 1;
    }
    Some(())
}

fn cell_curl_sum(
    cell: &Cell,
    before: PlanarFineField<'_>,
    after: PlanarFineField<'_>,
) -> Option<Rational> {
    let mut curl_sum = Rational::ZERO;
    let mut local = 0;
    while local < cell.edges.len() {
        let edge = cell.edges[local];
        let sum = word(before.electric[edge]).add(word(after.electric[edge]))?;
        curl_sum = add_signed(curl_sum, cell.signs[local], sum)?;
        local += 1;
    }
    Some(curl_sum)
}

fn add_signed(sum: Rational, sign: i8, value: Rational) -> Option<Rational> {
    if sign > 0 {
        sum.add(value)
    } else {
        sum.sub(value)
    }
}
