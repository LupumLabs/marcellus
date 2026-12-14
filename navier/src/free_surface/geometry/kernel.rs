//! Enclosures for this graph, at the exact original-word ray parameter.

use super::fixed::{
    Capacity, Enclosure, SCALE, TAU_LOWER, TAU_UPPER, add3, ceil_div, checked, floor_div, maximum,
};
use super::{Graph, Meter, Ray};
use crate::free_surface::phase::{self, TurnCoordinate};
use crate::free_surface::response::WAVES;

#[derive(Clone, Copy, Debug)]
pub(super) struct Point {
    pub clearance: Enclosure,
    pub derivative: Enclosure,
    pub gradient: [Enclosure; 2],
}

#[derive(Clone, Copy, Debug)]
pub(super) struct Rates {
    pub curvature: i128,
    pub gradient: [i128; 2],
}

const TURN_PERIOD: i128 = 1_i128 << 64;

/// The exact represented coordinate is `lower / 2^64` turns modulo one.
/// `error` bounds the radian distance from the entire incoming metre enclosure
/// after multiplication by the original k0 word and division by real 2*pi.
fn coordinate(radians: Enclosure) -> Result<(TurnCoordinate, i128), Capacity> {
    let low = checked(radians.lower.checked_mul(TURN_PERIOD))?;
    let high = checked(radians.upper.checked_mul(TURN_PERIOD))?;
    let lower = floor_div(low, TAU_LOWER)?.min(floor_div(low, TAU_UPPER)?);
    let upper = maximum(ceil_div(high, TAU_LOWER)?, ceil_div(high, TAU_UPPER)?);
    let width = checked(upper.checked_sub(lower))?;
    let turn_error = ceil_div(width, 1_i128 << 16)?;
    let radian_error = Enclosure::point(turn_error)
        .mul(Enclosure::point(TAU_UPPER))?
        .upper;
    Ok((wrap_turn(lower)?, radian_error))
}

fn wrap_turn(lower: i128) -> Result<TurnCoordinate, Capacity> {
    let remainder = lower % TURN_PERIOD;
    let wrapped = if remainder < 0 {
        checked(remainder.checked_add(TURN_PERIOD))?
    } else {
        remainder
    };
    if wrapped < 0 || wrapped > u64::MAX as i128 {
        return Err(Capacity);
    }
    let word = wrapped as u64;
    Ok(TurnCoordinate::from_word(word))
}

fn mode_rates(graph: &Graph, ray: &Ray, mode: usize) -> Result<Rates, Capacity> {
    let wave = WAVES[mode];
    let first = Enclosure::point(i128::from(wave[0]) * SCALE);
    let second = Enclosure::point(i128::from(wave[1]) * SCALE);
    let omega = graph.k0.mul(
        first
            .mul(ray.direction[0])?
            .add(second.mul(ray.direction[1])?)?,
    )?;
    let frequency = Enclosure::point(omega.magnitude()?);
    let amplitude = Enclosure::point(graph.amplitudes[mode]);
    let common = amplitude.mul(frequency)?.mul(graph.k0)?;
    Ok(Rates {
        curvature: amplitude.mul(frequency.square()?)?.upper,
        gradient: [common.mul(first)?.upper, common.mul(second)?.upper],
    })
}

pub(super) fn rates(graph: &Graph, ray: &Ray) -> Result<Rates, Capacity> {
    let first = mode_rates(graph, ray, 0)?;
    let second = mode_rates(graph, ray, 1)?;
    let third = mode_rates(graph, ray, 2)?;
    Ok(Rates {
        curvature: add3(first.curvature, second.curvature, third.curvature)?,
        gradient: [
            add3(first.gradient[0], second.gradient[0], third.gradient[0])?,
            add3(first.gradient[1], second.gradient[1], third.gradient[1])?,
        ],
    })
}

#[derive(Clone, Copy, Debug)]
struct Contribution {
    height: Enclosure,
    gradient: [Enclosure; 2],
}

fn contribution(
    graph: &Graph,
    mode: usize,
    coordinates: [TurnCoordinate; 2],
    errors: [i128; 2],
    work: &mut Meter,
) -> Result<Contribution, super::GeometryRefusal> {
    let wave = WAVES[mode];
    let first_error = checked(i128::from(wave[0]).checked_mul(errors[0]))?;
    let second_error = checked(i128::from(wave[1]).checked_mul(errors[1]))?;
    let total_error = checked(first_error.checked_add(second_error))?;
    let phase_error = checked(total_error.checked_mul(2))?;
    work.phase()?;
    let returned = phase::evaluate(wave, coordinates);
    let cosine = Enclosure {
        lower: i128::from(returned.cosine().lower_q48()),
        upper: i128::from(returned.cosine().upper_q48()),
    }
    .expand(phase_error)?;
    let sine = Enclosure {
        lower: i128::from(returned.sine().lower_q48()),
        upper: i128::from(returned.sine().upper_q48()),
    }
    .expand(phase_error)?;
    let [a, b] = graph.coefficients[mode];
    let height = a.mul(cosine)?.add(b.mul(sine)?)?;
    let angular_derivative = b.mul(cosine)?.sub(a.mul(sine)?)?.mul(graph.k0)?;
    Ok(Contribution {
        height,
        gradient: [
            angular_derivative.mul(Enclosure::point(i128::from(wave[0]) * SCALE))?,
            angular_derivative.mul(Enclosure::point(i128::from(wave[1]) * SCALE))?,
        ],
    })
}

pub(super) fn point(
    graph: &Graph,
    ray: &Ray,
    parameter: i128,
    work: &mut Meter,
) -> Result<Point, super::GeometryRefusal> {
    work.point()?;
    let parameter = Enclosure::point(parameter);
    let first_metres = ray.origin[0].add(ray.direction[0].mul(parameter)?)?;
    let second_metres = ray.origin[1].add(ray.direction[1].mul(parameter)?)?;
    let first_coordinate = coordinate(graph.k0.mul(first_metres)?)?;
    let second_coordinate = coordinate(graph.k0.mul(second_metres)?)?;
    let coordinates = [first_coordinate.0, second_coordinate.0];
    let errors = [first_coordinate.1, second_coordinate.1];
    let first = contribution(graph, 0, coordinates, errors, work)?;
    let second = contribution(graph, 1, coordinates, errors, work)?;
    let third = contribution(graph, 2, coordinates, errors, work)?;
    let height = first.height.add(second.height)?.add(third.height)?;
    let gradient = [
        first.gradient[0]
            .add(second.gradient[0])?
            .add(third.gradient[0])?,
        first.gradient[1]
            .add(second.gradient[1])?
            .add(third.gradient[1])?,
    ];
    let clearance = ray.origin[2]
        .add(ray.direction[2].mul(parameter)?)?
        .sub(height)?;
    let derivative = ray.direction[2].sub(
        gradient[0]
            .mul(ray.direction[0])?
            .add(gradient[1].mul(ray.direction[1])?)?,
    )?;
    Ok(Point {
        clearance,
        derivative,
        gradient,
    })
}

pub(super) fn over_interval(
    point: Point,
    radius: i128,
    rates: Rates,
) -> Result<(Enclosure, Enclosure, [Enclosure; 2]), Capacity> {
    let radius = Enclosure::point(radius);
    let first = Enclosure::point(point.derivative.magnitude()?).mul(radius)?;
    let second = Enclosure::point(rates.curvature).mul(radius.square()?)?;
    let half_second = ceil_div(second.upper, 2)?;
    let clearance_radius = checked(first.upper.checked_add(half_second))?;
    let derivative_radius = Enclosure::point(rates.curvature).mul(radius)?.upper;
    let gradient = [
        point.gradient[0].expand(Enclosure::point(rates.gradient[0]).mul(radius)?.upper)?,
        point.gradient[1].expand(Enclosure::point(rates.gradient[1]).mul(radius)?.upper)?,
    ];
    Ok((
        point.clearance.expand(clearance_radius)?,
        point.derivative.expand(derivative_radius)?,
        gradient,
    ))
}

pub(super) fn normals(gradient: [Enclosure; 2]) -> Result<[Enclosure; 3], Capacity> {
    let denominator = Enclosure::ONE
        .add(gradient[0].square()?)?
        .add(gradient[1].square()?)?
        .sqrt()?;
    Ok([
        gradient[0].neg()?.div_positive(denominator)?,
        gradient[1].neg()?.div_positive(denominator)?,
        Enclosure::ONE.div_positive(denominator)?,
    ])
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn turn_bridge_wraps_signed_coordinates_and_keeps_conversion_error() {
        for value in [-4096, -7, -1, 0, 1, 7, 4096] {
            let radians = Enclosure::point(value * SCALE);
            let (coordinate, error) = coordinate(radians).unwrap();
            let represented = coordinate.word() as f64 / 18_446_744_073_709_551_616.0;
            let actual = value as f64 / (2.0 * std::f64::consts::PI);
            let separation = (represented - actual).rem_euclid(1.0);
            let distance = separation.min(1.0 - separation) * 2.0 * std::f64::consts::PI;
            // This native numerical comparison is a regression, not the proof
            // of the real-pi bridge. Its roundoff is explicitly padded here.
            assert!(distance <= error as f64 / SCALE as f64 + 1e-12);
            assert!(error >= 0);
        }
    }
}
