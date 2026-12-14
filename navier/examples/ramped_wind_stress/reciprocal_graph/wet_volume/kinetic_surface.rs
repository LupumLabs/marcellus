//! Kinetic surface power on the frozen graph at the stored stage velocities.

use super::super::{
    TraceInterval,
    assembly::{Geometry, Slab},
    invalid,
};
use crate::{
    moving_graph_kinematics::{
        evaluate_profile, graph_depth_powers,
        spectrum::{ExactMean, Spectrum, Wave},
    },
    stretching::word_ratio,
};
use navier::free_surface::response::WAVES;
use num_bigint::{BigInt, Sign};
use num_rational::BigRational as Q;
use std::{array::from_fn, collections::BTreeSet, io};

#[cfg(test)]
#[path = "kinetic_surface_tests.rs"]
mod tests;

pub(super) struct SurfacePower {
    pub(super) normal_flux: ExactMean,
    pub(super) admitted: ProjectionPower,
    pub(super) original: ProjectionPower,
}

pub(super) struct ProjectionPower {
    pub(super) moving_boundary_power: ExactMean,
    pub(super) omitted_signed_work: ExactMean,
    pub(super) omitted_energy_mean_square: ExactMean,
    pub(super) omitted_normal_mean_square: ExactMean,
    pub(super) defect_square_upper: ExactMean,
}

/// Combine native trial columns in each Cartesian component and power of r = 1 + z/H.
pub(super) fn velocity_profiles(slab: &Slab, velocity: &[Q]) -> io::Result<[Vec<Spectrum>; 3]> {
    if velocity.len() != slab.row_waves().count() {
        return Err(invalid(
            "stored velocity does not match the native slab rows",
        ));
    }
    let waves = slab.velocity_waves();
    let mut profiles: [Vec<Vec<[Q; 2]>>; 3] =
        from_fn(|_| vec![vec![[Q::ZERO, Q::ZERO]; waves.len()]; slab.degree + 1]);
    for (row, (wave, weight)) in slab.row_waves().zip(velocity).enumerate() {
        if *weight == Q::ZERO {
            continue;
        }
        let mode = waves
            .iter()
            .position(|&w| w == wave)
            .expect("slab row wave");
        for (profile, column) in profiles.iter_mut().zip(slab.profile(row)) {
            for (phase, polynomial) in column.into_iter().enumerate() {
                for (power, coefficient) in polynomial.into_iter().enumerate() {
                    profile[power][mode][phase] += coefficient * weight;
                }
            }
        }
    }
    Ok(profiles.map(|profile| {
        profile
            .iter()
            .map(|phases| Spectrum::from_wave_phases(waves, phases))
            .collect()
    }))
}

pub(super) fn measure(
    slab: &Slab,
    geometry: &Geometry<'_>,
    waves: &[Wave],
    trace: &[Vec<TraceInterval>],
    velocity: &[Q],
) -> io::Result<SurfacePower> {
    let admitted: BTreeSet<_> = waves.iter().copied().collect();
    if geometry.waves() != WAVES
        || waves.len() != admitted.len()
        || !waves.iter().copied().all(positive_half)
        || !WAVES.iter().all(|wave| admitted.contains(wave))
    {
        return Err(invalid(
            "invalid frozen graph or admitted kinetic height band",
        ));
    }

    let profiles = velocity_profiles(slab, velocity)?;
    let powers = graph_depth_powers(geometry.relative_height(), slab.degree);
    let top = profiles
        .each_ref()
        .map(|profile| evaluate_profile(profile, &powers));
    let eta = geometry.relative_height().clone().scaled(slab.depth());
    // The projected area measure absorbs the length of the graph normal.
    let normal = (0..2).fold(top[2].clone(), |normal, axis| {
        normal.subtract(top[axis].product(&eta.clone().derivative(axis, slab.wavenumber())))
    });
    if normal.has_dc()
        || normal.first_non_hermitian().is_some()
        || normal
            .waves()
            .filter(|&wave| positive_half(wave))
            .any(|wave| !admitted.contains(&wave))
    {
        return Err(invalid(
            "physical kinetic normal rate escaped the zero-mean admitted band",
        ));
    }
    verify_trace(&normal, waves, trace, velocity)?;

    let density = slab.mass_per_area() / slab.depth();
    let energy = kinetic_density(&top, &density);
    let whole = SurfaceMoments::new(&energy, &normal);
    Ok(SurfacePower {
        admitted: project(&energy, &normal, waves, &whole)?,
        original: project(&energy, &normal, &WAVES, &whole)?,
        normal_flux: whole.work,
    })
}

fn positive_half([x, y]: Wave) -> bool {
    x > 0 || (x == 0 && y > 0)
}

fn kinetic_density(velocity: &[Spectrum; 3], density: &Q) -> Spectrum {
    let square: Spectrum = velocity.iter().map(|u| u.product(u)).sum();
    square.scaled(&(density / BigInt::from(2)))
}

fn normalized_phases(field: &Spectrum, wave: Wave) -> [ExactMean; 2] {
    let [[cosine, sine], [cosine_split, sine_split]] = field.normalized_phases(wave);
    // The spectrum returns a + b/sqrt(2). ExactMean stores a + (b/2)*sqrt(2).
    [
        ExactMean::from_parts([cosine, cosine_split / BigInt::from(2)]),
        ExactMean::from_parts([sine, sine_split / BigInt::from(2)]),
    ]
}

fn verify_trace(
    normal: &Spectrum,
    waves: &[Wave],
    trace: &[Vec<TraceInterval>],
    velocity: &[Q],
) -> io::Result<()> {
    if trace.len() != 2 * waves.len() || trace.iter().any(|row| row.len() != velocity.len()) {
        return Err(invalid(
            "kinetic normal rate and reciprocal trace row dimensions disagree",
        ));
    }
    for (&wave, rows) in waves.iter().zip(trace.as_chunks::<2>().0) {
        for (phase, (rate, row)) in normalized_phases(normal, wave)
            .into_iter()
            .zip(rows)
            .enumerate()
        {
            let mut lower = Q::ZERO;
            let mut upper = Q::ZERO;
            for (entry, weight) in row.iter().zip(velocity) {
                if !entry.lower.is_finite() || !entry.upper.is_finite() || entry.lower > entry.upper
                {
                    return Err(invalid("reciprocal trace has an invalid interval"));
                }
                let sign = weight.numer().sign();
                if entry.is_zero() || sign == Sign::NoSign {
                    continue;
                }
                let endpoints = if sign == Sign::Minus {
                    [entry.upper, entry.lower]
                } else {
                    [entry.lower, entry.upper]
                };
                lower += word_ratio(endpoints[0].to_bits()) * weight;
                upper += word_ratio(endpoints[1].to_bits()) * weight;
            }
            let [a, b] = rate.parts();
            let from_lower = ExactMean::from_parts([a - &lower, b.clone()]);
            let from_upper = ExactMean::from_parts([a - &upper, b.clone()]);
            if from_lower.sign() == Sign::Minus || from_upper.sign() == Sign::Plus {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    format!(
                        "physical kinetic normal rate is outside Bv for wave {wave:?} phase {phase}"
                    ),
                ));
            }
        }
    }
    Ok(())
}

struct SurfaceMoments {
    work: ExactMean,
    energy_square: ExactMean,
    normal_square: ExactMean,
}

impl SurfaceMoments {
    fn new(energy: &Spectrum, normal: &Spectrum) -> Self {
        Self {
            work: energy.mean_product(normal),
            energy_square: energy.mean_product(energy),
            normal_square: normal.mean_product(normal),
        }
    }
}

fn product(left: &ExactMean, right: &ExactMean) -> ExactMean {
    let [a, b] = left.parts();
    let [c, d] = right.parts();
    ExactMean::from_parts([a * c + b * d * BigInt::from(2), a * d + b * c])
}

fn difference(left: &ExactMean, right: &ExactMean) -> ExactMean {
    let [a, b] = left.parts();
    let [c, d] = right.parts();
    ExactMean::from_parts([a - c, b - d])
}

fn project(
    energy: &Spectrum,
    normal: &Spectrum,
    waves: &[Wave],
    whole: &SurfaceMoments,
) -> io::Result<ProjectionPower> {
    let mut moving_boundary_power = ExactMean::default();
    let mut omitted_energy_mean_square = whole.energy_square.clone();
    let mut omitted_normal_mean_square = whole.normal_square.clone();
    let minus_one = -Q::ONE;
    // The real phases are orthonormal. Their sums remove just the retained
    // pairs from the full period means, leaving any DC in the complement.
    for &wave in waves {
        let energy = normalized_phases(energy, wave);
        let normal = normalized_phases(normal, wave);
        for (energy, normal) in energy.iter().zip(&normal) {
            moving_boundary_power.add_scaled(&product(energy, normal), &Q::ONE);
            omitted_energy_mean_square.add_scaled(&product(energy, energy), &minus_one);
            omitted_normal_mean_square.add_scaled(&product(normal, normal), &minus_one);
        }
    }
    let omitted_signed_work = difference(&whole.work, &moving_boundary_power);
    let defect_square_upper = product(&omitted_energy_mean_square, &omitted_normal_mean_square);
    let defect_square = product(&omitted_signed_work, &omitted_signed_work);
    if omitted_energy_mean_square.sign() == Sign::Minus
        || omitted_normal_mean_square.sign() == Sign::Minus
        || difference(&defect_square_upper, &defect_square).sign() == Sign::Minus
    {
        return Err(invalid(
            "kinetic projection violates the squared defect bound",
        ));
    }
    Ok(ProjectionPower {
        moving_boundary_power,
        omitted_signed_work,
        omitted_energy_mean_square,
        omitted_normal_mean_square,
        defect_square_upper,
    })
}
