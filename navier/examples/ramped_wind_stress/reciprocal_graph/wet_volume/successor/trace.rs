//! The height-space projection of each physical Cartesian normal trace.

use super::{
    super::{I, interval::dot, invalid, row_audit::Rows},
    Primitives,
};
use crate::{
    moving_graph_kinematics::spectrum::{Spectrum, Wave},
    reciprocal_graph::assembly::Slab,
};
use num_bigint::BigInt;
use num_rational::BigRational as Q;
use std::io;

fn phases(wave: Wave) -> [Spectrum; 2] {
    [[Q::ONE, Q::ZERO], [Q::ZERO, Q::ONE]]
        .map(|phase| Spectrum::from_wave_phases(&[wave], &[phase]))
}

pub(in super::super) fn enclose(
    slab: &Slab,
    waves: &[Wave],
    primitives: &Primitives,
) -> io::Result<Rows> {
    let center = &primitives.centers[..slab.degree];
    let tail = primitives.tail_through(slab.degree - 1);
    let uncertainty = I::bounds(&-tail, tail);
    let root_two = I::integer(2).sqrt_nonnegative();
    let native_phases: Vec<_> = slab.velocity_waves().iter().copied().map(phases).collect();
    let columns = slab
        .row_waves()
        .enumerate()
        .map(|(i, wave)| {
            let mode = slab
                .velocity_waves()
                .iter()
                .position(|&k| wave == k)
                .unwrap();
            let [x, y, _] = slab.profile(i);
            if x.iter().chain(&y).any(|phase| phase.len() > center.len()) {
                return Err(invalid(
                    "wet successor trace exceeds its horizontal profile degree",
                ));
            }
            let horizontal =
                [x, y].map(|axis| axis.map(|phase| phase.iter().map(I::exact).collect::<Vec<_>>()));
            Ok((mode, horizontal))
        })
        .collect::<io::Result<Vec<_>>>()?;
    let mut rows = Vec::with_capacity(2 * waves.len());
    let scale = slab.depth() * slab.wavenumber();
    for &wave in waves {
        let [cosine, sine] = phases(wave);
        // Periodic integration by parts gives <phi, -div ∫ u_h dz> =
        // <grad phi, ∫ u_h dz>. The Cartesian basis is divergence free
        // and has no bed-normal velocity, so the flux is the graph trace.
        for (test, sign) in [(sine, -1), (cosine, 1)] {
            let k = wave.map(|index| I::exact(&(&scale * BigInt::from(sign * index))));
            let integrals: Vec<_> = native_phases
                .iter()
                .map(|pair| {
                    pair.each_ref().map(|trial| {
                        let product = test.product(trial);
                        center
                            .iter()
                            .map(|moment| {
                                // Cauchy-Schwarz bounds the absolute product mean
                                // of the two unit-norm phases by one.
                                let mean = product.mean_product(moment);
                                I::embed(mean.parts(), &root_two).add(&uncertainty)
                            })
                            .collect::<Vec<_>>()
                    })
                })
                .collect();
            rows.push(
                columns
                    .iter()
                    .map(|(mode, velocity)| {
                        velocity
                            .iter()
                            .zip(&k)
                            .fold(I::default(), |sum, (axis, k)| {
                                let [cosine, sine] = axis;
                                let moments = &integrals[*mode];
                                let value = dot(cosine, &moments[0][..cosine.len()])
                                    .add(&dot(sine, &moments[1][..sine.len()]));
                                sum.add(&k.multiply(&value))
                            })
                    })
                    .collect(),
            );
        }
    }
    Ok(rows)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        JOIN_CELL, PRESSURE_DEPTH, PRESSURE_POINT, WORK, commit_cell,
        reciprocal_graph::{
            TraceInterval,
            assembly::{Geometry, TraceCheck, height_band},
        },
        start_ramp,
    };
    use navier::free_surface::response::{Budget, Operator, Parameters, VerticalOrder, WAVES};

    #[test]
    fn projected_rows_match_the_original_complete_held_chart() {
        let parameters = Parameters::new([1.0, 1.0, 0.125, 1.0, 0.125, 1.0]).unwrap();
        let operator = Operator::new(parameters, VerticalOrder::STARTING).unwrap();
        let (mut state, mut probe) = start_ramp(&operator, PRESSURE_POINT, PRESSURE_DEPTH).unwrap();
        let mut budget = Budget::new(WORK);
        let cell = (0..=JOIN_CELL)
            .map(|i| commit_cell(&mut state, &mut probe, None, i, &mut budget).unwrap())
            .last()
            .unwrap();
        let slab = Slab::enriched(cell.receipt());
        let incoming = slab.receipt_state(cell.receipt().source(), WAVES.len());
        let geometry = Geometry::new(&WAVES, &incoming.height, slab.depth()).unwrap();
        let support = slab.support(&geometry).unwrap();
        let waves = height_band(&WAVES, &[&support]).unwrap();
        let full = slab
            .trace(&geometry, &waves, &support, TraceCheck::Cartesian)
            .unwrap();
        let primitives = Primitives::new(geometry.relative_height(), slab.degree).unwrap();
        let projected = enclose(&slab, &waves, &primitives).unwrap();
        assert!(projected.iter().flatten().any(|entry| !entry.is_zero()));
        for (entry, TraceInterval { lower, upper }) in
            projected.iter().flatten().zip(full.into_iter().flatten())
        {
            assert!(entry.lower() <= Q::from_float(upper).unwrap());
            assert!(entry.upper() >= Q::from_float(lower).unwrap());
        }
    }
}
