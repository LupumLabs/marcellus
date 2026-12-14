//! Uniform Picard enclosure for stages frozen on each incoming B4 graph.

use super::{
    super::{
        ExactState, I, Problem, Rows, Slab, invalid, row_audit::quadratic, successor::SolvedChart,
    },
    source::{Family, Posterior, q48_upper},
};
use crate::{
    moving_graph_kinematics::spectrum::Spectrum,
    reciprocal_graph::{
        State,
        decision::{
            RADAU_INVERSE_DENOMINATOR, RADAU_INVERSE_NUMERATORS, RADAU_WEIGHT_DENOMINATOR,
            RADAU_WEIGHT_NUMERATORS,
        },
        moving_decision::{SCALE, admit},
    },
};
use num_bigint::BigInt;
use num_rational::BigRational as Q;
use std::{array::from_fn, io};

#[path = "frozen_source/shape.rs"]
mod shape;
#[cfg(test)]
#[path = "frozen_source/tests.rs"]
mod tests;

use shape::ChartChanges;

pub(in crate::reciprocal_graph::wet_volume) struct Certificate {
    pub(in crate::reciprocal_graph::wet_volume) family: Family,
    pub(in crate::reciprocal_graph::wet_volume) depth_lower: [Q; 2],
    pub(in crate::reciprocal_graph::wet_volume) nominal_contraction: Q,
    pub(in crate::reciprocal_graph::wet_volume) nominal_defect: Q,
    pub(in crate::reciprocal_graph::wet_volume) candidate_distance_upper: Q,
}

struct Radau {
    inverse: [[Q; 2]; 2],
    weights: [Q; 2],
    stage_scales: [Q; 2],
    source_gain: Q,
    time_gain: Q,
}

impl Radau {
    fn checked() -> io::Result<Self> {
        let inverse = RADAU_INVERSE_NUMERATORS
            .map(|row| row.map(|n| Q::new(n.into(), RADAU_INVERSE_DENOMINATOR.into())));
        let weights =
            RADAU_WEIGHT_NUMERATORS.map(|n| Q::new(n.into(), RADAU_WEIGHT_DENOMINATOR.into()));
        let diagonal = from_fn::<_, 2, _>(|j| &weights[j] * (&inverse[j][j] - Q::ONE));
        let off_diagonal =
            (&weights[0] * &inverse[0][1] + &weights[1] * &inverse[1][0]) / BigInt::from(2);
        // The symmetric part of diag(b) A^-1 dominates diag(b). In the
        // passive operator the trace blocks cancel and the strain is positive
        // semidefinite, so the inverse has energy-dual to energy gain at most one.
        if weights.iter().any(|weight| weight <= &Q::ZERO)
            || diagonal.iter().any(|entry| entry < &Q::ZERO)
            || off_diagonal.pow(2) > &diagonal[0] * &diagonal[1]
        {
            return Err(invalid("frozen source family lacks Radau coercivity"));
        }

        let source_square = inverse
            .iter()
            .zip(&weights)
            .map(|(row, weight)| weight * (&row[0] + &row[1]).pow(2))
            .sum();
        let time_square = inverse
            .iter()
            .zip(&weights)
            .flat_map(|(row, output)| {
                row.iter()
                    .zip(&weights)
                    .map(move |(a, input)| output * a.pow(2) / input)
            })
            .sum();
        let stage_scales = weights.each_ref().map(|b| sqrt_upper(&b.recip()));
        Ok(Self {
            inverse,
            weights,
            stage_scales,
            source_gain: sqrt_upper(&source_square),
            time_gain: sqrt_upper(&time_square),
        })
    }

    fn acceleration(&self, source: &ExactState, stages: &[ExactState; 2], j: usize) -> Vec<Q> {
        source
            .velocity
            .iter()
            .zip(&stages[0].velocity)
            .zip(&stages[1].velocity)
            .map(|((v0, v1), v2)| &self.inverse[j][0] * (v1 - v0) + &self.inverse[j][1] * (v2 - v0))
            .collect()
    }
}

fn sqrt_upper(square: &Q) -> Q {
    I::exact(square).sqrt_nonnegative().upper()
}

fn velocity_norm(mass: &Rows, velocity: &[Q]) -> Q {
    let velocity: Vec<_> = velocity.iter().map(I::exact).collect();
    quadratic(mass, &velocity).sqrt_nonnegative().upper()
}

fn height_norm(problem: &Problem, height: &[Q]) -> Q {
    sqrt_upper(
        &height
            .iter()
            .zip(&problem.restoring)
            .map(|(h, c)| c * h.pow(2))
            .sum(),
    )
}

struct Admission {
    relative_defect: Q,
    contraction: Q,
    root_radius: Q,
    words: [u64; 3],
}

fn admit_family(radius: &Q, nominal_gain: &Q, variation: &Q, defect: &Q) -> io::Result<Admission> {
    if radius <= &Q::ZERO {
        return Err(invalid(
            "frozen source family needs a positive common radius",
        ));
    }
    let relative_defect = defect / radius;
    let words = [
        q48_upper(nominal_gain)?,
        q48_upper(variation)?,
        q48_upper(&relative_defect)?,
    ];
    let [nominal, variation, relative] = words;
    if !admit(nominal, variation, relative) {
        return Err(invalid(
            "frozen source family Picard map does not certify a self-map and contraction",
        ));
    }
    let contraction = Q::new((nominal + variation).into(), SCALE.into());
    let root_radius = defect / (Q::ONE - &contraction);
    Ok(Admission {
        relative_defect,
        contraction,
        root_radius,
        words,
    })
}

pub(super) fn certify(
    slab: &Slab,
    problem: &Problem,
    source: &State,
    posterior: &Posterior<'_>,
    frozen: &SolvedChart,
) -> io::Result<Certificate> {
    posterior.check_center(source)?;
    let half_depth = slab.depth() / BigInt::from(2);
    if posterior.depth_lower <= half_depth
        || slab.viscosity_depth() < Q::ZERO
        || problem.duration <= Q::ZERO
    {
        return Err(invalid(
            "frozen source family needs positive physical scales and a wet mid-depth plane",
        ));
    }
    let (nv, nh) = (problem.mass.len(), problem.restoring.len());
    let source = ExactState::decode(source, nv, nh)?;
    let stages = [
        ExactState::decode(&frozen.stages[0], nv, nh)?,
        ExactState::decode(&frozen.stages[1], nv, nh)?,
    ];
    let radau = Radau::checked()?;
    let replay = frozen.source_replay();
    // This smaller ball is contained in the first-replay Picard ball. The
    // nominal map agrees there, so uniqueness identifies its nominal root
    // with the already enclosed frozen root.
    let mut radius = (&replay.ball_radius - &replay.candidate_distance_upper) / BigInt::from(2);
    let stage_depths = stages.each_ref().map(|stage| {
        let height = Spectrum::from_wave_phases(&problem.waves, stage.height.as_chunks::<2>().0);
        slab.depth() - height.sup_upper()
    });
    let height_gains = radau
        .stage_scales
        .each_ref()
        .map(|scale| &posterior.height_sup_gain * scale);
    for (depth, gain) in stage_depths.iter().zip(&height_gains) {
        let wet_radius = (depth - &half_depth) / (gain * BigInt::from(2));
        radius = radius.min(wet_radius);
    }
    if radius <= Q::ZERO {
        return Err(invalid("frozen source family lacks a common wet ball"));
    }
    let depth_lower = from_fn(|j| &stage_depths[j] - &radius * &height_gains[j]);
    let SourceTerms {
        center_defect: source_defect,
        derivative_variation,
    } = source_terms(
        slab,
        problem,
        posterior,
        &frozen.mass,
        &source,
        &stages,
        &radius,
    )?;
    let nominal_defect = sqrt_upper(&replay.weighted_residual_square);
    let total_defect = &nominal_defect + &source_defect;
    let admission = admit_family(
        &radius,
        &replay.contraction,
        &derivative_variation,
        &total_defect,
    )?;
    let source_residual = &source_defect + &derivative_variation * &radius;
    let root_shift = (&source_defect + &derivative_variation * &admission.root_radius)
        / (Q::ONE - &replay.contraction);
    // The true Picard stage norm weights the kinetic and restoring squares
    // together. The joint endpoint has the same scale as either block.
    let endpoint_radius = &radau.stage_scales[1] * &admission.root_radius;
    let endpoint_shift = &radau.stage_scales[1] * &root_shift;
    Ok(Certificate {
        family: Family {
            ball_radius: radius,
            source_defect,
            source_residual,
            derivative_variation,
            relative_defect: admission.relative_defect,
            contraction: admission.contraction,
            root_radius: admission.root_radius,
            root_shift,
            endpoint_energy_radius: I::exact(&endpoint_radius).upper(),
            endpoint_velocity_radius: endpoint_radius.clone(),
            endpoint_height_radius: endpoint_radius,
            endpoint_velocity_shift: endpoint_shift.clone(),
            endpoint_height_shift: endpoint_shift,
            admission_words: admission.words,
        },
        depth_lower,
        nominal_contraction: replay.contraction.clone(),
        nominal_defect,
        candidate_distance_upper: replay.candidate_distance_upper.clone(),
    })
}

/// Source perturbation in the true, weighted stage energy-dual norm.
pub(super) struct SourceTerms {
    pub(super) center_defect: Q,
    pub(super) derivative_variation: Q,
}

pub(super) fn source_terms(
    slab: &Slab,
    problem: &Problem,
    posterior: &Posterior<'_>,
    mass: &Rows,
    source: &ExactState,
    stages: &[ExactState; 2],
    radius: &Q,
) -> io::Result<SourceTerms> {
    let radau = Radau::checked()?;
    let changes = ChartChanges::new(slab, problem, posterior)?;
    let speed = stages
        .each_ref()
        .map(|stage| velocity_norm(mass, &stage.velocity));
    let velocity_cap = (0..2)
        .map(|j| &speed[j] + &radau.stage_scales[j] * radius)
        .max()
        .expect("two Radau stages");
    let dt = &problem.duration;
    // At a fixed perturbed source, only the chart changes the stage
    // derivative. The reciprocal trace is one off-diagonal block pair.
    let derivative_variation = &radau.time_gain * &changes.mass
        + dt * (&changes.strain
            + &changes.trace
            + &changes.convection * &velocity_cap * BigInt::from(2));

    let chart_square = (0..2)
        .map(|j| {
            let acceleration = radau.acceleration(source, stages, j);
            let momentum = &changes.mass * velocity_norm(mass, &acceleration)
                + dt * (&changes.strain * &speed[j]
                    + &changes.trace * height_norm(problem, &stages[j].height)
                    + &changes.convection * speed[j].pow(2));
            let kinematic = dt * &changes.trace * &speed[j];
            &radau.weights[j] * (momentum.pow(2) + kinematic.pow(2))
        })
        .sum();
    // The perturbation of the time rows is ΔM a_j − alpha_j M(h0') ξ
    // and −alpha_j ζ. The factor 1 + mass includes ΔM applied to ξ.
    let incoming_gain = ((Q::ONE + &changes.mass) * changes.prior_velocity_gain).max(Q::ONE);
    let center_defect =
        &radau.source_gain * incoming_gain * &posterior.radius + sqrt_upper(&chart_square);
    Ok(SourceTerms {
        center_defect,
        derivative_variation,
    })
}
