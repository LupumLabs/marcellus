//! Newton proof for a family of stages fixed on each source's incoming graph.

use super::{
    CenterBound, Certificate, Coordinates, EndpointGains, Envelope, Problem, Slab, certify_ball,
    check_equations, inverse_tableau, jacobian, sqrt_q,
};
use crate::reciprocal_graph::{
    decision::{RADAU_WEIGHT_DENOMINATOR, RADAU_WEIGHT_NUMERATORS},
    moving_decision::{SCALE, admit},
    wet_volume::{
        invalid,
        moving::{
            equations::AuditedFrozenStages,
            frozen_source,
            source::{Family, Posterior, q48_upper},
        },
    },
};
use num_rational::BigRational as Q;
use std::io;

pub(in crate::reciprocal_graph::wet_volume::moving) fn certify(
    slab: &Slab,
    problem: &Problem,
    audited: &AuditedFrozenStages<'_>,
    posterior: &Posterior<'_>,
) -> io::Result<(Certificate, Family)> {
    let forms = &audited.forms;
    check_equations(
        slab,
        problem,
        &forms.mass,
        &audited.states,
        [forms; 2],
        &audited.raw,
    )?;
    posterior.check_center(audited.source())?;
    let coordinates = Coordinates::new(problem, &forms.mass)?;
    let jacobian = jacobian::assemble_frozen(slab, problem, audited, &inverse_tableau())?;
    let center = CenterBound::replay(&coordinates, &jacobian, &audited.raw)?;
    let envelope = Envelope::frozen(slab, problem, audited, &coordinates)?;
    let (nominal, gains) = certify_ball(center, envelope, &coordinates, problem, &forms.mass)?;
    let [input_transfer, output_transfer] = metric_transfers(problem, &coordinates, &gains);
    let radius = &nominal.ball_radius;
    let physical_radius = &input_transfer * radius;
    let source = frozen_source::source_terms(
        slab,
        problem,
        posterior,
        &forms.mass,
        &audited.initial,
        &audited.states,
        &physical_radius,
    )?;
    let preconditioner_output = output_transfer * &nominal.inverse_gain;
    let source_defect = source.center_defect * &preconditioner_output;
    let derivative_variation = source.derivative_variation * preconditioner_output * input_transfer;
    let source_residual = &source_defect + &derivative_variation * radius;
    let defect = &nominal.defect + &source_defect;
    let relative_defect = &defect / radius;
    let admission_words = [
        nominal.admission_words[0],
        q48_upper(&(&nominal.variation_gain + &derivative_variation))?,
        q48_upper(&relative_defect)?,
    ];
    let [center, variation, relative] = admission_words;
    if !admit(center, variation, relative) {
        return Err(invalid(
            "frozen Newton source family does not certify a common self-map and contraction",
        ));
    }
    let contraction = Q::new((center + variation).into(), SCALE.into());
    let root_radius = defect / (Q::ONE - &contraction);
    let root_shift =
        (&source_defect + &derivative_variation * &root_radius) / (Q::ONE - &nominal.contraction);
    let family = Family {
        ball_radius: radius.clone(),
        source_defect,
        source_residual,
        derivative_variation,
        relative_defect,
        contraction,
        endpoint_energy_radius: gains.joint_radius(&root_radius),
        endpoint_velocity_radius: &gains.velocity * &root_radius,
        endpoint_height_radius: &gains.height * &root_radius,
        endpoint_velocity_shift: &gains.velocity * &root_shift,
        endpoint_height_shift: &gains.height * &root_shift,
        root_radius,
        root_shift,
        admission_words,
    };
    Ok((nominal, family))
}

fn metric_transfers(problem: &Problem, coordinates: &Coordinates, gains: &EndpointGains) -> [Q; 2] {
    use super::coordinates::dyadic;
    let b = RADAU_WEIGHT_NUMERATORS.map(|n| Q::new(n.into(), RADAU_WEIGHT_DENOMINATOR.into()));
    let b_dyadic = coordinates.sqrt_b.map(|word| dyadic(word).pow(2));
    let b_ratios = b.iter().zip(&b_dyadic);
    let c_dyadic = coordinates.sqrt_c.iter().map(|&word| dyadic(word).pow(2));
    let c_ratios = problem.restoring.iter().zip(c_dyadic);
    let stage_in = b_ratios.clone().map(|(b, s)| b / s).max().unwrap();
    let stage_out = b_ratios.map(|(b, s)| s / b).max().unwrap();
    let height_in = c_ratios.clone().map(|(c, s)| c / s).max().unwrap();
    let height_out = c_ratios.map(|(c, s)| s / c).max().unwrap();
    let mass = &gains.normalized_mass_upper;
    // L^-1 M L^-T <= mass I bounds E^-1 on velocity and D on the
    // momentum dual. Each transfer combines independent block norms.
    [
        sqrt_q(&(stage_in * (&height_in).max(mass))),
        sqrt_q(&(stage_out * (&height_out).max(mass))),
    ]
}
