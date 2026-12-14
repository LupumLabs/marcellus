//! Uniform moving-stage admission in the fixed nominal Newton coordinates.

use super::super::source::{Family, Posterior, q48_upper};
use super::{
    Certificate, Problem, Slab,
    coordinates::{Coordinates, EndpointGains, dyadic},
    invalid, sqrt_q,
};
use crate::reciprocal_graph::moving_decision::{SCALE, admit};
use num_rational::BigRational as Q;
use std::{array::from_fn, io};

pub(super) fn certify(
    slab: &Slab,
    problem: &Problem,
    posterior: &Posterior<'_>,
    coordinates: &Coordinates,
    endpoint_gains: &EndpointGains,
    inverse: &[[Q; 2]; 2],
    nominal: &Certificate,
) -> io::Result<Family> {
    let depth = slab.depth();
    let stage_depth = nominal.depth_lower.iter().min().expect("two stages");
    if stage_depth <= &Q::ZERO {
        return Err(invalid(
            "moving source family does not certify positive stage depth",
        ));
    }
    // The stage depth bounds subtract a bound on |h_j| from the flat depth.
    // The same excursion encloses the top of every column from above.
    let excursion = (depth - stage_depth) / depth;
    let evaluation = posterior
        .column_evaluation
        .value_square(&(Q::ONE + &excursion));
    let stage_mass_upper = Q::ONE + excursion * &evaluation;
    let transfer = sqrt_q(
        &(&endpoint_gains.normalized_mass_upper
            / (&posterior.incoming_mass_lower * &posterior.relative_mass_lower)),
    );
    let restoring_gain_square = problem
        .restoring
        .iter()
        .zip(&coordinates.sqrt_c)
        .map(|(c, &s)| dyadic(s).pow(2) / c)
        .max()
        .expect("nonempty restoring metric");
    let row_scales: [Q; 2] = from_fn(|j| {
        let alpha: Q = inverse[j].iter().sum();
        alpha.clone().max(-alpha) * dyadic(coordinates.sqrt_b[j])
    });

    // The raw source shift is -alpha_j (M(h_j) dv_0, dh_0). The two
    // blocks act on orthogonal parts of the B4 energy norm.
    let row_scale = sqrt_q(&row_scales.iter().map(|scale| scale.pow(2)).sum());
    let source_defect = &nominal.inverse_gain
        * row_scale
        * (&stage_mass_upper * &transfer).max(sqrt_q(&restoring_gain_square))
        * &posterior.radius;

    // At fixed stages the derivative shift in a direction dx is
    // -alpha_j (M'(h_j)[dx_h_j] dv_0, 0). The column boundary density
    // converts the unit-column evaluation to physical height by 1/depth.
    // Each block depends only on its own stage's scaled height direction.
    let shape_scale = row_scales
        .iter()
        .zip(&nominal.height_sup_gains)
        .map(|(scale, height)| scale * height)
        .max()
        .expect("two stages");
    let derivative_variation =
        &nominal.inverse_gain * shape_scale * evaluation * transfer * &posterior.radius / depth;

    let defect = &nominal.defect + &source_defect;
    let relative_defect = &defect / &nominal.ball_radius;
    let admission_words = [
        nominal.admission_words[0],
        q48_upper(&(&nominal.variation_gain + &derivative_variation))?,
        q48_upper(&relative_defect)?,
    ];
    let [center, variation, relative] = admission_words;
    if !admit(center, variation, relative) {
        return Err(invalid(
            "moving source family does not certify a common self-map and contraction",
        ));
    }
    let contraction = Q::new((center + variation).into(), SCALE.into());
    let root_radius = defect / (Q::ONE - &contraction);
    // Compare the two maps at the perturbed root, then use the nominal
    // contraction to bound the distance between the two roots.
    let root_shift = &source_defect / (Q::ONE - &nominal.contraction);
    Ok(Family {
        ball_radius: nominal.ball_radius.clone(),
        source_residual: source_defect.clone(),
        source_defect,
        derivative_variation,
        relative_defect,
        contraction,
        endpoint_velocity_radius: &endpoint_gains.velocity * &root_radius,
        endpoint_height_radius: &endpoint_gains.height * &root_radius,
        endpoint_energy_radius: endpoint_gains.joint_radius(&root_radius),
        endpoint_velocity_shift: &endpoint_gains.velocity * &root_shift,
        endpoint_height_shift: &endpoint_gains.height * &root_shift,
        root_radius,
        root_shift,
        admission_words,
    })
}
