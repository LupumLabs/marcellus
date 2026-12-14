//! Local existence, uniqueness and endpoint error for wet Newton stages.

use super::{
    super::{ExactState, I, Problem, Rows, Slab, invalid},
    equations::{AuditedStages, StageForms},
    source::{Family, Posterior, q48_upper},
};
use crate::reciprocal_graph::{
    State,
    decision::{RADAU_INVERSE_DENOMINATOR, RADAU_INVERSE_NUMERATORS},
    moving_decision::{SCALE, admit},
};
use num_bigint::BigInt;
use num_rational::BigRational as Q;
use std::{array::from_fn, io};

#[path = "certificate/coordinates.rs"]
mod coordinates;
#[path = "certificate/frozen.rs"]
pub(super) mod frozen;
#[path = "certificate/jacobian.rs"]
mod jacobian;
#[path = "certificate/source_family.rs"]
mod source_family;
#[path = "certificate/variation.rs"]
mod variation;

use coordinates::{Coordinates, EndpointGains};
use variation::Envelope;

pub(in crate::reciprocal_graph::wet_volume) struct Certificate {
    pub(in crate::reciprocal_graph::wet_volume) ball_radius: Q,
    pub(in crate::reciprocal_graph::wet_volume) center_gain: Q,
    pub(in crate::reciprocal_graph::wet_volume) variation_gain: Q,
    pub(in crate::reciprocal_graph::wet_volume) relative_defect: Q,
    pub(in crate::reciprocal_graph::wet_volume) defect: Q,
    pub(in crate::reciprocal_graph::wet_volume) inverse_gain: Q,
    pub(in crate::reciprocal_graph::wet_volume) contraction: Q,
    pub(in crate::reciprocal_graph::wet_volume) root_radius: Q,
    pub(in crate::reciprocal_graph::wet_volume) endpoint_velocity_radius: Q,
    pub(in crate::reciprocal_graph::wet_volume) endpoint_height_radius: Q,
    pub(in crate::reciprocal_graph::wet_volume) depth_lower: [Q; 2],
    pub(in crate::reciprocal_graph::wet_volume) height_sup_gains: [Q; 2],
    pub(in crate::reciprocal_graph::wet_volume) admission_words: [u64; 3],
}

fn add_up(a: f64, b: f64) -> f64 {
    let sum = a + b;
    if sum == 0.0 { sum } else { sum.next_up() }
}

fn mul_up(a: f64, b: f64) -> f64 {
    if a == 0.0 || b == 0.0 {
        0.0
    } else {
        (a * b).next_up()
    }
}

fn sqrt_up(value: f64) -> f64 {
    if value == 0.0 {
        0.0
    } else {
        value.sqrt().next_up()
    }
}

fn l2_up(values: impl IntoIterator<Item = f64>) -> f64 {
    sqrt_up(values.into_iter().map(|v| mul_up(v, v)).fold(0.0, add_up))
}

fn sqrt_q(value: &Q) -> Q {
    I::exact(value).sqrt_nonnegative().upper()
}

fn nonnegative_bound(value: f64) -> io::Result<Q> {
    Q::from_float(value)
        .filter(|q| q >= &Q::ZERO)
        .ok_or_else(|| invalid("moving proof norm bound is outside the finite nonnegative range"))
}

pub(super) fn certify(
    slab: &Slab,
    problem: &Problem,
    source: &State,
    reference_mass: &Rows,
    audited: &AuditedStages,
    posterior: Option<&Posterior<'_>>,
) -> io::Result<(Certificate, Option<Family>)> {
    let AuditedStages { states, forms, raw } = audited;
    let (nv, nh) = check_equations(slab, problem, reference_mass, states, forms.each_ref(), raw)?;
    if let Some(posterior) = posterior {
        posterior.check_center(source)?;
    }
    let source = ExactState::decode(source, nv, nh)?;
    let inverse = inverse_tableau();
    let acceleration = from_fn(|j| {
        (0..nv)
            .map(|i| {
                inverse[j]
                    .iter()
                    .zip(states)
                    .map(|(a, stage)| a * (&stage.velocity[i] - &source.velocity[i]))
                    .sum()
            })
            .collect()
    });
    let coordinates = Coordinates::new(problem, reference_mass)?;
    let jacobian = jacobian::assemble(slab, problem, audited, &inverse, &acceleration)?;
    let center = CenterBound::replay(&coordinates, &jacobian, raw)?;
    let envelope = Envelope::build(slab, problem, states, &inverse, &acceleration, &coordinates)?;
    let (nominal, endpoint_gains) =
        certify_ball(center, envelope, &coordinates, problem, reference_mass)?;
    let family = posterior
        .map(|posterior| {
            source_family::certify(
                slab,
                problem,
                posterior,
                &coordinates,
                &endpoint_gains,
                &inverse,
                &nominal,
            )
        })
        .transpose()?;
    Ok((nominal, family))
}

fn check_equations(
    slab: &Slab,
    problem: &Problem,
    reference_mass: &Rows,
    states: &[ExactState; 2],
    forms: [&StageForms; 2],
    raw: &[[Vec<I>; 2]; 2],
) -> io::Result<(usize, usize)> {
    let nv = slab.row_waves().count();
    let nh = problem.restoring.len();
    if nv == 0
        || nh == 0
        || problem.waves.len() * 2 != nh
        || reference_mass.len() != nv
        || reference_mass.iter().any(|row| row.len() != nv)
        || states
            .iter()
            .any(|state| state.velocity.len() != nv || state.height.len() != nh)
        || raw.iter().any(|[p, e]| p.len() != nv || e.len() != nh)
        || forms.iter().any(|s| {
            s.mass.len() != nv
                || s.strain.len() != nv
                || s.trace.len() != nh
                || s.mass
                    .iter()
                    .chain(&s.strain)
                    .chain(&s.trace)
                    .any(|r| r.len() != nv)
        })
    {
        return Err(invalid("moving proof rows and coordinates disagree"));
    }
    if slab.depth() <= &Q::ZERO
        || slab.wavenumber() <= &Q::ZERO
        || slab.mass_per_area() <= Q::ZERO
        || slab.viscosity_depth() < Q::ZERO
        || problem.duration <= Q::ZERO
        || problem.restoring.iter().any(|c| c <= &Q::ZERO)
    {
        return Err(invalid("moving proof needs positive physical scales"));
    }
    Ok((nv, nh))
}

fn inverse_tableau() -> [[Q; 2]; 2] {
    RADAU_INVERSE_NUMERATORS
        .map(|row| row.map(|a| Q::new(a.into(), RADAU_INVERSE_DENOMINATOR.into())))
}

struct CenterBound {
    center_gain: Q,
    inverse_gain: Q,
    defect: Q,
}

impl CenterBound {
    fn replay(
        coordinates: &Coordinates,
        jacobian: &Rows,
        raw: &[[Vec<I>; 2]; 2],
    ) -> io::Result<Self> {
        let (center_gain, inverse_gain, defect) = coordinates.replay(jacobian, raw)?;
        if center_gain >= Q::ONE {
            return Err(invalid(
                "moving center derivative does not certify an invertible preconditioner",
            ));
        }
        Ok(Self {
            center_gain,
            inverse_gain,
            defect,
        })
    }
}

fn certify_ball(
    center: CenterBound,
    envelope: Envelope,
    coordinates: &Coordinates,
    problem: &Problem,
    reference_mass: &Rows,
) -> io::Result<(Certificate, EndpointGains)> {
    let CenterBound {
        center_gain,
        inverse_gain,
        defect,
    } = center;
    let slope = &inverse_gain * &envelope.hessian;
    let radius = if slope == Q::ZERO {
        envelope.wet_radius
    } else {
        let half_margin_radius = (Q::ONE - &center_gain) / (&slope * BigInt::from(2));
        envelope.wet_radius.min(half_margin_radius)
    };
    let variation_gain = slope * &radius;
    let relative_defect = &defect / &radius;
    let admission_words = [
        q48_upper(&center_gain)?,
        q48_upper(&variation_gain)?,
        q48_upper(&relative_defect)?,
    ];
    let [center, variation, relative] = admission_words;
    if !admit(center, variation, relative) {
        return Err(invalid(
            "moving Newton map does not certify a self-map and contraction",
        ));
    }
    // Center gain below one proves H D J E^-1 is invertible, so zeros of
    // the fixed-point map's increment are zeros of the physical residual.
    let contraction = Q::new((center + variation).into(), SCALE.into());
    let root_radius = &defect / (Q::ONE - &contraction);
    let endpoint_gains = coordinates.endpoint_gains(problem, reference_mass)?;
    let endpoint_velocity_radius = &endpoint_gains.velocity * &root_radius;
    let endpoint_height_radius = &endpoint_gains.height * &root_radius;
    let depth_lower =
        from_fn(|j| &envelope.center_depths[j] - &radius * &envelope.height_sup_gains[j]);
    let nominal = Certificate {
        ball_radius: radius,
        center_gain,
        variation_gain,
        relative_defect,
        defect,
        inverse_gain,
        contraction,
        root_radius,
        endpoint_velocity_radius,
        endpoint_height_radius,
        depth_lower,
        height_sup_gains: envelope.height_sup_gains,
        admission_words,
    };
    Ok((nominal, endpoint_gains))
}
