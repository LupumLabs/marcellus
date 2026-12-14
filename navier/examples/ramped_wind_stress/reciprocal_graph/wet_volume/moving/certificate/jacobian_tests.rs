use super::super::{
    coordinates::{Coordinates, dyadic},
    l2_up, nonnegative_bound,
    variation::Envelope,
};
use super::*;
use crate::{
    JOIN_CELL,
    handoff_scan::MatchedTrials,
    reciprocal_graph::{
        State,
        advance::cholesky,
        decision::{RADAU_INVERSE_DENOMINATOR, RADAU_INVERSE_NUMERATORS},
        moving_decision::admit,
        wet_volume::{
            convection::CertifiedEndpoint,
            interval::dot,
            moving::{certificate::certify, equations::AuditedStages, source::Posterior},
            sweep::rounding::Rounded,
        },
    },
};
use navier::free_surface::response::{Operator, Parameters, VerticalOrder, WAVES};

fn time_rows(source: &ExactState, stages: &[ExactState; 2], inverse: &[[Q; 2]; 2]) -> [Vec<Q>; 2] {
    from_fn(|j| {
        (0..source.velocity.len())
            .map(|i| {
                &inverse[j][0] * (&stages[0].velocity[i] - &source.velocity[i])
                    + &inverse[j][1] * (&stages[1].velocity[i] - &source.velocity[i])
            })
            .collect()
    })
}

fn stencil_weight(half: i32, at: i32, node: i32, step_denominator: i32) -> I {
    // Derivative of the node's Lagrange polynomial at a stencil node.
    let weight = if node == at {
        (-half..=half)
            .filter(|&k| k != at)
            .map(|k| Q::new(step_denominator.into(), (at - k).into()))
            .sum()
    } else {
        (-half..=half).filter(|&k| k != at && k != node).fold(
            Q::new(step_denominator.into(), (node - at).into()),
            |value, k| value * Q::new((at - k).into(), (node - k).into()),
        )
    };
    I::exact(&weight)
}

fn add_sample(derivative: &mut [I], sample: &AuditedStages, weight: &I) {
    for (out, value) in derivative
        .iter_mut()
        .zip(sample.raw.iter().flatten().flatten())
    {
        *out = out.add(&value.multiply(weight));
    }
}

fn assert_direction(jacobian: &Rows, direction: &[I], measured: &[I]) {
    assert_eq!(jacobian.len(), measured.len());
    for (i, (row, measured)) in jacobian.iter().zip(measured).enumerate() {
        let enclosure = dot(row, direction);
        assert!(measured.lower() <= enclosure.upper(), "Jacobian row {i}");
        assert!(enclosure.lower() <= measured.upper(), "Jacobian row {i}");
        assert!(measured.upper() - measured.lower() < Q::new(1.into(), 10_i64.pow(12).into()));
    }
}

#[test]
fn frozen_jacobian_keeps_the_incoming_chart_fixed_under_stage_height_motion() {
    let parameters = Parameters::new([1.0, 1.0, 0.125, 1.0, 0.125, 1.0]).unwrap();
    let order = VerticalOrder::STARTING;
    let operator = Operator::new(parameters, order).unwrap();
    let trials = MatchedTrials::new(&operator, &operator, JOIN_CELL, None).unwrap();
    let cell = trials.successors()[0];
    let slab = Slab::new(cell);
    let (problem, _) = slab
        .problem(cell, [WAVES.as_slice(), &[[2, 0]]].concat())
        .unwrap();
    let (nv, nh) = (problem.mass.len(), problem.restoring.len());
    let rest = State {
        velocity: vec![0.0; nv],
        height: vec![0.0; nh],
    };
    let shear = 2 * order.poloidal();
    let elevation = 2 * WAVES.len();
    let mut stages = [rest.clone(), rest.clone()];
    stages[1].velocity[shear] = 1.0 / 16.0;
    let inverse = [[3, 1], [-9, 5]].map(|row| row.map(|a| Q::new(a.into(), 2.into())));
    let frozen = AuditedFrozenStages::new(&slab, &problem, &rest, &stages).unwrap();
    let moving = AuditedStages::new(&slab, &problem, &frozen.initial, &stages).unwrap();
    let acceleration = time_rows(&frozen.initial, &moving.states, &inverse);
    let moving_jacobian = assemble(&slab, &problem, &moving, &inverse, &acceleration).unwrap();
    let fixed_jacobian = assemble_frozen(&slab, &problem, &frozen, &inverse).unwrap();

    // The first stage has zero velocity. Its acceleration from the second
    // stage still gives a nonzero mass-shape derivative in the moving model.
    let column = nv + elevation;
    assert!(moving_jacobian[shear][column].strictly_positive());
    assert!(fixed_jacobian[shear][column].is_zero());

    // The fixed-chart rows are affine in stage elevation. A finite
    // difference on the same incoming chart gives the exact derivative.
    let step = 1_i64 << 14;
    stages[0].height[elevation] = 1.0 / step as f64;
    let shifted = AuditedFrozenStages::new(&slab, &problem, &rest, &stages).unwrap();
    let measured: Vec<_> = shifted
        .raw
        .iter()
        .flatten()
        .flatten()
        .zip(frozen.raw.iter().flatten().flatten())
        .map(|(shifted, center)| shifted.subtract(center).multiply(&I::integer(step)))
        .collect();
    let mut direction = vec![I::default(); fixed_jacobian.len()];
    direction[column] = I::integer(1);
    assert_direction(&fixed_jacobian, &direction, &measured);
}

#[test]
fn jacobian_encloses_the_derivative_of_the_mixed_moving_rows() {
    let parameters = Parameters::new([1.0, 1.0, 0.125, 1.0, 0.125, 1.0]).unwrap();
    let operator = Operator::new(parameters, VerticalOrder::STARTING).unwrap();
    let trials = MatchedTrials::new(&operator, &operator, JOIN_CELL, None).unwrap();
    let cell = trials.successors()[0];
    let slab = Slab::new(cell);
    let (problem, _) = slab.problem(cell, WAVES.to_vec()).unwrap();
    let (nv, nh) = (problem.mass.len(), problem.restoring.len());
    let words = |stage: i32, offset: f64| State {
        velocity: (0..nv)
            .map(|i| {
                f64::from((i as i32 % 7) - 3 * stage) / 256.0
                    + f64::from((i as i32 + stage) % 5 - 2) * offset
            })
            .collect(),
        height: (0..nh)
            .map(|i| f64::from((i as i32 + 2 * stage) % 7 - 3) * offset)
            .collect(),
    };
    let source = ExactState::decode(&words(0, 0.0), nv, nh).unwrap();
    let centers = [words(1, 0.0), words(2, 0.0)];
    let center = AuditedStages::new(&slab, &problem, &source, &centers).unwrap();
    let inverse = [[3, 1], [-9, 5]].map(|row| row.map(|a| Q::new(a.into(), 2.into())));
    let acceleration = time_rows(&source, &center.states, &inverse);
    let jacobian = assemble(&slab, &problem, &center, &inverse, &acceleration).unwrap();

    // The column residual along this line is a polynomial of degree at most
    // 3d + 3. Symmetric Lagrange interpolation extracts its first derivative.
    let half = (3 * slab.degree + 3).div_ceil(2) as i32;
    let step = 1 << 14;
    let mut derivative = vec![I::default(); jacobian.len()];
    for j in (-half..=half).filter(|&j| j != 0) {
        let test = AuditedStages::new(
            &slab,
            &problem,
            &source,
            &[
                words(1, f64::from(j) / f64::from(step)),
                words(2, f64::from(j) / f64::from(step)),
            ],
        )
        .unwrap();
        add_sample(&mut derivative, &test, &stencil_weight(half, 0, j, step));
    }

    let direction = [words(1, 1.0), words(2, 1.0)]
        .iter()
        .zip(&centers)
        .flat_map(|(b, a)| {
            b.velocity
                .iter()
                .chain(&b.height)
                .zip(a.velocity.iter().chain(&a.height))
        })
        .map(|(b, a)| I::integer((b - a) as i64))
        .collect::<Vec<_>>();
    assert_direction(&jacobian, &direction, &derivative);
}

fn normalized_raw_norm(coordinates: &Coordinates, nv: usize, difference: &[I]) -> Q {
    let width = nv + coordinates.sqrt_c.len();
    assert_eq!(difference.len(), 2 * width);
    let inverse_columns: Vec<_> = (0..nv)
        .map(|i| coordinates.velocity_inverse_column(i))
        .collect();
    let mut magnitudes = Vec::with_capacity(difference.len());
    for (j, stage) in difference.chunks_exact(width).enumerate() {
        let momentum: Vec<_> = stage[..nv]
            .iter()
            .map(|r| Rounded::from_fixed(r).unwrap())
            .collect();
        let b = coordinates.sqrt_b[j];
        for column in &inverse_columns {
            // e_i^T L^-1 p equals (L^-T e_i)^T p.
            let component = column
                .iter()
                .zip(&momentum)
                .fold(Rounded::ZERO, |sum, (&c, &x)| sum.add(c.multiply(x)));
            magnitudes.push(component.scale(b).magnitude());
        }
        for (entry, &c) in stage[nv..].iter().zip(&coordinates.sqrt_c) {
            magnitudes.push(
                Rounded::from_fixed(entry)
                    .unwrap()
                    .scale(b)
                    .scale(c)
                    .magnitude(),
            );
        }
    }
    nonnegative_bound(l2_up(magnitudes)).unwrap()
}

#[test]
fn nonflat_wet_ball_bounds_the_mixed_derivative_variation() {
    let parameters = Parameters::new([1.0, 1.0, 0.125, 1.0, 0.125, 1.0]).unwrap();
    let order = VerticalOrder::STARTING;
    let operator = Operator::new(parameters, order).unwrap();
    let trials = MatchedTrials::new(&operator, &operator, JOIN_CELL, None).unwrap();
    let cell = trials.successors()[0];
    let slab = Slab::new(cell);
    let (problem, _) = slab
        .problem(cell, [WAVES.as_slice(), &[[2, 0]]].concat())
        .unwrap();
    let (nv, nh) = (problem.mass.len(), problem.restoring.len());
    let width = nv + nh;
    // First transverse cosine row of k=[1,0], with physical profile
    // u_y=r sqrt(2) cos(x). The shape direction tests the cosine at 2k.
    let shear = 2 * order.poloidal();
    let top_cos = 2 * WAVES.len();
    let mut incoming = State {
        velocity: vec![0.0; nv],
        height: vec![0.0; nh],
    };
    incoming.height[..2].copy_from_slice(&[1.0 / 256.0, -1.0 / 512.0]);
    let source = ExactState::decode(&incoming, nv, nh).unwrap();
    let step = 1 << 11;
    let audit_at = |node: i32| {
        let offset = f64::from(node) / f64::from(step);
        let mut first = incoming.clone();
        let mut second = incoming.clone();
        first.height[top_cos] = offset;
        second.height[..2].copy_from_slice(&[1.0 / 512.0, 1.0 / 256.0]);
        second.velocity[shear] = 1.0 / 16.0 + offset;
        let audit = AuditedStages::new(&slab, &problem, &source, &[first, second]).unwrap();
        // The stencil nodes and velocity additions are exact dyadics.
        let offset = Q::new(node.into(), step.into());
        assert_eq!(audit.states[0].height[top_cos], offset);
        assert_eq!(
            audit.states[1].velocity[shear],
            Q::new(1.into(), 16.into()) + offset
        );
        audit
    };
    let [center, inside] = [audit_at(0), audit_at(1)];
    let inverse = [[3, 1], [-9, 5]].map(|row| row.map(|a| Q::new(a.into(), 2.into())));
    let acceleration = time_rows(&source, &center.states, &inverse);
    // The incoming and first center charts are identical in this case.
    let reference_mass = &center.forms[0].mass;
    let coordinates = Coordinates::new(&problem, reference_mass).unwrap();
    let envelope = Envelope::build(
        &slab,
        &problem,
        &center.states,
        &inverse,
        &acceleration,
        &coordinates,
    )
    .unwrap();
    let displacement = Q::new(1.into(), step.into());
    // Use the same dyadic Cholesky as the production coordinates. The
    // physical direction has only one height and one velocity coordinate.
    let midpoint = reference_mass
        .iter()
        .map(|row| {
            row.iter()
                .map(|a| Rounded::from_fixed(a).unwrap().midpoint())
                .collect()
        })
        .collect();
    let lower = cholesky(&midpoint).unwrap();
    let kinetic_square: Q = lower[shear].iter().map(|&a| dyadic(a).pow(2)).sum();
    let direction_square = (dyadic(coordinates.sqrt_b[0]) * dyadic(coordinates.sqrt_c[top_cos]))
        .pow(2)
        + dyadic(coordinates.sqrt_b[1]).pow(2) * &kinetic_square;
    assert!(envelope.wet_radius > Q::ZERO);
    assert!(direction_square > Q::ZERO);
    assert!(displacement.pow(2) * &direction_square < envelope.wet_radius.pow(2));
    for (depth, gain) in envelope
        .center_depths
        .iter()
        .zip(&envelope.height_sup_gains)
    {
        assert!(depth > &(gain * &envelope.wet_radius));
    }

    // The column residual has degree at most 3d + 3 along this line.
    // One exact stencil encloses its derivative at both chart states.
    let half = (3 * slab.degree + 3).div_ceil(2) as i32;
    let mut observed = [vec![I::default(); 2 * width], vec![I::default(); 2 * width]];
    for node in -half..=half {
        let other;
        let sample = match node {
            0 => &center,
            1 => &inside,
            _ => {
                other = audit_at(node);
                &other
            }
        };
        for (at, derivative) in (0..2).zip(&mut observed) {
            add_sample(derivative, sample, &stencil_weight(half, at, node, step));
        }
    }
    let mut direction = vec![I::default(); 2 * width];
    direction[nv + top_cos] = I::integer(1);
    direction[width + shear] = I::integer(1);
    for (audit, measured) in [&center, &inside].into_iter().zip(&observed) {
        let acceleration = time_rows(&source, &audit.states, &inverse);
        let jacobian = assemble(&slab, &problem, audit, &inverse, &acceleration).unwrap();
        assert_direction(&jacobian, &direction, measured);
    }

    // A first-stage frozen chart misses the mass-shape derivative sourced
    // by the second velocity in the inverse Radau row. First-stage velocity
    // and its perturbation vanish, and its x-dependent graph has zero
    // normal trace for the transverse test field.
    let frozen = center.forms[0].mass[shear][shear]
        .multiply(&I::exact(&inverse[0][1]))
        .add(&center.forms[0].trace[top_cos][shear].multiply(&I::exact(
            &(&problem.duration * &problem.restoring[top_cos]),
        )));
    let mass_shape = observed[0][shear].subtract(&frozen);
    assert!(mass_shape.lower() > Q::new(1.into(), 128.into()));

    let difference: Vec<_> = observed[1]
        .iter()
        .zip(&observed[0])
        .map(|(a, b)| a.subtract(b))
        .collect();
    let shear_difference = difference[shear].lower();
    assert!(shear_difference > &displacement / BigInt::from(2));
    let measured = normalized_raw_norm(&coordinates, nv, &difference);
    // The raw momentum component is a row of L applied to the normalized
    // momentum. Its signed lower bound also bounds the normalized norm below.
    let measured_square_lower =
        (dyadic(coordinates.sqrt_b[0]) * shear_difference).pow(2) / kinetic_square;
    assert!(Q::ZERO < measured_square_lower && measured_square_lower <= measured.pow(2));
    // For z=c+t d, the variation bound is
    // ||D (J(z)-J(c)) d|| <= Lambda t ||E d||^2.
    let cap = envelope.hessian * displacement * direction_square;
    assert!(
        measured <= cap,
        "mixed stage derivative variation exceeds the wet-ball bound"
    );
}

#[test]
fn source_family_accounts_for_the_nonzero_mixed_derivative_at_flat_rest() {
    let parameters = Parameters::new([1.0, 1.0, 0.125, 1.0, 0.125, 1.0]).unwrap();
    let order = VerticalOrder::STARTING;
    let operator = Operator::new(parameters, order).unwrap();
    let trials = MatchedTrials::new(&operator, &operator, JOIN_CELL, None).unwrap();
    let cell = trials.successors()[0];
    let slab = Slab::new(cell);
    let (mut problem, _) = slab
        .problem(cell, [WAVES.as_slice(), &[[2, 0]]].concat())
        .unwrap();
    problem.wind.iter_mut().for_each(|wind| wind.fill(Q::ZERO));
    let (nv, nh) = (problem.mass.len(), problem.restoring.len());
    let width = nv + nh;
    let rest = State {
        velocity: vec![0.0; nv],
        height: vec![0.0; nh],
    };
    let mut shifted = rest.clone();
    let shear = 2 * order.poloidal();
    let top_cos = 2 * WAVES.len();
    shifted.velocity[shear] = 2.0_f64.powi(-44);
    shifted.height[top_cos] = 2.0_f64.powi(-46);
    let dv = dyadic(shifted.velocity[shear]);
    let dh = dyadic(shifted.height[top_cos]);
    let stages = [rest.clone(), rest.clone()];
    let sources = [&rest, &shifted].map(|source| ExactState::decode(source, nv, nh).unwrap());
    let [nominal_rows, shifted_rows] = sources
        .each_ref()
        .map(|source| AuditedStages::new(&slab, &problem, source, &stages).unwrap());
    let inverse = RADAU_INVERSE_NUMERATORS
        .map(|row| row.map(|a| Q::new(a.into(), RADAU_INVERSE_DENOMINATOR.into())));
    let [nominal_jacobian, shifted_jacobian] = sources.each_ref().map(|source| {
        assemble(
            &slab,
            &problem,
            &nominal_rows,
            &inverse,
            &time_rows(source, &nominal_rows.states, &inverse),
        )
        .unwrap()
    });
    let mass = &problem.mass[shear][shear];
    let radius = &dv * BigInt::from(2);
    let source_square = mass * dv.pow(2) + &problem.restoring[top_cos] * dh.pow(2);
    assert!(source_square < radius.pow(2));
    for (j, coefficients) in inverse.iter().enumerate() {
        let alpha: Q = coefficients.iter().sum();
        let dv_time = -&alpha * &dv;
        let dh_time = -alpha * &dh;
        let momentum = shifted_rows.raw[j][0][shear].subtract(&nominal_rows.raw[j][0][shear]);
        let kinematic = shifted_rows.raw[j][1][top_cos].subtract(&nominal_rows.raw[j][1][top_cos]);
        let expected_momentum = &dv_time * mass;
        assert!(momentum.lower() <= expected_momentum && expected_momentum <= momentum.upper());
        assert!(kinematic.lower() <= dh_time && dh_time <= kinematic.upper());

        let row = j * width + shear;
        let own_height = j * width + nv + top_cos;
        let other_height = (1 - j) * width + nv + top_cos;
        let mixed = shifted_jacobian[row][own_height].subtract(&nominal_jacobian[row][own_height]);
        assert!(
            shifted_jacobian[row][other_height]
                .subtract(&nominal_jacobian[row][other_height])
                .is_zero()
        );
        // The normalized r*cos(x) shear tested against itself and the
        // normalized cos(2x) shape has boundary mean sqrt(2)/2 at flat depth.
        let expected =
            I::exact(&(dv_time / BigInt::from(2))).multiply(&I::integer(2).sqrt_nonnegative());
        assert!(mixed.lower() <= expected.upper() && expected.lower() <= mixed.upper());
        assert!(mixed.lower() > Q::ZERO || mixed.upper() < Q::ZERO);
    }

    let replay = |radius: Q| {
        let prior = CertifiedEndpoint {
            words: rest.clone(),
            energy_radius: radius,
            relative_mass_lower: Q::ONE,
        };
        let posterior = Posterior::new(&slab, &problem, &prior).unwrap();
        assert!(posterior.check_center(&shifted).is_err());
        assert_eq!(
            posterior.incoming_mass_relative_change == Q::ZERO,
            prior.energy_radius == Q::ZERO
        );
        let (nominal, family) = certify(
            &slab,
            &problem,
            &rest,
            &nominal_rows.forms[0].mass,
            &nominal_rows,
            Some(&posterior),
        )
        .unwrap();
        (nominal, family.unwrap())
    };
    let (nominal, zero) = replay(Q::ZERO);
    assert_eq!(zero.admission_words, nominal.admission_words);
    assert_eq!(zero.root_radius, nominal.root_radius);
    assert_eq!(zero.endpoint_height_radius, nominal.endpoint_height_radius);
    assert_eq!(
        zero.endpoint_velocity_radius,
        nominal.endpoint_velocity_radius
    );
    assert_eq!(zero.source_defect, Q::ZERO);
    assert_eq!(zero.derivative_variation, Q::ZERO);
    assert_eq!(zero.root_shift, Q::ZERO);
    assert_eq!(zero.endpoint_height_shift, Q::ZERO);
    assert_eq!(zero.endpoint_velocity_shift, Q::ZERO);

    let (nominal, family) = replay(radius);
    let [center, variation, relative] = family.admission_words;
    assert!(admit(center, variation, relative));
    assert_eq!(center, nominal.admission_words[0]);
    assert!(variation > nominal.admission_words[1]);
    assert!(relative > nominal.admission_words[2]);
    assert!(family.derivative_variation > Q::ZERO);
    assert_eq!(
        family.root_shift,
        family.source_residual / (Q::ONE - nominal.contraction)
    );
    assert!(family.root_radius > family.root_shift);
}
