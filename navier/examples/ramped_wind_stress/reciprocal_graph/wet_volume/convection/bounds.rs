//! Local contraction and trace bounds for the frozen wet Radau stages.

use super::super::{
    I,
    kinetic_surface::{ProjectionPower, SurfacePower, velocity_profiles},
    row_audit::{Audit, Ldl, quadratic},
};
use crate::{
    moving_graph_kinematics::spectrum::{Spectrum, Wave},
    reciprocal_graph::{
        assembly::{Geometry, Slab},
        certificate::ExactState,
        decision::{RADAU_WEIGHT_DENOMINATOR, RADAU_WEIGHT_NUMERATORS},
        invalid,
        nonlinear_decision::{SCALE, admit},
    },
};
use navier::free_surface::response::WAVES;
use num_bigint::{BigInt, Sign};
use num_rational::BigRational as Q;
use std::{array::from_fn, collections::BTreeSet, io};

#[path = "bounds/polynomial.rs"]
pub(in crate::reciprocal_graph::wet_volume) mod polynomial;
#[cfg(test)]
#[path = "bounds/tests.rs"]
mod tests;

pub(in crate::reciprocal_graph::wet_volume) struct Bounds<'a> {
    slab: &'a Slab,
    wet_mass: &'a [Vec<I>],
    restoring: &'a [I],
    duration_upper: Q,
    weights: [Q; 2],
    stage_scales: [Q; 2],
    density: Q,
    pub(super) relative_mass_lower: Q,
    pub(super) box_top: Q,
    pub(super) gradient_upper: Q,
    pub(super) point_evaluation_upper: Q,
    pub(super) bilinear_upper: Q,
    omitted_normal_gain_upper: Option<Q>,
}

pub(in crate::reciprocal_graph::wet_volume) struct Ball {
    pub(in crate::reciprocal_graph::wet_volume) beta: Q,
    pub(in crate::reciprocal_graph::wet_volume) radius: Q,
    pub(in crate::reciprocal_graph::wet_volume) contraction: Q,
    pub(super) center_speed_upper: [Q; 2],
    pub(super) center_gradient_upper: [Q; 2],
    pub(super) center_jacobian_upper: [Q; 2],
    stage_scales: [Q; 2],
    gain_word: u64,
    defect_word: u64,
}

pub(in crate::reciprocal_graph::wet_volume) struct CandidateError {
    pub(in crate::reciprocal_graph::wet_volume) weighted_error_upper: Q,
    pub(super) ball_words: [u64; 3],
    distance_square_upper: Q,
}

impl CandidateError {
    pub(in crate::reciprocal_graph::wet_volume) fn distance_upper(&self) -> Q {
        I::exact(&self.distance_square_upper)
            .sqrt_nonnegative()
            .upper()
    }
}

pub(in crate::reciprocal_graph::wet_volume) struct RootPower {
    pub(in crate::reciprocal_graph::wet_volume) defect_watts: I,
    pub(in crate::reciprocal_graph::wet_volume) rms_cap_watts: Q,
    pub(in crate::reciprocal_graph::wet_volume) perturbation_watts: Q,
}

impl<'a> Bounds<'a> {
    pub(super) fn new(
        slab: &'a Slab,
        geometry: &Geometry<'_>,
        flat_mass: &[Vec<Q>],
        audit: &Audit<'a>,
        waves: &[Wave],
    ) -> io::Result<Self> {
        let mut bound = Self::new_projected(slab, geometry, flat_mass, audit, waves)?;
        let height_band: BTreeSet<_> = waves.iter().copied().collect();
        if !slab.support(geometry)?.is_subset(&height_band) {
            return Err(invalid("wet nonlinear bounds require complete native rows"));
        }
        // The full Cartesian trace includes the physical complement of the
        // original three-pair mask. A projected solve has no such certificate.
        let flat: Vec<Vec<_>> = flat_mass
            .iter()
            .map(|row| row.iter().map(I::exact).collect())
            .collect();
        let flat_factor =
            Ldl::factor(&flat).ok_or_else(|| invalid("wet nonlinear flat mass is not positive"))?;
        bound.omitted_normal_gain_upper = Some(tail_gain(
            &flat_factor,
            audit.trace,
            waves,
            &bound.relative_mass_lower,
        )?);
        Ok(bound)
    }

    /// The momentum/height map uses an identical Galerkin projection in
    /// kinematics and restoring. The contraction only needs this reciprocity.
    pub(in crate::reciprocal_graph::wet_volume) fn new_projected(
        slab: &'a Slab,
        geometry: &Geometry<'_>,
        flat_mass: &[Vec<Q>],
        audit: &Audit<'a>,
        waves: &[Wave],
    ) -> io::Result<Self> {
        let nv = slab.row_waves().count();
        let nh = waves.len().checked_mul(2);
        let height_band: BTreeSet<_> = waves.iter().copied().collect();
        if nv == 0
            || !has_shape(flat_mass, nv, nv)
            || !has_shape(audit.mass, nv, nv)
            || !has_shape(audit.trace, audit.restoring.len(), nv)
            || nh != Some(audit.restoring.len())
            || height_band.len() != waves.len()
            || !waves
                .iter()
                .copied()
                .all(|[x, y]| x > 0 || (x == 0 && y > 0))
            || !WAVES.iter().all(|wave| height_band.contains(wave))
        {
            return Err(invalid("wet nonlinear bounds require matched energy rows"));
        }
        let mass_per_area = slab.mass_per_area();
        if slab.depth() <= &Q::ZERO
            || slab.wavenumber() <= &Q::ZERO
            || mass_per_area <= Q::ZERO
            || !audit.duration.strictly_positive()
            || !audit.restoring.iter().all(I::strictly_positive)
        {
            return Err(invalid(
                "wet nonlinear bounds require positive physical scales",
            ));
        }

        let root_two = I::integer(2).sqrt_nonnegative();
        let box_top = column_top(geometry, &root_two.upper())?;
        check_flat_gram(slab, flat_mass, &mass_per_area)?;
        let flat: Vec<Vec<_>> = flat_mass
            .iter()
            .map(|row| row.iter().map(I::exact).collect())
            .collect();
        let relative_mass_lower = relative_mass_lower(&flat, audit.mass)?;

        let (evaluation_square, derivative_square) = legendre_bounds(slab.degree, &box_top)?;
        let velocity_waves = slab.velocity_waves();
        let horizontal_square = horizontal_frequency_square(velocity_waves, slab.wavenumber())?;
        let box_to_wet = (Q::ONE + (&box_top - Q::ONE) * &evaluation_square) / &relative_mass_lower;
        // Rescale the unit-interval inverse inequality onto the enclosing
        // box. Its physical depth is H times the dimensionless top.
        let box_depth = slab.depth() * &box_top;
        let gradient_upper =
            sqrt_upper(&((horizontal_square + derivative_square / box_depth.pow(2)) * box_to_wet))?;
        let point_evaluation_upper = sqrt_upper(
            &(evaluation_square * BigInt::from(2 * velocity_waves.len())
                / (&mass_per_area * &relative_mass_lower)),
        )?;
        let bilinear_upper = &gradient_upper * &point_evaluation_upper;
        let (weights, stage_scales) = radau_weights()?;
        Ok(Self {
            slab,
            wet_mass: audit.mass,
            restoring: audit.restoring,
            duration_upper: audit.duration.upper(),
            weights,
            stage_scales,
            density: mass_per_area / slab.depth(),
            relative_mass_lower,
            box_top,
            gradient_upper,
            point_evaluation_upper,
            bilinear_upper,
            omitted_normal_gain_upper: None,
        })
    }

    pub(in crate::reciprocal_graph::wet_volume) fn ball(
        &self,
        first_replay: &[ExactState; 2],
        residual_square: &I,
    ) -> io::Result<Ball> {
        self.check_stages(first_replay)?;
        let [first, second] = first_replay
            .each_ref()
            .map(|stage| center_caps(self.slab, &stage.velocity, &self.box_top));
        let [
            [first_speed, first_gradient],
            [second_speed, second_gradient],
        ] = [first?, second?];
        let center_speed_upper = [first_speed, second_speed];
        let center_gradient_upper = [first_gradient, second_gradient];
        let center_jacobian_upper = from_fn(|stage| {
            &center_speed_upper[stage] * &self.gradient_upper + &center_gradient_upper[stage]
        });
        let center_gain = &self.duration_upper * center_jacobian_upper.iter().max().unwrap();
        let velocity_scale = self.stage_scales.iter().max().unwrap();
        // Each wet-mass stage deviation is at most R/sqrt(b_s), and the
        // derivative of the quadratic term has two bilinear terms.
        let gain_slope =
            &self.duration_upper * &self.bilinear_upper * velocity_scale * BigInt::from(2);
        let beta = sqrt_upper(&residual_square.upper())?;
        let (radius, contraction, [gain_word, defect_word]) =
            checked_radius(&beta, &center_gain, &gain_slope)?;
        Ok(Ball {
            beta,
            radius,
            contraction,
            center_speed_upper,
            center_gradient_upper,
            center_jacobian_upper,
            stage_scales: self.stage_scales.clone(),
            gain_word,
            defect_word,
        })
    }

    fn check_stages(&self, stages: &[ExactState; 2]) -> io::Result<()> {
        if stages.iter().any(|state| {
            state.velocity.len() != self.wet_mass.len()
                || state.height.len() != self.restoring.len()
        }) {
            return Err(invalid(
                "wet nonlinear state does not match the energy norm rows",
            ));
        }
        Ok(())
    }

    pub(in crate::reciprocal_graph::wet_volume) fn distance_square_upper(
        &self,
        center: &[ExactState; 2],
        candidate: &[ExactState; 2],
    ) -> io::Result<Q> {
        self.check_stages(center)?;
        self.check_stages(candidate)?;
        let difference = |center: &[Q], candidate: &[Q]| {
            center
                .iter()
                .zip(candidate)
                .map(|(center, candidate)| I::exact(&(candidate - center)))
                .collect::<Vec<I>>()
        };
        let weighted = (0..2).fold(I::default(), |sum, stage| {
            let dv = difference(&center[stage].velocity, &candidate[stage].velocity);
            let dh = difference(&center[stage].height, &candidate[stage].height);
            let square = self
                .restoring
                .iter()
                .zip(dh)
                .fold(quadratic(self.wet_mass, &dv), |sum, (c, dh)| {
                    sum.add(&c.multiply(&dh.square()))
                });
            sum.add(&I::exact(&self.weights[stage]).multiply(&square))
        });
        Ok(weighted.upper())
    }

    pub(super) fn root_power(
        &self,
        ball: &Ball,
        candidate: &CandidateError,
        surfaces: &[SurfacePower; 2],
    ) -> io::Result<[[RootPower; 2]; 2]> {
        let omitted_normal_gain_upper = self.omitted_normal_gain_upper()?;
        let displacement = sqrt_upper(&candidate.distance_square_upper)?;
        let stage_displacement = ball.stage_error_upper(&displacement);
        let stage_error = ball.stage_error_upper(&candidate.weighted_error_upper);
        let root_two = I::integer(2).sqrt_nonnegative();
        let projection = |stage: usize| {
            let surface = &surfaces[stage];
            let candidate_speed = &ball.center_speed_upper[stage]
                + &self.point_evaluation_upper * &stage_displacement[stage];
            let du = &self.point_evaluation_upper * &stage_error[stage];
            let delta_energy = &self.density * (candidate_speed + &du / BigInt::from(2)) * du;
            let delta_normal = omitted_normal_gain_upper * &stage_error[stage];
            Ok::<_, io::Error>([
                admitted_power(&surface.admitted)?,
                projected_power(&surface.original, &delta_energy, &delta_normal, &root_two)?,
            ])
        };
        Ok([projection(0)?, projection(1)?])
    }

    pub(super) fn omitted_normal_gain_upper(&self) -> io::Result<&Q> {
        self.omitted_normal_gain_upper
            .as_ref()
            .ok_or_else(|| invalid("physical normal-power bounds require a complete frozen trace"))
    }
}

impl Ball {
    pub(in crate::reciprocal_graph::wet_volume) fn stage_error_upper(
        &self,
        weighted_error_upper: &Q,
    ) -> [Q; 2] {
        self.stage_scales
            .each_ref()
            .map(|scale| scale * weighted_error_upper)
    }

    pub(in crate::reciprocal_graph::wet_volume) fn candidate_error_upper(
        &self,
        distance_square_upper: &Q,
        residual_square: &I,
    ) -> io::Result<CandidateError> {
        let relative_distance = sqrt_upper(&(distance_square_upper / self.radius.pow(2)))?;
        let distance_word = scaled_ceiling(&relative_distance)?;
        if !admit(self.gain_word, self.defect_word, distance_word) {
            return Err(invalid(
                "wet nonlinear candidate lies outside the certified ball",
            ));
        }
        let beta = sqrt_upper(&residual_square.upper())?;
        Ok(CandidateError {
            weighted_error_upper: beta / (Q::ONE - &self.contraction),
            ball_words: [self.gain_word, self.defect_word, distance_word],
            distance_square_upper: distance_square_upper.clone(),
        })
    }
}

fn has_shape<T>(rows: &[Vec<T>], n: usize, m: usize) -> bool {
    rows.len() == n && rows.iter().all(|row| row.len() == m)
}

fn sqrt_upper(square: &Q) -> io::Result<Q> {
    if square < &Q::ZERO {
        return Err(invalid("wet nonlinear square has a negative upper bound"));
    }
    Ok(I::exact(square).sqrt_nonnegative().upper())
}

fn column_top(geometry: &Geometry<'_>, root_two_upper: &Q) -> io::Result<Q> {
    let mut amplitude = Q::ZERO;
    for &wave in geometry.waves() {
        for coefficient in rational_phases(geometry.relative_height(), wave)? {
            amplitude += polynomial::absolute(coefficient);
        }
    }
    let excursion = amplitude * root_two_upper;
    if excursion >= Q::ONE || !geometry.wet_depth.is_finite() || geometry.wet_depth <= 0.0 {
        return Err(invalid(
            "wet nonlinear enclosing box needs positive graph depth",
        ));
    }
    Ok(Q::ONE + excursion)
}

fn rational_phases(spectrum: &Spectrum, wave: Wave) -> io::Result<[Q; 2]> {
    let [phase, radical] = spectrum.normalized_phases(wave);
    if radical != [Q::ZERO, Q::ZERO] {
        return Err(invalid(
            "wet nonlinear trial profile has nonrational phase amplitudes",
        ));
    }
    Ok(phase)
}

pub(in crate::reciprocal_graph::wet_volume) fn check_flat_gram(
    slab: &Slab,
    flat: &[Vec<Q>],
    mass_per_area: &Q,
) -> io::Result<()> {
    let profiles: Vec<_> = slab
        .row_waves()
        .enumerate()
        .map(|(index, wave)| (wave, slab.profile(index)))
        .collect();
    for (i, (wave, left)) in profiles.iter().enumerate() {
        if left.iter().flatten().any(|p| p.len() > slab.degree + 1) {
            return Err(invalid(
                "wet nonlinear trial exceeds its vertical polynomial degree",
            ));
        }
        for (j, (other, right)) in profiles[..=i].iter().enumerate() {
            let mut expected = Q::ZERO;
            if wave == other {
                let gram: Q = left
                    .iter()
                    .flatten()
                    .zip(right.iter().flatten())
                    .map(|(u, v)| polynomial::inner(u, v))
                    .sum();
                expected = mass_per_area * gram;
            }
            if flat[i][j] != expected || flat[j][i] != expected {
                return Err(invalid(
                    "wet nonlinear flat mass disagrees with the Cartesian Gram form",
                ));
            }
        }
    }
    Ok(())
}

fn relative_mass_lower(flat: &[Vec<I>], wet: &[Vec<I>]) -> io::Result<Q> {
    let n = flat.len();
    if !has_shape(wet, n, n)
        || wet.iter().enumerate().any(|(i, row)| {
            row[..i]
                .iter()
                .enumerate()
                .any(|(j, entry)| *entry != wet[j][i])
        })
    {
        return Err(invalid(
            "wet nonlinear mass rows do not form a matching symmetric norm",
        ));
    }
    let wet_factor =
        Ldl::factor(wet).ok_or_else(|| invalid("wet nonlinear wet mass is not positive"))?;
    let comparison_is_positive = |ratio: &Q| {
        let ratio = I::exact(ratio);
        let comparison: Vec<Vec<_>> = wet
            .iter()
            .zip(flat)
            .map(|(wet, flat)| {
                wet.iter()
                    .zip(flat)
                    .map(|(m, m_flat)| m.subtract(&ratio.multiply(m_flat)))
                    .collect()
            })
            .collect();
        Ldl::factor(&comparison).is_some()
    };
    // Close-to-flat graphs admit a tight dyadic comparison. Use positive
    // interval pivots as the deciding evidence for each candidate ratio.
    for bits in (1..=8).rev() {
        let ratio = Q::ONE - Q::new(1.into(), BigInt::from(1) << bits);
        if comparison_is_positive(&ratio) {
            return Ok(ratio);
        }
    }
    // SPD matrices also give M_flat <= tr(M_flat) I and
    // I <= tr(M_wet^-1) M_wet. The factor 2 leaves comparison slack.
    let flat_trace: Q = flat.iter().enumerate().map(|(i, row)| row[i].upper()).sum();
    let mut basis = vec![I::default(); n];
    let mut wet_inverse_trace = Q::ZERO;
    for i in 0..n {
        basis[i] = I::integer(1);
        wet_inverse_trace += wet_factor.dual_square(&basis).upper();
        basis[i] = I::default();
    }
    let ratio = (&flat_trace * &wet_inverse_trace * BigInt::from(2)).recip();
    if comparison_is_positive(&ratio) {
        Ok(ratio)
    } else {
        Err(invalid(
            "wet nonlinear mass comparison lacks positive interval pivots",
        ))
    }
}

fn tail_gain(flat: &Ldl, trace: &[Vec<I>], waves: &[Wave], relative_mass: &Q) -> io::Result<Q> {
    let sum: Q = waves
        .iter()
        .zip(trace.as_chunks::<2>().0)
        .filter(|(wave, _)| !WAVES.contains(wave))
        .flat_map(|(_, pair)| pair)
        .filter(|row| row.iter().any(|entry| !entry.is_zero()))
        .map(|row| flat.dual_square(row).upper())
        .sum();
    sqrt_upper(&(sum / relative_mass))
}

fn legendre_bounds(degree: usize, top: &Q) -> io::Result<(Q, Q)> {
    let basis = polynomial::checked_shifted_legendre(degree)
        .ok_or_else(|| invalid("wet nonlinear shifted Legendre Gram check failed"))?;
    let mut evaluation_square = Q::ZERO;
    let mut derivative_square = Q::ZERO;
    for (i, row) in basis.iter().enumerate() {
        let normalizing_square = BigInt::from(2 * i + 1);
        let derivative = polynomial::derivative(row);
        derivative_square += polynomial::inner(&derivative, &derivative) * &normalizing_square;
        evaluation_square += polynomial::sup(row, top).pow(2) * normalizing_square;
    }
    Ok((evaluation_square, derivative_square))
}

fn horizontal_frequency_square(waves: &[Wave], k0: &Q) -> io::Result<Q> {
    waves
        .iter()
        .map(|wave| wave.iter().map(|&k| BigInt::from(k).pow(2)).sum::<BigInt>())
        .max()
        .map(|wave_square| k0.pow(2) * wave_square)
        .ok_or_else(|| invalid("wet nonlinear velocity band is empty"))
}

fn center_caps(slab: &Slab, velocity: &[Q], top: &Q) -> io::Result<[Q; 2]> {
    let profiles = velocity_profiles(slab, velocity)?;
    let mut speed_square = Q::ZERO;
    let mut gradient_square = Q::ZERO;
    let root_two = I::integer(2).sqrt_nonnegative().upper();
    for profile in profiles {
        let mut component_speed = Q::ZERO;
        let mut component_gradient = [Q::ZERO, Q::ZERO, Q::ZERO];
        for &wave in slab.velocity_waves() {
            let k = wave.map(|index| slab.wavenumber() * BigInt::from(index.unsigned_abs()));
            let mut phases = [
                Vec::with_capacity(profile.len()),
                Vec::with_capacity(profile.len()),
            ];
            for coefficient in &profile {
                let [cosine, sine] = rational_phases(coefficient, wave)?;
                phases[0].push(cosine);
                phases[1].push(sine);
            }
            for polynomial in phases {
                let value = &root_two * polynomial::sup(&polynomial, top);
                component_speed += &value;
                for (gradient, k_axis) in component_gradient[..2].iter_mut().zip(&k) {
                    *gradient += &value * k_axis;
                }
                component_gradient[2] += &root_two
                    * polynomial::sup(&polynomial::derivative(&polynomial), top)
                    / slab.depth();
            }
        }
        speed_square += component_speed.pow(2);
        gradient_square += component_gradient
            .iter()
            .map(|value| value.pow(2))
            .sum::<Q>();
    }
    Ok([sqrt_upper(&speed_square)?, sqrt_upper(&gradient_square)?])
}

fn radau_weights() -> io::Result<([Q; 2], [Q; 2])> {
    let weights =
        RADAU_WEIGHT_NUMERATORS.map(|n| Q::new(n.into(), RADAU_WEIGHT_DENOMINATOR.into()));
    if weights.iter().any(|weight| weight <= &Q::ZERO) || &weights[0] + &weights[1] != Q::ONE {
        return Err(invalid("wet nonlinear Radau energy weights are invalid"));
    }
    let scales = weights
        .each_ref()
        .map(|weight| I::exact(weight).sqrt_nonnegative().lower().recip());
    Ok((weights, scales))
}

fn scaled_ceiling(value: &Q) -> io::Result<u64> {
    if value < &Q::ZERO {
        return Err(invalid("wet nonlinear Q48 admission bound is negative"));
    }
    u64::try_from((value * BigInt::from(SCALE)).ceil().to_integer())
        .map_err(|_| invalid("wet nonlinear Q48 admission bound exceeds its integer range"))
}

fn checked_radius(beta: &Q, center_gain: &Q, slope: &Q) -> io::Result<(Q, Q, [u64; 2])> {
    if beta < &Q::ZERO || center_gain < &Q::ZERO || slope < &Q::ZERO {
        return Err(invalid("wet nonlinear ball inputs must be nonnegative"));
    }
    // Leave room for the two independent Q48 upward roundings. With
    // m = 1 - center_gain - slack, solve slope*R^2 - m*R + beta <= 0.
    let margin = Q::ONE - center_gain - Q::new(2.into(), SCALE.into());
    if margin <= Q::ZERO {
        return Err(invalid(
            "wet nonlinear replay center leaves insufficient Q48 margin",
        ));
    }
    let discriminant = margin.pow(2) - slope * beta * BigInt::from(4);
    if discriminant < Q::ZERO {
        return Err(invalid(
            "wet nonlinear residual does not certify a ball with Q48 slack",
        ));
    }
    let radius = if beta == &Q::ZERO {
        if slope == &Q::ZERO {
            Q::ONE
        } else {
            &margin / (slope * BigInt::from(2))
        }
    } else {
        // The stable expression for the smaller root. Rounding the radical
        // downward keeps the chosen radius between that root and the vertex.
        let radical = I::exact(&discriminant).sqrt_nonnegative().lower();
        beta * BigInt::from(2) / (&margin + radical)
    };
    let contraction = center_gain + slope * &radius;
    if radius <= Q::ZERO || contraction >= Q::ONE || beta + &contraction * &radius > radius {
        return Err(invalid("wet nonlinear replay ball is not invariant"));
    }
    let gain_word = scaled_ceiling(&contraction)?;
    let defect_word = scaled_ceiling(&(beta / &radius))?;
    if !admit(gain_word, defect_word, 0) {
        return Err(invalid(
            "wet nonlinear replay ball failed the Q48 admission check",
        ));
    }
    Ok((radius, contraction, [gain_word, defect_word]))
}

fn admitted_power(projection: &ProjectionPower) -> io::Result<RootPower> {
    if projection.omitted_normal_mean_square.sign() != Sign::NoSign
        || projection.omitted_signed_work.sign() != Sign::NoSign
    {
        return Err(invalid(
            "wet nonlinear admitted power has a nonzero physical normal tail",
        ));
    }
    Ok(RootPower {
        defect_watts: I::default(),
        rms_cap_watts: Q::ZERO,
        perturbation_watts: Q::ZERO,
    })
}

fn projected_power(
    projection: &ProjectionPower,
    delta_energy: &Q,
    delta_normal: &Q,
    root_two: &I,
) -> io::Result<RootPower> {
    let tail = |square: &crate::moving_graph_kinematics::spectrum::ExactMean| {
        if square.sign() == Sign::Minus {
            return Err(invalid("wet nonlinear kinetic omission square is negative"));
        }
        sqrt_upper(&I::embed(square.parts(), root_two).upper())
    };
    let energy = tail(&projection.omitted_energy_mean_square)?;
    let normal = tail(&projection.omitted_normal_mean_square)?;
    let root_normal = &normal + delta_normal;
    let perturbation_watts = delta_energy * &root_normal + &energy * delta_normal;
    let rms_cap_watts = (energy + delta_energy) * root_normal;
    let work = I::embed(projection.omitted_signed_work.parts(), root_two);
    let defect_watts = I::bounds(
        &(-work.upper() - &perturbation_watts),
        &(-work.lower() + &perturbation_watts),
    );
    Ok(RootPower {
        defect_watts,
        rms_cap_watts,
        perturbation_watts,
    })
}
