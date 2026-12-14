//! Whole-ball variation of D F(E^-1 x) through the moving wet column.

use super::{
    super::{
        super::{ExactState, Problem, Slab, invalid, sweep::rounding::Rounded as R},
        equations::AuditedFrozenStages,
    },
    add_up,
    coordinates::{Coordinates, dyadic},
    l2_up, mul_up, nonnegative_bound, sqrt_q, sqrt_up,
};
use num_bigint::BigInt;
use num_rational::BigRational as Q;
use std::{array::from_fn, io};

type Profile = [[Vec<R>; 2]; 3];
type Jet = [Q; 4];

struct Trial {
    mode: usize,
    profile: Profile,
}

struct Profiles {
    degree: usize,
    trials: Vec<Trial>,
    frequency: Vec<[f64; 2]>,
    vertical_scale: [f64; 3],
    phase_sup: f64,
}

impl Profiles {
    fn new(slab: &Slab, phase_sup: &Q) -> io::Result<Self> {
        let waves = slab.velocity_waves();
        let trials = slab
            .row_waves()
            .enumerate()
            .map(|(row, wave)| {
                let mode = waves
                    .iter()
                    .position(|&w| w == wave)
                    .expect("native row wave");
                let mut profile: Profile = from_fn(|_| from_fn(|_| Vec::new()));
                for (target, exact) in profile
                    .iter_mut()
                    .flatten()
                    .zip(slab.profile(row).iter().flatten())
                {
                    *target = exact.iter().map(R::rational).collect::<io::Result<_>>()?;
                }
                Ok::<_, io::Error>(Trial { mode, profile })
            })
            .collect::<io::Result<_>>()?;
        let frequency = waves
            .iter()
            .map(|[x, y]| {
                let axis = |k: i32| {
                    R::rational(&(slab.wavenumber() * BigInt::from(k.abs()))).map(R::magnitude)
                };
                Ok::<_, io::Error>([axis(*x)?, axis(*y)?])
            })
            .collect::<io::Result<_>>()?;
        let inverse_depth = R::rational(&slab.depth().recip())?.magnitude();
        Ok(Self {
            degree: slab.degree,
            trials,
            frequency,
            vertical_scale: [1.0, inverse_depth, mul_up(inverse_depth, inverse_depth)],
            phase_sup: R::rational(phase_sup)?.magnitude(),
        })
    }

    fn combine(&self, amplitudes: &[R]) -> Vec<Profile> {
        let mut profiles =
            vec![from_fn(|_| from_fn(|_| vec![R::ZERO; self.degree + 1])); self.frequency.len()];
        for (trial, &amplitude) in self.trials.iter().zip(amplitudes) {
            for (polynomial, basis) in profiles[trial.mode]
                .iter_mut()
                .flatten()
                .zip(trial.profile.iter().flatten())
            {
                for (target, &coefficient) in polynomial.iter_mut().zip(basis) {
                    *target = target.add(amplitude.multiply(coefficient));
                }
            }
        }
        profiles
    }

    fn envelope(&self, profiles: &[Profile], boxes: &[R]) -> [f64; 4] {
        let mut maxima = [0.0_f64; 4];
        for &column in boxes {
            let mut value = [0.0; 3];
            let mut dz = [0.0; 3];
            let mut gradient = [[0.0; 3]; 3];
            let mut gradient_dz = [[0.0; 3]; 3];
            for (fields, k) in profiles.iter().zip(&self.frequency) {
                for (i, phases) in fields.iter().enumerate() {
                    for polynomial in phases {
                        let [u, uz, uzz] = self.evaluate(polynomial, column);
                        value[i] = add_up(value[i], u);
                        dz[i] = add_up(dz[i], uz);
                        for (axis, &k) in k.iter().enumerate() {
                            gradient[i][axis] = add_up(gradient[i][axis], mul_up(k, u));
                            gradient_dz[i][axis] = add_up(gradient_dz[i][axis], mul_up(k, uz));
                        }
                        gradient[i][2] = add_up(gradient[i][2], uz);
                        gradient_dz[i][2] = add_up(gradient_dz[i][2], uzz);
                    }
                }
            }
            let caps = [
                l2_up(value),
                l2_up(dz),
                l2_up(gradient.into_iter().flatten()),
                l2_up(gradient_dz.into_iter().flatten()),
            ];
            for (max, cap) in maxima.iter_mut().zip(caps) {
                *max = max.max(cap);
            }
        }
        maxima
    }

    fn evaluate(&self, polynomial: &[R], column: R) -> [f64; 3] {
        from_fn(|derivative| {
            let value = polynomial.iter().enumerate().skip(derivative).rev().fold(
                R::ZERO,
                |sum, (power, coefficient)| {
                    let factor: usize = (0..derivative).map(|j| power - j).product();
                    sum.multiply(column).add(coefficient.scale(factor as f64))
                },
            );
            mul_up(
                mul_up(value.magnitude(), self.vertical_scale[derivative]),
                self.phase_sup,
            )
        })
    }

    fn gains(&self, coordinates: &Coordinates, volume: &[R], shell: &[R]) -> io::Result<[Jet; 2]> {
        let mut squares = [[0.0; 4]; 2];
        // Cauchy-Schwarz over the columns of the exact inverse transpose.
        for i in 0..self.trials.len() {
            let profile = self.combine(&coordinates.velocity_inverse_column(i));
            for (sum, boxes) in squares.iter_mut().zip([volume, shell]) {
                for (square, cap) in sum.iter_mut().zip(self.envelope(&profile, boxes)) {
                    *square = add_up(*square, mul_up(cap, cap));
                }
            }
        }
        let [volume, shell] = squares.map(|envelope| exact_caps(envelope.map(sqrt_up)));
        Ok([volume?, shell?])
    }

    fn bounds(&self, coefficients: &[Q], boxes: &[R]) -> io::Result<Jet> {
        let amplitudes = coefficients
            .iter()
            .map(R::rational)
            .collect::<io::Result<Vec<_>>>()?;
        exact_caps(self.envelope(&self.combine(&amplitudes), boxes))
    }
}

fn exact_caps([u, uz, g, gz]: [f64; 4]) -> io::Result<Jet> {
    Ok([
        nonnegative_bound(u)?,
        nonnegative_bound(uz)?,
        nonnegative_bound(g)?,
        nonnegative_bound(gz)?,
    ])
}

fn subdivide(lower: &Q, upper: &Q, count: u32) -> io::Result<Vec<R>> {
    let width = (upper - lower) / BigInt::from(count);
    (0..count)
        .map(|j| {
            let start = lower + &width * BigInt::from(j);
            R::span(&start, &(&start + &width))
        })
        .collect()
}

pub(super) struct Envelope {
    pub(super) hessian: Q,
    pub(super) wet_radius: Q,
    pub(super) center_depths: [Q; 2],
    pub(super) height_sup_gains: [Q; 2],
}

struct Heights {
    pressure_grad_gain: Q,
    test_grad_gain: Q,
    sup_gain: Q,
}

impl Heights {
    fn new(slab: &Slab, problem: &Problem, coordinates: &Coordinates) -> Self {
        let mut height_square = Q::ZERO;
        let mut pressure_square = Q::ZERO;
        let mut test_square = Q::ZERO;
        for ((&[x, y], scales), restoring) in problem
            .waves
            .iter()
            .zip(coordinates.sqrt_c.as_chunks::<2>().0)
            .zip(problem.restoring.as_chunks::<2>().0)
        {
            let phase_gradient_square =
                slab.wavenumber().pow(2) * BigInt::from(2 * (x * x + y * y));
            for (&scale, c) in scales.iter().zip(restoring) {
                let scale = dyadic(scale);
                height_square += scale.recip().pow(2) * BigInt::from(2);
                pressure_square += &phase_gradient_square * (c / &scale).pow(2);
                test_square += &phase_gradient_square * scale.pow(2);
            }
        }
        Self {
            pressure_grad_gain: sqrt_q(&pressure_square),
            test_grad_gain: sqrt_q(&test_square),
            sup_gain: sqrt_q(&height_square),
        }
    }
}

fn pressure_gradient(slab: &Slab, problem: &Problem, stage: &ExactState, phase_sup: &Q) -> Q {
    let gradient: Q = problem
        .waves
        .iter()
        .zip(stage.height.as_chunks::<2>().0)
        .zip(problem.restoring.as_chunks::<2>().0)
        .map(|((&[x, y], h), c)| {
            let amplitudes = h
                .iter()
                .zip(c)
                .map(|(h, c)| c * h.clone().max(-h))
                .sum::<Q>();
            amplitudes * BigInt::from(x.abs() + y.abs())
        })
        .sum();
    gradient * slab.wavenumber() * phase_sup
}

fn center_depth(slab: &Slab, state: &ExactState, phase_sup: &Q) -> Q {
    let amplitude: Q = state.height.iter().map(|h| h.clone().max(-h)).sum();
    slab.depth() - amplitude * phase_sup
}

fn convection_hessian(slab: &Slab, problem: &Problem, wet_top: &Q, volume: &Jet) -> Q {
    // The physical column length times the density is the areal mass
    // times the dimensionless top.
    slab.mass_per_area()
        * wet_top
        * &problem.duration
        * BigInt::from(2)
        * volume[0].pow(2)
        * &volume[2]
}

impl Envelope {
    pub(super) fn build(
        slab: &Slab,
        problem: &Problem,
        stages: &[ExactState; 2],
        inverse: &[[Q; 2]; 2],
        acceleration: &[Vec<Q>; 2],
        coordinates: &Coordinates,
    ) -> io::Result<Self> {
        let phase_sup = sqrt_q(&Q::from_integer(2.into()));
        let heights = Heights::new(slab, problem, coordinates);
        let b = coordinates.sqrt_b.map(dyadic);
        let height_sup_gains = b.each_ref().map(|b| &heights.sup_gain / b);
        let center_depths = stages
            .each_ref()
            .map(|stage| center_depth(slab, stage, &phase_sup));
        let clearance = center_depths.iter().min().expect("two stages");
        if clearance <= &Q::ZERO {
            return Err(invalid("moving center lacks positive wet depth"));
        }
        // A narrow shell keeps the top evaluations local. Its padding is a
        // fraction of the smallest certified center depth.
        let padding = clearance / BigInt::from(32);
        let wet_radius = &padding / height_sup_gains.iter().max().expect("two stages");
        let wet_bottom = (clearance - &padding) / slab.depth();
        let wet_top = Q::from_integer(2.into()) - &wet_bottom;
        let volume_boxes = subdivide(&Q::ZERO, &wet_top, 128)?;
        let shell_boxes = subdivide(&wet_bottom, &wet_top, 8)?;
        let profiles = Profiles::new(slab, &phase_sup)?;
        let [volume, shell] = profiles.gains(coordinates, &volume_boxes, &shell_boxes)?;
        let density = slab.mass_per_area() / slab.depth();
        // |sym grad a : sym grad b| <= |grad a|_F |grad b|_F.
        let strain_factor = slab.viscosity_depth() * BigInt::from(2) / slab.depth();
        let dt = &problem.duration;
        let interior_hessian = convection_hessian(slab, problem, &wet_top, &volume);

        let mut square = Q::ZERO;
        for j in 0..2 {
            let b_j = &b[j];
            let hd = &height_sup_gains[j];
            let pressure_direction = &heights.pressure_grad_gain / b_j;
            let test_gradient = &heights.test_grad_gain * b_j;
            let pressure = pressure_gradient(slab, problem, &stages[j], &phase_sup)
                + &wet_radius * &pressure_direction;
            let jet = profiles.bounds(&stages[j].velocity, &shell_boxes)?;
            let [u, uz, g, gz] = from_fn(|i| &jet[i] + &wet_radius * (&shell[i] / b_j));
            let time_jet = profiles.bounds(&acceleration[j], &shell_boxes)?;
            let time_scale: Q = inverse[j]
                .iter()
                .zip(&b)
                .map(|(a, b)| a.clone().max(-a) / b)
                .sum();
            let delta_time = &shell[0] * &time_scale;
            let time = &time_jet[0] + &wet_radius * &delta_time;
            let time_z = &time_jet[1] + &wet_radius * &shell[1] * time_scale;
            let [p, pz, pg, pgz] = shell.each_ref().map(|cap| cap * b_j);
            let du = &shell[0] / b_j;
            let dg = &shell[2] / b_j;

            // For each column integrand f, the mixed second derivative adds
            // f_ab in the interior, a_h f_b + b_h f_a at the top,
            // and a_h b_h f_z at the top. The weak trace uses grad(psi)·u_h.
            let interior = &interior_hessian / b_j;
            let first = &density * &p * delta_time
                + dt * (&strain_factor * &pg * &dg
                    + &density * &p * (&dg * &u + &g * &du)
                    + &pressure_direction * &p);
            let vertical = &density * (&pz * time + &p * time_z)
                + dt * (&strain_factor * (&pgz * &g + &pg * &gz)
                    + &density * (&pz * &g * &u + &p * &gz * &u + &p * &g * &uz)
                    + pressure * &pz);
            let momentum = interior + hd * BigInt::from(2) * first + hd.pow(2) * vertical;
            let kinematic = dt * test_gradient * (hd * BigInt::from(2) * du + hd.pow(2) * uz);
            square += momentum.pow(2) + kinematic.pow(2);
        }
        Ok(Self {
            hessian: sqrt_q(&square),
            wet_radius,
            center_depths,
            height_sup_gains,
        })
    }

    pub(super) fn frozen(
        slab: &Slab,
        problem: &Problem,
        audited: &AuditedFrozenStages<'_>,
        coordinates: &Coordinates,
    ) -> io::Result<Self> {
        let phase_sup = sqrt_q(&Q::from_integer(2.into()));
        let clearance = center_depth(slab, &audited.initial, &phase_sup);
        if clearance <= Q::ZERO {
            return Err(invalid("frozen center lacks positive incoming depth"));
        }
        let heights = Heights::new(slab, problem, coordinates);
        let b = coordinates.sqrt_b.map(dyadic);
        let height_sup_gains = b.each_ref().map(|b| &heights.sup_gain / b);
        let padding = &clearance / BigInt::from(32);
        let wet_radius = &padding / height_sup_gains.iter().max().expect("two stages");
        let wet_top = Q::from_integer(2.into()) - (clearance - padding) / slab.depth();
        let boxes = subdivide(&Q::ZERO, &wet_top, 128)?;
        let [volume, _] = Profiles::new(slab, &phase_sup)?.gains(coordinates, &boxes, &[])?;
        let interior = convection_hessian(slab, problem, &wet_top, &volume);
        // Only the two convection bilinears contribute a Hessian while the
        // exact audited incoming chart is fixed at both stages.
        let square = b.iter().map(|b| (&interior / b).pow(2)).sum();
        let center_depths = audited
            .states
            .each_ref()
            .map(|stage| center_depth(slab, stage, &phase_sup));
        Ok(Self {
            hessian: sqrt_q(&square),
            wet_radius,
            center_depths,
            height_sup_gains,
        })
    }
}
