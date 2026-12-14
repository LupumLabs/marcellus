//! Cartesian momentum convection on a frozen water column.

use super::{
    super::{
        Problem, State,
        advance::Prepared,
        assembly::{Geometry, Slab},
        decision::{RADAU_WEIGHT_DENOMINATOR, RADAU_WEIGHT_NUMERATORS},
    },
    Audit, ExactState, HeightIntervals, I, StateRows, column_primitives,
    forms::coefficient_cap,
    height_intervals,
    kinetic_surface::velocity_profiles,
    observer_bounds, state_rows,
};
use crate::moving_graph_kinematics::{
    graph_depth_powers,
    spectrum::{ExactMean, Spectrum},
};
use num_bigint::BigInt;
use num_rational::BigRational as Q;
use std::{array::from_fn, borrow::Cow, io};

#[path = "convection/bounds.rs"]
pub(super) mod bounds;
#[path = "convection/nonlinear.rs"]
mod nonlinear;

pub(super) use nonlinear::{CertifiedEndpoint, Nonlinear};

#[cfg(test)]
#[path = "convection/nonlinear_tests.rs"]
mod nonlinear_tests;
#[cfg(test)]
#[path = "convection/tests.rs"]
mod tests;

type Profile = Vec<Spectrum>;
type Cartesian = [Profile; 3];

struct Trial {
    mode: usize,
    profile: [[Vec<Q>; 2]; 3],
}

pub(super) struct WeakRows<'a> {
    slab: &'a Slab,
    trials: Vec<Trial>,
    phases: Vec<[Spectrum; 2]>,
    primitives: Cow<'a, [Spectrum]>,
}

impl<'a> WeakRows<'a> {
    fn new(slab: &'a Slab, geometry: &Geometry<'_>) -> io::Result<Self> {
        // Test and advection polynomials have total degree at most 3d.
        // Index p stores (1 + eta/H)^(p+1)/(p+1), with the factor rho H applied to each row.
        let powers = column_primitives(3 * slab.degree)?;
        let last_power = *powers.last().expect("constant moment") as usize;
        let primitives = graph_depth_powers(geometry.relative_height(), last_power)
            .into_iter()
            .enumerate()
            .skip(1)
            .zip(powers)
            .map(|((power, spectrum), divisor)| {
                debug_assert_eq!(power, divisor as usize);
                spectrum.scaled(&Q::new(1.into(), divisor.into()))
            })
            .collect();
        Ok(Self::from_primitives(slab, primitives))
    }

    pub(super) fn from_primitives(slab: &'a Slab, primitives: Vec<Spectrum>) -> Self {
        Self::build(slab, Cow::Owned(primitives))
    }

    pub(super) fn borrowing_primitives(slab: &'a Slab, primitives: &'a [Spectrum]) -> Self {
        Self::build(slab, Cow::Borrowed(primitives))
    }

    fn build(slab: &'a Slab, primitives: Cow<'a, [Spectrum]>) -> Self {
        let waves = slab.velocity_waves();
        let trials = slab
            .row_waves()
            .enumerate()
            .map(|(row, wave)| Trial {
                mode: waves
                    .iter()
                    .position(|&k| k == wave)
                    .expect("slab row wave"),
                profile: slab.profile(row),
            })
            .collect();
        let phases = waves
            .iter()
            .map(|wave| {
                [[Q::ONE, Q::ZERO], [Q::ZERO, Q::ONE]]
                    .map(|phase| Spectrum::from_wave_phases(&[*wave], &[phase]))
            })
            .collect();
        Self {
            slab,
            trials,
            phases,
            primitives,
        }
    }

    fn assemble(&self, velocity: &Cartesian) -> Vec<ExactMean> {
        let advection = advective_acceleration(velocity, self.slab.depth(), self.slab.wavenumber());
        self.project(&advection)
    }

    fn project(&self, advection: &Cartesian) -> Vec<ExactMean> {
        // Reuse each component's depth moments for all native trial shapes at this wave.
        let moments: Vec<_> = self
            .phases
            .iter()
            .map(|phases| {
                advection.each_ref().map(|acceleration| {
                    phases
                        .each_ref()
                        .map(|phase| self.moments(acceleration, phase))
                })
            })
            .collect();
        let mass_per_area = self.slab.mass_per_area();
        self.trials
            .iter()
            .map(|trial| {
                let mut row = ExactMean::default();
                for (component, projected) in trial.profile.iter().zip(&moments[trial.mode]) {
                    for (polynomial, moments) in component.iter().zip(projected) {
                        for (coefficient, moment) in polynomial.iter().zip(moments) {
                            if *coefficient != Q::ZERO {
                                row.add_scaled(moment, coefficient);
                            }
                        }
                    }
                }
                row.scaled(&mass_per_area)
            })
            .collect()
    }

    pub(super) fn enclosed_loads(
        &self,
        stages: &[ExactState; 2],
        primitive_tail: &Q,
    ) -> io::Result<[Vec<I>; 2]> {
        Ok([
            self.enclosed_load(&stages[0], primitive_tail)?,
            self.enclosed_load(&stages[1], primitive_tail)?,
        ])
    }

    pub(super) fn enclosed_load(
        &self,
        stage: &ExactState,
        primitive_tail: &Q,
    ) -> io::Result<Vec<I>> {
        let velocity = velocity_profiles(self.slab, &stage.velocity)?;
        let advection =
            advective_acceleration(&velocity, self.slab.depth(), self.slab.wavenumber());
        Ok(self.enclosed_projection(&advection, primitive_tail))
    }

    pub(super) fn enclosed_projection(&self, advection: &Cartesian, primitive_tail: &Q) -> Vec<I> {
        let root_two = I::integer(2).sqrt_nonnegative();
        let centers = self.project(advection);
        // Bound the tested advection polynomial coefficient by coefficient.
        // The normalized test phase has supremum sqrt(2).
        let advection_caps: [Q; 3] = advection
            .each_ref()
            .map(|profile| profile.iter().map(Spectrum::sup_upper).sum());
        let scale = self.slab.mass_per_area() * root_two.upper() * primitive_tail;
        self.trials
            .iter()
            .zip(centers)
            .map(|(trial, center)| {
                let cap: Q = trial
                    .profile
                    .iter()
                    .zip(&advection_caps)
                    .map(|(component, advection)| coefficient_cap(component) * advection)
                    .sum();
                let radius = &scale * cap;
                I::embed(center.parts(), &root_two).add(&I::bounds(&-&radius, &radius))
            })
            .collect()
    }

    fn moments(&self, advection: &[Spectrum], phase: &Spectrum) -> Vec<ExactMean> {
        let mut moments = vec![ExactMean::default(); self.slab.degree + 1];
        for (power, coefficient) in nonzero(advection) {
            let weighted = phase.product(coefficient);
            // Only opposite signed waves contribute to the projected-area mean.
            for (moment, primitive) in moments.iter_mut().zip(&self.primitives[power..]) {
                moment.add_scaled(&weighted.mean_product(primitive), &Q::ONE);
            }
        }
        moments
    }

    fn stage_loads(&self, stages: &[ExactState; 2], root_two: &I) -> io::Result<StageLoads> {
        let rows = |state: &ExactState| {
            velocity_profiles(self.slab, &state.velocity).map(|velocity| self.assemble(&velocity))
        };
        let rows = [rows(&stages[0])?, rows(&stages[1])?];
        Ok(StageLoads {
            power: from_fn(|j| power(&stages[j].velocity, &rows[j])),
            bounds: rows.map(|rows| {
                rows.iter()
                    .map(|row| I::embed(row.parts(), root_two))
                    .collect()
            }),
        })
    }
}

fn nonzero(profile: &[Spectrum]) -> impl Iterator<Item = (usize, &Spectrum)> {
    profile
        .iter()
        .enumerate()
        .filter(|(_, c)| c.first_wave().is_some())
}

pub(super) fn derivative(profile: &[Spectrum], axis: usize, depth: &Q, k0: &Q) -> Profile {
    if axis == 2 {
        let inverse_depth = depth.recip();
        profile
            .iter()
            .enumerate()
            .skip(1)
            .map(|(power, coefficient)| {
                coefficient
                    .clone()
                    .scaled(&(&inverse_depth * BigInt::from(power)))
            })
            .collect()
    } else {
        profile
            .iter()
            .map(|coefficient| coefficient.clone().derivative(axis, k0))
            .collect()
    }
}

fn advective_acceleration(velocity: &Cartesian, depth: &Q, k0: &Q) -> Cartesian {
    advect(velocity, velocity, depth, k0)
}

pub(super) fn advect(advector: &Cartesian, field: &Cartesian, depth: &Q, k0: &Q) -> Cartesian {
    let degree = |v: &Cartesian| v.iter().map(Vec::len).max().expect("Cartesian field") - 1;
    field.each_ref().map(|component| {
        let mut result = vec![Spectrum::default(); degree(advector) + degree(field) + 1];
        for (axis, advecting) in advector.iter().enumerate() {
            // Horizontal derivatives hold z fixed. The vertical derivative is H^-1 d/dr.
            let gradient = derivative(component, axis, depth, k0);
            for (i, u) in nonzero(advecting) {
                for (j, gradient) in nonzero(&gradient) {
                    result[i + j].add(u.product(gradient));
                }
            }
        }
        result
    })
}

fn power(velocity: &[Q], rows: &[ExactMean]) -> ExactMean {
    debug_assert_eq!(velocity.len(), rows.len());
    let mut sum = ExactMean::default();
    for (coefficient, row) in velocity.iter().zip(rows) {
        sum.add_scaled(row, coefficient);
    }
    sum
}

struct StageLoads {
    power: [ExactMean; 2],
    bounds: [Vec<I>; 2],
}

pub(super) fn solve_with_convection(
    prepared: &Prepared<'_>,
    source: &State,
    loads: &[Vec<I>; 2],
) -> io::Result<[ExactState; 2]> {
    let problem = prepared.problem;
    let (nv, nh) = (problem.mass.len(), problem.restoring.len());
    let [first, second] = solve_with_convection_words(prepared, source, loads)?;
    Ok([
        ExactState::decode(&first, nv, nh)?,
        ExactState::decode(&second, nv, nh)?,
    ])
}

pub(super) fn solve_with_convection_words(
    prepared: &Prepared<'_>,
    source: &State,
    loads: &[Vec<I>; 2],
) -> io::Result<[State; 2]> {
    let problem = prepared.problem;
    let numerical_wind = from_fn(|stage| {
        problem.wind[stage]
            .iter()
            .zip(&loads[stage])
            .map(|(wind, load)| wind - load.midpoint())
            .collect()
    });
    Ok(prepared.solve(source, &numerical_wind)?)
}

pub(super) fn convection_residual_square(
    audit: &Audit<'_>,
    source: &StateRows,
    stages: &[StateRows; 2],
    loads: &[Vec<I>; 2],
) -> I {
    // Audit the original rows with the outward bounds on the algebraic loads.
    let wind = from_fn(|stage| {
        audit.wind[stage]
            .iter()
            .zip(&loads[stage])
            .map(|(wind, load)| wind.subtract(load))
            .collect()
    });
    Audit {
        wind: &wind,
        ..*audit
    }
    .residual_square(source, stages)
}

fn paired_heights(
    problem: &Problem,
    end: &ExactState,
    comparison: &ExactState,
    paired_radius: &Q,
) -> io::Result<HeightIntervals> {
    let height_change: Vec<_> = end
        .height
        .iter()
        .zip(&comparison.height)
        .map(|(new, old)| new - old)
        .collect();
    height_intervals(&observer_bounds(
        &problem.waves,
        &problem.restoring,
        &height_change,
        &paired_radius.pow(2),
    ))
}

fn velocity_change(end: &ExactState, comparison: &ExactState) -> Vec<I> {
    end.velocity
        .iter()
        .zip(&comparison.velocity)
        .map(|(new, old)| I::exact(&(new - old)))
        .collect()
}

pub(super) struct Replay {
    pub(super) original_power: [ExactMean; 2],
    pub(super) corrected_power: [ExactMean; 2],
    pub(super) forced_acceleration_rms: [I; 2],
    pub(super) corrected_acceleration_rms: [I; 2],
    pub(super) corrected_stages: [ExactState; 2],
    corrected_loads: [Vec<I>; 2],
    pub(super) paired_heights: HeightIntervals,
    pub(super) endpoint_velocity_change: Vec<I>,
    pub(super) paired_energy_radius: Q,
    pub(super) linear_residual_square_upper: Q,
    pub(super) endpoint_energy_radius_upper: Q,
    pub(super) nonlinear_residual_square: I,
}

pub(super) struct FrozenConvection<'a> {
    weak: WeakRows<'a>,
    geometry: &'a Geometry<'a>,
    prepared: &'a Prepared<'a>,
    source: &'a State,
    audit: &'a Audit<'a>,
    source_rows: StateRows,
    root_two: I,
}

impl<'a> FrozenConvection<'a> {
    pub(super) fn new(
        slab: &'a Slab,
        geometry: &'a Geometry<'a>,
        prepared: &'a Prepared<'a>,
        source: &'a State,
        audit: &'a Audit<'a>,
    ) -> io::Result<Self> {
        let problem = prepared.problem;
        let nv = problem.mass.len();
        let nh = problem.restoring.len();
        Ok(Self {
            weak: WeakRows::new(slab, geometry)?,
            geometry,
            prepared,
            source,
            audit,
            source_rows: state_rows(&ExactState::decode(source, nv, nh)?),
            root_two: I::integer(2).sqrt_nonnegative(),
        })
    }

    pub(super) fn measure(
        &self,
        stages: &[ExactState; 2],
        baseline_energy_radius: &Q,
    ) -> io::Result<Replay> {
        let original = self.weak.stage_loads(stages, &self.root_two)?;
        let corrected = solve_with_convection(self.prepared, self.source, &original.bounds)?;
        let corrected_rows = corrected.each_ref().map(state_rows);
        let corrected_residual = |loads: &StageLoads| {
            convection_residual_square(
                self.audit,
                &self.source_rows,
                &corrected_rows,
                &loads.bounds,
            )
        };
        // The linear certificate uses the algebraic prescribed loads, including their outward bounds.
        let linear_residual_square_upper = corrected_residual(&original).upper();
        let endpoint_factor = Q::new(
            RADAU_WEIGHT_DENOMINATOR.into(),
            RADAU_WEIGHT_NUMERATORS[1].into(),
        );
        let endpoint_energy_radius_upper =
            I::exact(&(&linear_residual_square_upper * endpoint_factor))
                .sqrt_nonnegative()
                .upper();
        let paired_energy_radius = baseline_energy_radius + &endpoint_energy_radius_upper;
        let paired_heights = paired_heights(
            self.prepared.problem,
            &corrected[1],
            &stages[1],
            &paired_energy_radius,
        )?;
        let endpoint_velocity_change = velocity_change(&corrected[1], &stages[1]);
        let mass_per_area = I::exact(&self.weak.slab.mass_per_area());
        let acceleration_rms = |load: &[I]| {
            self.audit
                .mass_factor
                .dual_square(load)
                .divide_positive(&mass_per_area)
                .sqrt_nonnegative()
        };
        let forced_acceleration_rms = original
            .bounds
            .each_ref()
            .map(|load| acceleration_rms(load));
        // Evaluating G on the corrected velocity gives the nonlinear row residual of those words.
        let updated = self.weak.stage_loads(&corrected, &self.root_two)?;
        let nonlinear_residual_square = corrected_residual(&updated);
        let corrected_acceleration_rms =
            updated.bounds.each_ref().map(|load| acceleration_rms(load));
        Ok(Replay {
            original_power: original.power,
            corrected_power: updated.power,
            forced_acceleration_rms,
            corrected_acceleration_rms,
            corrected_stages: corrected,
            corrected_loads: updated.bounds,
            paired_heights,
            endpoint_velocity_change,
            paired_energy_radius,
            linear_residual_square_upper,
            endpoint_energy_radius_upper,
            nonlinear_residual_square,
        })
    }
}
