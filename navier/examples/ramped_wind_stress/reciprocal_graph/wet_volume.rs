//! The B4 advance with the two volume forms integrated to the frozen graph.

use super::{
    ARMS, Clock, Matrix, Problem, TraceInterval, advance,
    assembly::{Geometry, Slab, TraceCheck, check_flat_replay, height_band},
    certificate::{ExactState, observer_bounds},
    decision::{RADAU_WEIGHT_DENOMINATOR, RADAU_WEIGHT_NUMERATORS},
    invalid,
};
use crate::{JOIN_CELL, moving_graph_kinematics::spectrum::ExactMean};
use navier::free_surface::response::{Receipt, WAVES};
use num_bigint::{BigInt, Sign};
use num_rational::BigRational as Q;
use std::io::{self, Write};

#[path = "wet_volume/convection.rs"]
mod convection;
#[path = "wet_volume/forms.rs"]
pub(super) mod forms;
#[path = "wet_volume/handoff.rs"]
mod handoff;
#[path = "wet_volume/interval.rs"]
mod interval;
#[path = "wet_volume/kinetic_power.rs"]
mod kinetic_power;
#[path = "wet_volume/kinetic_surface.rs"]
mod kinetic_surface;
#[path = "wet_volume/moving.rs"]
mod moving;
#[path = "wet_volume/moving_readout.rs"]
mod moving_readout;
#[path = "wet_volume/nonlinear_readout.rs"]
mod nonlinear_readout;
#[path = "wet_volume/readout.rs"]
mod readout;
#[path = "wet_volume/row_audit.rs"]
mod row_audit;
#[path = "wet_volume/source_readout.rs"]
mod source_readout;
#[path = "wet_volume/successor.rs"]
mod successor;
#[path = "wet_volume/sweep.rs"]
mod sweep;
#[path = "wet_volume/tail_readout.rs"]
mod tail_readout;
#[cfg(test)]
#[path = "wet_volume/tail_tests.rs"]
mod tail_tests;
#[cfg(test)]
#[path = "wet_volume/tests.rs"]
mod tests;

use interval::Interval as I;
use kinetic_power::KineticTrial;
use readout::{HeightIntervals, Measured, Physical, height_intervals};
use row_audit::{Audit, Ldl, Rows, StateRows};

const CASES: [(&str, usize, usize); 4] = [
    ("slab", 0, 0),
    ("wet_mass", 1, 0),
    ("wet_viscosity", 0, 1),
    ("wet", 1, 1),
];

pub(crate) struct WetVolumeReport([ArmReport; 2]);

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(crate) enum Detail<Next = ()> {
    Volume,
    KineticPower,
    Nonlinear,
    Following(SuccessorDetail, Next),
    RampTail([Next; 3]),
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(crate) enum SuccessorDetail {
    ChartHandoff,
    MovingStages,
    SourceFamily,
}

impl<Next> Detail<Next> {
    pub(crate) fn map_next<T>(self, mut next: impl FnMut(usize, Next) -> T) -> Detail<T> {
        match self {
            Self::Volume => Detail::Volume,
            Self::KineticPower => Detail::KineticPower,
            Self::Nonlinear => Detail::Nonlinear,
            Self::Following(detail, value) => Detail::Following(detail, next(0, value)),
            Self::RampTail([b5, b6, b7]) => {
                Detail::RampTail([next(0, b5), next(1, b6), next(2, b7)])
            }
        }
    }
}

impl WetVolumeReport {
    pub(crate) fn write(&self, writer: &mut impl Write) -> io::Result<()> {
        readout::write(writer, &self.0)?;
        kinetic_power::write(writer, &self.0)?;
        nonlinear_readout::write(writer, &self.0)?;
        handoff::write(writer, &self.0)?;
        moving_readout::write(writer, &self.0)?;
        source_readout::write(writer, &self.0)?;
        tail_readout::write(writer, &self.0)
    }
}

pub(crate) fn run(
    receipts: [&Receipt<'_>; 2],
    detail: Detail<[&Receipt<'_>; 2]>,
) -> io::Result<WetVolumeReport> {
    super::assembly::chart_checked()?;
    let [candidate, hold] = receipts;
    Ok(WetVolumeReport([
        ArmReport::measure(ARMS[0], candidate, detail.map_next(|_, cells| cells[0]))?,
        ArmReport::measure(ARMS[1], hold, detail.map_next(|_, cells| cells[1]))?,
    ]))
}

struct ArmReport {
    arm: &'static str,
    order: [usize; 2],
    stage_rows: usize,
    height_rows: usize,
    wet_depth: f64,
    cross_wave_mass_entries: usize,
    cross_wave_strain_entries: usize,
    pivot_lower: [Q; 6],
    endpoints: Vec<Measured>,
    deltas: Vec<Measured>,
    radius_upper: Vec<[Q; 2]>,
    interaction: HeightIntervals,
    kinetic: Option<KineticTrial>,
    nonlinear: Option<convection::Nonlinear>,
    handoff: Option<Box<handoff::Handoff>>,
}

struct Solution {
    height: Vec<Q>,
    velocity: Vec<I>,
    energy_radius: Q,
    wet_radius: Q,
    curl_radius: Q,
}

/// Each returned word is both the graph exponent and the divisor of a depth primitive.
fn column_primitives(max_degree: usize) -> io::Result<Vec<u32>> {
    (0..=max_degree)
        .map(|degree| {
            u32::try_from(degree)
                .ok()
                .and_then(super::wet_descriptor::column_primitive)
                .ok_or_else(|| invalid("wet column primitive degree exceeds the descriptor"))
        })
        .collect()
}

fn map_matrix<T, U>(matrix: &[Vec<T>], map: impl Fn(&T) -> U) -> Matrix<U> {
    matrix
        .iter()
        .map(|row| row.iter().map(&map).collect())
        .collect()
}

fn exact_symmetric<T: PartialEq>(matrix: &Matrix<T>, n: usize) -> bool {
    matrix.len() == n
        && matrix.iter().all(|row| row.len() == n)
        && matrix.iter().enumerate().all(|(i, row)| {
            row[..i]
                .iter()
                .enumerate()
                .all(|(j, value)| *value == matrix[j][i])
        })
}

fn expect_flat_form(direct: &Matrix<ExactMean>, slab: &Matrix<Q>) -> io::Result<()> {
    if direct.len() != slab.len()
        || direct.iter().zip(slab).any(|(direct, slab)| {
            direct.len() != slab.len()
                || direct.iter().zip(slab).any(|(exact, slab)| {
                    let [a, b] = exact.parts();
                    a != slab || *b != Q::ZERO
                })
        })
    {
        return Err(invalid(
            "zero graph does not recover the exact reference volume form",
        ));
    }
    Ok(())
}

fn cross_wave_entries(wave_rows: &[[i32; 2]], matrix: &Matrix<ExactMean>) -> usize {
    matrix
        .iter()
        .enumerate()
        .map(|(i, row)| {
            row[..i]
                .iter()
                .enumerate()
                .filter(|(j, entry)| wave_rows[i] != wave_rows[*j] && entry.sign() != Sign::NoSign)
                .count()
        })
        .sum()
}

fn scaled_difference(left: &Rows, right: &Rows, factor: i64) -> Rows {
    let factor = I::integer(factor);
    left.iter()
        .zip(right)
        .map(|(left, right)| {
            left.iter()
                .zip(right)
                .map(|(left, right)| factor.multiply(left).subtract(right))
                .collect()
        })
        .collect()
}

fn state_rows(state: &ExactState) -> StateRows {
    StateRows {
        velocity: state.velocity.iter().map(I::exact).collect(),
        height: state.height.iter().map(I::exact).collect(),
    }
}

impl ArmReport {
    fn measure(
        arm: &'static str,
        receipt: &Receipt<'_>,
        detail: Detail<&Receipt<'_>>,
    ) -> io::Result<Self> {
        Clock::check(receipt, JOIN_CELL)?;
        let order = crate::order_words(receipt.operator().order());
        if !super::assembly::allowed_order(receipt.operator().order()) {
            return Err(invalid(
                "wet volume requires the example's order 2/1 or 4/3",
            ));
        }
        let slab = Slab::enriched(receipt);
        let incoming = slab.receipt_state(receipt.source(), WAVES.len());
        let geometry = Geometry::new(&WAVES, &incoming.height, slab.depth())?;
        let original = geometry.support(slab.degree)?;
        let support = slab.support(&geometry)?;
        let waves = height_band(&WAVES, &[&original, &support])?;
        let source = slab.receipt_state(receipt.source(), waves.len());
        let (reference, flat_trace) = slab.problem(receipt, waves)?;
        check_flat_replay(receipt, &slab, &reference, &flat_trace)?;
        let trace = slab.trace(&geometry, &reference.waves, &support, TraceCheck::Cartesian)?;

        // Compare the same polynomial trial fields on the exact flat control
        // and under the original three-wave B4 graph.
        let flat = Geometry::new(&WAVES, &[0.0; 2 * WAVES.len()], slab.depth())?;
        let flat_forms = forms::assemble(&slab, &flat)?;
        expect_flat_form(&flat_forms.mass, &reference.mass)?;
        expect_flat_form(&flat_forms.viscosity, &reference.viscosity)?;
        let wet_forms = forms::assemble(&slab, &geometry)?;

        let nv = source.velocity.len();
        let nh = source.height.len();
        if !exact_symmetric(&wet_forms.mass, nv)
            || !exact_symmetric(&wet_forms.viscosity, nv)
            || !exact_symmetric(&reference.mass, nv)
            || !exact_symmetric(&reference.viscosity, nv)
        {
            return Err(invalid(
                "wet volume requires symmetric mass and strain forms",
            ));
        }
        if Q::from_float(geometry.wet_depth).is_none_or(|z| z <= slab.depth() / BigInt::from(2)) {
            return Err(invalid(
                "wet volume requires a fully wet Cartesian mid-depth plane",
            ));
        }

        let row_waves: Vec<_> = slab.row_waves().collect();
        let cross_wave_mass_entries = cross_wave_entries(&row_waves, &wet_forms.mass);
        let cross_wave_strain_entries = cross_wave_entries(&row_waves, &wet_forms.viscosity);
        let root_two = I::integer(2).sqrt_nonnegative();
        let mass_slab = map_matrix(&reference.mass, I::exact);
        let strain_slab = map_matrix(&reference.viscosity, I::exact);
        let mass_wet = map_matrix(&wet_forms.mass, |value| I::embed(value.parts(), &root_two));
        let strain_wet = map_matrix(&wet_forms.viscosity, |value| {
            I::embed(value.parts(), &root_two)
        });
        let mass = [&mass_slab, &mass_wet];
        let strain = [&strain_slab, &strain_wet];
        let factor = |form: &Rows, message| Ldl::factor(form).ok_or_else(|| invalid(message));
        let slab_m = factor(mass[0], "reference mass lacks positive interval LDL pivots")?;
        let wet_m = factor(mass[1], "wet mass lacks positive interval LDL pivots")?;
        let slab_k = factor(
            strain[0],
            "reference strain lacks positive interval LDL pivots",
        )?;
        let wet_k = factor(strain[1], "wet strain lacks positive interval LDL pivots")?;
        let mass_bound = factor(
            &scaled_difference(mass[0], mass[1], 2),
            "wet mass comparison bound failed",
        )?;
        let strain_bound = factor(
            &scaled_difference(mass[1], strain[1], readout::STRAIN_BOUND),
            "wet strain comparison bound failed",
        )?;
        let pivot_lower = [&slab_m, &wet_m, &slab_k, &wet_k, &mass_bound, &strain_bound]
            .map(Ldl::minimum_pivot_lower);
        let mass_factors = [&slab_m, &wet_m];
        let physical = Physical::new(&slab, mass[1], strain[1])?;
        let curl_dual = mass_factors.map(|mass| physical.curl_dual_upper(mass));

        // Source and stage binary words are exact dyadics for the residual.
        // TraceInterval encloses the same B in both original equations.
        let trace_bounds = map_matrix(&trace, |&TraceInterval { lower, upper }| {
            I::bounds(
                &crate::stretching::word_ratio(lower.to_bits()),
                &crate::stretching::word_ratio(upper.to_bits()),
            )
        });
        let duration = I::exact(&reference.duration);
        let restoring: Vec<_> = reference.restoring.iter().map(I::exact).collect();
        if !duration.strictly_positive() || !restoring.iter().all(I::strictly_positive) {
            return Err(invalid(
                "wet volume requires positive duration and restoring weights",
            ));
        }
        let wind = reference
            .wind
            .each_ref()
            .map(|load| load.iter().map(I::exact).collect());
        let source_rows = state_rows(&ExactState::decode(&source, nv, nh)?);
        let numerical_mass = [&reference.mass, &map_matrix(&mass_wet, I::midpoint)];
        let numerical_strain = [&reference.viscosity, &map_matrix(&strain_wet, I::midpoint)];
        let endpoint_factor = Q::new(
            RADAU_WEIGHT_DENOMINATOR.into(),
            RADAU_WEIGHT_NUMERATORS[1].into(),
        );

        let mut solutions = Vec::with_capacity(CASES.len());
        let mut radius_upper = Vec::with_capacity(CASES.len());
        let mut stage_rows = 0;
        let mut kinetic = None;
        let mut nonlinear = None;
        let mut handoff = None;
        let following = match detail {
            Detail::Following(mode, next) => Some(successor::Continuation::One(mode, next)),
            Detail::RampTail(cells) => Some(successor::Continuation::RampTail(cells)),
            _ => None,
        };
        for (_, m, k) in CASES {
            let problem = Problem {
                mass: numerical_mass[m].clone(),
                viscosity: numerical_strain[k].clone(),
                wind: reference.wind.clone(),
                waves: reference.waves.clone(),
                restoring: reference.restoring.clone(),
                duration: reference.duration.clone(),
            };
            let prepared = advance::Prepared::new(&problem, &trace)?;
            stage_rows = prepared.velocity_stage_rows();
            let [first, second] = prepared.solve(&source, &problem.wind)?;
            let stages = [
                ExactState::decode(&first, nv, nh)?,
                ExactState::decode(&second, nv, nh)?,
            ];
            let audit = Audit {
                mass: mass[m],
                mass_factor: mass_factors[m],
                viscosity: strain[k],
                trace: &trace_bounds,
                restoring: &restoring,
                duration: &duration,
                wind: &wind,
            };
            let residual =
                audit.residual_square_upper(&source_rows, &stages.each_ref().map(state_rows));
            // Weighted Radau coercivity gives endpoint error <= 2 sqrt(Q).
            let radius_square = &residual * &endpoint_factor;
            let energy_radius = I::exact(&radius_square).sqrt_nonnegative().upper();
            if !matches!(detail, Detail::Volume) && (m, k) == (1, 1) {
                let measure = |velocity: &[Q]| {
                    kinetic_surface::measure(&slab, &geometry, &problem.waves, &trace, velocity)
                };
                let original = [measure(&stages[0].velocity)?, measure(&stages[1].velocity)?];
                let convection = convection::FrozenConvection::new(
                    &slab, &geometry, &prepared, &source, &audit,
                )?;
                let replay = convection.measure(&stages, &energy_radius)?;
                let corrected = [
                    measure(&replay.corrected_stages[0].velocity)?,
                    measure(&replay.corrected_stages[1].velocity)?,
                ];
                if matches!(detail, Detail::Nonlinear) || following.is_some() {
                    let report = convection.solve_nonlinear(
                        &stages,
                        &energy_radius,
                        &replay,
                        &reference.mass,
                        &physical,
                        &curl_dual[m],
                    )?;
                    if let Some(following) = following {
                        let exact = ExactState::decode(&report.endpoint.words, nv, nh)?;
                        let sweep = sweep::measure(&slab, &geometry, &problem.waves, &exact)?;
                        let successor = successor::measure(
                            arm,
                            receipt,
                            following,
                            &problem.waves,
                            &report.endpoint,
                        )?;
                        handoff = Some(Box::new(handoff::Handoff { sweep, successor }));
                    }
                    nonlinear = Some(report);
                }
                kinetic = Some(KineticTrial::new(
                    original,
                    corrected,
                    problem.waves.len(),
                    replay,
                    &physical,
                    &curl_dual[m],
                )?);
            }
            let wet_radius = if m == 0 {
                &energy_radius * root_two.upper()
            } else {
                energy_radius.clone()
            };
            let curl_radius = &energy_radius * &curl_dual[m];
            radius_upper.push([residual, energy_radius.clone()]);
            let [_, second] = stages;
            solutions.push(Solution {
                height: second.height,
                velocity: second.velocity.iter().map(I::exact).collect(),
                energy_radius,
                wet_radius,
                curl_radius,
            });
        }

        let observe = |state: &Solution| {
            let observations = observer_bounds(
                &reference.waves,
                &reference.restoring,
                &state.height,
                &state.energy_radius.pow(2),
            );
            Ok::<_, io::Error>(Measured {
                heights: height_intervals(&observations)?,
                speed: physical.speed(&state.velocity, &state.wet_radius),
                curl: physical.curl(&state.velocity, &state.curl_radius),
                viscous_dissipation: physical
                    .viscous_dissipation(&state.velocity, &state.wet_radius),
            })
        };
        let endpoints = solutions.iter().map(observe).collect::<io::Result<_>>()?;
        let baseline = &solutions[0];
        let deltas = solutions
            .iter()
            .skip(1)
            .map(|solution| {
                observe(&Solution {
                    height: solution
                        .height
                        .iter()
                        .zip(&baseline.height)
                        .map(|(a, b)| a - b)
                        .collect(),
                    velocity: solution
                        .velocity
                        .iter()
                        .zip(&baseline.velocity)
                        .map(|(a, b)| a.subtract(b))
                        .collect(),
                    energy_radius: &solution.energy_radius + &baseline.energy_radius,
                    wet_radius: &solution.wet_radius + &baseline.wet_radius,
                    curl_radius: &solution.curl_radius + &baseline.curl_radius,
                })
            })
            .collect::<io::Result<_>>()?;
        let interaction_height: Vec<_> = (0..nh)
            .map(|i| {
                &solutions[3].height[i] - &solutions[1].height[i] - &solutions[2].height[i]
                    + &solutions[0].height[i]
            })
            .collect();
        let interaction_radius: Q = solutions
            .iter()
            .map(|solution| &solution.energy_radius)
            .sum();
        let interaction = height_intervals(&observer_bounds(
            &reference.waves,
            &reference.restoring,
            &interaction_height,
            &interaction_radius.pow(2),
        ))?;
        Ok(Self {
            arm,
            order,
            stage_rows,
            height_rows: nh,
            wet_depth: geometry.wet_depth,
            cross_wave_mass_entries,
            cross_wave_strain_entries,
            pivot_lower,
            endpoints,
            deltas,
            radius_upper,
            interaction,
            kinetic,
            nonlinear,
            handoff,
        })
    }
}
