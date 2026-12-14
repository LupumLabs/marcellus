use super::{Velocity, spectrum_at, sum_phases};
use crate::moving_graph_kinematics::spectrum::{ExactMean, ModePhases, Spectrum};
use crate::moving_graph_kinematics::{
    Clearance, clearance, height_phases, horizontal_profile_phases, poloidal_profile,
};
use crate::moving_graph_mechanical_energy::area_factor_error;
use crate::moving_graph_stress::slope_square_cap;
use crate::projected_convection::exact_velocity;
use crate::projected_convection::galerkin::forced::ExactStage;
use crate::stretching::{doubled_time_weights, word_ratio};
use navier::free_surface::response::{Loads, Method, Receipt};
use num_bigint::{BigInt, Sign};
use num_rational::BigRational as Q;
use std::array::from_fn;

pub(crate) struct Trajectory {
    // Power coefficients in the committed cell's normalized time.
    pub(super) velocity: Vec<Velocity>,
    pub(crate) height: HeightPath,
    pub(super) wind: AffineWind,
    cartesian: Vec<[Vec<ModePhases>; 3]>,
}

pub(crate) struct HeightPath {
    rational: Vec<ModePhases>,
    // An absent limb denotes interpolation of the original binary64 words.
    inverse_root_two: Option<Vec<ModePhases>>,
}

pub(super) struct AffineWind([[ModePhases; 3]; 2]);

pub(super) struct SourceBounds {
    pub(super) clearance: Clearance,
    pub(super) depth: Q,
    pub(super) area_remainder: Q,
    pub(super) traction: [Q; 3],
}

fn cartesian_profiles(
    receipt: &Receipt<'_>,
    velocity: &Velocity,
    h: &Q,
    k0: &Q,
) -> [Vec<ModePhases>; 3] {
    let order = receipt.operator().order();
    let vertical = poloidal_profile(order, |mode, row, phase| {
        velocity[mode].poloidal[row][phase].clone()
    });
    let [x, y] = horizontal_profile_phases(order, &vertical, h, k0, |mode, row, phase| {
        velocity[mode].transverse[row][phase].clone()
    });
    [x, y, vertical]
}

fn wind_phases(load: &Loads) -> [ModePhases; 3] {
    from_fn(|axis| {
        load.each_ref().map(|item| {
            let phase = if axis == 2 {
                item.normal
            } else {
                item.shear[axis]
            };
            phase.map(|value| word_ratio(value.to_bits()))
        })
    })
}

pub(super) fn absolute(value: &Q) -> Q {
    if value.numer().sign() == Sign::Minus {
        -value
    } else {
        value.clone()
    }
}

fn phase_caps<'a>(coefficients: impl Iterator<Item = &'a ModePhases> + Clone) -> ModePhases {
    from_fn(|mode| {
        from_fn(|phase| {
            coefficients
                .clone()
                .map(|values| absolute(&values[mode][phase]))
                .sum()
        })
    })
}

fn phase_sum(phases: &ModePhases) -> Q {
    phases.iter().flatten().sum()
}

fn time_coefficients(method: Method, vertices: [&ModePhases; 3]) -> Vec<ModePhases> {
    doubled_time_weights(method)[..=method.stages()]
        .iter()
        .map(|row| {
            let weights = row.map(|n| Q::new(n.into(), 2.into()));
            sum_phases(&weights, |j| vertices[j])
        })
        .collect()
}

impl HeightPath {
    pub(super) fn recorded(receipt: &Receipt<'_>) -> Self {
        let heights =
            [receipt.source(), &receipt.stages()[0], receipt.endpoint()].map(height_phases);
        Self {
            rational: time_coefficients(receipt.method(), heights.each_ref()),
            inverse_root_two: None,
        }
    }

    pub(super) fn solved(
        receipt: &Receipt<'_>,
        source: &ExactStage,
        stages: &[ExactStage],
    ) -> Self {
        // Backward Euler uses the first stage for the endpoint as well.
        let vertices = [source, &stages[0], &stages[receipt.method().stages() - 1]];
        let [rational, inverse_root_two] = [
            vertices.map(|state| &state.height),
            vertices.map(|state| &state.height_inverse_root_two),
        ]
        .map(|limb| time_coefficients(receipt.method(), limb));
        Self {
            rational,
            inverse_root_two: Some(inverse_root_two),
        }
    }

    pub(crate) fn degree(&self) -> usize {
        self.rational.len() - 1
    }

    pub(super) fn rational_at(&self, powers: &[Q; 3]) -> ModePhases {
        sum_phases(&powers[..self.rational.len()], |j| &self.rational[j])
    }

    pub(crate) fn spectrum_at(&self, powers: &[Q; 3]) -> Spectrum {
        let rational = self.rational_at(powers);
        match &self.inverse_root_two {
            Some(limb) => {
                let radical = sum_phases(&powers[..limb.len()], |j| &limb[j]);
                Spectrum::from_split_phases(&rational, &radical)
            }
            None => Spectrum::from_phases(&rational),
        }
    }

    pub(crate) fn wet_depth_lower(&self, depth: &Q) -> ExactMean {
        // Every normalized time power is at most one and both Fourier phases
        // have magnitude at most sqrt(2). That factor cancels in the second limb.
        let cap = |limb: &[ModePhases]| limb.iter().flatten().flatten().map(absolute).sum::<Q>();
        let rational = cap(&self.rational);
        let inverse_root_two = self.inverse_root_two.as_deref().map_or(Q::ZERO, cap);
        ExactMean::from_parts([depth - inverse_root_two, -rational])
    }
}

impl AffineWind {
    pub(super) fn new(receipt: &Receipt<'_>) -> Self {
        let [start, end] = [receipt.start_load(), receipt.end_load()].map(wind_phases);
        let delta =
            from_fn(|axis| sum_phases(&[-Q::ONE, Q::ONE], |term| [&start[axis], &end[axis]][term]));
        Self([start, delta])
    }

    pub(super) fn at(&self, theta: &Q) -> [Spectrum; 3] {
        let weights = [Q::ONE, theta.clone()];
        from_fn(|axis| spectrum_at(&weights, |term| &self.0[term][axis]))
    }
}

impl Trajectory {
    pub(crate) fn new(receipt: &Receipt<'_>, h: &Q, k0: &Q) -> Self {
        let order = receipt.operator().order();
        let vertices = [receipt.source(), &receipt.stages()[0], receipt.endpoint()];
        let base_velocity = vertices.map(|values| exact_velocity(values, order));
        let degree = receipt.method().stages();
        let mut velocity = Vec::with_capacity(degree + 1);
        for row in &doubled_time_weights(receipt.method())[..=degree] {
            let weights = row.map(|n| Q::new(n.into(), 2.into()));
            velocity.push(from_fn(|mode| {
                let mut value = base_velocity[0][mode].clone();
                for coefficient in value
                    .poloidal
                    .iter_mut()
                    .chain(&mut value.transverse)
                    .flatten()
                {
                    *coefficient *= &weights[0];
                }
                for (other, weight) in base_velocity[1..].iter().zip(&weights[1..]) {
                    value.add_scaled(&other[mode], weight);
                }
                value
            }));
        }
        let cartesian = velocity
            .iter()
            .map(|u| cartesian_profiles(receipt, u, h, k0))
            .collect();
        Self {
            velocity,
            height: HeightPath::recorded(receipt),
            wind: AffineWind::new(receipt),
            cartesian,
        }
    }

    pub(crate) fn velocity_profiles_at(&self, weights: &[Q]) -> [Vec<Spectrum>; 3] {
        from_fn(|axis| {
            (0..self.cartesian[0][axis].len())
                .map(|power| spectrum_at(weights, |term| &self.cartesian[term][axis][power]))
                .collect()
        })
    }

    pub(super) fn source_bounds(&self, h: &Q, k0: &Q) -> SourceBounds {
        // The coefficient L1 norm bounds each power polynomial on [0, 1].
        let height_caps = phase_caps(self.height.rational.iter());
        let slope_square = slope_square_cap(&height_caps, k0);
        SourceBounds {
            clearance: clearance(h, &height_caps),
            // This bounds |1 + eta / h| even for the polynomial extension.
            depth: Q::ONE + phase_sum(&height_caps) * BigInt::from(2) / h,
            area_remainder: area_factor_error(&slope_square),
            traction: from_fn(|axis| {
                phase_sum(&phase_caps(self.wind.0.iter().map(|term| &term[axis])))
            }),
        }
    }

    pub(super) fn area_work_error(&self, bounds: &SourceBounds, duration: &Q) -> Q {
        let power_cap: Q = (0..3)
            .map(|axis| {
                let velocity: Q =
                    (0..self.cartesian[0][axis].len())
                        .rev()
                        .fold(Q::ZERO, |value, power| {
                            value * &bounds.depth
                                + phase_sum(&phase_caps(
                                    self.cartesian.iter().map(|term| &term[axis][power]),
                                ))
                        });
                &bounds.traction[axis] * velocity
            })
            .sum::<Q>()
            * BigInt::from(2);
        duration * &bounds.area_remainder * power_cap
    }
}
