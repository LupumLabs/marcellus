use super::trajectory::{AffineWind, HeightPath};
use super::{Galerkin, Trajectory, Velocity, rows, rows_iter, rows_iter_mut};
use crate::moving_graph_kinematics::spectrum::{ExactMean, ModePhases, Spectrum};
use crate::moving_graph_kinematics::{evaluate_profile, graph_depth_powers};
use crate::moving_graph_mechanical_energy::AreaPotential;
use crate::moving_graph_stress::dot;
use navier::free_surface::response::{MODES, VerticalOrder};
use num_bigint::BigInt;
use num_rational::BigRational as Q;
use std::array::from_fn;

pub(crate) struct TimeRule {
    nodes: Vec<TimeNode>,
}

struct TimeNode {
    powers: [Q; 3],
    weights: [Q; 3],
}

impl TimeRule {
    pub(crate) fn new(degree: usize) -> Self {
        // At theta=i/n, use the cardinal polynomial prod_{j!=i}(n*theta-j)/(i-j).
        // Integrate its monomials exactly to keep the signs of all weights.
        let n = BigInt::from(degree);
        let nodes = (0..=degree)
            .map(|i| {
                let mut polynomial = vec![BigInt::from(1)];
                let mut denominator = BigInt::from(1);
                for j in (0..=degree).filter(|j| *j != i) {
                    let j = BigInt::from(j);
                    denominator *= BigInt::from(i) - &j;
                    let mut product = vec![BigInt::ZERO; polynomial.len() + 1];
                    for (k, value) in polynomial.iter().enumerate() {
                        product[k] -= value * &j;
                        product[k + 1] += value * &n;
                    }
                    polynomial = product;
                }
                let weight: Q = polynomial
                    .into_iter()
                    .enumerate()
                    .map(|(k, value)| Q::new(value, BigInt::from(k + 1) * &denominator))
                    .sum();
                let theta = Q::new(i.into(), n.clone());
                let powers = [Q::ONE, theta.clone(), theta.pow(2)];
                let weights = powers.each_ref().map(|power| power * &weight);
                TimeNode { powers, weights }
            })
            .collect();
        Self { nodes }
    }

    pub(crate) fn integral_nodes(&self) -> impl Iterator<Item = (&[Q; 3], &Q)> {
        self.nodes
            .iter()
            .map(|node| (&node.powers, &node.weights[0]))
    }
}

// The degree of the test trace is at most d*m after substitution through the
// height polynomial. Area has degree 6*m, the load is affine, and theta^j
// adds at most m more powers. Cartesian wind work has the same bound.
pub(super) fn degrees(order: VerticalOrder, m: usize) -> (usize, usize) {
    let d = (order.poloidal() + 1).max(order.transverse());
    (d, 1 + (d + 7) * m)
}

fn graph_sample(
    height: Spectrum,
    wind: &[Spectrum; 3],
    degree: usize,
    inverse_depth: &Q,
    k0: &Q,
) -> (Vec<Spectrum>, [Spectrum; 3]) {
    let slopes: [Spectrum; 2] = from_fn(|axis| height.clone().derivative(axis, k0));
    let area = AreaPotential::new(&dot(&slopes, &slopes)).area_factor();
    let depth = graph_depth_powers(&height.scaled(inverse_depth), degree);
    let load = wind.each_ref().map(|traction| area.product(traction));
    (depth, load)
}

pub(super) fn add_covector(
    target: &mut Velocity<ExactMean>,
    source: &Velocity<ExactMean>,
    weight: &Q,
) {
    for (target, value) in rows_iter_mut(target).zip(rows_iter(source)) {
        target.add_scaled(value, weight);
    }
}

#[derive(Clone)]
struct TraceTerm {
    axis: usize,
    phase: usize,
    power: usize,
    coefficient: Q,
}

pub(super) struct SurfaceProjection {
    order: VerticalOrder,
    phases: [[Spectrum; 2]; MODES],
    traces: Velocity<Vec<TraceTerm>>,
}

impl SurfaceProjection {
    pub(super) fn new(order: VerticalOrder, galerkin: &Galerkin) -> Self {
        let phases = from_fn(|mode| {
            from_fn(|phase| {
                let mut phases: ModePhases = Default::default();
                phases[mode][phase] = Q::ONE;
                Spectrum::from_phases(&phases)
            })
        });
        let traces = rows(order, |mode, transverse, row, phase| {
            let profiles = galerkin.test_profile(mode, transverse, row, phase);
            let mut terms = Vec::new();
            for (axis, component) in profiles.into_iter().enumerate() {
                for (phase, coefficients) in component.into_iter().enumerate() {
                    for (power, coefficient) in coefficients.into_iter().enumerate() {
                        if coefficient != Q::ZERO {
                            terms.push(TraceTerm {
                                axis,
                                phase,
                                power,
                                coefficient,
                            });
                        }
                    }
                }
            }
            terms
        });
        Self {
            order,
            phases,
            traces,
        }
    }

    pub(super) fn sample(&self, load: &[Spectrum; 3], depth: &[Spectrum]) -> Velocity<ExactMean> {
        // Pair each depth power with the full area-weighted load times the test
        // phase. Only the mean is selected, after the products.
        let projected: [[[_; 2]; 3]; MODES] = from_fn(|mode| {
            from_fn(|axis| {
                from_fn(|phase| {
                    let field = load[axis].product(&self.phases[mode][phase]);
                    depth
                        .iter()
                        .map(|r| r.mean_product(&field))
                        .collect::<Vec<_>>()
                })
            })
        });
        rows(self.order, |mode, transverse, row, phase| {
            let traces = &self.traces[mode];
            let block = if transverse {
                &traces.transverse
            } else {
                &traces.poloidal
            };
            let mut sum = ExactMean::default();
            for term in &block[row][phase] {
                let values = &projected[mode][term.axis][term.phase];
                // For the reference lid r=1, every power has the same pairing.
                let power = if depth.len() == 1 { 0 } else { term.power };
                sum.add_scaled(&values[power], &term.coefficient);
            }
            sum
        })
    }

    pub(super) fn zeroth_impulse(
        &self,
        height: &HeightPath,
        wind: &AffineWind,
        duration: &Q,
        h: &Q,
        k0: &Q,
    ) -> Velocity<ExactMean> {
        let m = height.degree();
        let (degree, _) = degrees(self.order, m);
        // No velocity or extra time powers are contracted into the zeroth
        // moment. The profile trace, cubic area and affine wind set the degree.
        let rule = TimeRule::new(1 + (degree + 6) * m);
        let inverse_depth = h.recip();
        let mut impulse = rows(self.order, |_, _, _, _| ExactMean::default());
        for node in &rule.nodes {
            let wind = wind.at(&node.powers[1]);
            let (depth, load) = graph_sample(
                height.spectrum_at(&node.powers),
                &wind,
                degree,
                &inverse_depth,
                k0,
            );
            let sample = self.sample(&load, &depth);
            add_covector(&mut impulse, &sample, &(duration * &node.weights[0]));
        }
        // The affine lid load has its exact time mean at the midpoint.
        let lid = self.sample(&wind.at(&Q::new(1.into(), 2.into())), &[Spectrum::one()]);
        add_covector(&mut impulse, &lid, &-duration);
        impulse
    }

    pub(super) fn measure(
        &self,
        path: &Trajectory,
        duration: &Q,
        h: &Q,
        k0: &Q,
        rule: &TimeRule,
    ) -> CellMoments {
        let m = path.velocity.len() - 1;
        let (d, _) = degrees(self.order, m);
        let mut graph: Vec<_> = (0..=m)
            .map(|_| rows(self.order, |_, _, _, _| ExactMean::default()))
            .collect();
        let one = Spectrum::one();
        let [lid_start, lid_end] = [Q::ZERO, Q::ONE]
            .map(|theta| self.sample(&path.wind.at(&theta), std::slice::from_ref(&one)));
        let lid = (0..=m)
            .map(|j| {
                let initial_weight = duration / BigInt::from((j + 1) * (j + 2));
                let final_weight = duration / BigInt::from(j + 2);
                rows(self.order, |mode, transverse, row, phase| {
                    let read = |bank: &Velocity<ExactMean>| {
                        let data = &bank[mode];
                        let block = if transverse {
                            &data.transverse
                        } else {
                            &data.poloidal
                        };
                        block[row][phase].clone()
                    };
                    let mut field = read(&lid_start).scaled(&initial_weight);
                    field.add_scaled(&read(&lid_end), &final_weight);
                    field
                })
            })
            .collect();
        let mut direct_work = [ExactMean::default(), ExactMean::default()];
        let inverse_depth = h.recip();
        for node in &rule.nodes {
            let powers = &node.powers[..=m];
            let wind = path.wind.at(&node.powers[1]);
            let (depth, graph_load) = graph_sample(
                path.height.spectrum_at(&node.powers),
                &wind,
                d,
                &inverse_depth,
                k0,
            );
            let samples = self.sample(&graph_load, &depth);
            for (j, moment) in graph.iter_mut().enumerate() {
                let weight = duration * &node.weights[j];
                add_covector(moment, &samples, &weight);
            }
            // Evaluate the actual Cartesian velocity separately from the basis
            // projections used by the covector contraction.
            let profiles = path.velocity_profiles_at(powers);
            let graph_value = profiles
                .iter()
                .zip(&graph_load)
                .map(|(u, load)| load.mean_product(&evaluate_profile(u, &depth)))
                .sum();
            let lid_value = profiles
                .iter()
                .zip(&wind)
                .map(|(u, load)| load.mean_product(&u.iter().cloned().sum()))
                .sum();
            let weight = duration * &node.weights[0];
            for (work, value) in direct_work.iter_mut().zip([graph_value, lid_value]) {
                work.add_scaled(&value, &weight);
            }
        }
        CellMoments {
            graph,
            lid,
            direct_work,
        }
    }
}

pub(super) struct CellMoments {
    pub(super) graph: Vec<Velocity<ExactMean>>,
    pub(super) lid: Vec<Velocity<ExactMean>>,
    pub(super) direct_work: [ExactMean; 2],
}

#[cfg(test)]
mod time_tests {
    use super::*;

    #[test]
    fn signed_cardinal_weights_integrate_through_maximum_augmented_degree() {
        let rule = TimeRule::new(33);
        assert!(rule.nodes.iter().any(|node| node.weights[0] < Q::ZERO));
        for degree in 0_u32..=33 {
            let moment: Q = rule
                .nodes
                .iter()
                .map(|node| &node.weights[0] * node.powers[1].pow(degree as i32))
                .sum();
            assert_eq!(moment, Q::new(1.into(), (degree + 1).into()));
        }
    }
}
