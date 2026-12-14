//! Exact time stages in the active reference-slab velocity and height basis.

use super::super::SplitVelocity;
use super::{Block, Galerkin, ModeVelocity, Wave, eliminate, word_ratio};
use crate::stretching::doubled_time_weights;
use navier::free_surface::response::{
    Coefficients, Loads, MODES, Method, Receipt, Traction, VerticalOrder,
};
use num_bigint::BigInt;
use num_rational::BigRational as Q;
use std::{array::from_fn, io};

#[path = "height_step.rs"]
pub(crate) mod height_step;

type Matrix = Vec<Vec<Q>>;
// Two phases of the rational part followed by two phases of the 1/√2 part.
type Parts = [Q; 4];
type Heights = [[Q; 2]; MODES];

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct ExactStage {
    pub(crate) velocity: SplitVelocity,
    // As with the velocity, height is the rational limb plus the other limb divided by sqrt(2).
    pub(crate) height: Heights,
    pub(crate) height_inverse_root_two: Heights,
}

impl ExactStage {
    pub(crate) fn from_words(values: &Coefficients, order: VerticalOrder) -> Self {
        Self::with_recorded_height(SplitVelocity::from_words(values, order), values)
    }

    fn with_recorded_height(velocity: SplitVelocity, values: &Coefficients) -> Self {
        Self {
            velocity,
            height: values
                .each_ref()
                .map(|mode| mode.height.map(|x| word_ratio(x.to_bits()))),
            height_inverse_root_two: Heights::default(),
        }
    }

    pub(crate) fn add_scaled(&mut self, other: &Self, scale: &Q) {
        self.velocity.add_scaled(&other.velocity, scale);
        for (target, source) in [
            (&mut self.height, &other.height),
            (
                &mut self.height_inverse_root_two,
                &other.height_inverse_root_two,
            ),
        ] {
            for (target, source) in target.iter_mut().flatten().zip(source.iter().flatten()) {
                *target += source * scale;
            }
        }
    }

    pub(crate) fn difference(&self, other: &Self) -> Self {
        let mut delta = self.clone();
        delta.add_scaled(other, &-Q::ONE);
        delta
    }
}

pub(crate) struct WeakForm {
    pub(crate) mass: Matrix,
    pub(crate) spatial: Matrix,
}

fn nodes(method: Method) -> Vec<Q> {
    match method {
        Method::BackwardEuler => vec![Q::ONE],
        Method::RadauIIA => vec![Q::new(1.into(), 3.into()), Q::ONE],
    }
}

fn solve_block(
    form: &WeakForm,
    source: &[Parts],
    loads: Option<&[Block]>,
    method: Method,
    duration: &Q,
    nodes: &[Q],
) -> io::Result<Vec<Vec<Parts>>> {
    let temporal = method.descriptor();
    let n = source.len();
    let size = n * temporal.stages;
    let divisor = duration * BigInt::from(temporal.scale);
    let mut matrix = vec![vec![Q::ZERO; size]; size];
    let mut rhs = vec![[Q::ZERO, Q::ZERO, Q::ZERO, Q::ZERO]; size];
    for stage in 0..temporal.stages {
        for other in 0..temporal.stages {
            let rate = Q::from_integer(temporal.matrix[stage][other].into()) / &divisor;
            for (i, row) in form.mass.iter().enumerate() {
                for (j, entry) in row.iter().enumerate() {
                    matrix[stage * n + i][other * n + j] = entry * &rate;
                }
            }
        }
        let source_rate = Q::from_integer(temporal.source[stage].into()) / &divisor;
        for (i, (spatial, mass)) in form.spatial.iter().zip(&form.mass).enumerate() {
            let row = stage * n + i;
            for (j, entry) in spatial.iter().enumerate() {
                matrix[row][stage * n + j] += entry;
            }
            for (part, target) in rhs[row].iter_mut().enumerate() {
                let initial: Q = mass.iter().zip(source).map(|(a, x)| a * &x[part]).sum();
                *target = &source_rate * initial;
            }
            if let Some(loads) = loads {
                rhs[row][0] += &loads[stage][i][0];
                rhs[row][1] += &loads[stage][i][1];
            }
        }
    }
    let values = eliminate(&matrix, &rhs)?;
    let stages: Vec<_> = values.chunks_exact(n).map(<[Parts]>::to_vec).collect();
    check_stages(form, source, loads, method, duration, nodes, &stages)?;
    Ok(stages)
}

fn check_stages(
    form: &WeakForm,
    source: &[Parts],
    loads: Option<&[Block]>,
    method: Method,
    duration: &Q,
    nodes: &[Q],
    stages: &[Vec<Parts>],
) -> io::Result<()> {
    // Recover physical derivatives from the source and stage interpolation
    // polynomial, independently of the assembled stage matrix and its RHS.
    let [_, linear, quadratic] = doubled_time_weights(method);
    let divisor = duration * BigInt::from(2);
    for (stage, node) in nodes.iter().enumerate() {
        let weights: [Q; 3] = from_fn(|vertex| {
            (node * BigInt::from(2 * quadratic[vertex]) + BigInt::from(linear[vertex])) / &divisor
        });
        let rates: Vec<Parts> = source
            .iter()
            .enumerate()
            .map(|(j, initial)| {
                from_fn(|part| {
                    &weights[0] * &initial[part]
                        + stages
                            .iter()
                            .zip(&weights[1..])
                            .map(|(values, weight)| weight * &values[j][part])
                            .sum::<Q>()
                })
            })
            .collect();
        for (i, (mass, spatial)) in form.mass.iter().zip(&form.spatial).enumerate() {
            for part in 0..4 {
                let momentum: Q = mass.iter().zip(&rates).map(|(m, d)| m * &d[part]).sum();
                let spatial: Q = spatial
                    .iter()
                    .zip(&stages[stage])
                    .map(|(a, u)| a * &u[part])
                    .sum();
                let external = loads.and_then(|load| load[stage][i].get(part));
                if &(momentum + spatial) != external.unwrap_or(&Q::ZERO) {
                    return Err(io::Error::other(format!(
                        "exact weak residual at stage {stage}, row {i}, phase {}, part {}",
                        part % 2,
                        part / 2,
                    )));
                }
            }
        }
    }
    Ok(())
}

fn top(shape: &super::Polynomial) -> Q {
    shape.0.iter().sum()
}

struct SurfaceBasis {
    poloidal: Vec<Q>,
    poloidal_derivative: Vec<Q>,
    transverse: Vec<Q>,
}

impl SurfaceBasis {
    fn new(galerkin: &Galerkin) -> Self {
        Self {
            poloidal: galerkin.poloidal.iter().map(top).collect(),
            poloidal_derivative: galerkin.poloidal_derivative.iter().map(top).collect(),
            transverse: galerkin.transverse.iter().map(top).collect(),
        }
    }

    fn load(&self, wave: &Wave, endpoints: [Traction; 2], node: &Q) -> [Block; 2] {
        let interpolate = |first: f64, last: f64| {
            let first = word_ratio(first.to_bits());
            let last = word_ratio(last.to_bits());
            &first + (last - &first) * node
        };
        let [first, last] = endpoints;
        let normal: [Q; 2] = from_fn(|phase| interpolate(first.normal[phase], last.normal[phase]));
        let shear: [[Q; 2]; 2] = from_fn(|axis| {
            from_fn(|phase| interpolate(first.shear[axis][phase], last.shear[axis][phase]))
        });
        let along = |weights: &[Q; 2], phase| -> Q {
            weights
                .iter()
                .zip(&shear)
                .map(|(weight, phases)| weight * &phases[phase])
                .sum()
        };
        let rotated = [-along(&wave.longitudinal, 1), along(&wave.longitudinal, 0)];
        let poloidal = self
            .poloidal
            .iter()
            .zip(&self.poloidal_derivative)
            .map(|(trace, slope)| from_fn(|phase| trace * &normal[phase] + slope * &rotated[phase]))
            .chain([[Q::ZERO, Q::ZERO]]) // the kinematic row has no applied load
            .collect();
        let across: [Q; 2] = from_fn(|phase| along(&wave.perpendicular, phase));
        let transverse = self
            .transverse
            .iter()
            .map(|trace| from_fn(|phase| trace * &across[phase]))
            .collect();
        [poloidal, transverse]
    }
}

fn weak_forms(
    galerkin: &Galerkin,
    wave: &Wave,
    top: &SurfaceBasis,
    parameters: [u64; 6],
) -> ([WeakForm; 2], Q) {
    let [h, rho, mu, g, gamma, _] = parameters.map(word_ratio);
    let relative_depth = &wave.square * &h * &h;
    let mass_scale = &rho * &h;
    let viscous_scale = mu / h;
    let restoring = rho * g + gamma * &wave.square;
    let [mut mass_p, mut mass_t] = galerkin.mass(wave);
    for entry in mass_p.iter_mut().chain(&mut mass_t).flatten() {
        *entry *= &mass_scale;
    }

    let bending: Vec<_> = galerkin
        .poloidal
        .iter()
        .zip(&galerkin.poloidal_derivative)
        .map(|(beta, slope)| {
            let mut shape = slope.derivative();
            shape.add_scaled(beta, &relative_depth);
            shape
        })
        .collect();
    let mut spatial_p: Matrix = galerkin
        .poloidal_derivative
        .iter()
        .zip(&bending)
        .zip(&top.poloidal)
        .map(|((di, bi), ti)| {
            galerkin
                .poloidal_derivative
                .iter()
                .zip(&bending)
                .map(|(dj, bj)| {
                    &viscous_scale
                        * (di.product_moment(dj) * BigInt::from(4)
                            + bi.product_moment(bj) / &relative_depth)
                })
                .chain([ti * &restoring])
                .collect()
        })
        .collect();
    let n = mass_p.len();
    for row in &mut mass_p {
        row.push(Q::ZERO);
    }
    let mut height_mass = vec![Q::ZERO; n];
    height_mass.push(Q::ONE);
    mass_p.push(height_mass);
    spatial_p.push(
        top.poloidal
            .iter()
            .map(|trace| -trace)
            .chain([Q::ZERO])
            .collect(),
    );

    let transverse_slope: Vec<_> = galerkin
        .transverse
        .iter()
        .map(super::Polynomial::derivative)
        .collect();
    let transverse_scale = &viscous_scale * &wave.square;
    let spatial_t = galerkin
        .transverse
        .iter()
        .zip(&transverse_slope)
        .map(|(a, da)| {
            galerkin
                .transverse
                .iter()
                .zip(&transverse_slope)
                .map(|(b, db)| {
                    &transverse_scale
                        * (da.product_moment(db) + &relative_depth * a.product_moment(b))
                })
                .collect()
        })
        .collect();
    (
        [
            WeakForm {
                mass: mass_p,
                spatial: spatial_p,
            },
            WeakForm {
                mass: mass_t,
                spatial: spatial_t,
            },
        ],
        restoring,
    )
}

pub(crate) struct ModalCellRows {
    pub(crate) forms: [WeakForm; 2],
    pub(crate) restoring: Q,
    pub(crate) loads: Vec<[Block; 2]>,
}

impl Galerkin {
    pub(crate) fn modal_cell_rows(&self, cell: &Receipt<'_>) -> [ModalCellRows; MODES] {
        let top = SurfaceBasis::new(self);
        let parameters = cell.operator().parameters().bits();
        let nodes = nodes(cell.method());
        from_fn(|mode| {
            let wave = &self.waves[mode];
            let (forms, restoring) = weak_forms(self, wave, &top, parameters);
            let endpoints = [cell.start_load()[mode], cell.end_load()[mode]];
            let loads = nodes
                .iter()
                .map(|node| top.load(wave, endpoints, node))
                .collect();
            ModalCellRows {
                forms,
                restoring,
                loads,
            }
        })
    }

    pub(crate) fn unloaded_modal_rows(&self, index: [i32; 2], cell: &Receipt<'_>) -> ModalCellRows {
        let parameters = cell.operator().parameters().bits();
        let wave = Wave::new(index, &word_ratio(parameters[5]), &self.inverse_depth);
        let (forms, restoring) = weak_forms(self, &wave, &SurfaceBasis::new(self), parameters);
        let zero_load = forms
            .each_ref()
            .map(|form| vec![[Q::ZERO; 2]; form.mass.len()]);
        ModalCellRows {
            forms,
            restoring,
            loads: vec![zero_load; cell.method().descriptor().stages],
        }
    }
}

fn solve_stages(
    galerkin: &Galerkin,
    source: &ExactStage,
    cell: &Receipt<'_>,
    wind: Option<[&Loads; 2]>,
) -> io::Result<Vec<ExactStage>> {
    let method = cell.method();
    let nodes = nodes(method);
    let duration = word_ratio(cell.duration().to_bits());
    let parameters = cell.operator().parameters().bits();
    let surface_basis = SurfaceBasis::new(galerkin);
    let solve_mode = |mode: usize| -> io::Result<_> {
        let wave = &galerkin.waves[mode];
        let ([form_p, form_t], _) = weak_forms(galerkin, wave, &surface_basis, parameters);
        let loads: Option<(Vec<_>, Vec<_>)> = wind.map(|endpoints| {
            let endpoints = endpoints.map(|load| load[mode]);
            nodes
                .iter()
                .map(|node| {
                    let [poloidal, transverse] = surface_basis.load(wave, endpoints, node);
                    (poloidal, transverse)
                })
                .unzip()
        });
        let pack = |rational: &Block, inverse_root_two: &Block| -> Vec<Parts> {
            rational
                .iter()
                .zip(inverse_root_two)
                .map(|([a0, a1], [b0, b1])| [a0.clone(), a1.clone(), b0.clone(), b1.clone()])
                .collect()
        };
        let a = &source.velocity.rational[mode];
        let b = &source.velocity.inverse_root_two[mode];
        let order = cell.operator().order();
        if [a, b].iter().any(|part| {
            part.poloidal.len() != order.poloidal() || part.transverse.len() != order.transverse()
        }) {
            return Err(io::Error::other(format!(
                "exact source for mode {mode} has the wrong vertical order"
            )));
        }
        let mut source_p = pack(&a.poloidal, &b.poloidal);
        let [cosine, sine] = source.height[mode].clone();
        let [cosine_radical, sine_radical] = source.height_inverse_root_two[mode].clone();
        source_p.push([cosine, sine, cosine_radical, sine_radical]);
        let source_t = pack(&a.transverse, &b.transverse);
        let poloidal = solve_block(
            &form_p,
            &source_p,
            loads.as_ref().map(|(load, _)| load.as_slice()),
            method,
            &duration,
            &nodes,
        )
        .map_err(|error| io::Error::other(format!("mode {mode} poloidal and height ({error})")))?;
        let transverse = solve_block(
            &form_t,
            &source_t,
            loads.as_ref().map(|(_, load)| load.as_slice()),
            method,
            &duration,
            &nodes,
        )
        .map_err(|error| io::Error::other(format!("mode {mode} transverse ({error})")))?;
        Ok((poloidal, transverse))
    };
    let modes = [solve_mode(0)?, solve_mode(1)?, solve_mode(2)?];
    Ok((0..method.stages())
        .map(|stage| {
            let velocity = |part: usize| {
                let phases = |packed: &Parts| [packed[part].clone(), packed[part + 1].clone()];
                modes.each_ref().map(|(poloidal, transverse)| ModeVelocity {
                    poloidal: poloidal[stage][..poloidal[stage].len() - 1]
                        .iter()
                        .map(phases)
                        .collect(),
                    transverse: transverse[stage].iter().map(phases).collect(),
                })
            };
            let height = |part: usize| {
                modes.each_ref().map(|(poloidal, _)| {
                    let height = poloidal[stage].last().expect("coupled height row");
                    [height[part].clone(), height[part + 1].clone()]
                })
            };
            ExactStage {
                velocity: SplitVelocity {
                    rational: velocity(0),
                    inverse_root_two: velocity(2),
                },
                height: height(0),
                height_inverse_root_two: height(2),
            }
        })
        .collect())
}

pub(in crate::projected_convection) fn forced_stages(
    galerkin: &Galerkin,
    velocity: &SplitVelocity,
    cell: &Receipt<'_>,
) -> io::Result<Vec<ExactStage>> {
    let source = ExactStage::with_recorded_height(velocity.clone(), cell.source());
    forced_stages_from_state(galerkin, &source, cell)
}

pub(crate) fn forced_stages_from_state(
    galerkin: &Galerkin,
    source: &ExactStage,
    cell: &Receipt<'_>,
) -> io::Result<Vec<ExactStage>> {
    solve_stages(
        galerkin,
        source,
        cell,
        Some([cell.start_load(), cell.end_load()]),
    )
}

pub(crate) fn homogeneous_endpoint(
    galerkin: &Galerkin,
    source: &ExactStage,
    cell: &Receipt<'_>,
) -> io::Result<ExactStage> {
    // Both methods are stiffly accurate.
    homogeneous_stages(galerkin, source, cell)?
        .pop()
        .ok_or_else(|| io::Error::other("exact step has no terminal stage"))
}

pub(crate) fn homogeneous_stages(
    galerkin: &Galerkin,
    source: &ExactStage,
    cell: &Receipt<'_>,
) -> io::Result<Vec<ExactStage>> {
    // The two forced trajectories share the same affine wind. Its weak load
    // cancels at every stage.
    solve_stages(galerkin, source, cell, None)
}
