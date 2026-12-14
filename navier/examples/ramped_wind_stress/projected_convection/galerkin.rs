use super::polynomial::Polynomial;
use crate::stretching::{triad_terms, word_ratio};
use navier::free_surface::response::{
    MODES, Parameters, RationalCoefficient, VerticalOrder, WAVES, poloidal_coefficient,
    transverse_coefficient,
};
use num_bigint::{BigInt, Sign};
use num_rational::BigRational as Q;
use std::{array::from_fn, io};

#[path = "forced.rs"]
pub(crate) mod forced;

type Phases<T> = [T; 2];
type Field = [Phases<Polynomial>; 3];
type Gradient = [Field; 3]; // derivative direction first
type ModalField = [Field; MODES];
type Block<T = Q> = Vec<Phases<T>>;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct ModeVelocity<T = Q> {
    pub(crate) poloidal: Block<T>,
    pub(crate) transverse: Block<T>,
}

impl ModeVelocity {
    pub(crate) fn add_scaled(&mut self, source: &Self, scale: &Q) {
        for (target, source) in self
            .poloidal
            .iter_mut()
            .chain(&mut self.transverse)
            .flatten()
            .zip(source.poloidal.iter().chain(&source.transverse).flatten())
        {
            *target += source * scale;
        }
    }
}

pub(crate) type Velocity<T = Q> = [ModeVelocity<T>; MODES];

// The active vertical orders bound each solve by 8 rows and each test and
// velocity polynomial by degree 9. The projected quadratic load has degree
// at most 18, so all integrals use only moments of powers up through 27.
pub(crate) struct Galerkin {
    poloidal: Vec<Polynomial>,
    poloidal_derivative: Vec<Polynomial>,
    transverse: Vec<Polynomial>,
    inverse_depth: Q,
    waves: [Wave; MODES],
}

struct Wave {
    k: [Q; 2],
    perpendicular: [Q; 2],
    square: Q,
    longitudinal: [Q; 2],
}

impl Wave {
    fn new(index: [i32; 2], k0: &Q, inverse_depth: &Q) -> Self {
        let k = index.map(|word| k0 * BigInt::from(word));
        let perpendicular = [-&k[1], k[0].clone()];
        let square: Q = k.iter().map(|v| v * v).sum();
        let longitudinal = k.each_ref().map(|v| v * inverse_depth / &square);
        Self {
            k,
            perpendicular,
            square,
            longitudinal,
        }
    }
}

fn shapes(
    count: usize,
    offset: usize,
    coefficient: fn(usize, usize) -> Option<RationalCoefficient>,
) -> Vec<Polynomial> {
    (0..count)
        .map(|index| {
            Polynomial(
                (0..=index + offset)
                    .map(|power| {
                        let c = coefficient(index, power).expect("active shape coefficient");
                        Q::new(c.numerator.into(), c.denominator.into())
                    })
                    .collect(),
            )
        })
        .collect()
}

fn profile(basis: &[Polynomial], amplitudes: &Block) -> Phases<Polynomial> {
    let mut result: Phases<Polynomial> = Default::default();
    for (shape, phases) in basis.iter().zip(amplitudes) {
        for (out, amplitude) in result.iter_mut().zip(phases) {
            out.add_scaled(shape, amplitude);
        }
    }
    result
}

impl Galerkin {
    pub(crate) fn new(parameters: Parameters, order: VerticalOrder) -> Self {
        let [h, _, _, _, _, k0] = parameters.bits();
        let [h, k0] = [h, k0].map(word_ratio);
        let inverse_depth = h.recip();
        let poloidal = shapes(order.poloidal(), 2, poloidal_coefficient);
        let poloidal_derivative = poloidal.iter().map(Polynomial::derivative).collect();
        Self {
            poloidal,
            poloidal_derivative,
            transverse: shapes(order.transverse(), 1, transverse_coefficient),
            waves: WAVES.map(|n| Wave::new(n, &k0, &inverse_depth)),
            inverse_depth,
        }
    }

    fn cartesian(&self, velocity: &Velocity) -> ModalField {
        from_fn(|mode| self.cartesian_mode(mode, &velocity[mode]))
    }

    fn cartesian_mode(&self, mode: usize, velocity: &ModeVelocity) -> Field {
        self.cartesian_wave(&self.waves[mode], velocity)
    }

    fn cartesian_wave(&self, wave: &Wave, velocity: &ModeVelocity) -> Field {
        let [w_cos, w_sin] = profile(&self.poloidal, &velocity.poloidal);
        let transverse = profile(&self.transverse, &velocity.transverse);
        let turned_slope = [w_sin.derivative(), w_cos.derivative().scaled(&-Q::ONE)];
        let horizontal = |axis: usize| {
            from_fn(|phase| {
                let mut u = turned_slope[phase].scaled(&wave.longitudinal[axis]);
                u.add_scaled(&transverse[phase], &wave.perpendicular[axis]);
                u
            })
        };
        [horizontal(0), horizontal(1), [w_cos, w_sin]]
    }

    pub(crate) fn test_profile(
        &self,
        mode: usize,
        transverse: bool,
        index: usize,
        phase: usize,
    ) -> [[Vec<Q>; 2]; 3] {
        self.test_wave_profile(&self.waves[mode], transverse, index, phase)
    }

    pub(crate) fn test_profile_at_wave(
        &self,
        index: [i32; 2],
        k0: &Q,
        transverse: bool,
        shape: usize,
        phase: usize,
    ) -> [[Vec<Q>; 2]; 3] {
        let wave = Wave::new(index, k0, &self.inverse_depth);
        self.test_wave_profile(&wave, transverse, shape, phase)
    }

    fn test_wave_profile(
        &self,
        wave: &Wave,
        transverse: bool,
        index: usize,
        phase: usize,
    ) -> [[Vec<Q>; 2]; 3] {
        let mut unit = ModeVelocity {
            poloidal: vec![[Q::ZERO, Q::ZERO]; self.poloidal.len()],
            transverse: vec![[Q::ZERO, Q::ZERO]; self.transverse.len()],
        };
        let block = if transverse {
            &mut unit.transverse
        } else {
            &mut unit.poloidal
        };
        block[index][phase] = Q::ONE;
        self.cartesian_wave(wave, &unit)
            .map(|component| component.map(|polynomial| polynomial.0))
    }

    pub(crate) fn velocity_inner(&self, a: &Velocity, b: &Velocity) -> Q {
        mean_dot(&self.cartesian(a), &self.cartesian(b))
    }

    pub(crate) fn wave_numbers_squared(&self) -> [&Q; MODES] {
        self.waves.each_ref().map(|wave| &wave.square)
    }

    fn gradient(&self, velocity: &ModalField) -> [Gradient; MODES] {
        from_fn(|mode| {
            let wave = &self.waves[mode];
            let horizontal = |axis: usize| {
                let k = &wave.k[axis];
                velocity[mode]
                    .each_ref()
                    .map(|[cosine, sine]| [sine.scaled(k), cosine.scaled(&-k)])
            };
            let vertical = velocity[mode].each_ref().map(|component| {
                component
                    .each_ref()
                    .map(|p| p.derivative().scaled(&self.inverse_depth))
            });
            [horizontal(0), horizontal(1), vertical]
        })
    }

    fn mass(&self, wave: &Wave) -> [Vec<Vec<Q>>; 2] {
        // The constant rho*h cancels from the mass and force rows together.
        let weight = &self.inverse_depth * &self.inverse_depth / &wave.square;
        let poloidal = self
            .poloidal
            .iter()
            .zip(&self.poloidal_derivative)
            .map(|(w, dw)| {
                self.poloidal
                    .iter()
                    .zip(&self.poloidal_derivative)
                    .map(|(v, dv)| w.product_moment(v) + &weight * dw.product_moment(dv))
                    .collect()
            })
            .collect();
        let transverse = self
            .transverse
            .iter()
            .map(|test| {
                self.transverse
                    .iter()
                    .map(|trial| &wave.square * test.product_moment(trial))
                    .collect()
            })
            .collect();
        [poloidal, transverse]
    }

    fn load(&self, wave: &Wave, force: &Field) -> [Block; 2] {
        let horizontal = |test: &Polynomial, weights: &[Q; 2], phase: usize| -> Q {
            weights
                .iter()
                .zip(force)
                .map(|(weight, component)| weight * component[phase].product_moment(test))
                .sum()
        };
        let poloidal = self
            .poloidal
            .iter()
            .zip(&self.poloidal_derivative)
            .map(|(w, dw)| {
                // A cosine test's horizontal component is in minus sine and
                // a sine test's horizontal component is in plus cosine.
                [
                    force[2][0].product_moment(w) - horizontal(dw, &wave.longitudinal, 1),
                    force[2][1].product_moment(w) + horizontal(dw, &wave.longitudinal, 0),
                ]
            })
            .collect();
        let transverse = self
            .transverse
            .iter()
            .map(|b| from_fn(|phase| horizontal(b, &wave.perpendicular, phase)))
            .collect();
        [poloidal, transverse]
    }

    pub(super) fn rate(&self, velocity: &Velocity) -> io::Result<Velocity> {
        let velocity = self.cartesian(velocity);
        let force = negative_convection(&velocity, &self.gradient(&velocity));
        let load = from_fn(|mode| {
            let [poloidal, transverse] = self.load(&self.waves[mode], &force[mode]);
            ModeVelocity {
                poloidal,
                transverse,
            }
        });
        self.mass_response(&load)
    }

    // Solves with the normalized depth Gram. Physical impulses are divided by rho*h.
    pub(crate) fn mass_response(&self, load: &Velocity) -> io::Result<Velocity> {
        let solve_mode = |mode: usize| -> io::Result<ModeVelocity> {
            let [mass_p, mass_t] = self.mass(&self.waves[mode]);
            let poloidal = solve(&mass_p, &load[mode].poloidal)
                .map_err(|error| io::Error::other(format!("poloidal mode {mode} ({error})")))?;
            let transverse = solve(&mass_t, &load[mode].transverse)
                .map_err(|error| io::Error::other(format!("transverse mode {mode} ({error})")))?;
            Ok(ModeVelocity {
                poloidal,
                transverse,
            })
        };
        Ok([solve_mode(0)?, solve_mode(1)?, solve_mode(2)?])
    }

    pub(crate) fn mass_box_norm_square(&self, caps: &Velocity, mass_scale: &Q) -> io::Result<Q> {
        // If M_v d = e and |e_i| <= caps_i, then
        // ||d||^2_{M_v} = e^T M_v^-1 e <= caps^T |M_v^-1| caps.
        let unit = mass_scale.recip();
        let mut norm_square = Q::ZERO;
        for (mode, (wave, caps)) in self.waves.iter().zip(caps).enumerate() {
            let [poloidal, transverse] = self.mass(wave);
            for (sector, gram, block) in [
                ("poloidal", poloidal, &caps.poloidal),
                ("transverse", transverse, &caps.transverse),
            ] {
                if block.len() != gram.len() {
                    return Err(io::Error::other(format!(
                        "{sector} mode {mode} covector caps do not match the active basis"
                    )));
                }
                let mut basis = vec![[Q::ZERO]; block.len()];
                for (i, column_caps) in block.iter().enumerate() {
                    // The Gram is normalized by rho*h. Scale the unit RHS
                    // to get the physical inverse column, valid for both phases.
                    basis[i][0] = unit.clone();
                    let column = solve(&gram, &basis).map_err(|error| {
                        io::Error::other(format!("{sector} mode {mode} mass column {i} ({error})"))
                    })?;
                    basis[i][0] = Q::ZERO;
                    for ([entry], row_caps) in column.into_iter().zip(block) {
                        let phase_product: Q =
                            row_caps.iter().zip(column_caps).map(|(a, b)| a * b).sum();
                        let magnitude = if entry.numer().sign() == Sign::Minus {
                            -entry
                        } else {
                            entry
                        };
                        norm_square += magnitude * phase_product;
                    }
                }
            }
        }
        Ok(norm_square)
    }

    pub(super) fn curl(&self, velocity: &Velocity) -> ModalField {
        self.gradient(&self.cartesian(velocity)).map(|g| {
            [(1, 2), (2, 0), (0, 1)].map(|(j, i)| from_fn(|p| g[j][i][p].subtract(&g[i][j][p])))
        })
    }
}

fn negative_convection(velocity: &ModalField, gradient: &[Gradient; MODES]) -> ModalField {
    const OTHER_MODES: [[usize; 2]; MODES] = [[1, 2], [0, 2], [0, 1]];
    const PHASES: [usize; 2] = [0, 1];
    // The catalogue's sole signed wave relation is wave 0 + wave 1 = wave 2.
    // These products are the normalized Fourier coefficients times sqrt(2).
    // Include both orders of the advecting and differentiated factors.
    let triad = triad_terms([&PHASES; MODES]);
    from_fn(|mode| {
        let [a, b] = OTHER_MODES[mode];
        from_fn(|component| {
            let mut force: Phases<Polynomial> = Default::default();
            for direction in 0..3 {
                for (left, right) in [
                    (&velocity[a][direction], &gradient[b][direction][component]),
                    (&gradient[a][direction][component], &velocity[b][direction]),
                ] {
                    for (indices, negative) in triad {
                        force[*indices[mode]].add_product(
                            &left[*indices[a]],
                            &right[*indices[b]],
                            !negative,
                        );
                    }
                }
            }
            force
        })
    })
}

fn eliminate<const RHS: usize>(matrix: &[Vec<Q>], load: &[[Q; RHS]]) -> io::Result<Vec<[Q; RHS]>> {
    let n = matrix.len();
    let mut upper = matrix.to_vec();
    let mut solution = load.to_vec();
    for column in 0..n {
        let pivot_row = (column..n)
            .find(|&row| upper[row][column] != Q::ZERO)
            .ok_or_else(|| io::Error::other(format!("singular exact pivot {column}")))?;
        upper.swap(column, pivot_row);
        solution.swap(column, pivot_row);
        let (completed, remaining) = upper.split_at_mut(column + 1);
        let pivot_row = &completed[column];
        let pivot = &pivot_row[column];
        let (known, pending) = solution.split_at_mut(column + 1);
        for (row, rhs) in remaining.iter_mut().zip(pending) {
            let multiplier = &row[column] / pivot;
            for (value, diagonal_row) in row[column + 1..].iter_mut().zip(&pivot_row[column + 1..])
            {
                *value -= diagonal_row * &multiplier;
            }
            for (value, diagonal_rhs) in rhs.iter_mut().zip(&known[column]) {
                *value -= diagonal_rhs * &multiplier;
            }
        }
    }
    for i in (0..n).rev() {
        let (head, known) = solution.split_at_mut(i + 1);
        for (phase, rhs) in head[i].iter_mut().enumerate() {
            let tail: Q = upper[i][i + 1..]
                .iter()
                .zip(&*known)
                .map(|(row, coefficient)| row * &coefficient[phase])
                .sum();
            *rhs = (&*rhs - tail) / &upper[i][i];
        }
    }
    Ok(solution)
}

fn solve<const RHS: usize>(mass: &[Vec<Q>], load: &[[Q; RHS]]) -> io::Result<Vec<[Q; RHS]>> {
    let solution = eliminate(mass, load)?;
    // Check every solution row against the original load and kinetic Gram.
    for (i, (row, rhs)) in mass.iter().zip(load).enumerate() {
        for (phase, expected) in rhs.iter().enumerate() {
            let actual: Q = row
                .iter()
                .zip(&solution)
                .map(|(value, coefficient)| value * &coefficient[phase])
                .sum();
            if &actual != expected {
                return Err(io::Error::other(format!(
                    "kinetic row {i}, phase {phase} residual"
                )));
            }
        }
    }
    Ok(solution)
}

// Real phases are orthonormal in the full-period area mean. The normalized
// depth integral turns that area mean into the volume mean.
pub(super) fn mean_dot(a: &ModalField, b: &ModalField) -> Q {
    a.iter()
        .flatten()
        .flatten()
        .zip(b.iter().flatten().flatten())
        .map(|(left, right)| left.product_moment(right))
        .sum()
}
