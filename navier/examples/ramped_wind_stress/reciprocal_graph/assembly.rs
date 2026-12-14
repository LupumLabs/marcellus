use super::velocity_descriptor::ADDED_VELOCITY_WAVES;
use super::{Matrix, Problem, State, TraceInterval, advance, invalid};
use crate::moving_graph_kinematics::{
    evaluate_profile, graph_depth_powers,
    spectrum::{Spectrum, Wave},
};
use crate::projected_convection::galerkin::Galerkin;
use crate::stretching::word_ratio;
use navier::free_surface::response::{Coefficients, Receipt, VerticalOrder, WAVES};
use num_bigint::{BigInt, Sign};
use num_rational::BigRational as Q;
use std::{
    array::from_fn,
    collections::{BTreeMap, BTreeSet},
    io,
};

const MAX_FROZEN_PAIRS: usize = 75;
const MAX_HEIGHT_PAIRS: usize = 1845;
const MAX_FROZEN_INDEX: [u32; 2] = [7, 14];
const MAX_TRACE_DEGREE: usize = 5;
const ENRICHED_VELOCITY_WAVES: [Wave; 5] = [
    WAVES[0],
    WAVES[1],
    WAVES[2],
    ADDED_VELOCITY_WAVES[0],
    ADDED_VELOCITY_WAVES[1],
];
const INVERSE_ROOT_TWO: [f64; 2] = [
    f64::from_bits(0x3fe6_a09e_667f_3bcc),
    f64::from_bits(0x3fe6_a09e_667f_3bcd),
];

fn positive_half([x, y]: Wave) -> bool {
    x > 0 || (x == 0 && y > 0)
}

fn signs(wave: Wave) -> [Wave; 2] {
    [wave, wave.map(|index| -index)]
}

pub(super) fn chart_checked() -> io::Result<()> {
    let [lower, upper] = INVERSE_ROOT_TWO.map(|x| word_ratio(x.to_bits()));
    let half = Q::new(1.into(), 2.into());
    if &lower * &lower >= half || upper.pow(2) <= half {
        return Err(invalid("invalid inverse square root of two enclosure"));
    }
    Ok(())
}

fn power_of_two(exponent: i32) -> f64 {
    if exponent >= -1022 {
        f64::from_bits(((1023 + exponent) as u64) << 52)
    } else {
        f64::from_bits(1 << (exponent + 1074))
    }
}

impl TraceInterval {
    const ZERO: Self = Self {
        lower: 0.0,
        upper: 0.0,
    };

    pub(super) fn rational(value: &Q) -> io::Result<Self> {
        if *value == Q::ZERO {
            return Ok(Self::ZERO);
        }
        let num = value.numer().magnitude();
        let den = value.denom().magnitude();
        // Use an integer quotient on a scale with at most 53 significant
        // bits. Both outward endpoints are exact binary64 dyadics.
        let exponent = (num.bits() as i64 - den.bits() as i64 - 52).max(-1074);
        if exponent > 971 {
            return Err(invalid(
                "rational value exceeds the binary64 enclosure range",
            ));
        }
        let exponent = exponent as i32;
        let (num, den) = if exponent < 0 {
            (num << -exponent, den.clone())
        } else {
            (num.clone(), den << exponent)
        };
        let floor = &num / &den;
        let exact = &floor * &den == num;
        let floor = u64::try_from(floor)
            .map_err(|_| invalid("rational quotient exceeds the binary64 significand"))?;
        let ceiling = floor + u64::from(!exact);
        let scale = power_of_two(exponent);
        let [lower, upper] = [floor, ceiling].map(|significand| significand as f64 * scale);
        if !upper.is_finite() {
            return Err(invalid("rational enclosure overflows binary64"));
        }
        Ok(if value.numer().sign() == Sign::Minus {
            Self {
                lower: -upper,
                upper: -lower,
            }
        } else {
            Self { lower, upper }
        })
    }

    fn split(a: &Q, b: &Q) -> io::Result<Self> {
        let a = Self::rational(a)?;
        if *b == Q::ZERO {
            return Ok(a);
        }
        let b = Self::rational(b)?;
        let [low, high] = INVERSE_ROOT_TWO;
        let lower = b.lower * if b.lower < 0.0 { high } else { low };
        let upper = b.upper * if b.upper < 0.0 { low } else { high };
        Ok(Self {
            lower: (a.lower + lower.next_down()).next_down(),
            upper: (a.upper + upper.next_up()).next_up(),
        })
    }

    pub(super) fn midpoint(self) -> f64 {
        self.lower.midpoint(self.upper)
    }

    pub(super) fn is_zero(self) -> bool {
        self.lower == 0.0 && self.upper == 0.0
    }
}

pub(super) struct Geometry<'a> {
    waves: &'a [Wave],
    relative_height: Spectrum,
    height: Spectrum,
    pub(super) wet_depth: f64,
}

impl<'a> Geometry<'a> {
    pub(super) fn new(waves: &'a [Wave], heights: &[f64], depth: &Q) -> io::Result<Self> {
        if waves.len() > MAX_FROZEN_PAIRS
            || heights.len() != waves.len() * 2
            || !heights.iter().all(|height| height.is_finite())
            || !waves.iter().all(|&wave| {
                positive_half(wave)
                    && wave[0].unsigned_abs() <= MAX_FROZEN_INDEX[0]
                    && wave[1].unsigned_abs() <= MAX_FROZEN_INDEX[1]
            })
            || waves.iter().collect::<BTreeSet<_>>().len() != waves.len()
        {
            return Err(invalid("invalid frozen height band"));
        }
        let phases: Vec<[Q; 2]> = heights
            .as_chunks::<2>()
            .0
            .iter()
            .map(|pair| pair.map(|value| word_ratio(value.to_bits())))
            .collect();
        let amplitude_sum: Q = phases
            .iter()
            .flatten()
            .map(|value| {
                if value.numer().sign() == Sign::Minus {
                    -value
                } else {
                    value.clone()
                }
            })
            .sum();
        // Both normalized phases have supremum sqrt(2).
        let root_two_upper = word_ratio(INVERSE_ROOT_TWO[1].to_bits()) * BigInt::from(2);
        let lower = depth - root_two_upper * amplitude_sum;
        if lower <= Q::ZERO {
            return Err(invalid(
                "frozen graph has no certified positive water depth",
            ));
        }
        let wet_depth = TraceInterval::rational(&lower)?.lower;
        if wet_depth <= 0.0 {
            return Err(invalid("positive graph depth underflows binary64"));
        }
        let height = Spectrum::from_wave_phases(waves, &phases);
        let relative_height = height.clone().scaled(&depth.recip());
        Ok(Self {
            waves,
            relative_height,
            height,
            wet_depth,
        })
    }

    pub(super) fn waves(&self) -> &[Wave] {
        self.waves
    }

    pub(super) fn relative_height(&self) -> &Spectrum {
        &self.relative_height
    }

    pub(super) fn support(&self, degree: usize) -> io::Result<BTreeSet<Wave>> {
        self.support_with_velocity(&WAVES, degree)
    }

    fn support_with_velocity(
        &self,
        velocity_waves: &[Wave],
        degree: usize,
    ) -> io::Result<BTreeSet<Wave>> {
        if degree > MAX_TRACE_DEGREE {
            return Err(invalid(
                "trace exceeds the example's bounded vertical degree",
            ));
        }
        // One velocity factor and up to degree graph factors. Include
        // absent or cancelled rows so the complete finite band is explicit.
        let factors: Vec<_> = std::iter::once([0, 0])
            .chain(self.waves.iter().copied().flat_map(signs))
            .collect();
        let mut support: BTreeSet<_> = velocity_waves.iter().copied().flat_map(signs).collect();
        for _ in 0..degree {
            support = support
                .into_iter()
                .flat_map(|[x, y]| factors.iter().map(move |&[a, b]| [x + a, y + b]))
                .collect();
        }
        support.retain(|&wave| positive_half(wave));
        if support.len() > MAX_HEIGHT_PAIRS {
            return Err(invalid(
                "frozen trace support exceeds the example height band",
            ));
        }
        Ok(support)
    }
}

pub(super) fn height_band(
    incoming: &[Wave],
    supports: &[&BTreeSet<Wave>],
) -> io::Result<Vec<Wave>> {
    let mut added: BTreeSet<_> = supports
        .iter()
        .flat_map(|set| set.iter().copied())
        .collect();
    for wave in incoming {
        added.remove(wave);
    }
    if incoming.len() + added.len() > MAX_HEIGHT_PAIRS {
        return Err(invalid("common height band exceeds the example bound"));
    }
    Ok(incoming.iter().copied().chain(added).collect())
}

#[derive(Clone, Copy)]
struct VelocityIndex {
    mode: usize,
    sector: usize,
    shape: usize,
    phase: usize,
}

pub(super) struct Slab {
    galerkin: Galerkin,
    velocity: Vec<VelocityIndex>,
    velocity_waves: &'static [Wave],
    parameters: [Q; 6],
    pub(super) degree: usize,
}

impl Slab {
    pub(super) fn new(cell: &Receipt<'_>) -> Self {
        Self::with_velocity_waves(cell, &WAVES)
    }

    pub(super) fn enriched(cell: &Receipt<'_>) -> Self {
        Self::with_velocity_waves(cell, &ENRICHED_VELOCITY_WAVES)
    }

    fn with_velocity_waves(cell: &Receipt<'_>, velocity_waves: &'static [Wave]) -> Self {
        let [p, t] = crate::order_words(cell.operator().order());
        let velocity = (0..velocity_waves.len())
            .flat_map(|mode| {
                [p, t]
                    .into_iter()
                    .enumerate()
                    .flat_map(move |(sector, len)| {
                        (0..len).flat_map(move |shape| {
                            (0..2).map(move |phase| VelocityIndex {
                                mode,
                                sector,
                                shape,
                                phase,
                            })
                        })
                    })
            })
            .collect();
        let parameters = cell.operator().parameters();
        Self {
            galerkin: Galerkin::new(parameters, cell.operator().order()),
            velocity,
            velocity_waves,
            parameters: parameters.bits().map(word_ratio),
            degree: p.max(t) + 1,
        }
    }

    pub(super) fn depth(&self) -> &Q {
        &self.parameters[0]
    }

    pub(super) fn mass_per_area(&self) -> Q {
        self.depth() * &self.parameters[1]
    }

    pub(super) fn viscosity_depth(&self) -> Q {
        self.depth() * &self.parameters[2]
    }

    pub(super) fn wavenumber(&self) -> &Q {
        &self.parameters[5]
    }

    pub(super) fn velocity_waves(&self) -> &'static [Wave] {
        self.velocity_waves
    }

    pub(super) fn row_waves(&self) -> impl Iterator<Item = Wave> + '_ {
        self.velocity
            .iter()
            .map(|index| self.velocity_waves[index.mode])
    }

    pub(super) fn support(&self, geometry: &Geometry<'_>) -> io::Result<BTreeSet<Wave>> {
        geometry.support_with_velocity(self.velocity_waves, self.degree)
    }

    pub(super) fn receipt_state(&self, values: &Coefficients, height_pairs: usize) -> State {
        let velocity = self
            .velocity
            .iter()
            .map(
                |&VelocityIndex {
                     mode,
                     sector,
                     shape,
                     phase,
                 }| {
                    values.get(mode).map_or(0.0, |value| {
                        let block = if sector == 0 {
                            &value.poloidal
                        } else {
                            &value.transverse
                        };
                        block[shape][phase]
                    })
                },
            )
            .collect();
        let mut height: Vec<_> = values.iter().flat_map(|mode| mode.height).collect();
        height.resize(height_pairs * 2, 0.0);
        State { velocity, height }
    }

    pub(super) fn problem(
        &self,
        cell: &Receipt<'_>,
        waves: Vec<Wave>,
    ) -> io::Result<(Problem, Matrix<Q>)> {
        let modes: Vec<_> = self
            .galerkin
            .modal_cell_rows(cell)
            .into_iter()
            .chain(self.velocity_waves[WAVES.len()..].iter().map(|&wave| {
                // The retained wind has support only on the original waves.
                self.galerkin.unloaded_modal_rows(wave, cell)
            }))
            .collect();
        if modes.iter().any(|mode| mode.loads.len() != 2) {
            return Err(invalid("reciprocal graph requires two stage loads"));
        }
        let height_positions = self
            .velocity_waves
            .iter()
            .map(|wave| {
                waves
                    .iter()
                    .position(|other| other == wave)
                    .ok_or_else(|| invalid("height band omits a velocity wave"))
            })
            .collect::<io::Result<Vec<_>>>()?;
        let [_, rho, _, gravity, gamma, k0] = &self.parameters;
        let order = cell.operator().order();
        let n = self.velocity.len();
        let mut mass = vec![vec![Q::ZERO; n]; n];
        let mut viscosity = mass.clone();
        let mut flat_trace = vec![vec![Q::ZERO; n]; 2 * self.velocity_waves.len()];
        let mut wind = [vec![Q::ZERO; n], vec![Q::ZERO; n]];
        let restoring: Vec<_> = waves
            .iter()
            .flat_map(|&[x, y]| {
                let k_squared = k0 * k0 * BigInt::from(x * x + y * y);
                let c = rho * gravity + gamma * k_squared;
                [c.clone(), c]
            })
            .collect();
        for (
            i,
            &VelocityIndex {
                mode,
                sector,
                shape,
                phase,
            },
        ) in self.velocity.iter().enumerate()
        {
            let modal = &modes[mode];
            let form = &modal.forms[sector];
            for (j, other) in self.velocity.iter().enumerate() {
                if other.mode == mode && other.sector == sector && other.phase == phase {
                    mass[i][j] = form.mass[shape][other.shape].clone();
                    viscosity[i][j] = form.spatial[shape][other.shape].clone();
                }
            }
            for (load, out) in modal.loads.iter().zip(&mut wind) {
                out[i] = load[sector][shape][phase].clone();
            }
            if sector == 0 {
                let h = order.poloidal();
                let row = mode * 2 + phase;
                let trace = -&form.spatial[h][shape];
                let c = &restoring[2 * height_positions[mode] + phase];
                if c != &modal.restoring || form.spatial[shape][h] != c * &trace {
                    return Err(invalid(
                        "original flat pressure and kinematic rows lack reciprocal pairing",
                    ));
                }
                flat_trace[row][i] = trace;
            }
        }
        Ok((
            Problem {
                mass,
                viscosity,
                restoring,
                wind,
                waves,
                duration: word_ratio(cell.duration().to_bits()),
            },
            flat_trace,
        ))
    }

    pub(super) fn profile(&self, column: usize) -> [[Vec<Q>; 2]; 3] {
        let VelocityIndex {
            mode,
            sector,
            shape,
            phase,
        } = self.velocity[column];
        if mode < WAVES.len() {
            self.galerkin.test_profile(mode, sector != 0, shape, phase)
        } else {
            self.galerkin.test_profile_at_wave(
                self.velocity_waves[mode],
                self.wavenumber(),
                sector != 0,
                shape,
                phase,
            )
        }
    }

    pub(super) fn trace(
        &self,
        geometry: &Geometry<'_>,
        waves: &[Wave],
        support: &BTreeSet<Wave>,
        check: TraceCheck<'_>,
    ) -> io::Result<Matrix<TraceInterval>> {
        let k0 = &self.parameters[5];
        let powers = graph_depth_powers(&geometry.relative_height, self.degree);
        let integrated: Vec<_> = powers[1..]
            .iter()
            .enumerate()
            .map(|(power, field)| {
                field
                    .clone()
                    .scaled(&(self.depth() / BigInt::from(power + 1)))
            })
            .collect();
        let slopes = from_fn(|axis| geometry.height.clone().derivative(axis, k0));
        let rows: BTreeMap<_, _> = waves
            .iter()
            .copied()
            .enumerate()
            .map(|(i, wave)| (wave, i * 2))
            .collect();
        if !support.iter().all(|wave| rows.contains_key(wave)) {
            return Err(invalid("allocated height band omits reachable trace rows"));
        }
        let mut matrix = vec![vec![TraceInterval::ZERO; self.velocity.len()]; waves.len() * 2];
        for (column, &VelocityIndex { mode, shape, .. }) in self.velocity.iter().enumerate() {
            let wave = self.velocity_waves[mode];
            let profile = self.profile(column);
            // For a solenoidal basis field vanishing normally at the bed,
            // -div ∫_bed^graph u_h dz equals w - u_h·∇η at the graph.
            let flux: Spectrum = profile[..2]
                .iter()
                .enumerate()
                .map(|(axis, component)| {
                    composed_component(wave, component, &integrated)
                        .derivative(axis, k0)
                        .scaled(&-Q::ONE)
                })
                .sum();
            if flux.has_dc() || flux.first_non_hermitian().is_some() {
                return Err(invalid(
                    "wet trace must have zero mean and conjugate symmetry",
                ));
            }
            if matches!(check, TraceCheck::Cartesian)
                || (matches!(check, TraceCheck::CartesianAddedShapeZero)
                    && shape == 0
                    && mode >= WAVES.len())
            {
                let direct = cartesian_trace(wave, &profile, &powers, &slopes);
                if direct.subtract(flux.clone()).first_wave().is_some() {
                    return Err(invalid(
                        "Cartesian graph-normal and column-flux rows disagree",
                    ));
                }
            }
            if let TraceCheck::Flat(expected) = check {
                for (&wave, &row) in &rows {
                    let [rational, radical] = flux.normalized_phases(wave);
                    if radical != [Q::ZERO, Q::ZERO]
                        || rational
                            != [
                                expected[row][column].clone(),
                                expected[row + 1][column].clone(),
                            ]
                    {
                        return Err(invalid(
                            "zero graph does not recover the original flat velocity trace",
                        ));
                    }
                }
            }
            for wave in flux.waves().filter(|&wave| positive_half(wave)) {
                if !support.contains(&wave) {
                    return Err(invalid("wet trace escaped the finite product support"));
                }
                let row = rows[&wave];
                let [rational, radical] = flux.normalized_phases(wave);
                for phase in 0..2 {
                    matrix[row + phase][column] =
                        TraceInterval::split(&rational[phase], &radical[phase])?;
                }
            }
        }
        Ok(matrix)
    }
}

pub(super) fn check_flat_replay(
    cell: &Receipt<'_>,
    slab: &Slab,
    problem: &Problem,
    flat: &Matrix<Q>,
) -> io::Result<()> {
    let geometry = Geometry::new(&[], &[], slab.depth())?;
    let support = slab.support(&geometry)?;
    let waves = slab.velocity_waves();
    let mut restoring = Vec::with_capacity(2 * waves.len());
    for wave in waves {
        let i = problem
            .waves
            .iter()
            .position(|other| other == wave)
            .ok_or_else(|| invalid("height band omits a flat velocity wave"))?;
        restoring.extend_from_slice(&problem.restoring[2 * i..2 * i + 2]);
    }
    let reference = Problem {
        mass: problem.mass.clone(),
        viscosity: problem.viscosity.clone(),
        restoring,
        wind: problem.wind.clone(),
        waves: waves.to_vec(),
        duration: problem.duration.clone(),
    };
    let trace = slab.trace(&geometry, waves, &support, TraceCheck::Flat(flat))?;
    let source = slab.receipt_state(cell.source(), waves.len());
    let step = advance::solve(&reference, &source, trace)?;
    let retained = slab
        .velocity
        .iter()
        .take_while(|index| index.mode < WAVES.len())
        .count();
    for (stage, actual) in step.stages.iter().zip(cell.stages()) {
        let actual = slab.receipt_state(actual, waves.len());
        if stage.velocity[..retained]
            .iter()
            .zip(actual.velocity)
            .any(|(a, b)| (a - b).abs() > 4e-15)
            || stage.height[..2 * WAVES.len()]
                .iter()
                .zip(actual.height)
                .any(|(a, b)| (a - b).abs() > 4e-17)
        {
            return Err(invalid(
                "zero-graph solve failed to replay the committed flat stages",
            ));
        }
        if stage.velocity[retained..]
            .iter()
            .chain(&stage.height[2 * WAVES.len()..])
            .any(|&entry| entry != 0.0)
        {
            return Err(invalid(
                "zero graph excited an added velocity or height row",
            ));
        }
    }
    Ok(())
}

#[derive(Clone, Copy)]
pub(super) enum TraceCheck<'a> {
    Cartesian,
    CartesianAddedShapeZero,
    Flat(&'a Matrix<Q>),
    FiniteSupport,
}

fn spectrum(wave: Wave, phases: [Q; 2]) -> Spectrum {
    Spectrum::from_wave_phases(&[wave], &[phases])
}

fn composed_component(wave: Wave, component: &[Vec<Q>; 2], powers: &[Spectrum]) -> Spectrum {
    // Each phase is a single basis wave times a polynomial in graph depth.
    // Compose the polynomial before multiplying by that wave.
    component
        .iter()
        .enumerate()
        .map(|(phase, polynomial)| {
            let shape: Spectrum = polynomial
                .iter()
                .zip(powers)
                .filter(|(coefficient, _)| **coefficient != Q::ZERO)
                .map(|(coefficient, power)| power.clone().scaled(coefficient))
                .sum();
            let unit = from_fn(|j| if j == phase { Q::ONE } else { Q::ZERO });
            shape.product(&spectrum(wave, unit))
        })
        .sum()
}

fn cartesian_trace(
    wave: Wave,
    profile: &[[Vec<Q>; 2]; 3],
    powers: &[Spectrum],
    slopes: &[Spectrum; 2],
) -> Spectrum {
    let composed = profile.each_ref().map(|component| {
        let length = component[0].len().max(component[1].len());
        let polynomial: Vec<_> = (0..length)
            .map(|degree| {
                let phases = from_fn(|j| component[j].get(degree).cloned().unwrap_or(Q::ZERO));
                spectrum(wave, phases)
            })
            .collect();
        evaluate_profile(&polynomial, powers)
    });
    let [u, v, w] = composed;
    w.subtract(u.product(&slopes[0]))
        .subtract(v.product(&slopes[1]))
}

pub(super) fn allowed_order(order: VerticalOrder) -> bool {
    order == VerticalOrder::STARTING || [order.poloidal(), order.transverse()] == [4, 3]
}
