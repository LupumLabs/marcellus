use super::port::{
    BENCHMARK, amplified, approximate, exact, slope_corners, unforced, upper, wave_numbers, words,
};
use super::*;
use navier::free_surface::response::piecewise_flow::charge::radius::{
    DimensionalRadius, RadiusRefusal, RadiusWordsV1,
    kernel::{
        evaluate_radius,
        port::{
            PortCandidates, PortRefusal,
            allowance::{
                AllowanceCandidates, AllowanceRefusal, PortReferenceV1, PortReferenceV2,
                evaluate_port_allowance,
            },
            evaluate_port_radius,
        },
    },
    propose_radius,
};
use navier::free_surface::response::piecewise_flow::{
    PiecewiseFlowLimits, PiecewiseModeCoefficients, PiecewiseOperator, PiecewiseRadauPlan,
};
use navier::free_surface::response::{Budget, Traction};
use proptest::prelude::*;

pub(super) type External = [[[u64; 2]; 3]; 2];
/// Word of a zero air density: no added mass to check.
const NO_AIR: u64 = 0;

/// Monomial coefficients in theta of the quadratic through theta = 0, 1/3, 1.
fn interpolate(nodes: [Q; 3]) -> [Q; 3] {
    let [h0, h1, h2] = nodes;
    let half = Q::new(BigInt::from(1), BigInt::from(2));
    [
        h0.clone(),
        q(-4) * &h0 + q(9) * &half * &h1 - &half * &h2,
        q(3) * &h0 - q(9) * &half * &h1 + q(3) * &half * &h2,
    ]
}

fn integral(curve: &[Q; 3]) -> Q {
    let mut total = q(0);
    for i in 0..3 {
        for j in 0..3 {
            total += &curve[i] * &curve[j] / q((i + j + 1) as i64);
        }
    }
    total
}

/// Width of one depth element, a dyadic fraction of the normalized depth.
fn width(element: usize) -> Q {
    let nodes = DepthDescriptorV1::NODES_Q32;
    Q::new(
        BigInt::from(nodes[element + 1] - nodes[element]),
        BigInt::from(1_u64 << 32),
    )
}

/// `int_0^1` of each primal poloidal basis function over the normalized
/// depth: the hats of nodes 1 to 9, then the bubbles `int_0^s P_j(2t - 1) dt`,
/// whose integral is `-1/6` at `j = 1` and zero above.
fn trace_weights() -> Vec<Q> {
    let mut weights: Vec<Q> = (1..10)
        .map(|node| {
            let below = width(node - 1);
            if node < 9 {
                (below + width(node)) / q(2)
            } else {
                below / q(2)
            }
        })
        .collect();
    for element in 0..9 {
        for bubble in 0..5 {
            weights.push(if bubble == 0 {
                -width(element) / q(6)
            } else {
                q(0)
            });
        }
    }
    weights
}

/// Monomials in theta of the surface normal velocity of one mode and phase.
fn velocity(packet: &PiecewiseCellWordsV1, mode: usize, phase: usize) -> [Q; 3] {
    let weights = trace_weights();
    let node = |words: &PiecewiseModeWords| -> Q {
        (0..54)
            .map(|c| &weights[c] * word(words.poloidal[c][phase]))
            .sum()
    };
    interpolate([
        node(&packet.source[mode]),
        node(&packet.stages[0][mode]),
        node(&packet.stages[1][mode]),
    ])
}

/// Independent exact values of `X^2`, `Y^2`, `V^2` and `A^2`.
pub(super) struct Targets {
    pub(super) defect: Q,
    pub(super) spread: Q,
    pub(super) gyro: Q,
    pub(super) mass: Q,
}

pub(super) fn targets(
    packet: &PiecewiseCellWordsV1,
    external: &External,
    references: &[PortReferenceV2; 3],
) -> Targets {
    let density = word(packet.parameters[1]);
    let duration = word(packet.duration);
    let mut sums = [q(0), q(0), q(0), q(0)];
    for mode in 0..3 {
        let height: [[Q; 3]; 2] = [0, 1].map(|phase| {
            interpolate([
                word(packet.source[mode].height[phase]),
                word(packet.stages[0][mode].height[phase]),
                word(packet.stages[1][mode].height[phase]),
            ])
        });
        let normal: [[Q; 3]; 2] = [0, 1].map(|phase| velocity(packet, mode, phase));
        let rate: [[Q; 3]; 2] = [0, 1].map(|phase| {
            [
                &normal[phase][1] / &duration,
                q(2) * &normal[phase][2] / &duration,
                q(0),
            ]
        });
        let reference = &references[mode];
        let reactive = word(reference.reactive);
        let slope = word(reference.slope);
        let gyro = word(reference.gyro);
        let mass = word(reference.mass);
        let weight = exact(reference.wave_number) / &density;
        let mut moments = [q(0), q(0), q(0), q(0)];
        for phase in 0..2 {
            let start =
                word(external[0][mode][phase]) - word(packet.endpoint_load[0][mode][0][phase]);
            let end =
                word(external[1][mode][phase]) - word(packet.endpoint_load[1][mode][0][phase]);
            let load = [start.clone(), end - start, q(0)];
            // J (a0, a1) = (a1, -a0).
            let sign = if phase == 0 { q(1) } else { q(-1) };
            let other = 1 - phase;
            let curve: [Q; 3] = [0, 1, 2].map(|t| {
                &load[t]
                    - &reactive * &height[phase][t]
                    - &sign * (&slope * &height[other][t] + &gyro * &normal[other][t])
                    - &mass * &rate[phase][t]
            });
            moments[0] += integral(&curve);
            moments[1] += integral(&height[phase]);
            moments[2] += integral(&normal[phase]);
            moments[3] += integral(&rate[phase]);
        }
        let spreads = [
            q(1),
            exact(reference.spread),
            exact(reference.gyro_spread),
            exact(reference.mass_spread),
        ];
        for k in 0..4 {
            sums[k] += &weight * &spreads[k] * &spreads[k] * &moments[k];
        }
    }
    let scale = &duration * &duration / q(2);
    let [defect, spread, gyro, mass] = sums.map(|sum| &scale * sum);
    Targets {
        defect,
        spread,
        gyro,
        mass,
    }
}

/// `|rho_a / q - m| <= dm` with `q^2 = k0^2 |n|^2`, on exact values.
pub(super) fn mass_covers(
    packet: &PiecewiseCellWordsV1,
    air: u64,
    reference: &PortReferenceV2,
    mode: usize,
) -> bool {
    let n = WAVES[mode];
    let base = word(packet.parameters[5]);
    let wave_square = &base * &base * q((n[0] * n[0] + n[1] * n[1]) as i64);
    let air = word(air);
    let mass = word(reference.mass);
    let tolerance = exact(reference.mass_spread);
    let upper = &mass + &tolerance;
    let lower = &mass - &tolerance;
    reference.mass >> 63 == 0
        && &air * &air <= &upper * &upper * &wave_square
        && (lower <= q(0) || &lower * &lower * &wave_square <= &air * &air)
}

pub(super) fn ratio_to_f64(value: &Q) -> f64 {
    let scaled = |n: &BigInt| -> (f64, i64) {
        let bits = n.bits() as i64;
        let shift = (bits - 60).max(0);
        let reduced: BigInt = n >> shift as usize;
        (reduced.to_string().parse::<f64>().unwrap(), shift)
    };
    let (n, a) = scaled(value.numer());
    let (d, b) = scaled(value.denom());
    n / d * 2.0_f64.powi((a - b) as i32)
}

/// Smallest binary64 word whose square is at or above an exact value.
pub(super) fn upper_root(square: &Q) -> RadiusWordsV1 {
    let mut guess = ratio_to_f64(square).sqrt();
    let covers = |g: f64| {
        let value = exact(words(g));
        &value * &value >= *square
    };
    while guess > 0.0 && covers(guess) {
        guess = f64::from_bits(guess.to_bits() - 1);
    }
    while !covers(guess) {
        guess = f64::from_bits(guess.to_bits() + 1);
    }
    words(guess)
}

pub(super) fn below(word: RadiusWordsV1) -> RadiusWordsV1 {
    words(f64::from_bits(approximate(word).to_bits() - 1))
}

pub(super) fn minimal(
    packet: &PiecewiseCellWordsV1,
    external: &External,
    references: &[PortReferenceV2; 3],
) -> AllowanceCandidates {
    let targets = targets(packet, external, references);
    let defect_root = upper_root(&targets.defect);
    let spread_root = upper_root(&targets.spread);
    let gyro_root = upper_root(&targets.gyro);
    let mass_root = upper_root(&targets.mass);
    let roots = [defect_root, spread_root, gyro_root, mass_root];
    let sum: Q = roots.iter().map(|root| exact(*root)).sum();
    let guess: f64 = roots.iter().map(|root| approximate(*root)).sum();
    AllowanceCandidates {
        defect_root,
        spread_root,
        gyro_root,
        mass_root,
        allowance: upper(&sum, guess),
    }
}

pub(super) fn own_load(packet: &PiecewiseCellWordsV1) -> External {
    [0, 1].map(|end| [0, 1, 2].map(|mode| packet.endpoint_load[end][mode][0]))
}

/// The two-term reference law.
pub(super) fn reference(
    reactive: f64,
    slope: f64,
    spread: f64,
    wave: RadiusWordsV1,
) -> PortReferenceV2 {
    PortReferenceV1 {
        reactive: reactive.to_bits(),
        slope: slope.to_bits(),
        spread: words(spread),
        wave_number: wave,
    }
    .into()
}

/// The reference mass word nearest `rho_a / q` and the smallest tolerance word
/// covering the exact added mass.
pub(super) fn with_mass(
    packet: &PiecewiseCellWordsV1,
    air: f64,
    mut reference: PortReferenceV2,
    mode: usize,
) -> PortReferenceV2 {
    let n = WAVES[mode];
    let base = f64::from_bits(packet.parameters[5]);
    let wave = base * ((n[0] * n[0] + n[1] * n[1]) as f64).sqrt();
    reference.mass = (air / wave).to_bits();
    covered(packet, air.to_bits(), reference, mode)
}

/// The smallest tolerance word covering the exact added mass from the
/// reference mass word.
pub(super) fn covered(
    packet: &PiecewiseCellWordsV1,
    air: u64,
    mut reference: PortReferenceV2,
    mode: usize,
) -> PortReferenceV2 {
    // Rounding the mass word errs by about one unit in its last place.
    let start = f64::from_bits(reference.mass) * f64::EPSILON;
    let mut covers = |tolerance: u64| {
        reference.mass_spread = words(f64::from_bits(tolerance));
        mass_covers(packet, air, &reference, mode)
    };
    if covers(0) {
        reference.mass_spread = RadiusWordsV1::ZERO;
        return reference;
    }
    let mut high = start.max(f64::MIN_POSITIVE);
    while !covers(high.to_bits()) {
        high *= 2.0;
    }
    // Positive binary64 words are ordered as their bit patterns.
    let (mut low, mut high) = (0_u64, high.to_bits());
    while high - low > 1 {
        let middle = low + (high - low) / 2;
        if covers(middle) {
            high = middle;
        } else {
            low = middle;
        }
    }
    reference.mass_spread = words(f64::from_bits(high));
    reference
}

fn synthetic(heights: [[f64; 2]; 3], loads: [f64; 2]) -> PiecewiseCellWordsV1 {
    let mut packet = empty(BENCHMARK, 0.5);
    for (phase, &initial) in heights[0].iter().enumerate() {
        packet.source[0].height[phase] = initial.to_bits();
        packet.stages[0][0].height[phase] = heights[1][phase].to_bits();
        packet.stages[1][0].height[phase] = heights[2][phase].to_bits();
        packet.source[2].height[phase] = (0.5 * heights[2][phase]).to_bits();
        packet.stages[1][2].height[phase] = (-0.25 * initial).to_bits();
    }
    packet.endpoint_load[0][0][0][0] = loads[0].to_bits();
    packet.endpoint_load[1][0][0][1] = loads[1].to_bits();
    packet
}

#[test]
fn thresholds_are_the_exact_roots_of_the_two_moments() {
    let packet = synthetic(
        [[0.01, -0.004], [0.012, 0.001], [0.009, 0.006]],
        [0.5, -0.25],
    );
    let q = wave_numbers();
    let references = [
        reference(-25.0, 5.145, 2.0, q[0]),
        reference(0.0, 0.0, 0.0, q[1]),
        reference(-7.0, 1.47, 0.5, q[2]),
    ];
    let mut external = own_load(&packet);
    external[1][0][0] = 0.75_f64.to_bits();
    external[0][2][1] = (-0.125_f64).to_bits();
    let candidates = minimal(&packet, &external, &references);
    let result =
        evaluate_port_allowance(&packet, &external, NO_AIR, &references, &candidates).unwrap();
    assert_eq!(result.radius().words(), candidates.allowance);

    let short = AllowanceCandidates {
        defect_root: below(candidates.defect_root),
        ..candidates
    };
    assert!(matches!(
        evaluate_port_allowance(&packet, &external, NO_AIR, &references, &short),
        Err(AllowanceRefusal::InsufficientDefectRoot)
    ));
    let narrow = AllowanceCandidates {
        spread_root: below(candidates.spread_root),
        ..candidates
    };
    assert!(matches!(
        evaluate_port_allowance(&packet, &external, NO_AIR, &references, &narrow),
        Err(AllowanceRefusal::InsufficientSpreadRoot)
    ));
    let low = AllowanceCandidates {
        allowance: below(candidates.allowance),
        ..candidates
    };
    assert!(matches!(
        evaluate_port_allowance(&packet, &external, NO_AIR, &references, &low),
        Err(AllowanceRefusal::InsufficientAllowance)
    ));

    // A packet describing other waves is refused before any moment is read.
    let mut foreign = packet.clone();
    foreign.integer_waves[0] = [4, 0];
    assert!(matches!(
        evaluate_port_allowance(&foreign, &external, NO_AIR, &references, &candidates),
        Err(AllowanceRefusal::WaveDescriptor)
    ));

    // A wave-number word below q on the oblique wave.
    let mut uncovered = references;
    uncovered[2].wave_number = words(1.565);
    assert!(matches!(
        evaluate_port_allowance(&packet, &external, NO_AIR, &uncovered, &candidates),
        Err(AllowanceRefusal::InsufficientWaveNumber(2))
    ));
}

#[test]
fn a_reference_solved_under_its_own_feedback_has_no_defect() {
    // Affine height and a cell load equal to the external load minus the
    // feedback on that height: the defect vanishes identically.
    let mut packet = empty(BENCHMARK, 0.5);
    let (reactive, slope): (f64, f64) = (-24.0, 6.0);
    // Affine height through the nodes theta = 0, 1/3, 1.
    packet.source[0].height = [0.0_f64.to_bits(), 0.0_f64.to_bits()];
    packet.stages[0][0].height = [1.0_f64.to_bits(), (-2.0_f64).to_bits()];
    packet.stages[1][0].height = [3.0_f64.to_bits(), (-6.0_f64).to_bits()];
    let height_end: [f64; 2] = [3.0, -6.0];
    let external_end: [f64; 2] = [2.0, 1.0];
    let q = wave_numbers();
    let references = [
        reference(reactive, slope, 0.0, q[0]),
        reference(0.0, 0.0, 0.0, q[1]),
        reference(0.0, 0.0, 0.0, q[2]),
    ];
    let mut external = own_load(&packet);
    for phase in 0..2 {
        external[1][0][phase] = external_end[phase].to_bits();
        let turned = if phase == 0 {
            height_end[1]
        } else {
            -height_end[0]
        };
        packet.endpoint_load[1][0][0][phase] =
            (external_end[phase] - reactive * height_end[phase] - slope * turned).to_bits();
    }
    let zero = AllowanceCandidates {
        defect_root: RadiusWordsV1::ZERO,
        spread_root: RadiusWordsV1::ZERO,
        gyro_root: RadiusWordsV1::ZERO,
        mass_root: RadiusWordsV1::ZERO,
        allowance: RadiusWordsV1::ZERO,
    };
    let result = evaluate_port_allowance(&packet, &external, NO_AIR, &references, &zero).unwrap();
    assert!(result.radius().is_zero());
    let inflated = AllowanceCandidates {
        defect_root: words(1.0e-9),
        allowance: words(1.0e-9),
        ..zero
    };
    assert!(matches!(
        evaluate_port_allowance(&packet, &external, NO_AIR, &references, &inflated),
        Err(AllowanceRefusal::Port(PortRefusal::Radius(
            RadiusRefusal::NonzeroForZero
        )))
    ));
}

/// Air density of the benchmark, in kg/m^3.
const AIR: f64 = 1.225;
/// Benchmark gyroscopic coefficient `2 rho_a V_eff` at 10 m/s, in Pa s/m.
const GYRO: f64 = 17.678492;
/// Poloidal coordinates of the top hat, an interior hat and the first two
/// bubbles of the top element.
const TOP_HAT: usize = 8;
const INNER_HAT: usize = 3;
const FIRST_BUBBLE: usize = 9 + 5 * 8;

/// A synthetic cell whose modes 0 and 2 move, with a quadratic surface
/// velocity from hats and bubbles.
fn moving(
    heights: [[f64; 2]; 3],
    loads: [f64; 2],
    poloidal: [[f64; 4]; 3],
) -> PiecewiseCellWordsV1 {
    let mut packet = synthetic(heights, loads);
    let coordinates = [TOP_HAT, INNER_HAT, FIRST_BUBBLE, FIRST_BUBBLE + 1];
    for (node, values) in poloidal.iter().enumerate() {
        for (k, &coordinate) in coordinates.iter().enumerate() {
            let words = if node == 0 {
                &mut packet.source
            } else {
                &mut packet.stages[node - 1]
            };
            words[0].poloidal[coordinate][0] = values[k].to_bits();
            words[0].poloidal[coordinate][1] = (-0.5 * values[(k + 1) % 4]).to_bits();
            words[2].poloidal[coordinate][1] = (0.25 * values[k]).to_bits();
        }
    }
    packet
}

/// The three-term law at the benchmark air on modes 0 and 2.
fn three_term(packet: &PiecewiseCellWordsV1) -> [PortReferenceV2; 3] {
    let q = wave_numbers();
    let mut references = [
        reference(-25.0, 5.145, 2.0, q[0]),
        reference(0.0, 0.0, 0.0, q[1]),
        reference(-7.0, 1.47, 0.5, q[2]),
    ];
    for (mode, gyro_spread) in [(0, 0.5), (2, 0.25)] {
        references[mode].gyro = (if mode == 0 { GYRO } else { -0.5 * GYRO }).to_bits();
        references[mode].gyro_spread = words(gyro_spread);
    }
    let massed = [0, 1, 2].map(|mode| with_mass(packet, AIR, references[mode], mode));
    // A wider tolerance than the exact one on mode 0, so that `A` is not tiny.
    let mut massed = massed;
    massed[0].mass_spread = words(0.01);
    massed
}

fn moving_cell() -> PiecewiseCellWordsV1 {
    moving(
        [[0.01, -0.004], [0.012, 0.001], [0.009, 0.006]],
        [0.5, -0.25],
        [
            [0.02, -0.01, 0.004, 0.003],
            [0.015, 0.005, -0.002, 0.001],
            [-0.01, 0.012, 0.003, -0.004],
        ],
    )
}

#[test]
fn three_term_roots_flip_at_their_exact_thresholds() {
    let packet = moving_cell();
    let references = three_term(&packet);
    let air = AIR.to_bits();
    let mut external = own_load(&packet);
    external[1][0][0] = 0.75_f64.to_bits();
    external[0][2][1] = (-0.125_f64).to_bits();
    let candidates = minimal(&packet, &external, &references);
    let targets = targets(&packet, &external, &references);
    assert!(
        [
            &targets.defect,
            &targets.spread,
            &targets.gyro,
            &targets.mass
        ]
        .iter()
        .all(|target| **target > q(0))
    );
    let run = |references: &[PortReferenceV2; 3], candidates: &AllowanceCandidates| {
        evaluate_port_allowance(&packet, &external, air, references, candidates)
    };
    let result = run(&references, &candidates).unwrap();
    assert_eq!(result.radius().words(), candidates.allowance);
    assert_eq!(result.air_density(), air);

    // Each root and the sum, one word below its threshold.
    let below_by = |field: usize| {
        let mut short = candidates;
        let root = [
            &mut short.defect_root,
            &mut short.spread_root,
            &mut short.gyro_root,
            &mut short.mass_root,
            &mut short.allowance,
        ];
        *root[field] = below(*root[field]);
        run(&references, &short)
    };
    assert!(matches!(
        below_by(0),
        Err(AllowanceRefusal::InsufficientDefectRoot)
    ));
    assert!(matches!(
        below_by(1),
        Err(AllowanceRefusal::InsufficientSpreadRoot)
    ));
    assert!(matches!(
        below_by(2),
        Err(AllowanceRefusal::InsufficientGyroRoot)
    ));
    assert!(matches!(
        below_by(3),
        Err(AllowanceRefusal::InsufficientMassRoot)
    ));
    assert!(matches!(
        below_by(4),
        Err(AllowanceRefusal::InsufficientAllowance)
    ));

    // The tolerance must reach the exact added mass `rho_a / q`, irrational
    // on the oblique wave, from either side.
    for mode in [1, 2] {
        let mut tight = references;
        tight[mode].mass_spread = below(references[mode].mass_spread);
        assert!(!mass_covers(&packet, air, &tight[mode], mode));
        assert!(matches!(
            run(&tight, &candidates),
            Err(AllowanceRefusal::AddedMassOutside(m)) if m == mode
        ));
    }
    let mut heavy = references;
    heavy[1].mass = (2.0 * f64::from_bits(references[1].mass)).to_bits();
    heavy[1] = covered(&packet, air, heavy[1], 1);
    let heavy_candidates = minimal(&packet, &external, &heavy);
    assert!(run(&heavy, &heavy_candidates).is_ok());
    let mut tight = heavy;
    tight[1].mass_spread = below(heavy[1].mass_spread);
    assert!(matches!(
        run(&tight, &heavy_candidates),
        Err(AllowanceRefusal::AddedMassOutside(1))
    ));

    // Sign words.
    let mut negative = references;
    negative[2].mass = (-0.0_f64).to_bits();
    assert!(matches!(
        run(&negative, &candidates),
        Err(AllowanceRefusal::NegativeAddedMass(2))
    ));
    for word in [(-AIR).to_bits(), (-0.0_f64).to_bits()] {
        assert!(matches!(
            evaluate_port_allowance(&packet, &external, word, &references, &candidates),
            Err(AllowanceRefusal::NegativeAirDensity)
        ));
    }
    // Without the air the added mass of the reference is refused.
    assert!(matches!(
        evaluate_port_allowance(&packet, &external, NO_AIR, &references, &candidates),
        Err(AllowanceRefusal::AddedMassOutside(0))
    ));
}

#[test]
fn the_surface_velocity_is_the_poloidal_trace_not_the_height_rate() {
    // Moving heights, no poloidal field: `v = a = 0`, whatever `d eta / dt`.
    let packet = synthetic(
        [[0.01, -0.004], [0.012, 0.001], [0.009, 0.006]],
        [0.5, -0.25],
    );
    let references = three_term(&packet);
    let external = own_load(&packet);
    let still = targets(&packet, &external, &references);
    assert_eq!((still.gyro, still.mass), (q(0), q(0)));
    let candidates = minimal(&packet, &external, &references);
    assert_eq!(candidates.gyro_root, RadiusWordsV1::ZERO);
    assert_eq!(candidates.mass_root, RadiusWordsV1::ZERO);
    let air = AIR.to_bits();
    assert!(evaluate_port_allowance(&packet, &external, air, &references, &candidates).is_ok());
    // The gyroscopic and added-mass loads leave the defect of the two-term law.
    let two_term = references.map(|reference| PortReferenceV2 {
        gyro: 0,
        mass: 0,
        gyro_spread: RadiusWordsV1::ZERO,
        mass_spread: RadiusWordsV1::ZERO,
        ..reference
    });
    assert_eq!(
        minimal(&packet, &external, &two_term).defect_root,
        candidates.defect_root
    );
    for inflated in [
        AllowanceCandidates {
            gyro_root: words(1.0e-12),
            ..candidates
        },
        AllowanceCandidates {
            mass_root: words(1.0e-12),
            ..candidates
        },
    ] {
        assert!(matches!(
            evaluate_port_allowance(&packet, &external, air, &references, &inflated),
            Err(AllowanceRefusal::Port(PortRefusal::Radius(
                RadiusRefusal::NonzeroForZero
            )))
        ));
    }

    // A top hat of one, held over the cell, is a surface velocity of half the
    // top element width. Heights rising at that velocity close the kinematic
    // charge exactly: the trace has the scale of the kinematic charge.
    let duration = 0.75;
    let mut kinematic = empty(BENCHMARK, duration);
    let rise = duration / 8192.0;
    let heights = [0.0, rise / 3.0, rise];
    for (node, &height) in heights.iter().enumerate() {
        let words = if node == 0 {
            &mut kinematic.source
        } else {
            &mut kinematic.stages[node - 1]
        };
        words[0].poloidal[TOP_HAT][0] = 1.0_f64.to_bits();
        words[0].height[0] = height.to_bits();
    }
    assert_eq!(width(8) / q(2), Q::new(BigInt::from(1), BigInt::from(8192)));
    let charge = evaluate_cell(&kinematic, &DualNodeWords::ZERO).unwrap();
    assert_eq!(ratio(charge.kinematic()), q(0));
    assert_eq!(
        velocity(&kinematic, 0, 0),
        [Q::new(BigInt::from(1), BigInt::from(8192)), q(0), q(0)]
    );
    let q = wave_numbers();
    let mut gyroscopic = [0, 1, 2].map(|mode| reference(0.0, 0.0, 0.0, q[mode]));
    gyroscopic[0].gyro_spread = words(2.0);
    let external = own_load(&kinematic);
    let candidates = minimal(&kinematic, &external, &gyroscopic);
    let traced = targets(&kinematic, &external, &gyroscopic);
    assert!(traced.gyro > q_zero() && traced.mass == q_zero());
    let result =
        evaluate_port_allowance(&kinematic, &external, NO_AIR, &gyroscopic, &candidates).unwrap();
    assert_eq!(result.radius().words(), candidates.gyro_root);
    let short = AllowanceCandidates {
        gyro_root: below(candidates.gyro_root),
        ..candidates
    };
    assert!(matches!(
        evaluate_port_allowance(&kinematic, &external, NO_AIR, &gyroscopic, &short),
        Err(AllowanceRefusal::InsufficientGyroRoot)
    ));
}

/// Coefficients of one node of a packet, in floating point.
fn node_values(packet: &PiecewiseCellWordsV1, node: usize) -> [PiecewiseModeCoefficients; 3] {
    let words = if node == 0 {
        &packet.source
    } else {
        &packet.stages[node - 1]
    };
    words.map(|mode| PiecewiseModeCoefficients {
        poloidal: mode.poloidal.map(|phase| phase.map(f64::from_bits)),
        transverse: mode.transverse.map(|phase| phase.map(f64::from_bits)),
        height: mode.height.map(f64::from_bits),
    })
}

#[test]
fn the_surface_trace_matches_the_floating_field_on_the_actual_stepper() {
    let held: Normal = [[40.0, 0.0], [0.0, 0.0], [0.0, 15.0]];
    let cells = run(&[[[0.0; 2]; 3], held, held], 0.25);
    let packet = &cells[1].packet;
    let mut budget = Budget::new(1 << 40);
    let operator = PiecewiseOperator::new(
        Parameters::new(BENCHMARK).unwrap(),
        PiecewiseFlowLimits::default(),
        &mut budget,
    )
    .unwrap();
    let q = wave_numbers();
    let mut compared = 0;
    for mode in [0, 2] {
        for phase in 0..2 {
            let exact_curve = velocity(packet, mode, phase);
            let floating: [Q; 3] = [0, 1, 2].map(|node| {
                let values = node_values(packet, node);
                let top = operator.field(&values, mode, phase, 8, 1.0).unwrap();
                Q::from_float(top.w).unwrap()
            });
            let floating_curve = interpolate(floating);
            let (exact_square, floating_square) =
                (integral(&exact_curve), integral(&floating_curve));
            if exact_square == q_zero() {
                continue;
            }
            let error = ratio_to_f64(&((&exact_square - &floating_square) / &exact_square));
            assert!(error.abs() < 1.0e-9, "mode {mode} phase {phase}: {error:e}");
            compared += 1;
        }
    }
    assert!(compared >= 2);
    // The kernel's gyroscopic root is the oracle's on the stepper's cell.
    let mut gyroscopic = [0, 1, 2].map(|mode| reference(0.0, 0.0, 0.0, q[mode]));
    gyroscopic[0].gyro_spread = words(1.0);
    gyroscopic[2].gyro_spread = words(0.5);
    let external = own_load(packet);
    let candidates = minimal(packet, &external, &gyroscopic);
    assert!(exact(candidates.gyro_root) > q_zero());
    assert!(evaluate_port_allowance(packet, &external, NO_AIR, &gyroscopic, &candidates).is_ok());
    let short = AllowanceCandidates {
        gyro_root: below(candidates.gyro_root),
        ..candidates
    };
    assert!(matches!(
        evaluate_port_allowance(packet, &external, NO_AIR, &gyroscopic, &short),
        Err(AllowanceRefusal::InsufficientGyroRoot)
    ));
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(32))]

    /// Acceptance is exactly the conjunction of the three rational inequalities.
    #[test]
    fn acceptance_matches_the_rational_oracle(
        heights in prop::array::uniform3(prop::array::uniform2(-0.05_f64..0.05)),
        loads in prop::array::uniform2(-2.0_f64..2.0),
        outer in prop::array::uniform2(-2.0_f64..2.0),
        reactive in -40.0_f64..40.0,
        slope in -10.0_f64..10.0,
        spread in 0.0_f64..5.0,
        slack in prop::array::uniform3(-1.0e-3_f64..1.0e-3),
    ) {
        let packet = synthetic(heights, loads);
        let q = wave_numbers();
        let references = [
            reference(reactive, slope, spread, q[0]),
            reference(0.5 * reactive, -slope, 0.0, q[1]),
            reference(0.0, 0.25 * slope, 0.5 * spread, q[2]),
        ];
        let mut external = own_load(&packet);
        external[0][0][1] = outer[0].to_bits();
        external[1][2][0] = outer[1].to_bits();
        let Targets { defect, spread: wide, .. } = targets(&packet, &external, &references);
        let base = minimal(&packet, &external, &references);
        let candidates = AllowanceCandidates {
            defect_root: words(approximate(base.defect_root) * (1.0 + slack[0])),
            spread_root: words(approximate(base.spread_root) * (1.0 + slack[1])),
            allowance: words(approximate(base.allowance) * (1.0 + slack[2])),
            ..base
        };
        let first = exact(candidates.defect_root);
        let second = exact(candidates.spread_root);
        let expected = &first * &first >= defect
            && &second * &second >= wide
            && exact(candidates.allowance) >= &first + &second
            && (wide > q_zero() || candidates.spread_root.significand == 0);
        let actual = evaluate_port_allowance(&packet, &external, NO_AIR, &references, &candidates);
        prop_assert_eq!(actual.is_ok(), expected, "{:?}", actual.err());
    }

    /// Under the three-term law acceptance is exactly the conjunction of the
    /// added-mass rows and the five rational inequalities.
    #[test]
    fn three_term_acceptance_matches_the_rational_oracle(
        poloidal in prop::array::uniform3(prop::array::uniform4(-0.03_f64..0.03)),
        gyro in prop::array::uniform3(-30.0_f64..30.0),
        gyro_spread in prop::array::uniform3(0.0_f64..2.0),
        // Relative offsets of the reference mass and of its tolerance.
        offset in prop::array::uniform3(-0.02_f64..0.02),
        tolerance in prop::array::uniform3(0.0_f64..0.06),
        air in prop::option::weighted(0.8, 0.0_f64..3.0),
        slack in prop::array::uniform5(-2.5e-4_f64..1.0e-3),
    ) {
        let packet = moving(
            [[0.01, -0.004], [0.012, 0.001], [0.009, 0.006]],
            [0.5, -0.25],
            poloidal,
        );
        let density = air.unwrap_or(0.0);
        let word = density.to_bits();
        let mut references = three_term(&packet);
        for mode in 0..3 {
            references[mode].gyro = gyro[mode].to_bits();
            references[mode].gyro_spread = words(gyro_spread[mode]);
            let nearest = with_mass(&packet, density, references[mode], mode);
            let exact_mass = f64::from_bits(nearest.mass);
            references[mode].mass = (exact_mass * (1.0 + offset[mode])).to_bits();
            references[mode].mass_spread = words(exact_mass * tolerance[mode]);
        }
        let external = own_load(&packet);
        let goal = targets(&packet, &external, &references);
        let base = minimal(&packet, &external, &references);
        let candidates = AllowanceCandidates {
            defect_root: words(approximate(base.defect_root) * (1.0 + slack[0])),
            spread_root: words(approximate(base.spread_root) * (1.0 + slack[1])),
            gyro_root: words(approximate(base.gyro_root) * (1.0 + slack[2])),
            mass_root: words(approximate(base.mass_root) * (1.0 + slack[3])),
            allowance: words(approximate(base.allowance) * (1.0 + slack[4])),
        };
        let roots = [
            (candidates.defect_root, &goal.defect),
            (candidates.spread_root, &goal.spread),
            (candidates.gyro_root, &goal.gyro),
            (candidates.mass_root, &goal.mass),
        ];
        let sum: Q = roots.iter().map(|(root, _)| exact(*root)).sum();
        let expected = (0..3).all(|mode| mass_covers(&packet, word, &references[mode], mode))
            && roots.iter().all(|(root, target)| {
                exact(*root) * exact(*root) >= **target
                    && (**target > q_zero() || root.significand == 0)
            })
            && exact(candidates.allowance) >= sum;
        let actual = evaluate_port_allowance(&packet, &external, word, &references, &candidates);
        prop_assert_eq!(actual.is_ok(), expected, "{:?}", actual.err());
    }
}

fn q_zero() -> Q {
    q(0)
}

pub(super) type Normal = [[f64; 2]; 3];

pub(super) struct Solved {
    pub(super) packet: PiecewiseCellWordsV1,
    pub(super) dual: DualNodeWords,
}

/// The actual T9 stepper from rest under normal loads affine between nodes,
/// with the proposer's dual certificate of every cell.
pub(super) fn run(loads: &[Normal], duration: f64) -> Vec<Solved> {
    let mut budget = Budget::new(1 << 60);
    let limits = PiecewiseFlowLimits::default();
    let charge_limits = PiecewiseChargeLimits::default();
    let operator =
        PiecewiseOperator::new(Parameters::new(BENCHMARK).unwrap(), limits, &mut budget).unwrap();
    let plan = PiecewiseRadauPlan::new(&operator, duration, limits, &mut budget).unwrap();
    let dual_plan = PiecewiseDualPlan::new(&operator, charge_limits, &mut budget).unwrap();
    let traction = |normal: Normal| {
        let mut load = [Traction::ZERO; 3];
        for mode in 0..3 {
            load[mode].normal = normal[mode];
        }
        load
    };
    let mut state = operator.rest(0.0).unwrap();
    let mut cells = Vec::new();
    for cell in 0..loads.len() - 1 {
        let forcing = operator
            .traction_cell(
                cell as f64 * duration,
                duration,
                traction(loads[cell]),
                traction(loads[cell + 1]),
            )
            .unwrap();
        let pending = state.prepare(&plan, &forcing, limits, &mut budget).unwrap();
        let packet = pending.receipt().capture();
        let dual = dual_plan
            .propose(pending.receipt(), charge_limits, &mut budget)
            .unwrap();
        cells.push(Solved { packet, dual });
        pending.commit();
    }
    cells
}

pub(super) fn bits(normal: Normal) -> [[u64; 2]; 3] {
    normal.map(|mode| mode.map(f64::to_bits))
}

/// Node heights of a run: rest, then the end of every cell.
pub(super) fn node_heights(cells: &[Solved]) -> Vec<Normal> {
    let mut nodes = vec![[[0.0; 2]; 3]];
    for cell in cells {
        nodes.push([0, 1, 2].map(|mode| cell.packet.stages[1][mode].height.map(f64::from_bits)));
    }
    nodes
}

/// External loads minus the feedback `(Hc + G J) eta` at every node.
pub(super) fn fed(outer: &[Normal], heights: &[Normal], law: &[(f64, f64); 3]) -> Vec<Normal> {
    outer
        .iter()
        .zip(heights)
        .map(|(load, height)| {
            [0, 1, 2].map(|mode| {
                let (reactive, slope) = law[mode];
                [
                    load[mode][0] - (reactive * height[mode][0] + slope * height[mode][1]),
                    load[mode][1] - (reactive * height[mode][1] - slope * height[mode][0]),
                ]
            })
        })
        .collect()
}

struct History {
    plain: f64,
    once: f64,
    twice: f64,
    prescribed: f64,
    coupled: f64,
}

/// Three iterates of the actual stepper and the checked radius histories.
fn history(duration: f64, cells: usize, rate: f64) -> History {
    // External normal load: a ramp over the first cell, then held.
    let held: Normal = [[40.0, 0.0], [0.0, 0.0], [0.0, 15.0]];
    let mut outer = vec![[[0.0; 2]; 3]];
    outer.extend(std::iter::repeat_n(held, cells));
    let q = wave_numbers();
    // Reference response near 20 m/s: reactive estimate and slope coefficient.
    let law: [(f64, f64); 3] = [(-160.0, 14.4), (0.0, 0.0), (-60.0, 6.4)];
    let references = [0, 1, 2].map(|mode| reference(law[mode].0, law[mode].1, 0.0, q[mode]));
    let external = |cell: usize| -> External { [bits(outer[cell]), bits(outer[cell + 1])] };
    let total = |cells: &[Solved]| -> f64 {
        cells
            .iter()
            .enumerate()
            .map(|(cell, solved)| {
                let packet = &solved.packet;
                let candidates = minimal(packet, &external(cell), &references);
                evaluate_port_allowance(packet, &external(cell), NO_AIR, &references, &candidates)
                    .unwrap();
                approximate(candidates.allowance)
            })
            .sum()
    };

    // Iterate 0 ignores the feedback: the whole feedback is defect.
    let zeroth = run(&outer, duration);
    let plain = total(&zeroth);
    // Later iterates load each cell with the feedback of the previous iterate.
    let first = run(&fed(&outer, &node_heights(&zeroth), &law), duration);
    let once = total(&first);
    let second = run(&fed(&outer, &node_heights(&first), &law), duration);
    let twice = total(&second);

    // The checked allowances close a wind-coupled radius history on iterate 2.
    let mut corners = slope_corners(0.588);
    for mode in 0..3 {
        corners[mode].height_response = words(f64::hypot(law[mode].0, law[mode].1));
    }
    let x = rate * duration;
    let growth = words(1.0 + x + 1.01 * x * x);
    let mut coupled = DimensionalRadius::ZERO;
    let mut prescribed = DimensionalRadius::ZERO;
    for (cell, solved) in second.iter().enumerate() {
        let packet = &solved.packet;
        let charge = evaluate_cell(packet, &solved.dual).unwrap();
        let own = propose_radius(&prescribed, packet.duration, &charge).unwrap();
        prescribed = evaluate_radius(&prescribed, packet.duration, &charge, &own)
            .unwrap()
            .radius();
        let allowed = minimal(packet, &external(cell), &references);
        let allowance =
            evaluate_port_allowance(packet, &external(cell), NO_AIR, &references, &allowed)
                .unwrap();
        let step = super::port::Cell {
            packet: packet.clone(),
            charge: charge.clone(),
        };
        let mut candidates = PortCandidates {
            rate: words(rate),
            growth,
            ..unforced(&step, &coupled)
        };
        candidates.next = amplified(&candidates, approximate(allowed.allowance));
        coupled = evaluate_port_radius(
            &coupled,
            &packet.parameters,
            packet.duration,
            &charge,
            &corners,
            &allowance.radius(),
            &candidates,
        )
        .unwrap()
        .radius();
    }
    History {
        plain,
        once,
        twice,
        prescribed: approximate(prescribed.words()),
        coupled: approximate(coupled.words()),
    }
}

#[test]
fn picard_feedback_on_the_actual_stepper_closes_a_wind_coupled_history() {
    let rate = 0.03;
    let result = history(0.25, 8, rate);
    // The plain defect is the whole feedback; an iterate leaves its
    // interpolation error, second order in the cell duration.
    assert!(result.once < 0.5 * result.plain);
    assert!(result.twice < 0.25 * result.plain);
    assert!(result.coupled >= result.prescribed);
    let growth = (rate * 2.0_f64).exp() * 1.001;
    assert!(result.coupled <= growth * (result.prescribed + result.twice));
}

/// Finer cells. Prints the numbers quoted in the notes.
#[test]
#[ignore = "about a minute"]
fn picard_history_at_fine_cells() {
    for (duration, cells) in [(0.125, 16), (0.0625, 32), (0.03125, 64)] {
        let result = history(duration, cells, 0.03);
        eprintln!(
            "D = {duration}: allowance {:e} plain, {:e}, {:e}; radius {:e} prescribed, {:e} coupled",
            result.plain, result.once, result.twice, result.prescribed, result.coupled
        );
        assert!(result.twice < 0.25 * result.plain);
    }
}
