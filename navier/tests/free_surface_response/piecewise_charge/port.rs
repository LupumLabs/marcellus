use super::*;
use navier::free_surface::response::piecewise_flow::charge::radius::{
    DimensionalRadius, RadiusRefusal, RadiusWordsV1,
    kernel::{
        evaluate_radius,
        port::{PortCandidates, PortCornerV1, PortRefusal, evaluate_port_radius},
    },
    propose_radius,
};
use proptest::prelude::*;
use std::sync::LazyLock;

/// h, rho, mu, g, gamma, k0 of the three-wave benchmark.
pub(super) const BENCHMARK: [f64; 6] = [1.0, 1000.0, 0.001, 9.81, 0.072, 0.7];

/// Exact canonical words of a nonnegative binary64 value.
pub(super) fn words(value: f64) -> RadiusWordsV1 {
    assert!(value.is_finite() && value >= 0.0);
    if value == 0.0 {
        return RadiusWordsV1::ZERO;
    }
    let bits = value.to_bits();
    let field = ((bits >> 52) & 0x7ff) as i32;
    let fraction = bits & ((1_u64 << 52) - 1);
    let (mantissa, power) = if field == 0 {
        (fraction, -1074)
    } else {
        (fraction | (1_u64 << 52), field - 1075)
    };
    let shift = mantissa.leading_zeros();
    RadiusWordsV1 {
        significand: mantissa << shift,
        exponent: power - shift as i32,
    }
}

pub(super) fn exact(words: RadiusWordsV1) -> Q {
    let significand = Q::from_integer(BigInt::from(words.significand));
    let scale = Q::from_integer(BigInt::from(1) << words.exponent.unsigned_abs() as usize);
    if words.exponent >= 0 {
        significand * scale
    } else {
        significand / scale
    }
}

pub(super) fn approximate(words: RadiusWordsV1) -> f64 {
    words.significand as f64 * 2.0_f64.powi(words.exponent)
}

/// Smallest binary64 word at or above an exact value, searched from a guess.
pub(super) fn upper(value: &Q, mut guess: f64) -> RadiusWordsV1 {
    while guess > 0.0 && &exact(words(guess)) >= value {
        guess = f64::from_bits(guess.to_bits() - 1);
    }
    while &exact(words(guess)) < value {
        guess = f64::from_bits(guess.to_bits() + 1);
    }
    words(guess)
}

pub(super) fn admitted(value: f64) -> DimensionalRadius {
    DimensionalRadius::admit(words(value)).unwrap()
}

pub(super) struct Cell {
    pub(super) packet: PiecewiseCellWordsV1,
    pub(super) charge: ExactCellCharge,
}

pub(super) fn cell(duration: f64) -> Cell {
    let mut packet = empty(BENCHMARK, duration);
    packet.stages[0][0].height[0] = 1.0_f64.to_bits();
    packet.stages[1][0].height[0] = 3.0_f64.to_bits();
    let charge = evaluate_cell(&packet, &DualNodeWords::ZERO).unwrap();
    Cell { packet, charge }
}

static SECOND: LazyLock<Cell> = LazyLock::new(|| cell(1.0));

/// Wave-number words: the first two are exact, the oblique one is rounded up.
pub(super) fn wave_numbers() -> [RadiusWordsV1; 3] {
    [words(0.7), words(0.7 * 2.0), words(1.5653)]
}

/// Slope corners at friction stress `tau` for `sigma / tau <= 50` along the
/// wind and `50 / 5` on the oblique wave. The crosswind wave has no input.
pub(super) fn slope_corners(tau: f64) -> [PortCornerV1; 3] {
    let q = wave_numbers();
    let response = [50.0 * tau * 0.7, 0.0, 10.0 * tau * 1.5653];
    [0, 1, 2].map(|mode| PortCornerV1 {
        height_response: words(response[mode]),
        velocity_response: RadiusWordsV1::ZERO,
        wave_number: q[mode],
    })
}

/// Independent exact statement of the three acceptance inequalities.
struct Oracle {
    density: Q,
    weight: Q,
    tension: Q,
    base_square: Q,
}

impl Oracle {
    fn new(parameters: &[u64; 6]) -> Self {
        let density = word(parameters[1]);
        Self {
            weight: &density * word(parameters[3]),
            density,
            tension: word(parameters[4]),
            base_square: word(parameters[5]) * word(parameters[5]),
        }
    }

    fn wave_square(&self, mode: usize) -> Q {
        let n = WAVES[mode];
        &self.base_square * q((n[0] * n[0] + n[1] * n[1]) as i64)
    }

    fn covers(&self, mode: usize, corner: &PortCornerV1) -> bool {
        let wave = exact(corner.wave_number);
        &wave * &wave >= self.wave_square(mode)
    }

    fn rate(&self, mode: usize, corner: &PortCornerV1, rate: &Q) -> bool {
        let wave = exact(corner.wave_number);
        let restoring = &self.weight + &self.tension * self.wave_square(mode);
        let response = exact(corner.height_response);
        let demand = &response * &response * &wave;
        let shifted = rate * &self.density + exact(corner.velocity_response) * &wave;
        q(4) * rate * shifted * restoring >= demand
    }

    fn growth_target(rate: &Q, duration: &Q) -> Option<Q> {
        let x = rate * duration;
        (x <= q(1)).then(|| q(1) + &x + &x * &x)
    }

    fn accepts(
        &self,
        corners: &[PortCornerV1; 3],
        duration: &Q,
        roots: &Q,
        allowance: &Q,
        candidates: &PortCandidates,
    ) -> bool {
        let rate = exact(candidates.rate);
        let growth = exact(candidates.growth);
        (0..3)
            .all(|mode| self.covers(mode, &corners[mode]) && self.rate(mode, &corners[mode], &rate))
            && Self::growth_target(&rate, duration).is_some_and(|target| growth >= target)
            && exact(candidates.next) >= growth * (roots + allowance)
    }
}

pub(super) fn unforced(cell: &Cell, prior: &DimensionalRadius) -> PortCandidates {
    let step = propose_radius(prior, cell.packet.duration, &cell.charge).unwrap();
    PortCandidates {
        rate: RadiusWordsV1::ZERO,
        growth: words(1.0),
        combined_root: step.combined_root,
        kinematic_root: step.kinematic_root,
        next: step.next,
    }
}

pub(super) fn roots(candidates: &PortCandidates) -> Q {
    exact(candidates.combined_root) + exact(candidates.kinematic_root)
}

fn amplified_guess(candidates: &PortCandidates, allowance: f64) -> f64 {
    approximate(candidates.growth)
        * (approximate(candidates.combined_root)
            + approximate(candidates.kinematic_root)
            + allowance)
}

pub(super) fn amplified(candidates: &PortCandidates, allowance: f64) -> RadiusWordsV1 {
    upper(
        &(exact(candidates.growth) * (roots(candidates) + exact(words(allowance)))),
        amplified_guess(candidates, allowance),
    )
}

#[test]
fn silent_port_reduces_to_the_unforced_step() {
    let cell = &*SECOND;
    let prior = admitted(0.25);
    let candidates = unforced(cell, &prior);
    let corners = wave_numbers().map(PortCornerV1::silent);
    let plain = evaluate_radius(
        &prior,
        cell.packet.duration,
        &cell.charge,
        &propose_radius(&prior, cell.packet.duration, &cell.charge).unwrap(),
    )
    .unwrap();
    let port = evaluate_port_radius(
        &prior,
        &cell.packet.parameters,
        cell.packet.duration,
        &cell.charge,
        &corners,
        &DimensionalRadius::ZERO,
        &candidates,
    )
    .unwrap();
    assert_eq!(port.radius().words(), plain.radius().words());
    assert_eq!(port.rate(), RadiusWordsV1::ZERO);

    // Any response refuses a zero rate.
    let mut loud = corners;
    loud[2].height_response = words(1.0e-9);
    assert!(matches!(
        evaluate_port_radius(
            &prior,
            &cell.packet.parameters,
            cell.packet.duration,
            &cell.charge,
            &loud,
            &DimensionalRadius::ZERO,
            &candidates,
        ),
        Err(PortRefusal::InsufficientRate(2))
    ));
}

#[test]
fn benchmark_rate_growth_and_step_flip_at_their_exact_thresholds() {
    let cell = &*SECOND;
    let oracle = Oracle::new(&cell.packet.parameters);
    let prior = admitted(0.25);
    let allowance = 0.008_620_31;
    // 20 m/s with the declared drag: tau = rho_a u*^2 = 0.588 Pa.
    let corners = slope_corners(0.588);
    let base = unforced(cell, &prior);
    let run = |candidates: &PortCandidates| {
        evaluate_port_radius(
            &prior,
            &cell.packet.parameters,
            cell.packet.duration,
            &cell.charge,
            &corners,
            &admitted(allowance),
            candidates,
        )
    };
    let with = |rate: f64, growth: f64| {
        let mut candidates = PortCandidates {
            rate: words(rate),
            growth: words(growth),
            ..base
        };
        candidates.next = amplified(&candidates, allowance);
        candidates
    };

    // Deep trace constant: |G| sqrt(q / rho) / (2 sqrt(R)) is 2.7488e-3 on (1,0).
    let accepted = with(0.002_75, 1.002_76);
    let result = run(&accepted).unwrap();
    assert_eq!(result.radius().words(), accepted.next);
    assert_eq!(result.rate(), accepted.rate);
    assert!(matches!(
        run(&with(0.002_74, 1.002_76)),
        Err(PortRefusal::InsufficientRate(0))
    ));
    // 1 + x + x^2 at x = 0.00275 is 1.0027575625.
    assert!(matches!(
        run(&with(0.002_75, 1.002_757)),
        Err(PortRefusal::InsufficientGrowth)
    ));
    // The binary64 word just below the amplified sum.
    let mut short = accepted;
    short.next = words(f64::from_bits(approximate(accepted.next).to_bits() - 1));
    assert!(matches!(run(&short), Err(PortRefusal::InsufficientNext)));

    // The kernel and the rational oracle agree across the rate threshold.
    let duration = word(cell.packet.duration);
    let allowed = exact(words(allowance));
    let mut flips = 0;
    let mut previous = false;
    for step in 0..40 {
        let candidates = with(0.002_70 + 2.5e-6 * step as f64, 1.002_9);
        let expected = oracle.accepts(
            &corners,
            &duration,
            &roots(&candidates),
            &allowed,
            &candidates,
        );
        assert_eq!(run(&candidates).is_ok(), expected, "rate step {step}");
        flips += usize::from(step > 0 && expected != previous);
        previous = expected;
    }
    assert_eq!(flips, 1);
    assert!(previous);
}

#[test]
fn velocity_coefficient_lowers_the_admitted_rate() {
    let cell = &*SECOND;
    let prior = admitted(0.25);
    let mut corners = slope_corners(0.588);
    let base = unforced(cell, &prior);
    let candidates = |rate: f64| {
        let mut candidates = PortCandidates {
            rate: words(rate),
            growth: words(1.002_76),
            ..base
        };
        candidates.next = amplified(&candidates, 0.0);
        candidates
    };
    let run = |corners: &[PortCornerV1; 3], rate: f64| {
        evaluate_port_radius(
            &prior,
            &cell.packet.parameters,
            cell.packet.duration,
            &cell.charge,
            corners,
            &DimensionalRadius::ZERO,
            &candidates(rate),
        )
    };
    assert!(matches!(
        run(&corners, 0.002_0),
        Err(PortRefusal::InsufficientRate(0))
    ));
    // beta C = 7e-3 1/s on (1,0): its rate root drops from 2.75e-3 to about
    // 9.5e-4, and the oblique wave, 1.84e-3 without credit, becomes binding.
    corners[0].velocity_response = words(10.0);
    assert!(run(&corners, 0.002_0).is_ok());
    assert!(run(&corners, 0.001_9).is_ok());
    assert!(matches!(
        run(&corners, 0.001_8),
        Err(PortRefusal::InsufficientRate(2))
    ));
    // With credit on both waves the following wave binds again.
    corners[2].velocity_response = words(10.0);
    assert!(run(&corners, 0.001_0).is_ok());
    assert!(matches!(
        run(&corners, 0.000_9),
        Err(PortRefusal::InsufficientRate(0))
    ));
}

#[test]
fn refusals_name_the_failed_premise() {
    let cell = &*SECOND;
    let prior = admitted(0.25);
    let base = unforced(cell, &prior);
    let corners = slope_corners(0.588);
    let run = |parameters: &[u64; 6],
               corners: &[PortCornerV1; 3],
               prior: &DimensionalRadius,
               candidates: &PortCandidates| {
        evaluate_port_radius(
            prior,
            parameters,
            cell.packet.duration,
            &cell.charge,
            corners,
            &DimensionalRadius::ZERO,
            candidates,
        )
    };
    let parameters = cell.packet.parameters;

    // A wave-number word below q, on the oblique wave: 1.565 < 0.7 sqrt 5.
    let mut covered = PortCandidates {
        rate: words(0.002_75),
        growth: words(1.002_76),
        ..base
    };
    covered.next = amplified(&covered, 0.0);
    assert!(run(&parameters, &corners, &prior, &covered).is_ok());
    let mut low = corners;
    low[2].wave_number = words(1.565);
    assert!(matches!(
        run(&parameters, &low, &prior, &covered),
        Err(PortRefusal::InsufficientWaveNumber(2))
    ));

    // rate * D above one.
    let mut fast = PortCandidates {
        rate: words(1.25),
        growth: words(4.0),
        ..base
    };
    fast.next = amplified(&fast, 0.0);
    assert!(matches!(
        run(&parameters, &corners, &prior, &fast),
        Err(PortRefusal::GrowthRange)
    ));

    // Noncanonical words and bad parameters.
    let loose = PortCandidates {
        growth: RadiusWordsV1 {
            significand: 1,
            exponent: 0,
        },
        ..covered
    };
    assert!(matches!(
        run(&parameters, &corners, &prior, &loose),
        Err(PortRefusal::Radius(RadiusRefusal::Noncanonical))
    ));
    let mut negative = parameters;
    negative[1] = (-1000.0_f64).to_bits();
    assert!(matches!(
        run(&negative, &corners, &prior, &covered),
        Err(PortRefusal::NonpositiveParameter)
    ));
    let mut infinite = parameters;
    infinite[4] = f64::INFINITY.to_bits();
    assert!(matches!(
        run(&infinite, &corners, &prior, &covered),
        Err(PortRefusal::NonfiniteParameter)
    ));

    // No inflation of an exactly zero amplified sum.
    let still = empty(BENCHMARK, 1.0);
    let rest = evaluate_cell(&still, &DualNodeWords::ZERO).unwrap();
    let inflated = PortCandidates {
        rate: words(0.002_75),
        growth: words(1.002_76),
        combined_root: RadiusWordsV1::ZERO,
        kinematic_root: RadiusWordsV1::ZERO,
        next: words(1.0),
    };
    assert!(matches!(
        evaluate_port_radius(
            &DimensionalRadius::ZERO,
            &still.parameters,
            still.duration,
            &rest,
            &corners,
            &DimensionalRadius::ZERO,
            &inflated,
        ),
        Err(PortRefusal::Radius(RadiusRefusal::NonzeroForZero))
    ));
}

/// Largest ratio of port work to `2E` over states of the reduced two-phase
/// oscillator `M z'' + R z = -(Hc + G J) z - beta z'`, by direct search. By
/// rotation invariance the height is `(s, 0)`; `2E = M |z'|^2 + R |z|^2 = 1`.
fn searched_work_ratio(mass: f64, restoring: f64, reactive: f64, slope: f64, velocity: f64) -> f64 {
    const GRID: usize = 1500;
    let mut best = 0.0_f64;
    for i in 0..=GRID {
        let theta = std::f64::consts::FRAC_PI_2 * i as f64 / GRID as f64;
        let s = theta.cos() / restoring.sqrt();
        let t = theta.sin() / mass.sqrt();
        for j in 0..GRID {
            let psi = std::f64::consts::TAU * j as f64 / GRID as f64;
            let rate = [t * psi.cos(), t * psi.sin()];
            // J (s, 0) = (0, -s).
            let load = [
                -reactive * s - velocity * rate[0],
                slope * s - velocity * rate[1],
            ];
            best = best.max(load[0] * rate[0] + load[1] * rate[1]);
        }
    }
    best
}

/// Smallest rate the kernel does not refuse on the following wave, by bisection.
fn kernel_rate_threshold(reactive: f64, slope: f64, velocity: f64) -> f64 {
    let cell = &*SECOND;
    let prior = admitted(0.25);
    let base = unforced(cell, &prior);
    let mut corners = wave_numbers().map(PortCornerV1::silent);
    corners[0].height_response = words(reactive.hypot(slope));
    corners[0].velocity_response = words(velocity);
    let refused = |rate: f64| {
        let candidates = PortCandidates {
            rate: words(rate),
            ..base
        };
        matches!(
            evaluate_port_radius(
                &prior,
                &cell.packet.parameters,
                cell.packet.duration,
                &cell.charge,
                &corners,
                &DimensionalRadius::ZERO,
                &candidates,
            ),
            Err(PortRefusal::InsufficientRate(0))
        )
    };
    let (mut low, mut high) = (0.0_f64, 1.0_f64);
    assert!(refused(low) && !refused(high));
    for _ in 0..60 {
        let middle = 0.5 * (low + high);
        if refused(middle) {
            low = middle;
        } else {
            high = middle;
        }
    }
    high
}

#[test]
fn rate_threshold_is_the_sharp_work_ratio_of_the_reduced_oscillator() {
    let [_, density, _, gravity, tension, base] = BENCHMARK;
    // The kernel's trace constant is q / rho, so the oscillator mass is rho / q.
    let mass = density / base;
    let restoring = density * gravity + tension * base * base;
    for (reactive, slope, velocity) in [
        (0.0, 20.58, 0.0),
        (15.0, 20.58, 0.0),
        (0.0, 20.58, 10.0),
        (-30.0, 5.0, 3.0),
    ] {
        let threshold = kernel_rate_threshold(reactive, slope, velocity);
        let searched = searched_work_ratio(mass, restoring, reactive, slope, velocity);
        // The search never exceeds the certified rate and reaches it.
        assert!(
            searched <= threshold * (1.0 + 1.0e-9),
            "{reactive} {slope} {velocity}"
        );
        assert!(
            searched >= threshold * (1.0 - 1.0e-5),
            "{reactive} {slope} {velocity}: {searched} against {threshold}"
        );
    }

    // Pure slope law: the exact exponent of z'' + w^2 z = i (G / M) z stays
    // strictly below the energy rate |G| / (2 M w), which the kernel returns.
    let slope = 20.58_f64;
    let threshold = kernel_rate_threshold(0.0, slope, 0.0);
    let frequency_square = restoring / mass;
    let feedback = slope / mass;
    let exponent = (((frequency_square * frequency_square + feedback * feedback).sqrt()
        - frequency_square)
        / 2.0)
        .sqrt();
    let energy_rate = slope / (2.0 * mass * frequency_square.sqrt());
    assert!((threshold - energy_rate).abs() <= 1.0e-12 * energy_rate);
    assert!(exponent < energy_rate);
    assert!(energy_rate - exponent < 1.0e-6 * energy_rate);
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(48))]

    /// Acceptance is exactly the conjunction of the rational inequalities.
    #[test]
    fn acceptance_matches_the_rational_oracle(
        response in prop::array::uniform3(0.0_f64..40.0),
        velocity in prop::array::uniform3(0.0_f64..20.0),
        wave_slack in prop::array::uniform3(-1.0e-3_f64..1.0e-3),
        rate in 0.0_f64..0.02,
        growth in 1.0_f64..1.03,
        allowance in 0.0_f64..0.05,
        next_slack in -1.0e-3_f64..1.0e-3,
    ) {
        let cell = &*SECOND;
        let oracle = Oracle::new(&cell.packet.parameters);
        let prior = admitted(0.25);
        let base = unforced(cell, &prior);
        let nominal = [0.7, 1.4, 0.7 * 5.0_f64.sqrt()];
        let corners = [0, 1, 2].map(|mode| PortCornerV1 {
            height_response: words(response[mode]),
            velocity_response: words(velocity[mode]),
            wave_number: words(nominal[mode] * (1.0 + wave_slack[mode])),
        });
        let mut candidates = PortCandidates {
            rate: words(rate),
            growth: words(growth),
            ..base
        };
        candidates.next = words(amplified_guess(&candidates, allowance) * (1.0 + next_slack));
        let expected = oracle.accepts(
            &corners,
            &word(cell.packet.duration),
            &roots(&candidates),
            &exact(words(allowance)),
            &candidates,
        );
        let actual = evaluate_port_radius(
            &prior,
            &cell.packet.parameters,
            cell.packet.duration,
            &cell.charge,
            &corners,
            &admitted(allowance),
            &candidates,
        );
        prop_assert_eq!(actual.is_ok(), expected, "{:?}", actual.err());
        if let Ok(result) = actual {
            prop_assert_eq!(result.radius().words(), candidates.next);
            prop_assert!(exact(result.radius().words()) > q(0));
        }
    }
}
