//! Tests that need the provider hooks or private state.

use std::{f64::consts::PI, panic::AssertUnwindSafe};

use minerva::metis::{CROSSING_MAX_GUARDS, CrossingError};
use num_bigint::BigUint;
use proptest::prelude::*;

use super::{
    event::refusal,
    flow::{Cut, Fault, Provider, split, transfer},
    *,
};
use crate::periodic::PeriodicTransport;

const FIRST_ORDER: Kinetics = Kinetics::FirstOrder {
    rate: 0.603_539_217_162_787_6,
};
const SURFACE: Kinetics = Kinetics::SurfaceSink {
    flux: 0.023_873_241_463_784_303,
};
const COUPLED: Kinetics = Kinetics::MassTransfer {
    diffusivity: 0.002,
    saturation: 1.0,
    surface_rate: Some(0.004),
    sherwood: Sherwood::CreepingFlow,
};
const LIE: Provider = Provider {
    lie: true,
    midpoint: false,
    tamper: None,
    propose: None,
};
const MIDPOINT: Provider = Provider {
    lie: false,
    midpoint: true,
    tamper: None,
    propose: None,
};

fn sampling_model(volume: f64) -> Model {
    Model::new(
        PeriodicTransport::new(4, 4.0, 0.05, 0.0).unwrap(),
        volume,
        Solid::new(1.0, 1.0).unwrap(),
        Fluid::new(1.0, 1.0, 0.0, 300.0).unwrap(),
        0.25,
        Stepping {
            max_substep: 1.0,
            max_cell_fraction: 0.5,
            event_time_tolerance: 1e-12,
            max_event_iterations: 64,
        },
    )
    .unwrap()
}

#[test]
fn concentration_keeps_subnormal_samples() {
    let unit = f64::from_bits(1);
    assert_eq!(
        sampling_model(2.0 * unit).concentration(&[unit; 4], 0.5),
        Ok(0.5)
    );
    assert_eq!(
        sampling_model(unit).concentration(&[0.0, unit, 0.0, 0.0], 0.5),
        Ok(0.5)
    );
}

#[test]
fn concentration_keeps_remote_term_at_subnormal_tie() {
    let unit = f64::from_bits(1);
    let field = [unit, 2.0 * unit, 0.0, 0.0];
    let position = 2.0_f64.powi(-200);
    assert_eq!(
        sampling_model(2.0).concentration(&field, position),
        Ok(unit)
    );
    assert_eq!(
        sampling_model(2.0_f64.next_down()).concentration(&field, position),
        Ok(unit)
    );
    assert_eq!(
        sampling_model(2.0_f64.next_up()).concentration(&field, position),
        Err(NumericalError::Nonfinite)
    );
}

#[test]
fn uniform_concentration_ignores_rounded_weight_sum() {
    let amount = 7_666_135_900.653_151_5;
    let volume = 1.990_742_579_185_745e-15;
    assert_eq!(
        sampling_model(volume).concentration(&[amount; 4], 0.338_562_913_400_135_17),
        Ok(amount / volume),
    );
}

#[test]
fn uniform_concentration_keeps_range_decisions_at_every_position() {
    let unit = f64::from_bits(1);
    for position in [0.0, 2.0_f64.powi(-200), 0.5, 0.75, 3.5] {
        assert_eq!(
            sampling_model(2.0).concentration(&[unit; 4], position),
            Err(NumericalError::Nonfinite),
        );
        assert_eq!(
            sampling_model(1.0).concentration(&[f64::MAX; 4], position),
            Ok(f64::MAX),
        );
    }
}

#[test]
fn concentration_distinguishes_zero_from_range_loss() {
    let model = sampling_model(2.0);
    assert_eq!(model.concentration(&[0.0; 4], 0.5), Ok(0.0));
    assert_eq!(model.concentration(&[0.0, 1.0, 0.0, 0.0], 0.0), Ok(0.0));
    assert_eq!(
        model.concentration(&[f64::from_bits(1); 4], 0.5),
        Err(NumericalError::Nonfinite)
    );
    assert_eq!(
        sampling_model(0.5).concentration(&[f64::MAX; 4], 0.5),
        Err(NumericalError::Nonfinite)
    );
    for invalid in [f64::INFINITY, f64::NEG_INFINITY, f64::NAN] {
        for position in [0.0, 0.5, 1.0] {
            assert_eq!(
                model.concentration(&[1.0, invalid, 1.0, 1.0], position),
                Err(NumericalError::Nonfinite)
            );
        }
    }
}

#[test]
fn sink_rate_readings_preserve_compensating_radius_scales() {
    for sign in [-1, 1] {
        let stock = 10.0_f64.powi(sign * 210);
        let density = 10.0_f64.powi(-sign * 300);
        let flux = 10.0_f64.powi(-sign * 200);
        let model = Model::new(
            PeriodicTransport::new(10, 1.0, 0.05, 0.0).unwrap(),
            1.0,
            Solid::new(1.0, density).unwrap(),
            Fluid::new(1.0, density, 0.0, 300.0).unwrap(),
            stock / 4.0,
            Stepping {
                max_substep: 1.0,
                max_cell_fraction: 0.5,
                event_time_tolerance: 1e-12,
                max_event_iterations: 64,
            },
        )
        .unwrap();
        let radius = (3.0 / (4.0 * PI)).cbrt() * 10.0_f64.powi(sign * 170);
        let expected = (4.0 * PI * radius) * (radius * flux);
        let actual = model
            .rate(Kinetics::SurfaceSink { flux }, stock, 0.0)
            .unwrap();
        assert!((actual / expected - 1.0).abs() < 2e-14);
        assert_eq!(
            model.rate(
                Kinetics::FirstOrder {
                    rate: f64::from_bits(1)
                },
                0.5,
                0.0
            ),
            Err(NumericalError::Nonfinite)
        );
    }
}

#[test]
fn composed_rates_preserve_compensating_film_and_surface_scales() {
    for (stock, density, diffusivity, saturation, surface) in [
        (1e-320, 1e300, 1e200, 1e-10, 1e300),
        (1e210, 1e-300, 1e-200, 1e-10, 1e-200),
    ] {
        let template = sampling_model(1.0);
        let solid = Solid::new(1.0, density).unwrap();
        let radius = solid.radius(stock).unwrap();
        let model = Model::new(
            PeriodicTransport::new(4, 4.0, 0.05, 0.0).unwrap(),
            1.0,
            solid,
            Fluid::new(1.0, density, 0.0, 300.0).unwrap(),
            stock / 4.0,
            template.stepping(),
        )
        .unwrap();
        let film_rate = (4.0 * PI * radius) * (diffusivity * saturation);
        let surface_rate = (4.0 * PI * (radius * surface)) * (radius * saturation);
        let smaller = film_rate.min(surface_rate);
        let expected_series = smaller / (1.0 + smaller / film_rate.max(surface_rate));
        for (surface_rate, expected) in [(None, film_rate), (Some(surface), expected_series)] {
            let law = Kinetics::MassTransfer {
                diffusivity,
                saturation,
                surface_rate,
                sherwood: Sherwood::Stagnant,
            };
            let actual = model.rate(law, stock, 0.0).unwrap();
            assert!((actual / expected - 1.0).abs() < 2e-14);
            assert_eq!(model.rate(law, stock, saturation), Ok(0.0));
        }
        let sink = Kinetics::DiffusionSink {
            diffusivity,
            saturation,
        };
        assert!((model.rate(sink, stock, 0.0).unwrap() / film_rate - 1.0).abs() < 2e-14);
        assert_eq!(
            model.rate(
                Kinetics::DiffusionSink {
                    diffusivity,
                    saturation: 0.0,
                },
                stock,
                0.0
            ),
            Ok(0.0)
        );
    }
}

#[test]
fn composed_rates_distinguish_zero_from_range_loss() {
    let model = sampling_model(1.0);
    for (diffusivity, saturation, expected) in [
        (f64::MAX, 0.0, Ok(0.0)),
        (f64::MAX, 1.0, Err(NumericalError::Nonfinite)),
        (
            f64::from_bits(1),
            f64::from_bits(1),
            Err(NumericalError::Nonfinite),
        ),
    ] {
        for kinetics in [
            Kinetics::DiffusionSink {
                diffusivity,
                saturation,
            },
            Kinetics::MassTransfer {
                diffusivity,
                saturation,
                surface_rate: None,
                sherwood: Sherwood::Stagnant,
            },
        ] {
            assert_eq!(model.rate(kinetics, 1.0, 0.0), expected);
        }
    }
    let radius = model.solid().radius(1.0).unwrap();
    let limited = model
        .rate(
            Kinetics::MassTransfer {
                diffusivity: f64::MAX,
                saturation: 1.0,
                surface_rate: Some(1.0),
                sherwood: Sherwood::Stagnant,
            },
            1.0,
            0.0,
        )
        .unwrap();
    assert!((limited / (4.0 * PI * radius * radius) - 1.0).abs() < 2e-14);
}

#[test]
fn creeping_transfer_preserves_compensating_peclet_scales() {
    for (stock, density, fluid_density, viscosity, gravity, diffusivity, saturation) in [
        (-1000, 200, 0, 0, -100, -1074, 1000),
        (500, -100, -101, 400, 1000, 1000, -1000),
    ] {
        let power = |exponent: i32| {
            if exponent == -1074 {
                f64::from_bits(1)
            } else {
                2.0_f64.powi(exponent)
            }
        };
        let stock = power(stock);
        let diffusivity = power(diffusivity);
        let saturation = power(saturation);
        let model = Model::new(
            PeriodicTransport::new(16, 1.0, 0.05, 0.0).unwrap(),
            1.0,
            Solid::new(1.0, power(density)).unwrap(),
            Fluid::new(power(viscosity), power(fluid_density), power(gravity), 1.0).unwrap(),
            stock / 4.0,
            Stepping {
                max_substep: 1.0,
                max_cell_fraction: 0.5,
                event_time_tolerance: 1e-12,
                max_event_iterations: 64,
            },
        )
        .unwrap();
        let radius = model.solid().radius(stock).unwrap();
        let slip = model.slip(stock).unwrap();
        // This ordering keeps both intermediates normal in these two cases.
        let peclet = (radius / diffusivity) * (2.0 * slip.abs());
        let sherwood = 1.0 + (1.0 + peclet).cbrt();
        let expected = 4.0 * PI * radius * (diffusivity * saturation / 2.0) * sherwood;
        let kinetics = Kinetics::MassTransfer {
            diffusivity,
            saturation,
            surface_rate: None,
            sherwood: Sherwood::CreepingFlow,
        };
        let actual = model.rate(kinetics, stock, 0.0).unwrap();
        assert!((actual / expected - 1.0).abs() < 2e-14);
    }
}

fn owner(
    (cells, diffusivity, density, residual): (usize, f64, f64, f64),
    max_substep: f64,
    field: Vec<f64>,
    grains: Vec<(Grain, Kinetics)>,
    provider: Provider,
) -> Suspension {
    let step = Stepping {
        max_substep,
        max_cell_fraction: 0.5,
        event_time_tolerance: 1e-12,
        max_event_iterations: 64,
    };
    let transport = PeriodicTransport::new(cells, 1.0, diffusivity, 0.05).unwrap();
    let solid = Solid::new(density * 4.0 * PI / 3.0, density).unwrap();
    let fluid = Fluid::new(1.0, 1.0, 1.0, 300.0).unwrap();
    let model = Model::new(transport, 1.0, solid, fluid, residual, step).unwrap();
    let regime = Regime {
        max_particle_reynolds: 1.0,
        max_radius_ratio: 2.0,
        min_brownian_peclet: 10.0,
    };
    let (actions, budget) = (
        grains.len() as u64,
        DelayBudget {
            attempts: 800,
            accepted: 800,
        },
    );
    let tolerance = MassTolerance {
        absolute: 1e-12,
        relative: 1e-12,
    };
    let mut sim =
        Suspension::new(model, regime, field, grains, actions, budget, tolerance).unwrap();
    sim.context.provider = provider;
    sim
}

/// Configuration O with one grain at `x0 = 0.1`, `s0 = 1`.
fn oracle(kinetics: Kinetics, max_substep: f64, provider: Provider) -> Suspension {
    let field = (0..32).map(|j| 1.0 + 0.5 * (2.0 * PI * j as f64 / 32.0).cos());
    let grains = vec![(
        Grain {
            id: GrainId(0),
            position: 0.1,
            stock: 1.0,
        },
        kinetics,
    )];
    owner(
        (32, 1e-3, 1.135, 0.008),
        max_substep,
        field.collect(),
        grains,
        provider,
    )
}

/// Configuration C: two field-coupled grains.
fn coupled(max_substep: f64, provider: Provider) -> Suspension {
    let field = (0..32).map(|j| (0.5 + 0.25 * (2.0 * PI * j as f64 / 32.0).cos()) / 32.0);
    let grains = vec![
        (
            Grain {
                id: GrainId(0),
                position: 0.1,
                stock: 0.02,
            },
            COUPLED,
        ),
        (
            Grain {
                id: GrainId(1),
                position: 0.55,
                stock: 0.01,
            },
            COUPLED,
        ),
    ];
    owner(
        (32, 2e-3, 2.35, 1e-4),
        max_substep,
        field.collect(),
        grains,
        provider,
    )
}

fn ratios(values: &[f64]) -> Vec<f64> {
    values.windows(2).map(|pair| pair[0] / pair[1]).collect()
}

/// Exact value of a nonnegative finite word, times 2^1074.
fn scaled(value: f64) -> BigUint {
    let bits = value.to_bits();
    assert!(bits >> 63 == 0 && value.is_finite());
    let (exponent, fraction) = (bits >> 52, bits & ((1 << 52) - 1));
    if exponent == 0 {
        BigUint::from(fraction)
    } else {
        BigUint::from(fraction | (1 << 52)) << (exponent - 1) as usize
    }
}

#[test]
fn surface_sink_first_integral_under_the_midpoint_flow() {
    let mut sim = oracle(SURFACE, 0.1, MIDPOINT);
    let mut work = SubstepBudget::new(790);
    for step in 1..=790 {
        let prepared = sim.prepare_until(step as f64 / 100.0, &mut work);
        prepared.unwrap().commit();
        let (time, record) = (sim.state.time, sim.state.grains[0]);
        let drift =
            (record.position - 0.1 - 0.05 * time - 0.1 * (1.0 - record.stock)).rem_euclid(1.0);
        assert!(drift.min(1.0 - drift) <= 1e-14);
    }
}

#[test]
fn strang_is_second_order_lie_is_first() {
    for (provider, range) in [(Provider::default(), 3.5..=4.6), (LIE, 1.8..=2.2)] {
        let mut solutions: Vec<SuspensionState> = Vec::new();
        for steps in [50_u32, 100, 200, 400, 800] {
            let mut sim = coupled(2.0 / f64::from(steps), provider);
            let mut work = SubstepBudget::new(1_000);
            let (_, receipt) = sim.prepare_until(2.0, &mut work).unwrap().commit();
            assert_eq!(
                (receipt.substeps, receipt.arrival),
                (steps, Arrival::Horizon { at: 2.0 })
            );
            solutions.push(sim.state);
        }
        // Successive differences: field ℓ¹ plus stock ℓ¹.
        let differences: Vec<f64> = solutions
            .windows(2)
            .map(|pair| {
                let cells = pair[0].dissolved.iter().zip(&pair[1].dissolved);
                let grains = pair[0].grains.iter().zip(&pair[1].grains);
                cells.map(|(a, b)| (a - b).abs()).sum::<f64>()
                    + grains.map(|(a, b)| (a.stock - b.stock).abs()).sum::<f64>()
            })
            .collect();
        assert!(
            ratios(&differences)
                .iter()
                .all(|ratio| range.contains(ratio))
        );
    }
    // Independent NumPy prototype, 800 Strang sub-steps (4.36, 4.09, 3.78 above).
    let mut sim = coupled(2.0 / 800.0, Provider::default());
    sim.prepare_until(2.0, &mut SubstepBudget::new(1_000))
        .unwrap()
        .commit();
    for (record, (stock, position)) in sim.state.grains.iter().zip([
        (0.018_259_585_556, 0.242_945_026_834),
        (0.007_741_962_529, 0.675_601_206_325),
    ]) {
        assert!((record.stock - stock).abs() < 1e-11 && (record.position - position).abs() < 1e-11);
    }
}

#[test]
fn event_time_order_follows_stock_order() {
    let mut errors = Vec::new();
    for max_substep in [0.1, 0.05, 0.025] {
        let mut sim = oracle(FIRST_ORDER, max_substep, MIDPOINT);
        let mut work = SubstepBudget::new(10_000);
        let prepared = sim.prepare_until(10.0, &mut work).unwrap();
        let Arrival::Event { at, bracket, .. } = &prepared.receipt().arrival else {
            panic!("expected an event");
        };
        assert!(bracket.hi - bracket.lo <= 1e-12);
        errors.push((at - 8.0).abs());
    }
    assert!(errors[2] < 4e-4, "event errors={errors:?}");
    assert!(
        ratios(&errors)
            .iter()
            .all(|ratio| (3.6..=4.4).contains(ratio)),
        "event errors={errors:?}"
    );
}

#[test]
fn ledger_refuses_absorbed_residual() {
    let big = 2.0_f64.powi(54);
    let step = Stepping {
        max_substep: 1.0,
        max_cell_fraction: 0.5,
        event_time_tolerance: 0.0,
        max_event_iterations: 1,
    };
    let transport = PeriodicTransport::new(3, 3.0, 0.0, 0.0).unwrap();
    let (solid, fluid) = (
        Solid::new(1.0, 1.0).unwrap(),
        Fluid::new(1.0, 1.0, 0.0, 300.0).unwrap(),
    );
    let model = Model::new(transport, 1.0, solid, fluid, 1.0, step).unwrap();
    let regime = Regime {
        max_particle_reynolds: 1.0,
        max_radius_ratio: 2.0,
        min_brownian_peclet: 0.0,
    };
    let exact = MassTolerance {
        absolute: 0.0,
        relative: 0.0,
    };
    let grains = vec![(
        Grain {
            id: GrainId(0),
            position: 1.0,
            stock: 2.0,
        },
        FIRST_ORDER,
    )];
    let none = DelayBudget {
        attempts: 0,
        accepted: 0,
    };
    let mut sim = Suspension::new(model, regime, vec![big; 3], grains, 1, none, exact).unwrap();
    // Hand-built cut: the grain sits on the center of cell 1 with stock at the residual.
    sim.state.grains[0].stock = 1.0;
    sim.context.initial_inventory = sim.state.total_salt();
    let source = sim.state.clone();
    let policy = InventoryPolicy::new(4, 1, 2).unwrap();
    let mut checks = InventoryBudget::new(1);
    let refused = sim.prepare_extinguish_checked(GrainId(0), policy, &mut checks);
    assert_eq!(
        refused.err(),
        Some(SuspensionError::InventoryCheck(InventoryError::Drift))
    );
    assert_eq!(
        (checks.remaining(), &sim.state, sim.marking()),
        (0, &source, &[1][..])
    );
    // The measured check sees no drift: 2^54 + 1 rounds to 2^54.
    let prepared = sim.prepare_extinguish(GrainId(0)).unwrap();
    assert_eq!(prepared.candidate().dissolved(), &[big; 3]);
    let receipt = *prepared.receipt();
    assert_eq!(
        (receipt.mass_error, receipt.major, receipt.minor),
        (0.0, (1, 1.0), (2, 0.0))
    );
    prepared.commit();
    assert_eq!(sim.marking(), &[0]);
}

#[test]
fn provider_unwind_retains_everything() {
    let mut sim = oracle(SURFACE, 0.1, Provider::default());
    let (source, budget) = (sim.state.clone(), sim.budget);
    let mut work = SubstepBudget::new(1_000);
    let delay = Delay::new(&sim.context, 10.0);
    let outcome = std::panic::catch_unwind(AssertUnwindSafe(|| {
        let _ = prepare_delay(
            &mut sim.state,
            &mut sim.budget,
            |state| -> Result<(SuspensionState, DelayReceipt), SuspensionError> {
                assert!(delay.build(state, &mut work).is_ok());
                panic!("provider unwind after the numerical work");
            },
        );
    }));
    assert!(outcome.is_err());
    assert_eq!(
        (&sim.state, sim.budget.accepted),
        (&source, budget.accepted)
    );
    assert_eq!(sim.budget.attempts, budget.attempts - 1);
    assert!(work.remaining() < 1_000);
    assert_eq!(sim.marking(), &[1]);
}

/// Tamper hook: a stock above the one at `lo`, an increase on the read samples.
fn raise(_: f64, stocks: &mut [f64]) {
    stocks[0] = 2.0;
}

/// Tamper hook: a stock with no order.
fn unordered(_: f64, stocks: &mut [f64]) {
    stocks[0] = f64::NAN;
}

/// Proposal hooks: words outside `(lo, hi)`.
fn at_lo(lo: f64, _: f64, _: f64) -> f64 {
    lo
}

fn past_hi(_: f64, hi: f64, _: f64) -> f64 {
    hi.next_up()
}

fn nowhere(_: f64, _: f64, _: f64) -> f64 {
    f64::NAN
}

/// The event bracket of a delay to `t = 10`, committed.
fn arrive(sim: &mut Suspension, work: &mut SubstepBudget) -> (Bracket, u32) {
    let (_, receipt) = sim.prepare_until(10.0, work).unwrap().commit();
    let Arrival::Event { bracket, .. } = receipt.arrival else {
        panic!("expected an event, found {:?}", receipt.arrival);
    };
    (bracket, receipt.event_trials)
}

#[test]
fn a_fresh_flow_rereads_the_checked_bracket() {
    for (kinetics, provider) in [(SURFACE, Provider::default()), (FIRST_ORDER, MIDPOINT)] {
        let mut sim = oracle(kinetics, 0.1, provider);
        let mut work = SubstepBudget::new(1_000);
        // The event sub-step then starts at the committed cut t = 7.95.
        sim.prepare_until(7.95, &mut work).unwrap().commit();
        let source = sim.state.clone();
        let (bracket, _) = arrive(&mut sim, &mut work);
        let crossing = bracket.crossing();
        assert!(7.95 < bracket.lo && bracket.hi <= 8.05);
        let start = Cut {
            time: source.time,
            origin: source.time,
            field: source.dissolved,
            grains: source.grains,
        };
        let delay = Delay::new(&sim.context, 10.0);
        let ticks = [crossing.lo(), crossing.hi()];
        let reads = delay.reread(&start, &ticks, &mut work).unwrap();
        assert_eq!(reads, [crossing.lower(), crossing.upper()]);
        let residual = sim.context.model.residual();
        assert!(reads[0][0] > residual && residual >= reads[1][0]);
        assert_eq!((crossing.crossed(), bracket.sole()), (1, Some(GrainId(0))));
    }
}

proptest! {
    #[test]
    fn remote_positive_sample_breaks_subnormal_ties(
        even_half in 0_u64..(1_u64 << 50),
        increment in 1_u64..256,
        exponent in 128_i32..=1000,
    ) {
        let model = sampling_model(2.0);
        let left_units = 4 * even_half + 1;
        let left = f64::from_bits(left_units);
        let position = 2.0_f64.powi(-exponent);
        let uniform = model.concentration(&[left; 4], position);
        let tie = if even_half == 0 {
            Err(NumericalError::Nonfinite)
        } else {
            Ok(f64::from_bits(2 * even_half))
        };
        prop_assert_eq!(&uniform, &tie);
        prop_assert_eq!(
            model.concentration(&[left, f64::from_bits(left_units - 1), 0.0, 0.0], position),
            tie,
        );
        prop_assert_eq!(
            model.concentration(&[left, f64::from_bits(left_units + increment), 0.0, 0.0], position),
            Ok(f64::from_bits(2 * even_half + 1)),
        );
    }

    #[test]
    fn sampling_preserves_uniform_concentration(
        amount_bits in 0_u64..0x7ff0_0000_0000_0000,
        volume_bits in 1_u64..0x7ff0_0000_0000_0000,
        position in 0.0_f64..4.0,
    ) {
        let amount = f64::from_bits(amount_bits);
        let volume = f64::from_bits(volume_bits);
        let model = sampling_model(volume);
        let concentration = amount / volume;
        let expected = if concentration.is_finite() && (amount == 0.0 || concentration != 0.0) {
            Ok(concentration)
        } else {
            Err(NumericalError::Nonfinite)
        };
        prop_assert_eq!(model.concentration(&[amount; 4], position), expected);
    }

    #[test]
    fn closed_stock_readings_do_not_increase_at_adjacent_time_words(
        word in 0.01_f64.to_bits()..=1.0_f64.to_bits(),
    ) {
        let model = Model::new(
            PeriodicTransport::new(10, 1.0, 0.05, 0.0).unwrap(),
            1.0, Solid::new(1.0, 1.0).unwrap(),
            Fluid::new(1.0, 1.0, 0.0, 300.0).unwrap(), 0.1,
            Stepping { max_substep: 1.0, max_cell_fraction: 0.5,
                event_time_tolerance: 1e-12, max_event_iterations: 64 },
        ).unwrap();
        let start = Cut {
            time: 0.0, origin: 0.0, field: vec![1.0; 10],
            grains: vec![Grain { id: GrainId(0), position: 0.1, stock: 1.0 }],
        };
        let time = f64::from_bits(word);
        for kinetics in [
            Kinetics::FirstOrder { rate: 0.125 },
            Kinetics::SurfaceSink { flux: 0.125 },
            Kinetics::DiffusionSink { diffusivity: 0.125, saturation: 0.25 },
        ] {
            let mut laws = Laws::default();
            laws.insert(GrainId(0), kinetics);
            let stepper = flow::Stepper { model: &model, laws: &laws, provider: Provider::default() };
            let before = stepper.step(&start, time).unwrap().cut.grains[0].stock;
            let after = stepper.step(&start, time.next_up()).unwrap().cut.grains[0].stock;
            prop_assert!(after <= before, "law={:?}, t={}, stocks=({}, {})", kinetics, time, before, after);
        }
    }

    #[test]
    fn midpoint_guard_readings_are_ordered_and_independent_of_query_order(
        fractions in prop::collection::vec(any::<u16>(), 1..16),
    ) {
        let sim = coupled(0.01, Provider::default());
        let start = Cut {
            time: 0.0,
            origin: 0.0,
            field: sim.state.dissolved.clone(),
            grains: sim.state.grains.clone(),
        };
        let mut ticks: Vec<_> = fractions.into_iter()
            .map(|fraction| (0.01 * f64::from(fraction) / f64::from(u16::MAX)).to_bits())
            .chain([0.0_f64.to_bits(), 0.01_f64.to_bits()])
            .collect();
        ticks.sort_unstable();
        ticks.dedup();
        let delay = Delay::new(&sim.context, 0.01);
        let mut work = SubstepBudget::new(64);
        let forward = delay.reread(&start, &ticks, &mut work).unwrap();
        for pair in forward.windows(2) {
            prop_assert!(pair[0].iter().zip(&pair[1]).all(|(a, b)| a >= b));
        }
        ticks.reverse();
        let mut backward = delay.reread(&start, &ticks, &mut work).unwrap();
        backward.reverse();
        prop_assert_eq!(forward, backward);
    }
}

#[test]
fn a_refused_reading_refuses_the_delay_and_keeps_the_state() {
    for (tamper, increase) in [(raise as fn(f64, &mut [f64]), true), (unordered, false)] {
        let provider = Provider {
            tamper: Some(tamper),
            ..Provider::default()
        };
        let mut sim = oracle(SURFACE, 0.1, provider);
        let (source, budget) = (sim.state.clone(), sim.budget);
        let mut work = SubstepBudget::new(1_000);
        let refused = sim.prepare_until(10.0, &mut work).err();
        let Some(SuspensionError::CrossingCheck { grain, refusal }) = refused else {
            panic!("expected a crossing-check refusal, found {refused:?}");
        };
        assert_eq!(grain, GrainId(0));
        match refusal {
            GuardRefusal::Increasing { from, to } => {
                assert!(increase && 7.9 < from && from < to && to < 8.1);
            }
            GuardRefusal::Incomparable { at } => assert!(!increase && 7.9 < at && at < 8.1),
        }
        let debited = DelayBudget {
            attempts: budget.attempts - 1,
            ..budget
        };
        assert_eq!(
            (&sim.state, sim.budget, sim.marking()),
            (&source, debited, &[1][..])
        );
        assert!(work.remaining() < 1_000);
    }
}

#[test]
fn outside_proposals_fall_back_to_bisection() {
    let mut work = SubstepBudget::new(10_000);
    let (plain, trials) = arrive(&mut oracle(SURFACE, 0.1, Provider::default()), &mut work);
    for propose in [at_lo as fn(f64, f64, f64) -> f64, past_hi, nowhere] {
        let provider = Provider {
            propose: Some(propose),
            ..Provider::default()
        };
        let (bracket, hooked) = arrive(&mut oracle(SURFACE, 0.1, provider), &mut work);
        // Tick midpoints settle the bracket; it still holds the crossing of the plain one.
        assert!(bracket.hi - bracket.lo <= 1e-12 && (bracket.hi - 8.0).abs() <= 1e-12);
        assert!(bracket.lo < plain.hi && plain.lo < bracket.hi);
        assert!(trials < hooked && hooked <= 64);
        assert_eq!(bracket.crossing().reads(), 2 + u64::from(hooked));
    }
}

#[test]
fn checker_refusals_map_to_suspension_refusals() {
    // Guard i is grain id i, so no family exceeds the checker limit.
    assert_eq!(usize::from(GrainId::LIMIT), CROSSING_MAX_GUARDS);
    let grain = GrainId(5);
    let pending = SuspensionError::PendingExtinction { grain };
    assert_eq!(refusal(CrossingError::Crossed { guard: 5 }), pending);
    let (from, to) = (1.0_f64, 2.0_f64);
    let (from_tick, to_tick) = (from.to_bits(), to.to_bits());
    let check = |refusal| SuspensionError::CrossingCheck { grain, refusal };
    assert_eq!(
        refusal(CrossingError::Increasing {
            guard: 5,
            from: from_tick,
            to: to_tick
        }),
        check(GuardRefusal::Increasing { from, to })
    );
    assert_eq!(
        refusal(CrossingError::Incomparable {
            guard: 5,
            tick: to_tick
        }),
        check(GuardRefusal::Incomparable { at: to })
    );
    let parameter = |name| SuspensionError::Numerical(NumericalError::Parameter(name));
    assert_eq!(
        refusal(CrossingError::Guards),
        parameter("at most 64 grains")
    );
    let outside = CrossingError::Crossed { guard: 64 };
    assert_eq!(refusal(outside), parameter("guard index below 64"));
    let flow = CrossingError::Flow(SuspensionError::Substeps);
    assert_eq!(refusal(flow), SuspensionError::Substeps);
}

#[test]
fn transfer_refuses_before_any_state_change() {
    let negative = transfer(GrainId(2), 1.0, -1e-300);
    let expected = SuspensionError::NegativeLoss { grain: GrainId(2) };
    assert!(matches!(negative, Err(Fault::Refused(error)) if error == expected));
    let nonfinite = transfer(GrainId(0), 1.0, f64::NAN);
    let expected = SuspensionError::Numerical(NumericalError::Nonfinite);
    assert!(matches!(nonfinite, Err(Fault::Refused(error)) if error == expected));
    assert!(matches!(transfer(GrainId(0), 1.0, 0.75), Err(Fault::Long)));
    assert!(matches!(transfer(GrainId(0), 1.0, -0.0), Ok((1.0, 0.0))));
}

#[test]
fn transfer_and_split_keep_exact_half_bounds_at_underflow() {
    for stock_bits in (1..256).step_by(2).chain([
        0x000f_ffff_ffff_fffd,
        0x000f_ffff_ffff_ffff,
        0x0010_0000_0000_0001,
        0x0010_0000_0000_0003,
        0x001f_ffff_ffff_ffff,
    ]) {
        let stock = f64::from_bits(stock_bits);
        let below = f64::from_bits(stock_bits / 2);
        let above = f64::from_bits(stock_bits / 2 + 1);
        assert_eq!(transfer(GrainId(0), stock, below).unwrap(), (above, below));
        assert!(matches!(
            transfer(GrainId(0), stock, above),
            Err(Fault::Long)
        ));
        let (major, minor) = split(stock, 0.5);
        assert_eq!((major, minor), (above, below));
        assert_eq!(scaled(stock), scaled(major) + scaled(minor));
    }
}

#[test]
fn closed_step_refuses_loss_above_exact_half_of_subnormal_stock() {
    let base = sampling_model(1.0);
    let model = Model::new(
        PeriodicTransport::new(4, 4.0, 0.05, 0.0).unwrap(),
        1.0,
        base.solid(),
        base.fluid(),
        f64::from_bits(1),
        base.stepping(),
    )
    .unwrap();
    let mut laws = Laws::default();
    laws.insert(GrainId(0), Kinetics::FirstOrder { rate: 1.0 });
    let stepper = flow::Stepper {
        model: &model,
        laws: &laws,
        provider: Provider::default(),
    };
    let start = Cut {
        time: 0.0,
        origin: 0.0,
        field: vec![0.0; 4],
        grains: vec![Grain {
            id: GrainId(0),
            position: 0.0,
            stock: f64::from_bits(3),
        }],
    };
    assert!(matches!(stepper.step(&start, 1.0), Err(Fault::Long)));
    let half = stepper.step(&start, 0.5).unwrap();
    assert_eq!(half.cut.grains[0].stock, f64::from_bits(2));
}

proptest! {
    #[test]
    fn transfer_admits_exactly_losses_at_most_half_stock(
        stock_bits in 1_u64..=0x7fef_ffff_ffff_ffff,
        loss_bits in 0_u64..=0x7fef_ffff_ffff_ffff,
    ) {
        let stock = f64::from_bits(stock_bits);
        let loss = f64::from_bits(loss_bits);
        let accepted = transfer(GrainId(0), stock, loss).is_ok();
        prop_assert_eq!(accepted, scaled(loss) * 2_u8 <= scaled(stock));
    }

    #[test]
    fn exact_split_and_sterbenz(
        stock_bits in 1_u64..0x7fef_ffff_ffff_ffff,
        fraction in 0.0_f64..1.0,
        amount_bits in 0_u64..0x7fef_ffff_ffff_ffff,
        weight in 0.0_f64..=0.5,
    ) {
        let stock = f64::from_bits(stock_bits);
        if let Ok((next, moved)) = transfer(GrainId(0), stock, stock / 2.0 * fraction) {
            prop_assert!(scaled(next) * 2_u8 >= scaled(stock));
            prop_assert_eq!(scaled(stock), scaled(next) + scaled(moved));
        }
        let amount = f64::from_bits(amount_bits);
        let (major, minor) = split(amount, weight);
        prop_assert!(major >= 0.0 && minor >= 0.0);
        prop_assert_eq!(scaled(major) + scaled(minor), scaled(amount));
        prop_assert!(scaled(major) * 2_u8 >= scaled(amount));
    }
}
