use std::f64::consts::{PI, TAU};

use minerva::metis::CROSSING_MAX_GUARDS;
use navier::{
    NumericalError,
    hybrid::{
        DelayBudget, MassTolerance, Particle, Simulation,
        suspension::{
            Arrival, Bracket, DelayReceipt, Fluid, Grain, GrainId, Kinetics, Model, Pending,
            Regime, Sherwood, Solid, Stepping, SubstepBudget, Suspension, SuspensionError,
            SuspensionState,
        },
    },
    inventory::{InventoryBudget, InventoryError, InventoryPolicy, Ledger},
    periodic::PeriodicTransport,
    stokes,
};
use proptest::prelude::*;

const RESIDUAL: f64 = 0.008;
const LAMBDA: f64 = 0.603_539_217_162_787_6; // 3 ln 5 / 8
const FLUX: f64 = 0.023_873_241_463_784_303; // 0.3 / (4π)
const FIRST_ORDER: Kinetics = Kinetics::FirstOrder { rate: LAMBDA };
const SURFACE: Kinetics = Kinetics::SurfaceSink { flux: FLUX };
const DIFFUSION: Kinetics = Kinetics::DiffusionSink {
    diffusivity: 0.6,
    saturation: FLUX,
};
const COUPLED: Kinetics = Kinetics::MassTransfer {
    diffusivity: 0.002,
    saturation: 1.0,
    surface_rate: Some(0.004),
    sherwood: Sherwood::CreepingFlow,
};
const PERMISSIVE: Regime = Regime {
    max_particle_reynolds: 1.0,
    max_radius_ratio: 2.0,
    min_brownian_peclet: 10.0,
};

fn id(value: u8) -> GrainId {
    GrainId::new(value).unwrap()
}

fn grain(value: u8, position: f64, stock: f64) -> Grain {
    let id = id(value);
    Grain {
        id,
        position,
        stock,
    }
}

fn allowances(attempts: u64, accepted: u64) -> DelayBudget {
    DelayBudget { attempts, accepted }
}

fn stepping(max_substep: f64) -> Stepping {
    let (max_cell_fraction, event_time_tolerance) = (0.5, 1e-12);
    Stepping {
        max_substep,
        max_cell_fraction,
        event_time_tolerance,
        max_event_iterations: 64,
    }
}

/// `C_s = 3/(4π)`, so `s = a³`; `β = 2 (ρ_s − 1)/9`.
fn model(cells: usize, diffusivity: f64, density: f64, residual: f64, step: Stepping) -> Model {
    let transport = PeriodicTransport::new(cells, 1.0, diffusivity, 0.05).unwrap();
    let solid = Solid::new(density * 4.0 * PI / 3.0, density).unwrap();
    let fluid = Fluid::new(1.0, 1.0, 1.0, 300.0).unwrap();
    Model::new(transport, 1.0, solid, fluid, residual, step).unwrap()
}

fn owner(
    model: Model,
    regime: Regime,
    field: Vec<f64>,
    grains: Vec<(Grain, Kinetics)>,
    count: u64,
) -> Result<Suspension, SuspensionError> {
    let actions = grains.len() as u64;
    let tolerance = MassTolerance {
        absolute: 1e-12,
        relative: 1e-12,
    };
    let budget = allowances(count, count);
    Suspension::new(model, regime, field, grains, actions, budget, tolerance)
}

fn oracle_field() -> Vec<f64> {
    (0..32)
        .map(|j| 1.0 + 0.5 * (TAU * j as f64 / 32.0).cos())
        .collect()
}

/// Configuration O: `β = 0.03`, `t* = 8` for each sink law.
fn oracle(grains: Vec<(Grain, Kinetics)>, max_substep: f64, count: u64) -> Suspension {
    let model = model(32, 1e-3, 1.135, RESIDUAL, stepping(max_substep));
    owner(model, PERMISSIVE, oracle_field(), grains, count).unwrap()
}

fn single(kinetics: Kinetics) -> Suspension {
    oracle(vec![(grain(0, 0.1, 1.0), kinetics)], 0.1, 8)
}

/// Configuration C: `β = 0.3`, field-coupled mass transfer, two grains.
fn coupled(max_substep: f64, count: u64) -> Suspension {
    let field = (0..32)
        .map(|j| (0.5 + 0.25 * (TAU * j as f64 / 32.0).cos()) / 32.0)
        .collect();
    let grains = vec![
        (grain(0, 0.1, 0.02), COUPLED),
        (grain(1, 0.55, 0.01), COUPLED),
    ];
    let model = model(32, 2e-3, 2.35, 1e-4, stepping(max_substep));
    owner(model, PERMISSIVE, field, grains, count).unwrap()
}

fn circular(value: f64) -> f64 {
    let wrapped = value.rem_euclid(1.0);
    wrapped.min(1.0 - wrapped)
}

fn bits(state: &SuspensionState) -> (u64, Vec<u64>, Vec<(u8, u64, u64)>) {
    let field = state.dissolved().iter().map(|value| value.to_bits());
    let grains = state.grains().iter();
    let grains = grains.map(|g| (g.id.get(), g.position.to_bits(), g.stock.to_bits()));
    (state.time().to_bits(), field.collect(), grains.collect())
}

/// Checks the receipt against the Minerva bracket that it carries.
fn event(receipt: &DelayReceipt) -> (Bracket, Pending) {
    let Arrival::Event {
        at,
        grain,
        bracket,
        pending,
    } = &receipt.arrival
    else {
        panic!("expected an event, found {:?}", receipt.arrival);
    };
    let crossing = bracket.crossing();
    let ends = (f64::from_bits(crossing.lo()), f64::from_bits(crossing.hi()));
    assert_eq!((*at, bracket.lo, bracket.hi), (bracket.hi, ends.0, ends.1));
    assert!(bracket.lo < bracket.hi);
    assert!(bracket.stock_lo > RESIDUAL && RESIDUAL >= bracket.stock_hi);
    // Checked invariant: every guard above s_min at lo, the contact mask at hi.
    assert!(crossing.lower().iter().all(|&stock| stock > RESIDUAL));
    let upper = crossing.upper().iter().enumerate();
    let contact = upper.filter(|&(_, &stock)| stock <= RESIDUAL);
    assert_eq!(
        contact.fold(0, |mask, (i, _)| mask | 1 << i),
        crossing.crossed()
    );
    // Guard i is grain id i: the least index is the smallest pending id.
    let least = usize::from(grain.get());
    assert_eq!((pending.first(), crossing.least()), (Some(*grain), least));
    let mask = pending.iter().fold(0, |mask, id| mask | 1 << id.get());
    assert_eq!(mask, crossing.crossed());
    let stocks = (crossing.lower()[least], crossing.upper()[least]);
    assert_eq!((bracket.stock_lo, bracket.stock_hi), stocks);
    // Two end reads, then one read per localization trial.
    assert_eq!(crossing.reads(), 2 + u64::from(receipt.event_trials));
    (bracket.clone(), *pending)
}

#[test]
fn first_order_tiny_rates_preserve_the_constant_slip_limit() {
    for rate in [0.0, f64::from_bits(1), 1e-310] {
        let mut sim = single(Kinetics::FirstOrder { rate });
        sim.prepare_until(1.0, &mut SubstepBudget::new(20))
            .unwrap()
            .commit();
        let record = sim.state().grains()[0];
        assert_eq!(record.stock, 1.0);
        assert!((record.position - 0.18).abs() < 1e-14);
    }
}

#[test]
fn first_order_stock_matches_closed_form() {
    let mut sim = single(FIRST_ORDER);
    let mut work = SubstepBudget::new(1_000);
    for (target, expected) in [(4.0, 5.0_f64.powf(-1.5)), (7.9, (-LAMBDA * 7.9).exp())] {
        let (_, receipt) = sim.prepare_until(target, &mut work).unwrap().commit();
        assert_eq!(receipt.arrival, Arrival::Horizon { at: target });
        let stock = sim.state().grains()[0].stock;
        assert!((stock - expected).abs() <= 1e-13 * expected);
    }
    assert!((sim.state().grains()[0].stock - 0.008_497_699_4).abs() < 1e-10);
}

#[test]
fn shrinking_sphere_extinction_time() {
    let mut sim = single(SURFACE);
    let mut work = SubstepBudget::new(1_000);
    let prepared = sim.prepare_until(10.0, &mut work).unwrap();
    let (bracket, pending) = event(prepared.receipt());
    assert!((bracket.hi - 8.0).abs() <= 1e-12 && (bracket.lo - 8.0).abs() <= 1e-12);
    assert_eq!(prepared.candidate().time(), bracket.hi);
    assert!((prepared.candidate().grains()[0].position - 0.5992).abs() <= 1e-12);
    assert_eq!(pending.iter().collect::<Vec<_>>(), [id(0)]);
    // The tolerance is the promise. Whether the ends are also neighbouring words
    // depends on how the platform rounds the closed-form seed.
    assert!(bracket.hi - bracket.lo <= 1e-12 && bracket.sole() == Some(id(0)));
    prepared.commit();
    assert_eq!(sim.state().time(), bracket.hi);
}

#[test]
fn diffusion_sink_extinction_and_position() {
    for (kinetics, expected) in [(DIFFUSION, 0.6248), (FIRST_ORDER, 0.571_577_784_461_267_3)] {
        let mut sim = single(kinetics);
        let mut work = SubstepBudget::new(1_000);
        let prepared = sim.prepare_until(10.0, &mut work).unwrap();
        let (bracket, _) = event(prepared.receipt());
        assert!((bracket.hi - 8.0).abs() <= 1e-12);
        assert!((prepared.candidate().grains()[0].position - expected).abs() <= 1e-12);
    }
}

#[test]
fn diffusion_sink_preserves_compensating_coefficient_scales() {
    for sign in [-1, 1] {
        let density = 2.0_f64.powi(sign * 800);
        let stock = 2.0_f64.powi(sign * 600);
        let diffusivity = 2.0_f64.powi(sign * 600);
        let saturation = 2.0_f64.powi(sign * 500);
        let constant = 2.0_f64.powi(sign * 300);
        let radius = (3.0 / (4.0 * PI)).cbrt() * (stock / density).cbrt();
        let target = radius * radius / (8.0 * constant);
        let model = Model::new(
            PeriodicTransport::new(16, 1.0, 0.05, 0.0).unwrap(),
            1.0,
            Solid::new(1.0, density).unwrap(),
            Fluid::new(1.0, density, 0.0, 300.0).unwrap(),
            stock / 4.0,
            stepping(target),
        )
        .unwrap();
        let law = Kinetics::DiffusionSink {
            diffusivity,
            saturation,
        };
        let regime = Regime {
            max_particle_reynolds: 0.0,
            max_radius_ratio: 1e30,
            min_brownian_peclet: 0.0,
        };
        let mut sim = owner(
            model,
            regime,
            vec![stock.max(1.0); 16],
            vec![(grain(0, 0.1, stock), law)],
            1,
        )
        .unwrap();
        let (_, receipt) = sim
            .prepare_until(target, &mut SubstepBudget::new(1))
            .unwrap()
            .commit();
        assert_eq!(receipt.arrival, Arrival::Horizon { at: target });
        let expected = stock * 0.75_f64.powf(1.5);
        assert!((sim.state().grains()[0].stock / expected - 1.0).abs() < 2e-14);
    }
}

#[test]
fn surface_sink_keeps_adjacent_time_words_ordered_and_detects_the_crossing() {
    let build = |residual| {
        let model = Model::new(
            PeriodicTransport::new(10, 1.0, 0.05, 0.0).unwrap(),
            1.0,
            Solid::new(1.0, 1.0).unwrap(),
            Fluid::new(1.0, 1.0, 0.0, 300.0).unwrap(),
            residual,
            stepping(1.0),
        )
        .unwrap();
        owner(
            model,
            Regime {
                min_brownian_peclet: 0.0,
                ..PERMISSIVE
            },
            vec![1.0; 10],
            vec![(grain(0, 0.1, 1.0), Kinetics::SurfaceSink { flux: 0.125 })],
            1,
        )
        .unwrap()
    };
    let low = 0.649_729_579_931_932_f64;
    let high = low.next_up();
    let mut stocks = Vec::new();
    for time in [low, high] {
        let mut sim = build(0.1);
        sim.prepare_until(time, &mut SubstepBudget::new(1))
            .unwrap()
            .commit();
        stocks.push(sim.state().grains()[0].stock);
    }
    assert!(stocks[1] <= stocks[0], "stocks={stocks:?}");
    let mut sim = build(stocks[0]);
    let (_, receipt) = sim
        .prepare_until(high, &mut SubstepBudget::new(100))
        .unwrap()
        .commit();
    assert!(matches!(receipt.arrival, Arrival::Event { at, .. } if at <= high));
    assert!(sim.state().grains()[0].stock <= stocks[0]);
}

#[test]
fn mixed_diffusion_sink_keeps_a_representable_rate_with_overflowing_film() {
    let stock = 1e-320;
    let target = 1e-305;
    let model = Model::new(
        PeriodicTransport::new(4, 4.0, 0.05, 0.0).unwrap(),
        1.0,
        Solid::new(1.0, 1e300).unwrap(),
        Fluid::new(1.0, 1e300, 0.0, 300.0).unwrap(),
        1e-322,
        stepping(target),
    )
    .unwrap();
    let inert = Kinetics::MassTransfer {
        diffusivity: 1.0,
        saturation: 0.0,
        surface_rate: None,
        sherwood: Sherwood::Stagnant,
    };
    let mut sim = owner(
        model,
        Regime {
            max_particle_reynolds: 0.0,
            max_radius_ratio: 0.1,
            min_brownian_peclet: 0.0,
        },
        vec![0.0; 4],
        vec![
            (
                grain(0, 0.0, stock),
                Kinetics::DiffusionSink {
                    diffusivity: 1e200,
                    saturation: 1e-10,
                },
            ),
            (grain(1, 2.0, stock), inert),
        ],
        1,
    )
    .unwrap();
    let mut work = SubstepBudget::new(32);
    let (_, receipt) = sim.prepare_until(target, &mut work).unwrap().commit();
    let remaining = sim.state().grains()[0].stock;
    assert!(remaining > 0.8 * stock && remaining < 0.9 * stock);
    assert_eq!(sim.state().grains()[1].stock, stock);
    assert_eq!(receipt.deposited, stock - remaining);
    assert_eq!(
        sim.state().dissolved().iter().sum::<f64>(),
        stock - remaining
    );
}

#[test]
fn sink_laws_keep_dissolution_when_radius_squared_underflows() {
    let stock = 1e-210;
    let density = 1e300;
    let flux = 1e200;
    let target = 1e-71;
    let radius = (3.0 / (4.0 * PI)).cbrt() * 1e-170;
    let recession = (flux / density) * (target / radius);
    let squared_shrink = (2e-271 / radius) * (target / radius);
    for (law, expected) in [
        (
            Kinetics::SurfaceSink { flux },
            stock * (1.0 - recession).powi(3),
        ),
        (
            Kinetics::DiffusionSink {
                diffusivity: 1e-70,
                saturation: 1e99,
            },
            stock * (1.0 - squared_shrink).powf(1.5),
        ),
    ] {
        let model = Model::new(
            PeriodicTransport::new(10, 1.0, 0.05, 0.0).unwrap(),
            1.0,
            Solid::new(1.0, density).unwrap(),
            Fluid::new(1.0, density, 0.0, 300.0).unwrap(),
            stock / 4.0,
            stepping(target),
        )
        .unwrap();
        let mut sim = owner(
            model,
            Regime {
                min_brownian_peclet: 0.0,
                ..PERMISSIVE
            },
            vec![1.0; 10],
            vec![(grain(0, 0.1, stock), law)],
            1,
        )
        .unwrap();
        sim.prepare_until(target, &mut SubstepBudget::new(1))
            .unwrap()
            .commit();
        assert!((sim.state().grains()[0].stock / expected - 1.0).abs() < 2e-14);
    }
}

#[test]
fn saturated_subnormal_bath_keeps_stock_and_has_no_event() {
    let unit = f64::from_bits(1);
    let model = Model::new(
        PeriodicTransport::new(4, 1.0, 0.05, 0.0).unwrap(),
        8.0 * unit,
        Solid::new(1.0, 1.0).unwrap(),
        Fluid::new(1.0, 1.0, 0.0, 300.0).unwrap(),
        0.5,
        stepping(0.01),
    )
    .unwrap();
    let law = Kinetics::MassTransfer {
        diffusivity: 0.002,
        saturation: 0.5,
        surface_rate: None,
        sherwood: Sherwood::Stagnant,
    };
    let mut sim = owner(
        model,
        Regime {
            max_radius_ratio: f64::MAX,
            min_brownian_peclet: 0.0,
            ..PERMISSIVE
        },
        vec![unit; 4],
        vec![(grain(0, 0.125, 1.0), law)],
        1,
    )
    .unwrap();
    let (_, receipt) = sim
        .prepare_until(0.01, &mut SubstepBudget::new(1))
        .unwrap()
        .commit();
    assert!(matches!(receipt.arrival, Arrival::Horizon { at } if at == 0.01));
    assert_eq!(sim.state().grains()[0].stock, 1.0);
    assert_eq!(sim.state().dissolved(), &[unit; 4]);
    assert!(sim.pending().is_empty());
}

#[test]
fn surface_sink_first_integral() {
    let mut sim = oracle(vec![(grain(0, 0.1, 1.0), SURFACE)], 0.1, 790);
    let mut work = SubstepBudget::new(790);
    for step in 1..=790 {
        let target = step as f64 / 100.0;
        let (_, receipt) = sim.prepare_until(target, &mut work).unwrap().commit();
        assert_eq!(receipt.substeps, 1);
        let (time, record) = (sim.state().time(), sim.state().grains()[0]);
        let invariant = record.position - 0.1 - 0.05 * time - 0.1 * (1.0 - record.stock);
        assert!(circular(invariant) <= 1e-14);
    }
}

#[test]
fn conservation_by_construction() {
    let mut sim = coupled(0.005, 400);
    let policy = InventoryPolicy::new(34, 1, 1_000_000_000_000).unwrap();
    let mut checks = InventoryBudget::new(400);
    let mut work = SubstepBudget::new(400);
    for step in 1..=400 {
        let before = sim.state().clone();
        let target = step as f64 * 0.005;
        let prepared = sim
            .prepare_until_checked(target, &mut work, policy, &mut checks)
            .unwrap();
        let (_, receipt) = prepared.commit();
        assert_eq!(receipt.measured.substeps, 1);
        assert_eq!(
            (receipt.ledger.cells(), receipt.ledger.stocks()),
            (32, (2, 2))
        );
        for (old, new) in before.grains().iter().zip(sim.state().grains()) {
            assert!(new.stock.to_bits() <= old.stock.to_bits());
        }
    }
    let initial = sim.initial_inventory();
    assert!((sim.state().total_salt() - initial).abs() <= 1e-12 * initial);
    assert_eq!(checks.remaining(), 0);
}

#[test]
fn positivity_comparison_and_no_clipping() {
    let mut sim = coupled(0.005, 1);
    let source = sim.state().dissolved().to_vec();
    let mut work = SubstepBudget::new(1_000);
    let (_, receipt) = sim.prepare_until(2.0, &mut work).unwrap().commit();
    let transport = PeriodicTransport::new(32, 1.0, 2e-3, 0.05).unwrap();
    let reference = transport.evolve(&source, 2.0).unwrap();
    let scale = source.iter().copied().fold(0.0, f64::max);
    for (value, flow) in sim.state().dissolved().iter().zip(&reference) {
        assert!(*value >= 0.0 && *value >= flow - 1e-12 * scale);
    }
    assert!(receipt.minimum_dissolved >= 0.0);
    // Sparse field, D = 0: RustFFT rounds one cell to about −3e-19 here. No clipping.
    let mut pulse = vec![0.0; 32];
    pulse[0] = 1.0;
    let model = model(32, 0.0, 1.135, RESIDUAL, stepping(0.01));
    let grains = vec![(grain(0, 0.5, 1.0), FIRST_ORDER)];
    let mut sparse = owner(model, PERMISSIVE, pulse, grains, 1).unwrap();
    let before = bits(sparse.state());
    let outcome = sparse.prepare_until(0.01, &mut work).map(|p| p.commit());
    assert!(matches!(
        outcome,
        Err(SuspensionError::Numerical(NumericalError::Negative { value, .. })) if value > -1e-17
    ));
    assert_eq!(bits(sparse.state()), before);
    assert_eq!(sparse.delay_budget(), allowances(0, 1));
}

#[test]
fn no_event_before_threshold() {
    let mut sim = single(FIRST_ORDER);
    let mut work = SubstepBudget::new(1_000);
    let (_, receipt) = sim.prepare_until(7.9, &mut work).unwrap().commit();
    assert_eq!(receipt.arrival, Arrival::Horizon { at: 7.9 });
    assert_eq!(receipt.event_trials, 0);
    assert!(sim.state().grains()[0].stock > RESIDUAL);
    assert_eq!(sim.marking(), &[1]);
    assert!(sim.pending().is_empty());
}

#[test]
fn event_stops_strictly_before_target() {
    let mut sim = single(SURFACE);
    let mut work = SubstepBudget::new(1_000);
    let (_, receipt) = sim.prepare_until(10.0, &mut work).unwrap().commit();
    let hi = event(&receipt).0.hi;
    assert!(hi < 10.0);
    let pending = Some(SuspensionError::PendingExtinction { grain: id(0) });
    assert_eq!(sim.prepare_until(10.0, &mut work).err(), pending);
    assert_eq!(sim.delay_budget(), allowances(7, 7));
    let (_, reset) = sim.prepare_extinguish(id(0)).unwrap().commit();
    assert_eq!(
        (reset.at, reset.major.1 + reset.minor.1),
        (hi, reset.residual)
    );
    assert_eq!((sim.marking(), sim.state().time()), (&[0][..], hi));
    assert!(sim.state().grains().is_empty());
    let (_, receipt) = sim.prepare_until(10.0, &mut work).unwrap().commit();
    assert_eq!(receipt.arrival, Arrival::Horizon { at: 10.0 });
    assert_eq!((receipt.substeps, receipt.minimum_stock), (1, None));

    let mut again = single(SURFACE);
    let (_, receipt) = again.prepare_until(hi, &mut work).unwrap().commit();
    assert_eq!((event(&receipt).0.hi, receipt.arrival.at()), (hi, hi));
}

#[test]
fn simultaneous_extinction_is_ordered_by_id() {
    let grains = vec![(grain(3, 0.2, 1.0), SURFACE), (grain(7, 0.6, 1.0), SURFACE)];
    let mut sim = oracle(grains, 0.1, 4);
    let mut work = SubstepBudget::new(1_000);
    let (_, receipt) = sim.prepare_until(10.0, &mut work).unwrap().commit();
    let (bracket, pending) = event(&receipt);
    assert_eq!(pending.iter().collect::<Vec<_>>(), [id(3), id(7)]);
    assert_eq!(sim.pending(), pending);
    // Both guards touch at hi: id 3 is the declared priority, not a finding.
    let crossing = bracket.crossing();
    assert_eq!((crossing.crossed(), crossing.least()), (1 << 3 | 1 << 7, 3));
    assert_eq!(bracket.sole(), None);
    let source = bits(sim.state());
    let order = Some(SuspensionError::ExtinctionOrder { expected: id(3) });
    assert_eq!(sim.prepare_extinguish(id(7)).err(), order);
    assert_eq!(bits(sim.state()), source);
    assert_eq!((sim.marking(), sim.remaining_actions()), (&[2][..], 2));
    let policy = InventoryPolicy::new(34, 1, 1_000_000_000_000).unwrap();
    let mut checks = InventoryBudget::new(2);
    for (grain, marking) in [(id(3), 1), (id(7), 0)] {
        let prepared = sim.prepare_extinguish_checked(grain, policy, &mut checks);
        let (_, receipt) = prepared.unwrap().commit();
        assert_eq!(receipt.measured.grain, grain);
        assert_eq!(receipt.measured.remaining_grains, marking);
        assert_eq!(
            (sim.marking(), sim.state().time()),
            (&[marking][..], bracket.hi)
        );
    }
    assert_eq!((sim.remaining_actions(), checks.remaining()), (0, 0));
}

#[test]
fn ledger_accepts_derived_deposit_refuses_drift() {
    let ledger = |cells, stocks| Ledger { cells, stocks };
    let source = ledger(&[1.0, 1.0, 1.0], &[0.5]);
    let strict = InventoryPolicy::new(4, 1, 5).unwrap();
    let mut checks = InventoryBudget::new(10);
    let moved = ledger(&[1.125, 1.125, 1.0], &[0.25]);
    let report = strict.check_ledger(source, moved, &mut checks).unwrap();
    assert!(report.inventory().is_exact());
    let cells_only = InventoryPolicy::new(3, 1, 5).unwrap();
    let drift = Err(InventoryError::Drift);
    assert_eq!(
        cells_only.check(source.cells, moved.cells, &mut checks),
        drift
    );
    let created = ledger(&[1.25, 1.25, 1.0], &[0.25]);
    assert_eq!(
        strict.check_ledger(source, created, &mut checks).err(),
        drift.err()
    );
    let loose = InventoryPolicy::new(4, 1, 4).unwrap();
    let report = loose.check_ledger(source, created, &mut checks).unwrap();
    assert!(!report.inventory().is_exact());
    let lost = ledger(&[1.0, 1.0, 1.0], &[0.25]);
    assert_eq!(
        strict.check_ledger(source, lost, &mut checks).err(),
        drift.err()
    );
    // A removed grain pads with +0.0; a wider policy pads both sides.
    let removed = ledger(&[1.25, 1.25, 1.0], &[]);
    let wide = InventoryPolicy::new(8, 0, 1).unwrap();
    let report = wide.check_ledger(source, removed, &mut checks).unwrap();
    assert_eq!(report.stocks(), (1, 0));
    let narrow = InventoryPolicy::new(3, 0, 1).unwrap();
    let refused = narrow.check_ledger(source, removed, &mut checks);
    assert!(matches!(refused, Err(InventoryError::Shape { .. })));
    // Seven admitted checks; each spends one credit, refused or not.
    assert_eq!(checks.remaining(), 3);
}

#[test]
fn cancellation_retains_everything() {
    let mut sim = single(SURFACE);
    let source = bits(sim.state());
    let mut work = SubstepBudget::new(1_000);
    let used = {
        let prepared = sim.prepare_until(10.0, &mut work).unwrap();
        let receipt = prepared.receipt();
        event(receipt);
        u64::from(receipt.substeps + receipt.halvings + receipt.event_trials)
    };
    assert_eq!(work.remaining(), 1_000 - used);
    assert_eq!((bits(sim.state()), sim.marking()), (source, &[1][..]));
    assert_eq!(sim.delay_budget(), allowances(7, 8));
    sim.prepare_until(10.0, &mut work).unwrap().commit();
    let cut = bits(sim.state());
    drop(sim.prepare_extinguish(id(0)).unwrap());
    assert_eq!(bits(sim.state()), cut);
    assert_eq!((sim.marking(), sim.remaining_actions()), (&[1][..], 1));
    let unknown = Some(SuspensionError::UnknownGrain { grain: id(1) });
    assert_eq!(sim.prepare_extinguish(id(1)).err(), unknown);
}

#[test]
fn preflight_refusals_spend_nothing() {
    let mut sim = single(SURFACE);
    let mut work = SubstepBudget::new(0);
    let mut checks = InventoryBudget::new(0);
    for target in [0.0, -1.0, f64::NAN, f64::INFINITY] {
        let refused = sim.prepare_until(target, &mut work).err();
        assert_eq!(refused, Some(SuspensionError::Time));
    }
    let narrow = InventoryPolicy::new(32, 0, 1).unwrap();
    let refused = sim.prepare_until_checked(1.0, &mut work, narrow, &mut checks);
    assert!(matches!(
        refused,
        Err(SuspensionError::InventoryCheck(
            InventoryError::Shape { .. }
        ))
    ));
    assert_eq!(sim.delay_budget(), allowances(8, 8));
    // Admitted work spends the attempt, then refuses on the empty work budget.
    let policy = InventoryPolicy::new(33, 0, 1).unwrap();
    let refused = sim.prepare_until_checked(1.0, &mut work, policy, &mut checks);
    assert_eq!(refused.err(), Some(SuspensionError::Substeps));
    assert_eq!(sim.delay_budget(), allowances(7, 8));
    let inactive = SuspensionError::GuardInactive {
        grain: id(0),
        stock: 1.0,
    };
    assert_eq!(sim.prepare_extinguish(id(0)).err(), Some(inactive));
    assert_eq!(sim.state().time(), 0.0);
}

#[test]
fn zero_dissolution_matches_the_pilot_field_bit_for_bit() {
    let transport = PeriodicTransport::new(32, 1.0, 1e-3, 0.05).unwrap();
    let packet = Particle {
        position: 0.1,
        salt_amount: 1.0,
    };
    let tolerance = MassTolerance {
        absolute: 1e-12,
        relative: 1e-12,
    };
    let budget = allowances(1, 1);
    let mut pilot =
        Simulation::new(transport, oracle_field(), packet, 1, budget, tolerance).unwrap();
    let still = Kinetics::FirstOrder { rate: 0.0 };
    let mut sim = oracle(vec![(grain(0, 0.1, 1.0), still)], 0.1, 1);
    let mut work = SubstepBudget::new(100);
    let (_, receipt) = sim.prepare_until(2.5, &mut work).unwrap().commit();
    pilot.advance_until(2.5).unwrap();
    assert_eq!((receipt.substeps, receipt.deposited), (25, 0.0));
    let words = |field: &[f64]| field.iter().map(|v| v.to_bits()).collect::<Vec<_>>();
    assert_eq!(
        words(sim.state().dissolved()),
        words(pilot.state().dissolved())
    );
    let record = sim.state().grains()[0];
    assert_eq!(record.stock, 1.0);
    // Slip 0.03 a0² adds to the fluid velocity; positions agree to rounding.
    let expected = pilot.state().particle().unwrap().position + 0.03 * 2.5;
    assert!((record.position - expected).abs() < 1e-14);
}

#[test]
fn self_interaction_regime() {
    let still = model(32, 0.0, 2.35, 1e-4, stepping(0.005));
    let grains = vec![(grain(0, 0.1, 0.02), COUPLED)];
    let refused = owner(still, PERMISSIVE, vec![0.01; 32], grains, 1);
    assert!(matches!(refused, Err(SuspensionError::Regime { .. })));
    let mut dissolved = Vec::new();
    for cells in [16, 32, 64, 128, 256] {
        let field = vec![0.3 / cells as f64; cells];
        let model = model(cells, 2e-3, 2.35, 1e-6, stepping(0.005));
        let grains = vec![(grain(0, 0.1003, 0.02), COUPLED)];
        let mut sim = owner(model, PERMISSIVE, field, grains, 1).unwrap();
        let mut work = SubstepBudget::new(1_000);
        let (_, receipt) = sim.prepare_until(2.0, &mut work).unwrap().commit();
        dissolved.push(receipt.deposited);
    }
    // Prototype: 1.70e-5, 1.34e-5, 8.05e-6, 4.87e-6.
    let differences: Vec<_> = dissolved.windows(2).map(|w| (w[1] - w[0]).abs()).collect();
    assert!(differences.windows(2).all(|w| w[1] < w[0]));
    assert!((differences[0] - 1.70e-5).abs() < 1e-7 && (differences[3] - 4.87e-6).abs() < 1e-8);
}

#[test]
fn static_regime_checks() {
    let build = |regime| {
        let model = model(32, 1e-3, 1.135, RESIDUAL, stepping(0.1));
        let grains = vec![(grain(0, 0.1, 1.0), SURFACE)];
        owner(model, regime, oracle_field(), grains, 1).err()
    };
    // Re_p(a0) = 2 · 1 · 0.03 = 0.06; a0 / R_c = √π ≈ 1.77.
    let fast = build(Regime {
        max_particle_reynolds: 0.05,
        ..PERMISSIVE
    });
    assert!(matches!(
        fast,
        Some(SuspensionError::Regime { what: "particle Reynolds number", value })
            if (value - 0.06).abs() < 1e-12
    ));
    for regime in [
        Regime {
            max_radius_ratio: 1.0,
            ..PERMISSIVE
        },
        Regime {
            min_brownian_peclet: f64::MAX,
            ..PERMISSIVE
        },
    ] {
        assert!(matches!(
            build(regime),
            Some(SuspensionError::Regime { .. })
        ));
    }
    assert_eq!(build(PERMISSIVE), None);
}

fn tiny_grain_regime(
    cross_section: f64,
    max_radius_ratio: f64,
) -> Result<Suspension, SuspensionError> {
    let model = Model::new(
        PeriodicTransport::new(4, 4.0, 0.05, 0.0).unwrap(),
        cross_section,
        Solid::new(1.0, 1e300).unwrap(),
        Fluid::new(1.0, 1e300, 1.0, 300.0).unwrap(),
        5e-301,
        stepping(0.1),
    )
    .unwrap();
    owner(
        model,
        Regime {
            max_particle_reynolds: 0.0,
            max_radius_ratio,
            min_brownian_peclet: 0.0,
        },
        vec![0.0; 4],
        vec![(grain(0, 0.0, 1e-300), Kinetics::FirstOrder { rate: 0.0 })],
        1,
    )
}

#[test]
fn radius_regime_keeps_subnormal_cross_section() {
    let result = tiny_grain_regime(f64::from_bits(1), 0.1);
    assert!(result.is_ok(), "{:?}", result.err());
    assert!(matches!(
        tiny_grain_regime(f64::from_bits(1), 1e-40),
        Err(SuspensionError::Regime { what: "radius to channel ratio", value })
            if value > 4.9e-39 && value < 5.0e-39,
    ));
}

#[test]
fn radius_regime_refuses_a_lost_positive_ratio() {
    assert!(matches!(
        tiny_grain_regime(1e300, 0.0),
        Err(SuspensionError::Numerical(NumericalError::Nonfinite)),
    ));
}

#[test]
fn construction_validates_every_grain() {
    let build = |grains: Vec<(Grain, Kinetics)>, actions: u64| {
        let model = model(32, 1e-3, 1.135, RESIDUAL, stepping(0.1));
        let tolerance = MassTolerance {
            absolute: 0.0,
            relative: 1e-12,
        };
        let budget = allowances(1, 1);
        let field = oracle_field();
        Suspension::new(model, PERMISSIVE, field, grains, actions, budget, tolerance).err()
    };
    let parameter = |name| Some(SuspensionError::Numerical(NumericalError::Parameter(name)));
    let order = parameter("grain ids sorted and unique");
    for first in [2, 1] {
        let pair = vec![
            (grain(first, 0.1, 1.0), SURFACE),
            (grain(1, 0.2, 1.0), SURFACE),
        ];
        assert_eq!(build(pair, 2), order);
    }
    let one = |record, kinetics| vec![(record, kinetics)];
    let position = parameter("grain position in [0,L)");
    assert_eq!(build(one(grain(0, 1.0, 1.0), SURFACE), 1), position);
    let stock = parameter("grain stock above the residual");
    assert_eq!(build(one(grain(0, 0.1, RESIDUAL), SURFACE), 1), stock);
    let actions = parameter("action budget below the grain count");
    assert_eq!(build(one(grain(0, 0.1, 1.0), SURFACE), 0), actions);
    let negative = Kinetics::FirstOrder { rate: -1.0 };
    let rate = parameter("first-order rate");
    assert_eq!(build(one(grain(0, 0.1, 1.0), negative), 1), rate);
    assert_eq!(GrainId::new(64), None);
    assert_eq!(GrainId::new(63).map(GrainId::get), Some(63));
}

#[test]
fn schmidt_preserves_compensating_scales_and_refuses_lost_results() {
    for (viscosity, density, diffusivity, expected) in [
        (1e308, 1e308, 10.0, 0.1),
        (
            2.0_f64.powi(1000),
            2.0_f64.powi(1000),
            2.0_f64.powi(100),
            2.0_f64.powi(-100),
        ),
        (
            2.0_f64.powi(-1000),
            2.0_f64.powi(-1000),
            2.0_f64.powi(-100),
            2.0_f64.powi(100),
        ),
        (f64::from_bits(1), 1.0, 1.0, f64::from_bits(1)),
    ] {
        let actual = Fluid::new(viscosity, density, 0.0, 300.0)
            .unwrap()
            .schmidt(diffusivity)
            .unwrap();
        assert_eq!(actual, expected);
    }
    for (viscosity, density) in [(f64::MAX, f64::from_bits(1)), (f64::from_bits(1), f64::MAX)] {
        assert_eq!(
            Fluid::new(viscosity, density, 0.0, 300.0)
                .unwrap()
                .schmidt(1.0),
            Err(NumericalError::Nonfinite)
        );
    }
}

#[test]
fn brownian_peclet_preserves_compensating_scales_and_exact_zeros() {
    let solid = Solid::new(1.0, 2.0).unwrap();
    let reference = (4.0 * PI / 3.0) / 1.380_649e-23;
    for (gravity, radius, temperature) in [
        (2.0_f64.powi(800), 2.0_f64.powi(-200), 1.0),
        (2.0_f64.powi(-800), 2.0_f64.powi(200), 1.0),
        (f64::from_bits(1), 1.0, f64::from_bits(1)),
    ] {
        let actual = Fluid::new(1.0, 1.0, gravity, temperature)
            .unwrap()
            .brownian_peclet(&solid, radius)
            .unwrap();
        assert!((actual / reference - 1.0).abs() < 5e-16);
    }
    for (density, gravity, radius, temperature) in [
        (2.0, f64::MAX, f64::MAX, f64::from_bits(1)),
        (1.0, 0.0, f64::MAX, f64::from_bits(1)),
        (1.0, f64::MAX, 0.0, f64::from_bits(1)),
    ] {
        assert_eq!(
            Fluid::new(1.0, density, gravity, temperature)
                .unwrap()
                .brownian_peclet(&solid, radius),
            Ok(0.0)
        );
    }
    for radius in [f64::from_bits(1), f64::MAX] {
        assert_eq!(
            Fluid::new(1.0, 1.0, 1.0, 300.0)
                .unwrap()
                .brownian_peclet(&solid, radius),
            Err(NumericalError::Nonfinite)
        );
    }
}

proptest! {
    #[test]
    fn schmidt_matches_exact_power_of_two_ratios(
        viscosity in -1074_i32..=1023,
        density in -1074_i32..=1023,
        diffusivity in -1074_i32..=1023,
    ) {
        let power = |exponent: i32| {
            if exponent >= -1022 {
                f64::from_bits(((exponent + 1023) as u64) << 52)
            } else {
                f64::from_bits(1 << (exponent + 1074))
            }
        };
        let actual = Fluid::new(power(viscosity), power(density), 0.0, 300.0)
            .unwrap()
            .schmidt(power(diffusivity));
        let exponent = viscosity - density - diffusivity;
        let expected = if (-1074..=1023).contains(&exponent) {
            Ok(power(exponent))
        } else {
            Err(NumericalError::Nonfinite)
        };
        prop_assert_eq!(actual, expected);
    }
}

#[test]
fn creeping_flow_sherwood_and_series_resistance() {
    assert_eq!(stokes::creeping_flow_sherwood(0.0).unwrap(), 2.0);
    assert!((stokes::creeping_flow_sherwood(999.0).unwrap() - 11.0).abs() < 1e-12);
    assert!(stokes::creeping_flow_sherwood(-1.0).is_err());
    assert!(stokes::creeping_flow_sherwood(f64::NAN).is_err());
    assert_eq!(stokes::series_mass_transfer(1.0, 1.0).unwrap(), 0.5);
    let series = stokes::series_mass_transfer(0.004, 0.02).unwrap();
    assert!((series - 1.0 / 300.0).abs() < 1e-15);
    assert!(stokes::series_mass_transfer(0.0, 1.0).is_err());
    assert!(stokes::series_mass_transfer(1.0, f64::INFINITY).is_err());
}

#[test]
fn coupled_scan_does_not_erase_an_interior_crossing_with_an_overshot_predictor() {
    let model = Model::new(
        PeriodicTransport::new(10, 1.0, 0.1, 0.0).unwrap(),
        1.0,
        Solid::new(4.0 * PI / 3.0, 1.0).unwrap(),
        Fluid::new(1.0, 1.0, 0.0, 300.0).unwrap(),
        0.97,
        stepping(0.5),
    )
    .unwrap();
    let kinetics = Kinetics::MassTransfer {
        diffusivity: 1.0 / (4.0 * PI),
        saturation: 1.0,
        surface_rate: None,
        sherwood: Sherwood::Stagnant,
    };
    let regime = Regime {
        max_particle_reynolds: 0.0,
        max_radius_ratio: 2.0,
        min_brownian_peclet: 0.0,
    };
    let mut sim = owner(
        model,
        regime,
        vec![0.0; 10],
        vec![(grain(0, 0.0, 1.0), kinetics)],
        1,
    )
    .unwrap();
    let (_, receipt) = sim
        .prepare_until(0.5, &mut SubstepBudget::new(64))
        .unwrap()
        .commit();
    let Arrival::Event { at, bracket, .. } = receipt.arrival else {
        panic!("midpoint saturation must not erase the crossing");
    };
    assert!(at > 0.0 && at < 0.1);
    assert!(receipt.halvings >= 1);
    assert!(bracket.stock_lo > 0.97 && bracket.stock_hi <= 0.97);
    assert_eq!(sim.state().grains()[0].stock, bracket.stock_hi);
    assert!(sim.state().dissolved().iter().all(|&n| n >= 0.0));
    assert!((sim.state().total_salt() - 1.0).abs() < 1e-12);
}

#[test]
fn field_coupled_event_brackets_the_fixed_numerical_trajectory() {
    let build = |max_event_iterations| {
        let step = Stepping {
            max_event_iterations,
            ..stepping(0.05)
        };
        let model = model(32, 2e-3, 2.35, 1e-4, step);
        let grains = vec![(grain(0, 0.3, 3e-4), COUPLED)];
        owner(model, PERMISSIVE, vec![0.1 / 32.0; 32], grains, 2).unwrap()
    };
    let mut sim = build(64);
    let mut work = SubstepBudget::new(1_000);
    let (_, receipt) = sim.prepare_until(10.0, &mut work).unwrap().commit();
    let Arrival::Event { at, bracket, .. } = receipt.arrival else {
        panic!("expected an event");
    };
    assert!(bracket.stock_lo > 1e-4 && 1e-4 >= bracket.stock_hi);
    assert!(bracket.crossing().is_tight() && at < 10.0);
    assert!(receipt.event_trials <= 16);
    let policy = InventoryPolicy::new(33, 1, 1_000_000_000_000).unwrap();
    let mut checks = InventoryBudget::new(1);
    let prepared = sim.prepare_extinguish_checked(id(0), policy, &mut checks);
    prepared.unwrap().commit();
    assert_eq!(sim.marking(), &[0]);

    let mut unresolved = build(1);
    let source = bits(unresolved.state());
    let outcome = unresolved.prepare_until(10.0, &mut work).err();
    assert!(matches!(
        outcome,
        Some(SuspensionError::EventUnresolved { lo, hi }) if lo < hi && hi < 10.0
    ));
    assert_eq!(bits(unresolved.state()), source);
    assert_eq!(unresolved.delay_budget(), allowances(1, 2));
}

#[test]
fn every_grain_id_is_a_crossing_guard() {
    assert_eq!(usize::from(GrainId::LIMIT), CROSSING_MAX_GUARDS);
    assert_eq!(GrainId::new(63).map(GrainId::get), Some(63));
    // Id 63 makes the widest family: 64 guards, 63 of them absent at +∞.
    let mut sim = oracle(vec![(grain(63, 0.1, 1.0), SURFACE)], 0.1, 1);
    let mut work = SubstepBudget::new(1_000);
    let (_, receipt) = sim.prepare_until(10.0, &mut work).unwrap().commit();
    let (bracket, pending) = event(&receipt);
    let crossing = bracket.crossing();
    assert_eq!(crossing.lower().len(), CROSSING_MAX_GUARDS);
    assert!(
        crossing.lower()[..63]
            .iter()
            .all(|stock| *stock == f64::INFINITY)
    );
    assert_eq!(
        (crossing.crossed(), bracket.sole()),
        (1 << 63, Some(id(63)))
    );
    assert_eq!(pending.first(), Some(id(63)));
    assert!((bracket.hi - 8.0).abs() <= 1e-12);
}
