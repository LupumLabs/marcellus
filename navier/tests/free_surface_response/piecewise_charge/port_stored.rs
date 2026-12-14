use super::air_records::RECORDS;
use super::port::{
    BENCHMARK, Cell, admitted, amplified, approximate, cell, exact, slope_corners, unforced, upper,
    wave_numbers, words,
};
use super::port_air::{
    centred, derived, derived_reference, law_with, propose, propose_reference,
    rectangle as air_rectangle,
};
use super::port_allowance::{
    External, Normal, below, bits, fed, minimal, node_heights, own_load, ratio_to_f64, reference,
    run, upper_root, with_mass,
};
use super::*;
use navier::free_surface::response::piecewise_flow::charge::radius::{
    DimensionalRadius, RadiusRefusal, RadiusWordsV1,
    kernel::port::{
        PortCandidates, PortRefusal,
        allowance::{
            AllowanceRefusal, PortAllowance, PortLawV2, PortReferenceV2, evaluate_port_allowance,
            evaluate_port_allowance_with_laws,
        },
        evaluate_port_radius,
        stored::{
            ResponseSourceV1, StoredCandidates, StoredCornerV1, StoredEntryCandidates,
            StoredRadius, StoredReadoutCandidates, StoredRefusal, StoredResponseV1, StoredWeightV1,
            air::{AirCorner, AirReference, evaluate_air_corner, evaluate_air_reference},
            evaluate_stored_entry, evaluate_stored_port_radius,
            evaluate_stored_port_radius_with_responses, evaluate_stored_readout,
        },
    },
    propose_radius,
};
use proptest::prelude::*;
use std::sync::LazyLock;

/// Reference law near 20 m/s: reactive estimate `Hc` and slope `G`, in Pa/m.
const LAW: [(f64, f64); 3] = [(-160.0, 14.4), (0.0, 0.0), (-60.0, 6.4)];
/// Half-width of a one percent reactive interval.
const SPREAD: [f64; 3] = [1.6, 0.0, 0.6];
/// Dyadic parameters: `R` is 23.75, 32 and 34.75 Pa/m.
const DYADIC: [f64; 6] = [2.0, 3.0, 5.0, 7.0, 11.0, 0.5];
/// Word of a zero air density: the stored energy without added mass.
const NO_AIR: u64 = 0;
/// Benchmark air density in kg/m^3, with `m_a = 1.75 kg/m^2` at
/// `q = 0.7 1/m`, `rho_a g = 12.017 Pa/m`.
pub(super) const AIR: f64 = 1.225;

fn value(x: f64) -> Q {
    word(x.to_bits())
}

/// Stored weight of a signed binary64 value.
fn weight(x: f64) -> StoredWeightV1 {
    StoredWeightV1 {
        magnitude: words(x.abs()),
        lowers: x < 0.0,
    }
}

fn signed(weight: &StoredWeightV1) -> Q {
    let magnitude = exact(weight.magnitude);
    if weight.lowers { -magnitude } else { magnitude }
}

/// `Hs = Hc` on every mode.
pub(super) fn wind_weights() -> [StoredWeightV1; 3] {
    LAW.map(|(reactive, _)| weight(reactive))
}

/// Largest binary64 word at or below an exact value.
fn lower(value: &Q) -> RadiusWordsV1 {
    let up = upper(value, ratio_to_f64(value));
    if &exact(up) == value { up } else { below(up) }
}

fn above(word: RadiusWordsV1) -> RadiusWordsV1 {
    words(f64::from_bits(approximate(word).to_bits() + 1))
}

fn smallest(value: &Q) -> RadiusWordsV1 {
    upper(value, ratio_to_f64(value))
}

/// Independent exact statement of every stored acceptance inequality.
pub(super) struct Oracle {
    words: [u64; 6],
    air_word: u64,
    density: Q,
    /// `rho + rho_a`.
    inertia: Q,
    weight: Q,
    tension: Q,
    base_square: Q,
}

impl Oracle {
    /// The air word is read as a nonnegative value; its sign is checked apart.
    pub(super) fn new(parameters: &[u64; 6], air: u64) -> Self {
        let density = word(parameters[1]);
        Self {
            words: *parameters,
            air_word: air,
            inertia: &density + word(air & !(1 << 63)),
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

    fn restoring(&self, mode: usize) -> Q {
        &self.weight + &self.tension * self.wave_square(mode)
    }

    fn stored(&self, mode: usize, weight: &StoredWeightV1) -> Q {
        self.restoring(mode) + signed(weight)
    }

    fn ratios(&self, weights: &[StoredWeightV1; 3]) -> Vec<Q> {
        (0..3)
            .map(|mode| self.stored(mode, &weights[mode]) / self.restoring(mode))
            .collect()
    }

    fn largest_ratio(&self, weights: &[StoredWeightV1; 3]) -> Q {
        self.ratios(weights).into_iter().max().unwrap()
    }

    fn ceiling(&self, weights: &[StoredWeightV1; 3]) -> Q {
        self.largest_ratio(weights)
            .max(q(1))
            .max(&self.inertia / &self.density)
    }

    fn floor(&self, weights: &[StoredWeightV1; 3]) -> Q {
        self.ratios(weights).into_iter().min().unwrap().min(q(1))
    }

    /// Square of the smallest rate passing one mode with no velocity credit.
    fn rate_square(&self, response: &Q, wave: &Q, stored: &Q) -> Q {
        response * response * wave / (q(4) * &self.inertia * stored)
    }

    fn entry(
        &self,
        prior: &Q,
        weights: &[StoredWeightV1; 3],
        candidates: &StoredEntryCandidates,
    ) -> bool {
        let ceiling = exact(candidates.ceiling);
        let entry = exact(candidates.entry);
        let modes = (0..3).all(|mode| {
            let stored = self.stored(mode, &weights[mode]);
            !(weights[mode].lowers && weights[mode].magnitude.significand == 0)
                && stored > q(0)
                && &ceiling * self.restoring(mode) >= stored
        });
        let target = &ceiling * prior * prior;
        self.air_word >> 63 == 0
            && modes
            && ceiling >= q(1)
            && &ceiling * &self.density >= self.inertia
            && &entry * &entry >= target
            && (target > q(0) || entry == q(0))
    }

    fn mode(
        &self,
        mode: usize,
        carried: &StoredWeightV1,
        corner: &StoredCornerV1,
        rate: &Q,
        ratio: &Q,
    ) -> bool {
        let wave = exact(corner.wave_number);
        let stored = self.stored(mode, &corner.weight);
        let response = exact(corner.response);
        let shifted = rate * &self.inertia + exact(corner.velocity_response) * &wave;
        corner.weight == *carried
            && corner.velocity_response == RadiusWordsV1::ZERO
            && &wave * &wave >= self.wave_square(mode)
            && stored > q(0)
            && q(4) * rate * shifted * &stored >= &response * &response * &wave
            && ratio * self.restoring(mode) >= stored
    }

    fn step(
        &self,
        cell: &Cell,
        prior: &StoredRadius,
        corners: &[StoredCornerV1; 3],
        defects: &Q,
        candidates: &StoredCandidates,
    ) -> bool {
        let duration = word(cell.packet.duration);
        let rate = exact(candidates.rate);
        let kinematic_ratio = exact(candidates.ratio);
        let growth = exact(candidates.growth);
        let a = exact(candidates.combined_root);
        let b = exact(candidates.kinematic_root);
        let next = exact(candidates.next);
        let x = &rate * &duration;
        let start = exact(prior.words());
        let combined = &start * &start + ratio(cell.charge.momentum()) / q(4);
        let kinematic = &duration * &kinematic_ratio * ratio(cell.charge.kinematic()) / q(2);
        let amplified = &growth * (&a + &b + defects);
        let modes = (0..3).all(|mode| {
            self.mode(
                mode,
                &prior.weights()[mode],
                &corners[mode],
                &rate,
                &kinematic_ratio,
            )
        });
        prior.parameters() == self.words
            && prior.air_density() == self.air_word
            && modes
            && x <= q(1)
            && growth >= q(1) + &x + &x * &x
            && &a * &a >= combined
            && (combined > q(0) || a == q(0))
            && &b * &b >= kinematic
            && (kinematic > q(0) || b == q(0))
            && next >= amplified
            && (amplified > q(0) || next == q(0))
    }

    fn readout(&self, stored: &StoredRadius, candidates: &StoredReadoutCandidates) -> bool {
        let floor = exact(candidates.floor);
        let readout = exact(candidates.readout);
        let start = exact(stored.words());
        let modes = (0..3).all(|mode| {
            let level = self.stored(mode, &stored.weights()[mode]);
            level > q(0) && &floor * self.restoring(mode) <= level
        });
        let target = &start * &start;
        stored.parameters() == self.words
            && stored.air_density() == self.air_word
            && floor > q(0)
            && floor <= q(1)
            && modes
            && &readout * &readout * &floor >= target
            && (target > q(0) || readout == q(0))
    }
}

/// Smallest rate word passing every mode, and the mode it binds on.
pub(super) fn sharp_rate(oracle: &Oracle, corners: &[StoredCornerV1; 3]) -> (RadiusWordsV1, usize) {
    let mut best = (RadiusWordsV1::ZERO, 0);
    for (mode, corner) in corners.iter().enumerate() {
        let square = oracle.rate_square(
            &exact(corner.response),
            &exact(corner.wave_number),
            &oracle.stored(mode, &corner.weight),
        );
        let rate = upper_root(&square);
        if exact(rate) > exact(best.0) {
            best = (rate, mode);
        }
    }
    best
}

fn sharp_entry(oracle: &Oracle, prior: &Q, weights: &[StoredWeightV1; 3]) -> StoredEntryCandidates {
    let ceiling = smallest(&oracle.ceiling(weights));
    StoredEntryCandidates {
        ceiling,
        entry: upper_root(&(exact(ceiling) * prior * prior)),
    }
}

/// Smallest words passing every check after the mode checks.
pub(super) fn sharp_step(
    cell: &Cell,
    prior: &StoredRadius,
    defects: &Q,
    rate: RadiusWordsV1,
    kinematic_ratio: RadiusWordsV1,
) -> StoredCandidates {
    let duration = word(cell.packet.duration);
    let x = exact(rate) * &duration;
    let growth = smallest(&(q(1) + &x + &x * &x));
    let start = exact(prior.words());
    let combined_root = upper_root(&(&start * &start + ratio(cell.charge.momentum()) / q(4)));
    let kinematic_root =
        upper_root(&(&duration * exact(kinematic_ratio) * ratio(cell.charge.kinematic()) / q(2)));
    let amplified = exact(growth) * (exact(combined_root) + exact(kinematic_root) + defects);
    StoredCandidates {
        rate,
        growth,
        ratio: kinematic_ratio,
        combined_root,
        kinematic_root,
        next: smallest(&amplified),
    }
}

pub(super) fn sharp_readout(oracle: &Oracle, stored: &StoredRadius) -> StoredReadoutCandidates {
    let floor = lower(&oracle.floor(&stored.weights()));
    let start = exact(stored.words());
    StoredReadoutCandidates {
        floor,
        readout: upper_root(&(&start * &start / exact(floor))),
    }
}

/// The checked allowance of a cell, with every reference mass at `rho_a / q`
/// for the air density word `air`.
pub(super) fn allowance_at(
    packet: &PiecewiseCellWordsV1,
    external: &External,
    air: u64,
    references: &[PortReferenceV2; 3],
) -> PortAllowance {
    let massed =
        [0, 1, 2].map(|mode| with_mass(packet, f64::from_bits(air), references[mode], mode));
    let candidates = minimal(packet, external, &massed);
    evaluate_port_allowance(packet, external, air, &massed, &candidates).unwrap()
}

/// The benchmark cell of the port tests and its checked allowances under the
/// wind law with a one percent interval, without and with the air.
struct Fixture {
    cell: Cell,
    allowance: PortAllowance,
    heavy: PortAllowance,
}

pub(super) fn fixture_references() -> [PortReferenceV2; 3] {
    let q = wave_numbers();
    [0, 1, 2].map(|mode| reference(LAW[mode].0, LAW[mode].1, SPREAD[mode], q[mode]))
}

static FIXTURE: LazyLock<Fixture> = LazyLock::new(|| {
    let cell = cell(1.0);
    let references = fixture_references();
    let external = own_load(&cell.packet);
    let allowance = allowance_at(&cell.packet, &external, NO_AIR, &references);
    let heavy = allowance_at(&cell.packet, &external, AIR.to_bits(), &references);
    assert_eq!(heavy.air_density(), AIR.to_bits());
    Fixture {
        cell,
        allowance,
        heavy,
    }
});

fn allowance_value(fixture: &Fixture) -> Q {
    exact(fixture.allowance.radius().words())
}

/// `Hs = Hc` with response `|G| + spread` on every mode.
pub(super) fn wind_corners() -> [StoredCornerV1; 3] {
    let q = wave_numbers();
    let weights = wind_weights();
    [0, 1, 2].map(|mode| StoredCornerV1 {
        weight: weights[mode],
        response: smallest(&(value(LAW[mode].1.abs()) + value(SPREAD[mode]))),
        velocity_response: RadiusWordsV1::ZERO,
        wave_number: q[mode],
    })
}

/// A stored radius at `prior` under `weights`, by the sharp entry.
pub(super) fn entered(oracle: &Oracle, prior: f64, weights: &[StoredWeightV1; 3]) -> StoredRadius {
    let candidates = sharp_entry(oracle, &value(prior), weights);
    evaluate_stored_entry(
        &admitted(prior),
        &oracle.words,
        oracle.air_word,
        weights,
        &candidates,
    )
    .unwrap()
}

static BENCHMARK_WORDS: LazyLock<[u64; 6]> =
    LazyLock::new(|| Parameters::new(BENCHMARK).unwrap().bits());
static DYADIC_WORDS: LazyLock<[u64; 6]> = LazyLock::new(|| Parameters::new(DYADIC).unwrap().bits());

#[test]
fn zero_weights_reproduce_the_port_step_word_for_word() {
    let fixture = &*FIXTURE;
    let cell = &fixture.cell;
    let prior = admitted(0.25);
    let parameters = cell.packet.parameters;
    let zero = [StoredWeightV1::ZERO; 3];
    let one = words(1.0);
    let entry = evaluate_stored_entry(
        &prior,
        &parameters,
        NO_AIR,
        &zero,
        &StoredEntryCandidates {
            ceiling: one,
            entry: prior.words(),
        },
    )
    .unwrap();
    assert_eq!(entry.words(), prior.words());
    let plain_corners = slope_corners(0.588);
    let corners = plain_corners.map(|corner| StoredCornerV1 {
        weight: StoredWeightV1::ZERO,
        response: corner.height_response,
        velocity_response: corner.velocity_response,
        wave_number: corner.wave_number,
    });
    let allowance = approximate(fixture.allowance.radius().words());
    let base = unforced(cell, &prior);
    let mut accepted = 0;
    for step in 0..40 {
        let mut candidates = PortCandidates {
            rate: words(0.002_70 + 2.5e-6 * step as f64),
            growth: words(1.002_9),
            ..base
        };
        candidates.next = amplified(&candidates, allowance);
        if step % 7 == 3 {
            candidates.next = below(candidates.next);
        }
        let port = evaluate_port_radius(
            &prior,
            &parameters,
            cell.packet.duration,
            &cell.charge,
            &plain_corners,
            &fixture.allowance.radius(),
            &candidates,
        );
        let stored = evaluate_stored_port_radius(
            &entry,
            &parameters,
            NO_AIR,
            cell.packet.duration,
            &cell.charge,
            &corners,
            &fixture.allowance,
            &DimensionalRadius::ZERO,
            &StoredCandidates {
                rate: candidates.rate,
                growth: candidates.growth,
                ratio: one,
                combined_root: candidates.combined_root,
                kinematic_root: candidates.kinematic_root,
                next: candidates.next,
            },
        );
        match (port, stored) {
            (Ok(port), Ok(stored)) => {
                accepted += 1;
                assert_eq!(stored.rate(), port.rate());
                assert_eq!(stored.growth(), port.growth());
                let read = evaluate_stored_readout(
                    &stored.radius(),
                    &parameters,
                    NO_AIR,
                    &StoredReadoutCandidates {
                        floor: one,
                        readout: stored.radius().words(),
                    },
                )
                .unwrap();
                assert_eq!(read.words(), port.radius().words(), "rate step {step}");
            }
            (Err(port), Err(StoredRefusal::Port(stored))) => {
                assert_eq!(
                    format!("{port:?}"),
                    format!("{stored:?}"),
                    "rate step {step}"
                );
            }
            (port, stored) => panic!("rate step {step}: {port:?} against {stored:?}"),
        }
    }
    assert!(accepted > 10 && accepted < 40);
}

#[test]
fn entry_ceiling_and_root_flip_at_their_exact_thresholds() {
    let parameters = &*BENCHMARK_WORDS;
    let oracle = Oracle::new(parameters, NO_AIR);
    let prior = admitted(0.25);
    let run = |weights: &[StoredWeightV1; 3], candidates: &StoredEntryCandidates| {
        let expected = oracle.entry(&value(0.25), weights, candidates);
        let actual = evaluate_stored_entry(&prior, parameters, NO_AIR, weights, candidates);
        assert_eq!(actual.is_ok(), expected, "{:?}", actual.err());
        actual
    };

    // A raising weight on the oblique wave sets the ceiling above one.
    let raised = [weight(-160.0), StoredWeightV1::ZERO, weight(500.0)];
    let sharp = sharp_entry(&oracle, &value(0.25), &raised);
    assert!(exact(sharp.ceiling) > q(1));
    let result = run(&raised, &sharp).unwrap();
    assert_eq!(result.words(), sharp.entry);
    assert_eq!(result.weights(), raised);
    let low = StoredEntryCandidates {
        ceiling: below(sharp.ceiling),
        entry: words(1.0),
    };
    assert!(matches!(
        run(&raised, &low),
        Err(StoredRefusal::InsufficientCeiling(2))
    ));
    let short = StoredEntryCandidates {
        entry: below(sharp.entry),
        ..sharp
    };
    assert!(matches!(
        run(&raised, &short),
        Err(StoredRefusal::InsufficientEntry)
    ));

    // Lowering weights only: the ceiling is one, not the largest ratio.
    let wind = wind_weights();
    let unit = sharp_entry(&oracle, &value(0.25), &wind);
    assert_eq!(unit.ceiling, words(1.0));
    assert_eq!(unit.entry, prior.words());
    assert!(run(&wind, &unit).is_ok());
    let under = StoredEntryCandidates {
        ceiling: below(unit.ceiling),
        ..unit
    };
    assert!(matches!(
        run(&wind, &under),
        Err(StoredRefusal::CeilingBelowOne)
    ));

    // A zero prior admits only a zero entry word.
    let rest = StoredEntryCandidates {
        ceiling: words(1.0),
        entry: RadiusWordsV1::ZERO,
    };
    let still =
        evaluate_stored_entry(&DimensionalRadius::ZERO, parameters, NO_AIR, &wind, &rest).unwrap();
    assert!(still.is_zero());
    let inflated = StoredEntryCandidates {
        entry: words(1.0e-12),
        ..rest
    };
    assert!(matches!(
        evaluate_stored_entry(
            &DimensionalRadius::ZERO,
            parameters,
            NO_AIR,
            &wind,
            &inflated
        ),
        Err(StoredRefusal::Port(PortRefusal::Radius(
            RadiusRefusal::NonzeroForZero
        )))
    ));

    // `R + Hs > 0` flips at `Hs = -R`, exact on dyadic parameters.
    let dyadic = &DYADIC_WORDS;
    let at = [weight(-23.75), StoredWeightV1::ZERO, StoredWeightV1::ZERO];
    assert!(matches!(
        evaluate_stored_entry(&prior, dyadic, NO_AIR, &at, &rest),
        Err(StoredRefusal::NonpositiveStoredWeight(0))
    ));
    let mut inside = at;
    inside[0].magnitude = below(inside[0].magnitude);
    let admitted_rest = StoredEntryCandidates {
        entry: prior.words(),
        ..rest
    };
    assert!(evaluate_stored_entry(&prior, dyadic, NO_AIR, &inside, &admitted_rest).is_ok());

    // Zero has one word.
    let mut negative_zero = wind;
    negative_zero[1].lowers = true;
    assert!(matches!(
        evaluate_stored_entry(&prior, parameters, NO_AIR, &negative_zero, &unit),
        Err(StoredRefusal::NoncanonicalWeight(1))
    ));
}

#[test]
fn stored_rate_flips_at_its_exact_threshold() {
    let fixture = &*FIXTURE;
    let cell = &fixture.cell;
    let parameters = &cell.packet.parameters;
    let oracle = Oracle::new(parameters, NO_AIR);
    let corners = wind_corners();
    let prior = entered(&oracle, 0.25, &wind_weights());
    let defects = allowance_value(fixture);
    let (rate, binding) = sharp_rate(&oracle, &corners);
    assert_eq!(binding, 0);
    let run = |corners: &[StoredCornerV1; 3], candidates: &StoredCandidates| {
        let expected = oracle.step(cell, &prior, corners, &defects, candidates);
        let actual = evaluate_stored_port_radius(
            &prior,
            parameters,
            NO_AIR,
            cell.packet.duration,
            &cell.charge,
            corners,
            &fixture.allowance,
            &DimensionalRadius::ZERO,
            candidates,
        );
        assert_eq!(actual.is_ok(), expected, "{:?}", actual.err());
        actual
    };
    let sharp = sharp_step(cell, &prior, &defects, rate, words(1.0));
    let result = run(&corners, &sharp).unwrap();
    assert_eq!(result.radius().words(), sharp.next);
    assert_eq!(result.radius().weights(), wind_weights());
    assert_eq!(result.rate(), rate);
    let slow = sharp_step(cell, &prior, &defects, below(rate), words(1.0));
    assert!(matches!(
        run(&corners, &slow),
        Err(StoredRefusal::Port(PortRefusal::InsufficientRate(0)))
    ));

    // The other checks after the modes, one word below their thresholds.
    let growth = StoredCandidates {
        growth: below(sharp.growth),
        ..sharp
    };
    assert!(matches!(
        run(&corners, &growth),
        Err(StoredRefusal::Port(PortRefusal::InsufficientGrowth))
    ));
    let combined = StoredCandidates {
        combined_root: below(sharp.combined_root),
        ..sharp
    };
    assert!(matches!(
        run(&corners, &combined),
        Err(StoredRefusal::Port(PortRefusal::Radius(
            RadiusRefusal::InsufficientRoot
        )))
    ));
    let next = StoredCandidates {
        next: below(sharp.next),
        ..sharp
    };
    assert!(matches!(
        run(&corners, &next),
        Err(StoredRefusal::Port(PortRefusal::InsufficientNext))
    ));

    // The residual premise adds to the allowance.
    let residual = admitted(0.001);
    let more = defects.clone() + exact(residual.words());
    let wider = sharp_step(cell, &prior, &more, rate, words(1.0));
    let step = |residual: &DimensionalRadius, candidates: &StoredCandidates| {
        evaluate_stored_port_radius(
            &prior,
            parameters,
            NO_AIR,
            cell.packet.duration,
            &cell.charge,
            &corners,
            &fixture.allowance,
            residual,
            candidates,
        )
    };
    assert!(step(&residual, &wider).is_ok());
    assert!(matches!(
        step(&residual, &sharp),
        Err(StoredRefusal::Port(PortRefusal::InsufficientNext))
    ));

    // Without the stored weight the whole reactive part is paid: refused.
    let mut unstored = corners;
    for (mode, corner) in unstored.iter_mut().enumerate() {
        corner.weight = StoredWeightV1::ZERO;
        let (reactive, slope) = LAW[mode];
        let hypot = value(reactive) * value(reactive) + value(slope) * value(slope);
        corner.response = smallest(&(exact(upper_root(&hypot)) + value(SPREAD[mode])));
    }
    let plain = entered(&oracle, 0.25, &[StoredWeightV1::ZERO; 3]);
    assert!(matches!(
        evaluate_stored_port_radius(
            &plain,
            parameters,
            NO_AIR,
            cell.packet.duration,
            &cell.charge,
            &unstored,
            &fixture.allowance,
            &DimensionalRadius::ZERO,
            &sharp,
        ),
        Err(StoredRefusal::Port(PortRefusal::InsufficientRate(0)))
    ));
}

#[test]
fn kinematic_ratio_flips_at_the_largest_stored_ratio() {
    let fixture = &*FIXTURE;
    let cell = &fixture.cell;
    let parameters = &cell.packet.parameters;
    let oracle = Oracle::new(parameters, NO_AIR);
    let defects = allowance_value(fixture);
    let run = |prior: &StoredRadius, corners: &[StoredCornerV1; 3], candidates| {
        let expected = oracle.step(cell, prior, corners, &defects, candidates);
        let actual = evaluate_stored_port_radius(
            prior,
            parameters,
            NO_AIR,
            cell.packet.duration,
            &cell.charge,
            corners,
            &fixture.allowance,
            &DimensionalRadius::ZERO,
            candidates,
        );
        assert_eq!(actual.is_ok(), expected, "{:?}", actual.err());
        actual
    };

    // Lowering weights only: `w = 1` is accepted; the crosswind ratio is one.
    let corners = wind_corners();
    let prior = entered(&oracle, 0.25, &wind_weights());
    let (rate, _) = sharp_rate(&oracle, &corners);
    let unit = sharp_step(cell, &prior, &defects, rate, words(1.0));
    assert!(run(&prior, &corners, &unit).is_ok());
    let under = StoredCandidates {
        ratio: below(unit.ratio),
        ..unit
    };
    assert!(matches!(
        run(&prior, &corners, &under),
        Err(StoredRefusal::InsufficientRatio(1))
    ));

    // A raising weight on the oblique wave: `w` must cover its ratio and
    // `B` must cover `D w K / 2`.
    let raised = [weight(-160.0), StoredWeightV1::ZERO, weight(500.0)];
    let mut corners = wind_corners();
    corners[2].weight = raised[2];
    corners[2].response = smallest(&(value(560.0) + value(6.4) + value(0.6)));
    let prior = entered(&oracle, 0.25, &raised);
    let (rate, _) = sharp_rate(&oracle, &corners);
    let ratio_word = smallest(&oracle.largest_ratio(&raised));
    let sharp = sharp_step(cell, &prior, &defects, rate, ratio_word);
    assert!(run(&prior, &corners, &sharp).is_ok());
    let under = StoredCandidates {
        ratio: below(ratio_word),
        ..sharp
    };
    assert!(matches!(
        run(&prior, &corners, &under),
        Err(StoredRefusal::InsufficientRatio(2))
    ));
    let short = StoredCandidates {
        kinematic_root: below(sharp.kinematic_root),
        ..sharp
    };
    assert!(matches!(
        run(&prior, &corners, &short),
        Err(StoredRefusal::Port(PortRefusal::Radius(
            RadiusRefusal::InsufficientRoot
        )))
    ));
    // The plain root of `D K / 2` no longer suffices.
    let plain = StoredCandidates {
        kinematic_root: unit.kinematic_root,
        ..sharp
    };
    assert!(exact(unit.kinematic_root) < exact(sharp.kinematic_root));
    assert!(matches!(
        run(&prior, &corners, &plain),
        Err(StoredRefusal::Port(PortRefusal::Radius(
            RadiusRefusal::InsufficientRoot
        )))
    ));
}

#[test]
fn readout_floor_and_root_flip_at_their_exact_thresholds() {
    let parameters = &*BENCHMARK_WORDS;
    let oracle = Oracle::new(parameters, NO_AIR);
    let wind = wind_weights();
    let stored = entered(&oracle, 0.25, &wind);
    let run = |stored: &StoredRadius, candidates: &StoredReadoutCandidates| {
        let expected = oracle.readout(stored, candidates);
        let actual = evaluate_stored_readout(stored, parameters, NO_AIR, candidates);
        assert_eq!(actual.is_ok(), expected, "{:?}", actual.err());
        actual
    };

    // The floor is the downwind ratio `(R - 160) / R`.
    let sharp = sharp_readout(&oracle, &stored);
    assert!(exact(sharp.floor) < q(1));
    let read = run(&stored, &sharp).unwrap();
    assert_eq!(read.words(), sharp.readout);
    assert!(exact(read.words()) > exact(stored.words()));
    let high = StoredReadoutCandidates {
        floor: above(sharp.floor),
        ..sharp
    };
    assert!(matches!(
        run(&stored, &high),
        Err(StoredRefusal::ExcessiveFloor(0))
    ));
    let short = StoredReadoutCandidates {
        readout: below(sharp.readout),
        ..sharp
    };
    assert!(matches!(
        run(&stored, &short),
        Err(StoredRefusal::InsufficientReadout)
    ));

    // Raising weights only: the floor is one, not the smallest ratio.
    let raised = [StoredWeightV1::ZERO, weight(100.0), weight(500.0)];
    let up = entered(&oracle, 0.25, &raised);
    let unit = sharp_readout(&oracle, &up);
    assert_eq!(unit.floor, words(1.0));
    assert!(run(&up, &unit).is_ok());
    for floor in [above(words(1.0)), RadiusWordsV1::ZERO] {
        let outside = StoredReadoutCandidates { floor, ..unit };
        assert!(matches!(run(&up, &outside), Err(StoredRefusal::FloorRange)));
    }

    // A zero stored radius admits only a zero readout word.
    let rest = evaluate_stored_entry(
        &DimensionalRadius::ZERO,
        parameters,
        NO_AIR,
        &wind,
        &StoredEntryCandidates {
            ceiling: words(1.0),
            entry: RadiusWordsV1::ZERO,
        },
    )
    .unwrap();
    let zero = StoredReadoutCandidates {
        floor: sharp.floor,
        readout: RadiusWordsV1::ZERO,
    };
    assert!(run(&rest, &zero).unwrap().is_zero());
    let inflated = StoredReadoutCandidates {
        readout: words(1.0e-12),
        ..zero
    };
    assert!(matches!(
        run(&rest, &inflated),
        Err(StoredRefusal::Port(PortRefusal::Radius(
            RadiusRefusal::NonzeroForZero
        )))
    ));

    // Other parameters fix another norm: refused, though `R + Hs < 0` there too.
    assert!(matches!(
        evaluate_stored_readout(&stored, &DYADIC_WORDS, NO_AIR, &sharp),
        Err(StoredRefusal::ForeignParameters)
    ));
}

#[test]
fn refusals_name_the_failed_premise() {
    let fixture = &*FIXTURE;
    let cell = &fixture.cell;
    let parameters = &cell.packet.parameters;
    let oracle = Oracle::new(parameters, NO_AIR);
    let defects = allowance_value(fixture);
    let corners = wind_corners();
    let prior = entered(&oracle, 0.25, &wind_weights());
    let (rate, _) = sharp_rate(&oracle, &corners);
    let sharp = sharp_step(cell, &prior, &defects, rate, words(1.0));
    let run = |prior: &StoredRadius, parameters: &[u64; 6], corners: &[StoredCornerV1; 3]| {
        evaluate_stored_port_radius(
            prior,
            parameters,
            NO_AIR,
            cell.packet.duration,
            &cell.charge,
            corners,
            &fixture.allowance,
            &DimensionalRadius::ZERO,
            &sharp,
        )
    };
    assert!(run(&prior, parameters, &corners).is_ok());

    // A radius stored under other weights.
    let other = entered(
        &oracle,
        0.25,
        &[weight(-150.0), StoredWeightV1::ZERO, weight(-60.0)],
    );
    assert!(matches!(
        run(&other, parameters, &corners),
        Err(StoredRefusal::ForeignWeight(0))
    ));
    let mut foreign = corners;
    foreign[2].weight = weight(-59.0);
    assert!(matches!(
        run(&prior, parameters, &foreign),
        Err(StoredRefusal::ForeignWeight(2))
    ));

    // Velocity credit, also where it would only lower the rate.
    let mut credited = corners;
    credited[2].velocity_response = words(10.0);
    assert!(matches!(
        run(&prior, parameters, &credited),
        Err(StoredRefusal::VelocityCredit(2))
    ));

    // A cell under other parameters, where also `R + Hs < 0`.
    assert!(matches!(
        run(&prior, &DYADIC_WORDS, &corners),
        Err(StoredRefusal::ForeignParameters)
    ));

    // A wave-number word below q on the oblique wave: 1.565 < 0.7 sqrt 5.
    let mut low = corners;
    low[2].wave_number = words(1.565);
    assert!(matches!(
        run(&prior, parameters, &low),
        Err(StoredRefusal::Port(PortRefusal::InsufficientWaveNumber(2)))
    ));

    // Ceiling below one, floor above one.
    assert!(matches!(
        evaluate_stored_entry(
            &admitted(0.25),
            parameters,
            NO_AIR,
            &wind_weights(),
            &StoredEntryCandidates {
                ceiling: words(0.5),
                entry: words(1.0),
            },
        ),
        Err(StoredRefusal::CeilingBelowOne)
    ));
    assert!(matches!(
        evaluate_stored_readout(
            &prior,
            parameters,
            NO_AIR,
            &StoredReadoutCandidates {
                floor: words(2.0),
                readout: words(1.0),
            },
        ),
        Err(StoredRefusal::FloorRange)
    ));

    // No inflation of an exactly zero amplified sum.
    let still = empty(BENCHMARK, 1.0);
    let rest = evaluate_cell(&still, &DualNodeWords::ZERO).unwrap();
    let q = wave_numbers();
    let silent = [0, 1, 2].map(|mode| reference(0.0, 0.0, 0.0, q[mode]));
    let none = evaluate_port_allowance(
        &still,
        &own_load(&still),
        NO_AIR,
        &silent,
        &minimal(&still, &own_load(&still), &silent),
    )
    .unwrap();
    assert!(none.radius().is_zero());
    let start = evaluate_stored_entry(
        &DimensionalRadius::ZERO,
        &still.parameters,
        NO_AIR,
        &wind_weights(),
        &StoredEntryCandidates {
            ceiling: words(1.0),
            entry: RadiusWordsV1::ZERO,
        },
    )
    .unwrap();
    let inflated = StoredCandidates {
        combined_root: RadiusWordsV1::ZERO,
        kinematic_root: RadiusWordsV1::ZERO,
        next: words(1.0),
        ..sharp
    };
    assert!(matches!(
        evaluate_stored_port_radius(
            &start,
            &still.parameters,
            NO_AIR,
            still.duration,
            &rest,
            &corners,
            &none,
            &DimensionalRadius::ZERO,
            &inflated,
        ),
        Err(StoredRefusal::Port(PortRefusal::Radius(
            RadiusRefusal::NonzeroForZero
        )))
    ));
}

#[test]
fn foreign_parameter_words_are_refused_before_any_arithmetic() {
    let fixture = &*FIXTURE;
    let cell = &fixture.cell;
    let parameters = cell.packet.parameters;
    let oracle = Oracle::new(&parameters, NO_AIR);
    let defects = allowance_value(fixture);
    let corners = wind_corners();
    let prior = entered(&oracle, 0.25, &wind_weights());
    assert_eq!(prior.parameters(), parameters);
    let (rate, _) = sharp_rate(&oracle, &corners);
    let sharp = sharp_step(cell, &prior, &defects, rate, words(1.0));
    let step = |parameters: &[u64; 6]| {
        evaluate_stored_port_radius(
            &prior,
            parameters,
            NO_AIR,
            cell.packet.duration,
            &cell.charge,
            &corners,
            &fixture.allowance,
            &DimensionalRadius::ZERO,
            &sharp,
        )
    };
    let next = step(&parameters).unwrap().radius();
    assert_eq!(next.parameters(), parameters);
    let readout = sharp_readout(&oracle, &next);
    assert!(evaluate_stored_readout(&next, &parameters, NO_AIR, &readout).is_ok());

    // One word one unit in the last place away, each in turn.
    for index in 0..6 {
        let mut changed = parameters;
        changed[index] += 1;
        assert!(
            matches!(step(&changed), Err(StoredRefusal::ForeignParameters)),
            "step, word {index}"
        );
        assert!(
            matches!(
                evaluate_stored_readout(&next, &changed, NO_AIR, &readout),
                Err(StoredRefusal::ForeignParameters)
            ),
            "readout, word {index}"
        );
    }

    // The guard precedes decoding: a nonfinite word is foreign, not decoded.
    let mut infinite = parameters;
    infinite[4] = f64::INFINITY.to_bits();
    assert!(matches!(
        step(&infinite),
        Err(StoredRefusal::ForeignParameters)
    ));
    assert!(matches!(
        evaluate_stored_readout(&next, &infinite, NO_AIR, &readout),
        Err(StoredRefusal::ForeignParameters)
    ));
}

/// Moment normal form of mode (1,0) at 10 and 20 m/s. The lowering weight
/// `Hs = K_a = -K_inf` encodes the stiffness. Both `Hs` and the upper slope
/// `G` are in Pa/m. With `Hc = Hs` the remainder response is `|G|`.
const MOMENT: [(f64, f64); 2] = [(43.596634, 5.145), (174.386538, 20.58)];
/// Deep-water 8 s factors `sqrt(c / f) exp(8 k)` and their
/// entry-readout prefactors `sqrt(c / f)`, at 10 and 20 m/s.
const DEEP_FACTOR: [f64; 2] = [1.0083803, 1.0322640];
const DEEP_PREFACTOR: [f64; 2] = [1.0028432, 1.0096263];

/// Weights and corners of the moment form; the other two modes are silent.
fn moment(stiffness: f64, slope: f64) -> ([StoredWeightV1; 3], [StoredCornerV1; 3]) {
    let weights = [
        weight(-stiffness),
        StoredWeightV1::ZERO,
        StoredWeightV1::ZERO,
    ];
    let q = wave_numbers();
    let corners = [0, 1, 2].map(|mode| StoredCornerV1 {
        weight: weights[mode],
        response: if mode == 0 {
            words(slope)
        } else {
            RadiusWordsV1::ZERO
        },
        velocity_response: RadiusWordsV1::ZERO,
        wave_number: q[mode],
    });
    (weights, corners)
}

/// A still benchmark cell of 0.25 s: zero charges and a zero allowance under
/// the air density word `air`.
fn still_cell(air: u64) -> (Cell, PortAllowance) {
    let packet = empty(BENCHMARK, 0.25);
    let charge = evaluate_cell(&packet, &DualNodeWords::ZERO).unwrap();
    let q = wave_numbers();
    let silent = [0, 1, 2].map(|mode| reference(0.0, 0.0, 0.0, q[mode]));
    let allowance = allowance_at(&packet, &own_load(&packet), air, &silent);
    assert!(allowance.radius().is_zero());
    (Cell { packet, charge }, allowance)
}

/// The plain radius after an 8 s history of still cells entered at plain
/// radius one, every word sharp, under the rate word `rate`.
fn eight_seconds(
    oracle: &Oracle,
    still: &(Cell, PortAllowance),
    weights: &[StoredWeightV1; 3],
    responses: &[StoredResponseV1; 3],
    rate: RadiusWordsV1,
) -> RadiusWordsV1 {
    let (cell, allowance) = still;
    let mut stored = entered(oracle, 1.0, weights);
    for _ in 0..32 {
        let candidates = sharp_step(cell, &stored, &q(0), rate, words(1.0));
        stored = evaluate_stored_port_radius_with_responses(
            &stored,
            &oracle.words,
            oracle.air_word,
            cell.packet.duration,
            &cell.charge,
            responses,
            allowance,
            &DimensionalRadius::ZERO,
            &candidates,
        )
        .unwrap()
        .radius();
    }
    let readout = sharp_readout(oracle, &stored);
    evaluate_stored_readout(&stored, &oracle.words, oracle.air_word, &readout)
        .unwrap()
        .words()
}

#[test]
fn air_density_lowers_the_rate_by_its_kinetic_factor_at_the_benchmark() {
    let free_still = still_cell(NO_AIR);
    let heavy_still = still_cell(AIR.to_bits());
    let still_at = |oracle: &Oracle| {
        if oracle.air_word == NO_AIR {
            &free_still
        } else {
            &heavy_still
        }
    };
    let cell = &free_still.0;
    let parameters = cell.packet.parameters;
    let free = Oracle::new(&parameters, NO_AIR);
    let heavy = Oracle::new(&parameters, AIR.to_bits());
    let factor = &heavy.inertia / &heavy.density;
    for (case, &(stiffness, slope)) in MOMENT.iter().enumerate() {
        let (weights, corners) = moment(stiffness, slope);
        let exact_square = |oracle: &Oracle| {
            oracle.rate_square(
                &exact(corners[0].response),
                &exact(corners[0].wave_number),
                &oracle.stored(0, &weights[0]),
            )
        };
        let (free_rate, free_mode) = sharp_rate(&free, &corners);
        let (mass_rate, mass_mode) = sharp_rate(&heavy, &corners);
        assert_eq!((free_mode, mass_mode), (0, 0));
        let free_square = exact_square(&free);
        let mass_square = exact_square(&heavy);
        // The squared exact rates differ by `(rho + rho_a) / rho` exactly.
        assert_eq!(&free_square / &mass_square, factor);
        let step = |oracle: &Oracle, rate: RadiusWordsV1| {
            let prior = entered(oracle, 0.25, &weights);
            let candidates = sharp_step(cell, &prior, &q(0), rate, words(1.0));
            let actual = evaluate_stored_port_radius(
                &prior,
                &parameters,
                oracle.air_word,
                cell.packet.duration,
                &cell.charge,
                &corners,
                &still_at(oracle).1,
                &DimensionalRadius::ZERO,
                &candidates,
            );
            let expected = oracle.step(cell, &prior, &corners, &q(0), &candidates);
            assert_eq!(actual.is_ok(), expected, "{:?}", actual.err());
            actual
        };
        // Accepted and refused words bracket each exact rate.
        for (oracle, rate, square) in [
            (&free, free_rate, &free_square),
            (&heavy, mass_rate, &mass_square),
        ] {
            let low = below(rate);
            assert!(&exact(low) * exact(low) < *square && *square <= exact(rate) * exact(rate));
            assert_eq!(step(oracle, rate).unwrap().rate(), rate);
            assert!(matches!(
                step(oracle, low),
                Err(StoredRefusal::Port(PortRefusal::InsufficientRate(0)))
            ));
        }
        // The air lowers the rate word: the mass word fails without the air.
        assert!(exact(mass_rate) < exact(free_rate));
        assert!(matches!(
            step(&free, mass_rate),
            Err(StoredRefusal::Port(PortRefusal::InsufficientRate(0)))
        ));
        assert!(step(&heavy, free_rate).is_ok());
        let ratio = approximate(free_rate) / approximate(mass_rate);
        assert!((ratio - ratio_to_f64(&factor).sqrt()).abs() < 1.0e-12);
        assert!((ratio - 1.000_612_3).abs() < 1.0e-7);

        // Outward 8 s factors: entry at the ceiling, readout at the floor.
        let outward = |oracle: &Oracle, rate: RadiusWordsV1| {
            let entry = sharp_entry(oracle, &q(1), &weights);
            let floor = lower(&oracle.floor(&weights));
            let prefactor = (approximate(entry.ceiling) / approximate(floor)).sqrt();
            let chained = approximate(eight_seconds(
                oracle,
                still_at(oracle),
                &weights,
                &corners.map(StoredResponseV1::Declared),
                rate,
            ));
            (
                prefactor,
                prefactor * (8.0 * approximate(rate)).exp(),
                chained,
            )
        };
        let (free_prefactor, free_factor, free_chained) = outward(&free, free_rate);
        let (mass_prefactor, mass_factor, mass_chained) = outward(&heavy, mass_rate);
        assert!((mass_prefactor - DEEP_PREFACTOR[case]).abs() < 1.0e-7);
        assert!((mass_factor - DEEP_FACTOR[case]).abs() < 1.0e-7);
        // The quadratic growth word over 32 cells adds at most `k^2` in the exponent.
        for (factor, chained, rate) in [
            (free_factor, free_chained, free_rate),
            (mass_factor, mass_chained, mass_rate),
        ] {
            let excess = approximate(rate) * approximate(rate) + 1.0e-12;
            assert!(chained >= factor && chained <= factor * (1.0 + excess));
        }
        eprintln!(
            "Air-density case {case}: rate {:e} without air, {:e} with rho_a = {AIR} (ratio {ratio:.9}); \
             prefactor {free_prefactor:.7} against {mass_prefactor:.7}; 8 s factor \
             {free_factor:.7} against {mass_factor:.7}; kernel history {free_chained:.7} \
             against {mass_chained:.7}",
            approximate(free_rate),
            approximate(mass_rate),
        );
    }
}

#[test]
fn entry_ceiling_covers_the_kinetic_factor_of_the_air() {
    let parameters = &*BENCHMARK_WORDS;
    let heavy = Oracle::new(parameters, AIR.to_bits());
    let prior = admitted(0.25);
    let run = |oracle: &Oracle, weights: &[StoredWeightV1; 3], candidates| {
        let expected = oracle.entry(&value(0.25), weights, candidates);
        let actual =
            evaluate_stored_entry(&prior, parameters, oracle.air_word, weights, candidates);
        assert_eq!(actual.is_ok(), expected, "{:?}", actual.err());
        actual
    };

    // Lowering weights only: the ceiling is `(rho + rho_a) / rho`, not one.
    let wind = wind_weights();
    let sharp = sharp_entry(&heavy, &value(0.25), &wind);
    assert_eq!(
        sharp.ceiling,
        smallest(&(value(1000.0 + AIR) / value(1000.0)))
    );
    let result = run(&heavy, &wind, &sharp).unwrap();
    assert_eq!(result.air_density(), AIR.to_bits());
    assert_eq!(result.words(), sharp.entry);
    let low = StoredEntryCandidates {
        ceiling: below(sharp.ceiling),
        entry: words(1.0),
    };
    assert!(matches!(
        run(&heavy, &wind, &low),
        Err(StoredRefusal::InsufficientMassCeiling)
    ));
    let unit = StoredEntryCandidates {
        ceiling: words(1.0),
        entry: words(1.0),
    };
    assert!(run(&Oracle::new(parameters, NO_AIR), &wind, &unit).is_ok());
    assert!(matches!(
        run(&heavy, &wind, &unit),
        Err(StoredRefusal::InsufficientMassCeiling)
    ));

    // A raising weight below the kinetic factor leaves it binding; one above
    // it binds itself.
    let slight = [weight(5.0), StoredWeightV1::ZERO, StoredWeightV1::ZERO];
    let ratio = heavy.largest_ratio(&slight);
    assert!(ratio > q(1) && ratio < &heavy.inertia / &heavy.density);
    let sharp = sharp_entry(&heavy, &value(0.25), &slight);
    assert!(run(&heavy, &slight, &sharp).is_ok());
    let low = StoredEntryCandidates {
        ceiling: below(sharp.ceiling),
        ..sharp
    };
    assert!(matches!(
        run(&heavy, &slight, &low),
        Err(StoredRefusal::InsufficientMassCeiling)
    ));
    let raised = [weight(-160.0), StoredWeightV1::ZERO, weight(500.0)];
    let sharp = sharp_entry(&heavy, &value(0.25), &raised);
    assert!(exact(sharp.ceiling) > &heavy.inertia / &heavy.density);
    assert!(run(&heavy, &raised, &sharp).is_ok());
    let low = StoredEntryCandidates {
        ceiling: below(sharp.ceiling),
        ..sharp
    };
    assert!(matches!(
        run(&heavy, &raised, &low),
        Err(StoredRefusal::InsufficientCeiling(2))
    ));

    // Negative words, negative zero included, are refused; nonfinite ones
    // are not decoded.
    let enter = |air: u64| evaluate_stored_entry(&prior, parameters, air, &wind, &sharp);
    for air in [
        (-AIR).to_bits(),
        (-0.0_f64).to_bits(),
        (-f64::MIN_POSITIVE).to_bits(),
    ] {
        assert!(matches!(enter(air), Err(StoredRefusal::NegativeAirDensity)));
    }
    for air in [
        f64::INFINITY.to_bits(),
        f64::NAN.to_bits(),
        (-f64::NAN).to_bits(),
    ] {
        assert!(matches!(
            enter(air),
            Err(StoredRefusal::Port(PortRefusal::NonfiniteParameter))
        ));
    }
    // The smallest positive word is admitted.
    let tiny = Oracle::new(parameters, 1);
    let ceiling = sharp_entry(&tiny, &value(0.25), &wind);
    assert!(exact(ceiling.ceiling) > q(1));
    assert!(run(&tiny, &wind, &ceiling).is_ok());
}

#[test]
fn foreign_air_density_is_refused_at_step_and_readout() {
    let fixture = &*FIXTURE;
    let cell = &fixture.cell;
    let parameters = cell.packet.parameters;
    let air = AIR.to_bits();
    let oracle = Oracle::new(&parameters, air);
    let defects = exact(fixture.heavy.radius().words());
    let corners = wind_corners();
    let prior = entered(&oracle, 0.25, &wind_weights());
    assert_eq!(prior.air_density(), air);
    let (rate, _) = sharp_rate(&oracle, &corners);
    let sharp = sharp_step(cell, &prior, &defects, rate, words(1.0));
    let step_with = |prior: &StoredRadius, air: u64, allowance: &PortAllowance| {
        evaluate_stored_port_radius(
            prior,
            &parameters,
            air,
            cell.packet.duration,
            &cell.charge,
            &corners,
            allowance,
            &DimensionalRadius::ZERO,
            &sharp,
        )
    };
    let step = |prior: &StoredRadius, parameters: &[u64; 6], air: u64| {
        evaluate_stored_port_radius(
            prior,
            parameters,
            air,
            cell.packet.duration,
            &cell.charge,
            &corners,
            &fixture.heavy,
            &DimensionalRadius::ZERO,
            &sharp,
        )
    };
    let next = step(&prior, &parameters, air).unwrap().radius();
    assert_eq!(next.air_density(), air);
    let readout = sharp_readout(&oracle, &next);
    assert!(evaluate_stored_readout(&next, &parameters, air, &readout).is_ok());

    // Zero, one unit in the last place either side, the negated word and
    // nonfinite words: each foreign, refused before any decoding.
    for other in [
        NO_AIR,
        air - 1,
        air + 1,
        (-AIR).to_bits(),
        f64::INFINITY.to_bits(),
        f64::NAN.to_bits(),
    ] {
        assert!(matches!(
            step(&prior, &parameters, other),
            Err(StoredRefusal::ForeignAirDensity)
        ));
        assert!(matches!(
            evaluate_stored_readout(&next, &parameters, other, &readout),
            Err(StoredRefusal::ForeignAirDensity)
        ));
    }

    // A radius stored without air is foreign under the air, at step and readout.
    let free = Oracle::new(&parameters, NO_AIR);
    let still = entered(&free, 0.25, &wind_weights());
    assert!(matches!(
        step(&still, &parameters, air),
        Err(StoredRefusal::ForeignAirDensity)
    ));
    assert!(matches!(
        evaluate_stored_readout(&still, &parameters, air, &readout),
        Err(StoredRefusal::ForeignAirDensity)
    ));
    // Foreign parameters are named first.
    assert!(matches!(
        step(&prior, &DYADIC_WORDS, NO_AIR),
        Err(StoredRefusal::ForeignParameters)
    ));

    // An allowance checked under another air density: its added-mass load is
    // that of another law.
    assert!(matches!(
        step_with(&prior, air, &fixture.allowance),
        Err(StoredRefusal::ForeignAllowance)
    ));
    assert!(matches!(
        step_with(&still, NO_AIR, &fixture.heavy),
        Err(StoredRefusal::ForeignAllowance)
    ));
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(48))]

    /// Entry, step and readout each accept exactly when the rational
    /// inequalities hold.
    #[test]
    fn acceptance_matches_the_rational_oracle(
        magnitude in prop::array::uniform3(0.0_f64..300.0),
        lowers in prop::array::uniform3(any::<bool>()),
        response in prop::array::uniform3(0.0_f64..40.0),
        credit in prop::bool::weighted(0.1),
        wave_slack in prop::array::uniform3(-1.0e-4_f64..1.0e-3),
        prior in 0.0_f64..1.0,
        // Ceiling, entry, rate, ratio, floor and readout words; the floor moves down.
        slack in prop::array::uniform6(-2.5e-4_f64..1.0e-3),
        growth_slack in -1.0e-6_f64..1.0e-5,
        root_slack in prop::array::uniform2(-1.0e-5_f64..1.0e-4),
        residual in 0.0_f64..0.05,
        next_slack in -1.0e-4_f64..1.0e-3,
        // Up to 400 kg/m^3 the kinetic factor and the stored ratios each bind.
        density in prop::option::weighted(0.6, 0.0_f64..400.0),
        // One parameter word, or at 6 the air word, of the step and the
        // readout changed by one bit.
        foreign in prop::option::weighted(0.15, 0_usize..7),
    ) {
        let fixture = &*FIXTURE;
        let cell = &fixture.cell;
        let parameters = &cell.packet.parameters;
        let air = density.map_or(NO_AIR, f64::to_bits);
        let oracle = Oracle::new(parameters, air);
        let weights = [0, 1, 2].map(|mode| StoredWeightV1 {
            magnitude: words(magnitude[mode]),
            lowers: lowers[mode] && magnitude[mode] > 0.0,
        });
        let start = value(prior);
        let sharp = sharp_entry(&oracle, &start, &weights);
        let entry_candidates = StoredEntryCandidates {
            ceiling: words(approximate(sharp.ceiling) * (1.0 + slack[0])),
            entry: words(approximate(sharp.entry) * (1.0 + slack[1])),
        };
        let entry =
            evaluate_stored_entry(&admitted(prior), parameters, air, &weights, &entry_candidates);
        prop_assert_eq!(
            entry.is_ok(),
            oracle.entry(&start, &weights, &entry_candidates),
            "{:?}",
            entry.err()
        );
        let stored = match entry {
            Ok(stored) => stored,
            Err(_) => {
                evaluate_stored_entry(&admitted(prior), parameters, air, &weights, &sharp).unwrap()
            }
        };

        let nominal = [0.7, 1.4, 0.7 * 5.0_f64.sqrt()];
        let corners = [0, 1, 2].map(|mode| StoredCornerV1 {
            weight: weights[mode],
            response: words(response[mode]),
            velocity_response: if credit && mode == 0 {
                words(1.0)
            } else {
                RadiusWordsV1::ZERO
            },
            wave_number: words(nominal[mode] * (1.0 + wave_slack[mode])),
        });
        let external = own_load(&cell.packet);
        let allowed = allowance_at(&cell.packet, &external, air, &fixture_references());
        let defects = exact(allowed.radius().words()) + value(residual);
        let mut call = *parameters;
        let mut call_air = air;
        match foreign {
            Some(6) => call_air ^= 1,
            Some(index) => call[index] ^= 1,
            None => {}
        }
        let called = Oracle::new(&call, call_air);
        let (rate, _) = sharp_rate(&oracle, &corners);
        let ratio_word = smallest(&oracle.largest_ratio(&weights));
        let base = sharp_step(
            cell,
            &stored,
            &defects,
            words(approximate(rate) * (1.0 + slack[2])),
            words(approximate(ratio_word) * (1.0 + slack[3])),
        );
        let mut candidates = StoredCandidates {
            growth: words(approximate(base.growth) * (1.0 + growth_slack)),
            combined_root: words(approximate(base.combined_root) * (1.0 + root_slack[0])),
            kinematic_root: words(approximate(base.kinematic_root) * (1.0 + root_slack[1])),
            ..base
        };
        candidates.next = words(
            approximate(candidates.growth)
                * (approximate(candidates.combined_root)
                    + approximate(candidates.kinematic_root)
                    + ratio_to_f64(&defects))
                * (1.0 + next_slack),
        );
        let step = evaluate_stored_port_radius(
            &stored,
            &call,
            call_air,
            cell.packet.duration,
            &cell.charge,
            &corners,
            &allowed,
            &admitted(residual),
            &candidates,
        );
        prop_assert_eq!(
            step.is_ok(),
            called.step(cell, &stored, &corners, &defects, &candidates),
            "{:?}",
            step.err()
        );
        let last = match step {
            Ok(result) => {
                prop_assert_eq!(result.radius().words(), candidates.next);
                prop_assert_eq!(result.radius().weights(), weights);
                result.radius()
            }
            Err(_) => stored,
        };

        let sharp = sharp_readout(&oracle, &last);
        let readout_candidates = StoredReadoutCandidates {
            floor: words(approximate(sharp.floor) * (1.0 - slack[4])),
            readout: words(approximate(sharp.readout) * (1.0 + slack[5])),
        };
        let readout = evaluate_stored_readout(&last, &call, call_air, &readout_candidates);
        prop_assert_eq!(
            readout.is_ok(),
            called.readout(&last, &readout_candidates),
            "{:?}",
            readout.err()
        );
    }
}

/// Final plain radius of a history on Picard iterate 2 of the actual stepper,
/// (a) paying `hypot(Hc, G)` at the rate and (b) storing `Hs = Hc`.
struct Comparison {
    plain: DimensionalRadius,
    plain_rate: RadiusWordsV1,
    stored: StoredRadius,
    read: DimensionalRadius,
    stored_rate: RadiusWordsV1,
}

fn comparison(duration: f64, cells: usize) -> Comparison {
    // External normal load: a ramp over the first cell, then held.
    let held: Normal = [[40.0, 0.0], [0.0, 0.0], [0.0, 15.0]];
    let mut outer = vec![[[0.0; 2]; 3]];
    outer.extend(std::iter::repeat_n(held, cells));
    let zeroth = run(&outer, duration);
    let first = run(&fed(&outer, &node_heights(&zeroth), &LAW), duration);
    let second = run(&fed(&outer, &node_heights(&first), &LAW), duration);
    let external = |cell: usize| -> External { [bits(outer[cell]), bits(outer[cell + 1])] };
    let parameters = second[0].packet.parameters;
    let oracle = Oracle::new(&parameters, NO_AIR);
    let waves = wave_numbers();
    let growth = |rate: RadiusWordsV1| {
        let x = exact(rate) * value(duration);
        smallest(&(q(1) + &x + &x * &x))
    };

    // (a) The whole response at the rate, with an exact reference law.
    let plain_references =
        [0, 1, 2].map(|mode| reference(LAW[mode].0, LAW[mode].1, 0.0, waves[mode]));
    let mut plain_corners = slope_corners(0.588);
    for (mode, corner) in plain_corners.iter_mut().enumerate() {
        let (reactive, slope) = LAW[mode];
        corner.height_response =
            upper_root(&(value(reactive) * value(reactive) + value(slope) * value(slope)));
    }
    let plain_rate = plain_corners
        .iter()
        .enumerate()
        .map(|(mode, corner)| {
            upper_root(&oracle.rate_square(
                &exact(corner.height_response),
                &exact(corner.wave_number),
                &oracle.restoring(mode),
            ))
        })
        .max_by(|a, b| exact(*a).cmp(&exact(*b)))
        .unwrap();
    let mut plain = DimensionalRadius::ZERO;
    for (cell, solved) in second.iter().enumerate() {
        let packet = &solved.packet;
        let charge = evaluate_cell(packet, &solved.dual).unwrap();
        let allowed = minimal(packet, &external(cell), &plain_references);
        let allowance =
            evaluate_port_allowance(packet, &external(cell), NO_AIR, &plain_references, &allowed)
                .unwrap();
        let step = Cell {
            packet: packet.clone(),
            charge: charge.clone(),
        };
        let mut candidates = PortCandidates {
            rate: plain_rate,
            growth: growth(plain_rate),
            ..unforced(&step, &plain)
        };
        candidates.next = amplified(&candidates, approximate(allowed.allowance));
        let result = evaluate_port_radius(
            &plain,
            &parameters,
            packet.duration,
            &charge,
            &plain_corners,
            &allowance.radius(),
            &candidates,
        );
        plain = result.unwrap().radius();
    }

    // (b) `Hs = Hc` stored; the rate pays `|G|` plus the spread of a one
    // percent interval, which the allowance also pays.
    let stored_references =
        [0, 1, 2].map(|mode| reference(LAW[mode].0, LAW[mode].1, SPREAD[mode], waves[mode]));
    let corners = wind_corners();
    let (stored_rate, _) = sharp_rate(&oracle, &corners);
    let mut stored = evaluate_stored_entry(
        &DimensionalRadius::ZERO,
        &parameters,
        NO_AIR,
        &wind_weights(),
        &StoredEntryCandidates {
            ceiling: words(1.0),
            entry: RadiusWordsV1::ZERO,
        },
    )
    .unwrap();
    for (cell, solved) in second.iter().enumerate() {
        let packet = &solved.packet;
        let charge = evaluate_cell(packet, &solved.dual).unwrap();
        let allowed = minimal(packet, &external(cell), &stored_references);
        let allowance = evaluate_port_allowance(
            packet,
            &external(cell),
            NO_AIR,
            &stored_references,
            &allowed,
        )
        .unwrap();
        let start = DimensionalRadius::admit(stored.words()).unwrap();
        let own = propose_radius(&start, packet.duration, &charge).unwrap();
        let rate_growth = growth(stored_rate);
        let amplified = exact(rate_growth)
            * (exact(own.combined_root)
                + exact(own.kinematic_root)
                + exact(allowance.radius().words()));
        let candidates = StoredCandidates {
            rate: stored_rate,
            growth: rate_growth,
            ratio: words(1.0),
            combined_root: own.combined_root,
            kinematic_root: own.kinematic_root,
            next: smallest(&amplified),
        };
        let result = evaluate_stored_port_radius(
            &stored,
            &parameters,
            NO_AIR,
            packet.duration,
            &charge,
            &corners,
            &allowance,
            &DimensionalRadius::ZERO,
            &candidates,
        );
        stored = result.unwrap().radius();
    }
    let read = evaluate_stored_readout(
        &stored,
        &parameters,
        NO_AIR,
        &sharp_readout(&oracle, &stored),
    )
    .unwrap();

    // The stored rate word does not pass the plain check.
    let solved = &second[0];
    let charge = evaluate_cell(&solved.packet, &solved.dual).unwrap();
    let allowed = minimal(&solved.packet, &external(0), &plain_references);
    let allowance = evaluate_port_allowance(
        &solved.packet,
        &external(0),
        NO_AIR,
        &plain_references,
        &allowed,
    )
    .unwrap();
    let step = Cell {
        packet: solved.packet.clone(),
        charge: charge.clone(),
    };
    let candidates = PortCandidates {
        rate: stored_rate,
        growth: growth(stored_rate),
        ..unforced(&step, &DimensionalRadius::ZERO)
    };
    assert!(matches!(
        evaluate_port_radius(
            &DimensionalRadius::ZERO,
            &parameters,
            solved.packet.duration,
            &charge,
            &plain_corners,
            &allowance.radius(),
            &candidates,
        ),
        Err(PortRefusal::InsufficientRate(0))
    ));
    Comparison {
        plain,
        plain_rate,
        stored,
        read,
        stored_rate,
    }
}

#[test]
fn stored_weights_shrink_the_wind_coupled_history_on_the_actual_stepper() {
    let result = comparison(0.25, 8);
    let plain = exact(result.plain.words());
    let read = exact(result.read.words());
    assert!(read < plain);
    assert!(exact(result.stored.words()) <= read);
    assert!(exact(result.stored_rate) < exact(result.plain_rate));
    eprintln!(
        "8 cells of 0.25 s: plain radius {:e} at rate {:e} 1/s; stored radius {:e}, read out \
         {:e}, at rate {:e} 1/s; exp(8 s rate) {:.4} against {:.4}",
        approximate(result.plain.words()),
        approximate(result.plain_rate),
        approximate(result.stored.words()),
        approximate(result.read.words()),
        approximate(result.stored_rate),
        (8.0 * approximate(result.plain_rate)).exp(),
        (8.0 * approximate(result.stored_rate)).exp(),
    );
}

/// Benchmark gyroscopic coefficient `2 rho_a V_eff` at 20 m/s, in Pa s/m.
const GYRO: f64 = 35.356984;

/// Allowances summed over an 8 cell history of 0.25 s on Picard iterate 2 of
/// the two-term feedback, and the plain radius it reads out, with the stored
/// kernel and the allowance at the air density word `air` under `references`.
fn air_history(air: u64, references: &[PortReferenceV2; 3]) -> (Q, DimensionalRadius) {
    let held: Normal = [[40.0, 0.0], [0.0, 0.0], [0.0, 15.0]];
    let mut outer = vec![[[0.0; 2]; 3]];
    outer.extend(std::iter::repeat_n(held, 8));
    let zeroth = run(&outer, 0.25);
    let first = run(&fed(&outer, &node_heights(&zeroth), &LAW), 0.25);
    let second = run(&fed(&outer, &node_heights(&first), &LAW), 0.25);
    let parameters = second[0].packet.parameters;
    let oracle = Oracle::new(&parameters, air);
    let corners = wind_corners();
    let (rate, _) = sharp_rate(&oracle, &corners);
    let weights = wind_weights();
    let mut stored = evaluate_stored_entry(
        &DimensionalRadius::ZERO,
        &parameters,
        air,
        &weights,
        &sharp_entry(&oracle, &q(0), &weights),
    )
    .unwrap();
    let mut charged = q(0);
    for (cell, solved) in second.iter().enumerate() {
        let packet = &solved.packet;
        let charge = evaluate_cell(packet, &solved.dual).unwrap();
        let external: External = [bits(outer[cell]), bits(outer[cell + 1])];
        let allowance = allowance_at(packet, &external, air, references);
        let cost = exact(allowance.radius().words());
        charged += &cost;
        let step = Cell {
            packet: packet.clone(),
            charge: charge.clone(),
        };
        let candidates = sharp_step(&step, &stored, &cost, rate, words(1.0));
        stored = evaluate_stored_port_radius(
            &stored,
            &parameters,
            air,
            packet.duration,
            &charge,
            &corners,
            &allowance,
            &DimensionalRadius::ZERO,
            &candidates,
        )
        .unwrap()
        .radius();
    }
    let readout = sharp_readout(&oracle, &stored);
    let read = evaluate_stored_readout(&stored, &parameters, air, &readout).unwrap();
    (charged, read)
}

#[test]
fn three_term_allowance_closes_a_stored_history_under_the_air_on_the_actual_stepper() {
    let two_term = fixture_references();
    let mut three_term = two_term;
    // The gyroscopic law along the wind and on the oblique wave, one percent wide.
    for (mode, gyro) in [(0, GYRO), (2, 0.5 * GYRO)] {
        three_term[mode].gyro = gyro.to_bits();
        three_term[mode].gyro_spread = words(0.01 * gyro);
    }
    let (plain_cost, plain) = air_history(NO_AIR, &two_term);
    let (air_cost, read) = air_history(AIR.to_bits(), &three_term);
    // The stepper was fed no gyroscopic or added-mass load: the allowance pays
    // both on the reference, and the history still closes.
    assert!(air_cost > plain_cost);
    assert!(exact(read.words()) > exact(plain.words()));
    eprintln!(
        "8 cells of 0.25 s: allowances {:e} two-term, {:e} three-term at rho_a = {AIR}; \
         read out {:e} against {:e}",
        ratio_to_f64(&plain_cost),
        ratio_to_f64(&air_cost),
        approximate(plain.words()),
        approximate(read.words()),
    );
}

/// Kernel 8 s factors with the corners derived from the benchmark rectangles for
/// mode (1,0) following at 10 and 20 m/s, under the deep trace `q / rho` of
/// the kernel.
const DERIVED_FACTOR: [f64; 2] = [1.0050615, 1.0170936];
/// Factors under the sharp trace `q tanh(q h) / rho`, with
/// the derived and with the declared corner.
const SHARP_DERIVED: [f64; 2] = [1.0043245, 1.0151823];
const SHARP_DECLARED: [f64; 2] = [1.0069025, 1.0269372];

/// The outward 8 s factor `sqrt(c / f) exp(8 k)` of a stored weight `Hs` and
/// a corner `Zr` on mode (1,0) under the trace constant `C`, in floats.
fn outward_factor(trace: f64, stored: f64, corner: f64) -> f64 {
    let [_, density, _, gravity, tension, base] = super::port::BENCHMARK;
    let restoring = density * gravity + tension * base * base;
    let kinetic = 1.0 + AIR / base * trace;
    let rate = corner * (trace / (4.0 * kinetic * (restoring + stored))).sqrt();
    let ceiling = kinetic.max((restoring + stored) / restoring).max(1.0);
    let floor = ((restoring + stored) / restoring).min(1.0);
    (ceiling / floor).sqrt() * (8.0 * rate).exp()
}

/// The derived corner of record `index` with the stored weight of the
/// moment form `stiffness`, and its responses next to two silent modes.
fn derived_responses(
    index: usize,
    stiffness: f64,
) -> (
    [StoredWeightV1; 3],
    AirCorner,
    [StoredResponseV1; 3],
    [StoredCornerV1; 3],
) {
    let (weights, corners) = moment(stiffness, 0.0);
    let law = law_with(&RECORDS[index], -stiffness);
    assert_eq!(law.weight, weights[0]);
    let corner = derived(&RECORDS[index], &law);
    let view = StoredCornerV1 {
        weight: law.weight,
        response: corner.response(),
        velocity_response: RadiusWordsV1::ZERO,
        wave_number: law.wave_number,
    };
    (
        weights,
        corner,
        [corner.into(), corners[1].into(), corners[2].into()],
        [view, corners[1], corners[2]],
    )
}

#[test]
fn derived_corners_shrink_the_eight_second_factor() {
    let still = still_cell(AIR.to_bits());
    let parameters = still.0.packet.parameters;
    let heavy = Oracle::new(&parameters, AIR.to_bits());
    let [_, density, _, _, _, base] = super::port::BENCHMARK;
    let deep = base / density;
    let sharp = base * (base * 1.0_f64).tanh() / density;
    for (case, &(stiffness, slope)) in MOMENT.iter().enumerate() {
        let (weights, corner, responses, view) = derived_responses([2, 4][case], stiffness);
        let (rate, mode) = sharp_rate(&heavy, &view);
        assert_eq!(mode, 0);
        let entry = sharp_entry(&heavy, &q(1), &weights);
        let floor = lower(&heavy.floor(&weights));
        let prefactor = (approximate(entry.ceiling) / approximate(floor)).sqrt();
        let factor = prefactor * (8.0 * approximate(rate)).exp();
        let chained = approximate(eight_seconds(&heavy, &still, &weights, &responses, rate));
        let excess = approximate(rate) * approximate(rate) + 1.0e-12;
        assert!(chained >= factor && chained <= factor * (1.0 + excess));
        assert!((factor - DERIVED_FACTOR[case]).abs() < 1.0e-7, "{factor}");
        let response = approximate(corner.response());
        let stored = -stiffness;
        // The float formula reproduces the kernel's deep factors and the
        // audit's sharp ones.
        assert!((outward_factor(deep, stored, response) - factor).abs() < 1.0e-9);
        assert!((outward_factor(deep, stored, slope) - DEEP_FACTOR[case]).abs() < 1.0e-7);
        let sharp_derived = outward_factor(sharp, stored, response);
        let sharp_declared = outward_factor(sharp, stored, slope);
        assert!((sharp_derived - SHARP_DERIVED[case]).abs() < 2.0e-7);
        assert!((sharp_declared - SHARP_DECLARED[case]).abs() < 2.0e-7);
        eprintln!(
            "Port-corner case {case}: corner {response:.7} derived against {slope} declared; \
             kernel 8 s factor (deep trace q / rho) {factor:.7} against {:.7}, history \
             {chained:.7}; sharp trace {sharp_derived:.7} against {sharp_declared:.7}",
            DEEP_FACTOR[case],
        );
    }
}

#[test]
fn derived_corners_step_as_their_words_and_are_recorded() {
    let (still, allowance) = still_cell(AIR.to_bits());
    let parameters = still.packet.parameters;
    let heavy = Oracle::new(&parameters, AIR.to_bits());
    let (weights, corner, responses, view) = derived_responses(2, MOMENT[0].0);
    let (rate, _) = sharp_rate(&heavy, &view);
    let prior = entered(&heavy, 0.25, &weights);
    let candidates = sharp_step(&still, &prior, &q(0), rate, words(1.0));
    let step = |responses: &[StoredResponseV1; 3]| {
        evaluate_stored_port_radius_with_responses(
            &prior,
            &parameters,
            AIR.to_bits(),
            still.packet.duration,
            &still.charge,
            responses,
            &allowance,
            &DimensionalRadius::ZERO,
            &candidates,
        )
    };
    let derived_step = step(&responses).unwrap();
    let declared_step = evaluate_stored_port_radius(
        &prior,
        &parameters,
        AIR.to_bits(),
        still.packet.duration,
        &still.charge,
        &view,
        &allowance,
        &DimensionalRadius::ZERO,
        &candidates,
    )
    .unwrap();
    assert!(heavy.step(&still, &prior, &view, &q(0), &candidates));
    assert_eq!(
        derived_step.radius().words(),
        declared_step.radius().words()
    );
    assert_eq!(derived_step.rate(), declared_step.rate());
    assert_eq!(derived_step.growth(), declared_step.growth());
    assert_eq!(
        derived_step.responses(),
        [
            ResponseSourceV1::Derived {
                record: corner.record(),
                gyro: corner.law().gyro,
            },
            ResponseSourceV1::Declared,
            ResponseSourceV1::Declared,
        ]
    );
    assert_eq!(declared_step.responses(), [ResponseSourceV1::Declared; 3]);
    // One rate word lower fails the derived corner's row.
    let low = StoredCandidates {
        rate: below(rate),
        ..candidates
    };
    assert!(matches!(
        evaluate_stored_port_radius_with_responses(
            &prior,
            &parameters,
            AIR.to_bits(),
            still.packet.duration,
            &still.charge,
            &responses,
            &allowance,
            &DimensionalRadius::ZERO,
            &low,
        ),
        Err(StoredRefusal::Port(PortRefusal::InsufficientRate(0)))
    ));
}

#[test]
fn foreign_derived_corners_are_refused_before_any_arithmetic() {
    let (still, allowance) = still_cell(AIR.to_bits());
    let parameters = still.packet.parameters;
    let heavy = Oracle::new(&parameters, AIR.to_bits());
    let (weights, _, responses, view) = derived_responses(2, MOMENT[0].0);
    let (rate, _) = sharp_rate(&heavy, &view);
    let prior = entered(&heavy, 0.25, &weights);
    let candidates = sharp_step(&still, &prior, &q(0), rate, words(1.0));
    let step = |responses: &[StoredResponseV1; 3]| {
        evaluate_stored_port_radius_with_responses(
            &prior,
            &parameters,
            AIR.to_bits(),
            still.packet.duration,
            &still.charge,
            responses,
            &allowance,
            &DimensionalRadius::ZERO,
            &candidates,
        )
        .err()
    };
    assert!(step(&responses).is_none());

    // The (1,2) corner in the slot of (1,0).
    let other = &RECORDS[8];
    let misplaced = derived(other, &law_with(other, 0.0));
    let mut swapped = responses;
    swapped[0] = misplaced.into();
    assert!(matches!(
        step(&swapped),
        Some(StoredRefusal::ForeignCornerMode(0))
    ));

    // A corner checked under other water words.
    let fixture = &RECORDS[2];
    let law = law_with(fixture, -MOMENT[0].0);
    let mut water = parameters;
    water[3] = 9.8_f64.to_bits();
    let mut rectangle = air_rectangle(fixture);
    rectangle.medium.gravity = water[3];
    let candidates_water = propose(&rectangle, &law, &water, AIR.to_bits());
    let foreign =
        evaluate_air_corner(&rectangle, &law, &water, AIR.to_bits(), &candidates_water).unwrap();
    let mut changed = responses;
    changed[0] = foreign.into();
    assert!(matches!(
        step(&changed),
        Some(StoredRefusal::ForeignCornerParameters(0))
    ));

    // A corner checked under another air density word.
    let light = 1.2_f64.to_bits();
    let mut rectangle = air_rectangle(fixture);
    rectangle.medium.air_density = light;
    let candidates_light = propose(&rectangle, &law, &parameters, light);
    let foreign =
        evaluate_air_corner(&rectangle, &law, &parameters, light, &candidates_light).unwrap();
    let mut changed = responses;
    changed[0] = foreign.into();
    assert!(matches!(
        step(&changed),
        Some(StoredRefusal::ForeignCornerAirDensity(0))
    ));

    // A corner derived under another stored weight than the prior carries.
    let shifted = derived(fixture, &law_with(fixture, -MOMENT[0].0 + 1.0));
    let mut changed = responses;
    changed[0] = shifted.into();
    assert!(matches!(
        step(&changed),
        Some(StoredRefusal::ForeignWeight(0))
    ));
}

/// Words of the derived reference of record `index` on the packet's mode
/// (1,0), centred on its rectangle, with the mass words nearest `rho_a / q`.
fn centred_reference(packet: &PiecewiseCellWordsV1, index: usize, gyro: f64) -> AirReference {
    let q = wave_numbers();
    let massed = with_mass(packet, AIR, reference(0.0, 0.0, 0.0, q[0]), 0);
    let mut law = centred(&RECORDS[index], massed.mass, massed.mass_spread);
    law.gyro = gyro.to_bits();
    derived_reference(&RECORDS[index], &law)
}

/// The allowance of a packet under its own load with these laws.
fn allowance_of(
    packet: &PiecewiseCellWordsV1,
    laws: &[PortLawV2; 3],
    views: &[PortReferenceV2; 3],
) -> Result<PortAllowance, AllowanceRefusal> {
    let external = own_load(packet);
    let candidates = minimal(packet, &external, views);
    evaluate_port_allowance_with_laws(packet, &external, AIR.to_bits(), laws, &candidates)
}

#[test]
fn derived_spreads_charge_the_allowance_as_their_words() {
    let cell = cell(1.0);
    let packet = &cell.packet;
    let references = fixture_references();
    let massed = [0, 1, 2].map(|mode| with_mass(packet, AIR, references[mode], mode));
    let twenty = &RECORDS[4];
    let derived = centred_reference(packet, 4, twenty.gyro);
    let laws = [derived.into(), massed[1].into(), massed[2].into()];
    let views = [derived.reference(), massed[1], massed[2]];
    let external = own_load(packet);
    let candidates = minimal(packet, &external, &views);
    let charged =
        evaluate_port_allowance_with_laws(packet, &external, AIR.to_bits(), &laws, &candidates)
            .unwrap();
    let plain =
        evaluate_port_allowance(packet, &external, AIR.to_bits(), &views, &candidates).unwrap();
    assert_eq!(charged.radius().words(), plain.radius().words());
    assert_eq!(
        charged.laws(),
        [
            ResponseSourceV1::Derived {
                record: derived.record(),
                gyro: twenty.gyro.to_bits(),
            },
            ResponseSourceV1::Declared,
            ResponseSourceV1::Declared,
        ]
    );
    assert_eq!(plain.laws(), [ResponseSourceV1::Declared; 3]);
    // The same law with the declared one percent spread of the fixture.
    let wide = PortReferenceV2 {
        spread: words(SPREAD[0]),
        ..views[0]
    };
    let wide_views = [wide, views[1], views[2]];
    let wide_candidates = minimal(packet, &external, &wide_views);
    assert!(exact(candidates.spread_root) < exact(wide_candidates.spread_root));
    eprintln!(
        "Port allowance on mode (1,0) at 20 m/s: spread {:e} Pa/m derived against {} \
         declared; spread root {:e} against {:e}",
        approximate(derived.spread()),
        SPREAD[0],
        approximate(candidates.spread_root),
        approximate(wide_candidates.spread_root),
    );

    // Foreign derived references are refused before any arithmetic.
    let refused = |law: PortLawV2| {
        let mut changed = laws;
        changed[0] = law;
        allowance_of(packet, &changed, &views).err()
    };
    let other = &RECORDS[8];
    let misplaced = derived_reference(other, &centred(other, 0, RadiusWordsV1::ZERO));
    assert!(matches!(
        refused(misplaced.into()),
        Some(AllowanceRefusal::ForeignReferenceMode(0))
    ));
    let mut water = packet.parameters;
    water[3] = 9.8_f64.to_bits();
    let mut rectangle = air_rectangle(twenty);
    rectangle.medium.gravity = water[3];
    let law = derived.law();
    let proposal = propose_reference(&rectangle, &law, &water, AIR.to_bits());
    let foreign =
        evaluate_air_reference(&rectangle, &law, &water, AIR.to_bits(), &proposal).unwrap();
    assert!(matches!(
        refused(foreign.into()),
        Some(AllowanceRefusal::ForeignReferenceParameters(0))
    ));
    let light = 1.2_f64.to_bits();
    let mut rectangle = air_rectangle(twenty);
    rectangle.medium.air_density = light;
    let proposal = propose_reference(&rectangle, &law, &packet.parameters, light);
    let foreign =
        evaluate_air_reference(&rectangle, &law, &packet.parameters, light, &proposal).unwrap();
    assert!(matches!(
        refused(foreign.into()),
        Some(AllowanceRefusal::ForeignReferenceAirDensity(0))
    ));
}

#[test]
fn stored_step_refuses_an_allowance_from_a_different_water_medium() {
    let air = AIR.to_bits();
    let (cell, _) = still_cell(air);
    let packet = &cell.packet;
    let parameters = &packet.parameters;
    let (weights, corner, responses, view) = derived_responses(2, MOMENT[0].0);
    let oracle = Oracle::new(parameters, air);
    let prior = entered(&oracle, 0.25, &weights);
    let (rate, _) = sharp_rate(&oracle, &view);
    let candidates_for = |allowance: &PortAllowance| {
        sharp_step(
            &cell,
            &prior,
            &exact(allowance.radius().words()),
            rate,
            words(1.0),
        )
    };
    let step = |allowance: &PortAllowance, candidates: &StoredCandidates| {
        evaluate_stored_port_radius_with_responses(
            &prior,
            parameters,
            air,
            packet.duration,
            &cell.charge,
            &responses,
            allowance,
            &DimensionalRadius::ZERO,
            candidates,
        )
    };

    // The imposed load gives a nonzero bound whose square scales as 1 / rho.
    let mut external = own_load(packet);
    for end in &mut external {
        end[0][0] = 1.0_f64.to_bits();
    }
    let q = wave_numbers();
    let silent = [1, 2].map(|mode| with_mass(packet, AIR, reference(0.0, 0.0, 0.0, q[mode]), mode));
    let fixture = &RECORDS[2];
    let reference = centred_reference(packet, 2, fixture.gyro);
    let with_derived = |packet: &PiecewiseCellWordsV1, reference: AirReference| {
        let laws = [reference.into(), silent[0].into(), silent[1].into()];
        let views = [reference.reference(), silent[0], silent[1]];
        let candidates = minimal(packet, &external, &views);
        evaluate_port_allowance_with_laws(packet, &external, air, &laws, &candidates).unwrap()
    };
    let own = with_derived(packet, reference);
    let matched = candidates_for(&own);
    assert_eq!(step(&own, &matched).unwrap().radius().words(), matched.next);

    // Either double the water density or change only the viscosity word.
    // The inviscid air rectangle does not even carry a viscosity word.
    for (slot, changed) in [
        (1, (2.0 * f64::from_bits(parameters[1])).to_bits()),
        (2, parameters[2] + 1),
    ] {
        let mut other = packet.clone();
        other.parameters[slot] = changed;
        let mut rectangle = air_rectangle(fixture);
        rectangle.medium.density = other.parameters[1];
        let law = reference.law();
        let proposal = propose_reference(&rectangle, &law, &other.parameters, air);
        let reference =
            evaluate_air_reference(&rectangle, &law, &other.parameters, air, &proposal).unwrap();
        assert_eq!(reference.record(), corner.record());
        assert_eq!(reference.law().gyro, corner.law().gyro);
        let foreign = with_derived(&other, reference);
        assert_eq!(foreign.laws(), own.laws());
        assert_eq!(foreign.air_density(), own.air_density());

        let candidates = candidates_for(&foreign);
        if slot == 1 {
            assert!(exact(foreign.radius().words()) < exact(own.radius().words()));
            assert!(matches!(
                step(&own, &candidates),
                Err(StoredRefusal::Port(PortRefusal::InsufficientNext))
            ));
        }
        assert!(
            matches!(
                step(&foreign, &candidates),
                Err(StoredRefusal::ForeignAllowance)
            ),
            "accepted allowance under foreign parameter word {slot}"
        );

        let views = [reference.reference(), silent[0], silent[1]];
        let candidate = minimal(&other, &external, &views);
        let declared = evaluate_port_allowance(&other, &external, air, &views, &candidate).unwrap();
        assert!(
            matches!(
                evaluate_stored_port_radius(
                    &prior,
                    parameters,
                    air,
                    packet.duration,
                    &cell.charge,
                    &view,
                    &declared,
                    &DimensionalRadius::ZERO,
                    &candidates,
                ),
                Err(StoredRefusal::ForeignAllowance),
            ),
            "accepted declared allowance under foreign parameter word {slot}"
        );
    }
}

#[test]
fn the_step_and_the_allowance_charge_one_frozen_law() {
    let (still, _) = still_cell(AIR.to_bits());
    let packet = &still.packet;
    let parameters = packet.parameters;
    let heavy = Oracle::new(&parameters, AIR.to_bits());
    let (weights, corner, responses, view) = derived_responses(2, MOMENT[0].0);
    let (rate, _) = sharp_rate(&heavy, &view);
    let prior = entered(&heavy, 0.25, &weights);
    let candidates = sharp_step(&still, &prior, &q(0), rate, words(1.0));
    let q = wave_numbers();
    let silent = [1, 2].map(|mode| with_mass(packet, AIR, reference(0.0, 0.0, 0.0, q[mode]), mode));
    let step = |responses: &[StoredResponseV1; 3], reference: AirReference| {
        let laws = [reference.into(), silent[0].into(), silent[1].into()];
        let views = [reference.reference(), silent[0], silent[1]];
        let allowance = allowance_of(packet, &laws, &views).unwrap();
        assert!(allowance.radius().is_zero());
        evaluate_stored_port_radius_with_responses(
            &prior,
            &parameters,
            AIR.to_bits(),
            packet.duration,
            &still.charge,
            responses,
            &allowance,
            &DimensionalRadius::ZERO,
            &candidates,
        )
    };
    let gyro = RECORDS[2].gyro;
    assert_eq!(corner.law().gyro, gyro.to_bits());
    let own = step(&responses, centred_reference(packet, 2, gyro)).unwrap();
    assert_eq!(
        own.responses()[0],
        ResponseSourceV1::Derived {
            record: corner.record(),
            gyro: gyro.to_bits(),
        }
    );
    // Another gyroscopic word, or another record, in the allowance.
    assert!(matches!(
        step(&responses, centred_reference(packet, 2, gyro + 1.0)),
        Err(StoredRefusal::ForeignAllowanceLaw(0))
    ));
    assert!(matches!(
        step(&responses, centred_reference(packet, 4, gyro)),
        Err(StoredRefusal::ForeignAllowanceLaw(0))
    ));
    // A declared corner rests on its own premise against any allowance.
    let declared_step = step(
        &view.map(StoredResponseV1::Declared),
        centred_reference(packet, 4, gyro),
    )
    .unwrap();
    assert_eq!(declared_step.responses(), [ResponseSourceV1::Declared; 3]);
}
