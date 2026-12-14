//! The enclosure ledger end to end: one certified chain per producer on the
//! fixtures of the kernel tests, each printed and pinned as a golden line.
//! The port cell at 20 m/s (Lean theorem), one stored cell under the
//! three-term air law, the drift readout over the four water cells at 10
//! and 5 m/s with assumed zero allowances, at 10 m/s with checked ones on
//! assumed and on step layers and with both kinds of allowance, on the
//! curvature, kinetic and atlas routes, the declared readout, their R3
//! readings (`unbounded`), and a calibration of 59 held-out triplets with
//! its refusals.
use super::declared::large;
use super::declared_step::{declared_chain, quiet};
use super::port::{BENCHMARK, admitted, amplified, cell, exact, slope_corners, unforced, upper};
use super::port::{wave_numbers, words};
use super::port_allowance::Solved;
use super::port_allowance::{External, minimal, own_load, ratio_to_f64, with_mass};
use super::port_stored::{
    AIR, Oracle, allowance_at, entered, fixture_references, sharp_rate, sharp_readout, sharp_step,
    wind_corners, wind_weights,
};
use super::sharp::raised;
use super::sharp_allowance::{
    NODE, assumed_layers, checked, layer_pair, readers, step_pair, step_words,
};
use super::sharp_atlas::joint;
use super::sharp_atlas_support::{ATLAS, atlas_cell};
use super::sharp_history::{CELLS, MODEL_5, joint_sum, reserve, words_above};
use super::sharp_radius::{
    CHARGES, Charges, DURATION, FINE, FINE_CHARGES, WATER, charges, height, history, propose, water,
};
use super::sharp_support::{MODEL_10, Model, Proposal, kinetic_words, run_in, search, value};
use super::*;
use navier::free_surface::response::enclosure::*;
use navier::free_surface::response::piecewise_flow::charge::radius::kernel::drift::sharp::*;
use navier::free_surface::response::piecewise_flow::charge::radius::kernel::port::PortCandidates;
use navier::free_surface::response::piecewise_flow::charge::radius::kernel::port::calibration::{
    CalibrationCandidates, FractionV1, HeldOutStartV1, LevelV1, evaluate_calibration,
};
use navier::free_surface::response::piecewise_flow::charge::radius::{
    DimensionalRadius, RadiusWordsV1,
};
use std::sync::LazyLock;

fn wind(speed: f64) -> WindSpeed {
    WindSpeed::new(speed).unwrap()
}

const SEA: Physical = Physical::new(Site::Sea);

#[test]
fn a_port_cell_reads_at_lean_theorem_authority() {
    let cell = cell(1.0);
    let prior = admitted(0.25);
    let allowance = 0.008_620_31;
    let corners = slope_corners(0.588);
    let mut candidates = PortCandidates {
        rate: words(0.002_75),
        growth: words(1.002_76),
        ..unforced(&cell, &prior)
    };
    candidates.next = amplified(&candidates, allowance);
    let inputs = PortCellWords {
        packet: &cell.packet,
        dual: &DualNodeWords::ZERO,
        prior: &prior,
        corners: &corners,
        allowance: &admitted(allowance),
        candidates: &candidates,
    };
    let (reading, assessment) = Reading::port_cell(wind(20.0), &inputs).unwrap();
    assert_eq!(reading.radius(), Some(candidates.next));
    assert_eq!(assessment.radius().words(), candidates.next);
    assert_eq!(reading.authority(), Some(Authority::LeanTheorem));
    let line = reading.to_string();
    eprintln!("{line}");
    assert_eq!(
        line,
        "joint error root (h, rho, mu, g, gamma, k0 = 1, 1000, 0.001, 9.81, 0.072, 0.7) \
         on [0, 1] s: <= 1.350e5 sqrt(J/m^2) \
         | R2 port law at U10 = 20 m/s \
         | Lean theorem (contact PortProducer.port_cell_successful) \
         | premises: weak solution; time-invariant coefficients; response corners; \
         normal-load defect; cell entry"
    );
    // The kernel's refusal passes through, and no reading exists.
    let mut short = candidates;
    short.next = words_below(candidates.next);
    let refused = Reading::port_cell(
        wind(20.0),
        &PortCellWords {
            candidates: &short,
            ..inputs
        },
    );
    assert!(matches!(refused, Err(LedgerRefusal::Port(_))));
}

fn words_below(word: RadiusWordsV1) -> RadiusWordsV1 {
    super::port_allowance::below(word)
}

#[test]
fn a_stored_cell_reads_the_three_term_air_law() {
    let fixture = cell(1.0);
    let packet = &fixture.packet;
    let air = AIR.to_bits();
    let oracle = Oracle::new(&packet.parameters, air);
    let weights = wind_weights();
    let corners = wind_corners();
    let prior = entered(&oracle, 0.25, &weights);
    let references = fixture_references();
    let external: External = own_load(packet);
    let massed = [0, 1, 2].map(|mode| with_mass(packet, AIR, references[mode], mode));
    let allowance = minimal(packet, &external, &massed);
    // The proposer reads the allowance it will be checked against.
    let cost = exact(
        allowance_at(packet, &external, air, &references)
            .radius()
            .words(),
    );
    let (rate, _) = sharp_rate(&oracle, &corners);
    let step = sharp_step(&fixture, &prior, &cost, rate, words(1.0));
    let inputs = StoredCellWords {
        packet,
        dual: &DualNodeWords::ZERO,
        external: &external,
        references: &massed,
        allowance: &allowance,
        corners: &corners,
        residual: &DimensionalRadius::ZERO,
        step: &step,
    };
    let stored = StoredCell::step(wind(20.0), &prior, &inputs).unwrap();
    assert_eq!(stored.assessment().radius().words(), step.next);
    let readout = sharp_readout(&oracle, &stored.assessment().radius());
    let reading = stored.readout(&readout).unwrap();
    assert_eq!(reading.radius(), Some(readout.readout));
    let line = reading.to_string();
    eprintln!("{line}");
    assert_eq!(
        line,
        "joint error root (h, rho, mu, g, gamma, k0 = 1, 1000, 0.001, 9.81, 0.072, 0.7) \
         on [0, 1] s: <= 1.360e5 sqrt(J/m^2) \
         | R2 three-term air law, stored route, at U10 = 20 m/s \
         | certified computation (meaning MassWindEnvelope.mass_wind_outward_cell_bound, mass_readout) \
         | premises: paired added-mass solution; added mass rho_a/q; time-invariant coefficients; \
         response corners; external load; law spreads; omitted defect; stored entry"
    );
    // The port and the stored route read one output under two closures.
    let mut candidates = PortCandidates {
        rate: words(0.002_75),
        growth: words(1.002_76),
        ..unforced(&fixture, &admitted(0.25))
    };
    candidates.next = amplified(&candidates, 0.0);
    let (port, _) = Reading::port_cell(
        wind(20.0),
        &PortCellWords {
            packet,
            dual: &DualNodeWords::ZERO,
            prior: &admitted(0.25),
            corners: &slope_corners(0.588),
            allowance: &DimensionalRadius::ZERO,
            candidates: &candidates,
        },
    )
    .unwrap();
    assert_eq!(port.sum(&reading), Err(KeyMismatch::Rung));
}

/// The history of the first four sharp drift cells under `model`.
fn four(model: &'static Model) -> &'static [SharpCellAssessment<'static>; 4] {
    static FIVE: LazyLock<[SharpCellAssessment<'static>; 4]> =
        LazyLock::new(|| std::array::from_fn(|c| search(&MODEL_5, c).assessment));
    if std::ptr::eq(model, &*MODEL_10) {
        &super::sharp_radius::FOUR
    } else {
        &FIVE
    }
}

/// The premises of a laminar step reading whose theorem reads the port
/// family of the route with its premises (`portFamily_of_route`): the
/// closure's, the slices and `CellProfilePremise`, before the steps' own.
const FAMILY: &str = "Piola denotation; weak solution; self-similar slice; drag law; \
                      molecular perturbation viscosity; step profile";

/// The premises of a reading on step layers (`route_step_checked_height_bound`):
/// the closure's and the step profile's coefficients, before the entry.
const STEP: &str = "Piola denotation; weak solution; drag law; molecular perturbation \
                    viscosity; step coefficients";

/// The ground of a reading with some assumed allowance, on every route.
const ROUTE: &str = "meaning DriftFamilyRoutes.route_height_bound";

/// The ground of a reading whose allowances were all checked on assumed
/// layer words, on every route.
const CHECKED: &str = "meaning DriftFamilyHeight.family_checked_height_bound over \
                       DriftFamilyRoutes.portFamily_of_route";

fn rest() -> [PiecewiseModeWords; 3] {
    empty(BENCHMARK, 1.0).source
}

/// The drift run over `cells` from an exact start, under an assumed zero
/// allowance on every step.
fn assumed_run<'b>(
    at: f64,
    history: &SharpHistoryAssessment<'b>,
    cells: &[Solved],
    charges: &[Charges],
) -> Reading<HeightErrorRoot, WindClosure> {
    let entry = DriftEntryPremise::assumed(rest(), RadiusWordsV1::ZERO).unwrap();
    let mut run = DriftRun::enter(wind(at), history, &entry, RadiusWordsV1::ZERO).unwrap();
    for (solved, charges) in cells.iter().zip(charges) {
        let premise = DriftAllowancePremise::assumed(
            run.radius().cell(),
            solved.packet.start,
            RadiusWordsV1::ZERO,
        )
        .unwrap();
        let candidates = propose(run.radius().words(), charges, RadiusWordsV1::ZERO);
        run.step(
            &solved.packet,
            &solved.dual,
            DriftStepAllowance::Assumed(premise),
            &candidates,
        )
        .unwrap();
    }
    run.readout(height(run.radius())).unwrap()
}

#[test]
fn drift_readouts_read_at_ten_and_five_meters_per_second_and_not_at_sea() {
    large(drift_readouts);
}

fn drift_readouts() {
    let mut readings = Vec::new();
    for (at, model, reynolds) in [(10.0, &*MODEL_10, "82.9"), (5.0, &*MODEL_5, "20.7")] {
        let cells = four(model);
        let history = evaluate_sharp_history(
            &model.basis,
            cells,
            reserve(),
            &words_above(&joint_sum(cells)),
        )
        .unwrap();
        let reading = assumed_run(at, &history, &WATER, &CHARGES);
        let line = reading.to_string();
        eprintln!("{line}");
        // Four cells from rest: the growth words differ below the fourth digit.
        assert_eq!(
            line,
            format!(
                "height error root (h, rho, mu, g, gamma, k0 = 1, 1000, 0.001, 9.81, 0.072, 0.7) \
         on [0, 0.5] s: <= 2.246e-1 sqrt(J/m^2) \
                 | R2 laminar step drift layer at U10 = {at} m/s, laminar window \
                 Re_s {reynolds} <= Re_c 360 diagnostic \
                 | certified computation ({ROUTE}) \
                 | premises: {FAMILY}; assumed drift allowance; exact start"
            )
        );
        let sea = reading.raised(SEA);
        assert_eq!(
            sea.to_string(),
            "height error root (h, rho, mu, g, gamma, k0 = 1, 1000, 0.001, 9.81, 0.072, 0.7) \
         on [0, 0.5] s: unbounded | R3 physical sea \
             | no gap supplier reaches this rung"
        );
        // A tank is another truth: its reading never adds to the sea's.
        let tank = reading.raised(Physical::new(Site::Tank(FacilityId::new("ZS17"))));
        assert_eq!(sea.sum(&tank), Err(KeyMismatch::Rung));
        readings.push(reading);
    }
    let [ten, five] = [0, 1].map(|n| exact(readings[n].radius().unwrap()));
    assert!(five < ten, "the weaker wind grows less");
    assert_eq!(readings[0].sum(&readings[1]), Err(KeyMismatch::Rung));
}

/// The drift reading over the first `C` sharp cells of `model` and of the
/// water history.
fn benchmark<const C: usize>(
    at: f64,
    model: &'static Model,
    water: &[Solved],
    charges: &[Charges],
) -> String {
    let searched: Vec<_> = (0..C).map(|c| search(model, c).assessment).collect();
    let cells: [SharpCellAssessment; C] = std::array::from_fn(|c| searched[c]);
    let history = evaluate_sharp_history(
        &model.basis,
        &cells,
        reserve(),
        &words_above(&joint_sum(&cells)),
    )
    .unwrap();
    assumed_run(at, &history, &water[..C], &charges[..C]).to_string()
}

/// The benchmark windows on the water history from rest, assumed
/// zero allowances: 5 m/s on `[0, 8 s]` and 10 m/s on `[0, 2 s]` read
/// laminar, 10 m/s on `[0, 8 s]` reads extrapolated past the window.
#[test]
#[ignore = "64 sharp cells per wind; run in release"]
fn benchmark_windows_read_laminar_inside_and_extrapolated_past() {
    let water = water(DURATION, CELLS);
    let charges: Vec<Charges> = water.iter().map(charges).collect();
    let lines = [
        benchmark::<CELLS>(5.0, &MODEL_5, &water, &charges),
        benchmark::<16>(10.0, &MODEL_10, &water, &charges),
        benchmark::<CELLS>(10.0, &MODEL_10, &water, &charges),
    ];
    for line in &lines {
        eprintln!("{line}");
    }
    assert!(lines[0].contains("laminar window Re_s 331.7 <= Re_c 360"));
    assert!(lines[1].contains("laminar window Re_s 331.7 <= Re_c 360"));
    assert!(lines[2].contains("EXTRAPOLATED past the laminar window: Re_s 1327.0 > Re_c 360"));
    assert!(lines[2].contains("closed at 2.170 s"));
}

#[test]
fn checked_allowances_read_the_layer_premise() {
    large(checked_readout);
}

fn checked_readout() {
    let history = history();
    let entry = DriftEntryPremise::assumed(rest(), RadiusWordsV1::ZERO).unwrap();
    let mut run = DriftRun::enter(wind(10.0), &history, &entry, RadiusWordsV1::ZERO).unwrap();
    for (solved, charges) in FINE.iter().zip(FINE_CHARGES.iter()) {
        let position = run.radius().cell();
        let layer = layer_pair(&MODEL_10, history.cell(position).unwrap().words(), NODE);
        let moments = readers(&solved.packet, NODE);
        let layer = assumed_layers(&layer);
        let (allowance, _) = checked(&history, position, &solved.packet, &layer, &moments);
        let candidates = propose(run.radius().words(), charges, allowance.words());
        run.step(
            &solved.packet,
            &solved.dual,
            DriftStepAllowance::Checked(&allowance),
            &candidates,
        )
        .unwrap();
    }
    let reading = run.readout(height(run.radius())).unwrap();
    let line = reading.to_string();
    eprintln!("{line}");
    assert_eq!(
        line,
        format!(
            "height error root (h, rho, mu, g, gamma, k0 = 1, 1000, 0.001, 9.81, 0.072, 0.7) \
         on [0, 0.5] s: <= 1.379e-2 sqrt(J/m^2) \
             | R2 laminar step drift layer at U10 = 10 m/s, laminar window \
             Re_s 82.9 <= Re_c 360 diagnostic \
             | certified computation ({CHECKED}) \
             | premises: {FAMILY}; layer words; exact start"
        )
    );
}

/// How one step of a test run takes its allowance.
#[derive(Clone, Copy, Debug)]
enum Take {
    /// Assumed at the zero word.
    Assumed,
    /// Checked on the proposer's layer words held as the caller's premise.
    AssumedLayers,
    /// Checked on the step layers of its sharp cell, one set per cell.
    StepLayers,
    /// Checked on step layers whose lift words lie one ulp above the
    /// cell's set: another checked set in the same sharp cell.
    OtherStepLayers,
}

/// The drift run over the sixteen fine cells of the four water cells at
/// 10 m/s from an exact start, step `n` taking its allowance as `take (n)`
/// says, and its readout.
fn run_of(take: fn(usize) -> Take) -> (DriftSteps, Reading<HeightErrorRoot, WindClosure>) {
    let history = history();
    let model = &*MODEL_10;
    let steps: Vec<[StepLayer; 2]> = (0..history.cells())
        .map(|c| step_pair(&history, model, c, NODE))
        .collect();
    let entry = DriftEntryPremise::assumed(rest(), RadiusWordsV1::ZERO).unwrap();
    let mut run = DriftRun::enter(wind(10.0), &history, &entry, RadiusWordsV1::ZERO).unwrap();
    for (n, (solved, charges)) in FINE.iter().zip(FINE_CHARGES.iter()).enumerate() {
        let position = run.radius().cell();
        let cell = *history.words(position).unwrap();
        let moments = readers(&solved.packet, NODE);
        let other: [StepLayer; 2] = std::array::from_fn(|i| {
            let (mut words, candidates) = step_words(model, i, &cell, NODE);
            words.lift = raised(words.lift);
            evaluate_step_layer(&history, position, SHARP_MODES[i], &words, &candidates).unwrap()
        });
        let layers = match take(n) {
            Take::Assumed => None,
            Take::AssumedLayers => Some(assumed_layers(&layer_pair(model, &cell, NODE))),
            Take::StepLayers => Some(steps[position].each_ref().map(DriftLayer::Step)),
            Take::OtherStepLayers => Some(other.each_ref().map(DriftLayer::Step)),
        };
        let checked =
            layers.map(|layers| checked(&history, position, &solved.packet, &layers, &moments).0);
        let allowance = match &checked {
            Some(allowance) => DriftStepAllowance::Checked(allowance),
            None => DriftStepAllowance::Assumed(
                DriftAllowancePremise::assumed(position, solved.packet.start, RadiusWordsV1::ZERO)
                    .unwrap(),
            ),
        };
        let words = checked.as_ref().map_or(RadiusWordsV1::ZERO, |a| a.words());
        let candidates = propose(run.radius().words(), charges, words);
        run.step(&solved.packet, &solved.dual, allowance, &candidates)
            .unwrap();
    }
    let reading = run.readout(height(run.radius())).unwrap();
    (run.steps(), reading)
}

/// The tail of a reading's line: its authority, ground and premises.
fn grounded(reading: &Reading<HeightErrorRoot, WindClosure>) -> String {
    let line = reading.to_string();
    let at = line.find("| certified computation").unwrap();
    line[at..].to_string()
}

/// A run with both kinds of allowance reads the route theorem with the
/// assumed allowance and the layer premise its checked steps need; a run
/// checked on step layers, one set per sharp cell, reads the step theorem
/// with no layer premise; another checked set inside one cell leaves the
/// layer premise standing.
#[test]
fn drift_readouts_take_their_ground_from_what_the_steps_read() {
    large(step_grounds);
}

fn step_grounds() {
    let (steps, mixed) = run_of(|n| {
        if n == 0 {
            Take::Assumed
        } else {
            Take::AssumedLayers
        }
    });
    assert_eq!(steps, DriftSteps::Assumed { checked: true });
    assert_eq!(
        grounded(&mixed),
        format!(
            "| certified computation ({ROUTE}) \
             | premises: {FAMILY}; layer words; assumed drift allowance; exact start"
        )
    );
    let (steps, step) = run_of(|_| Take::StepLayers);
    assert_eq!(steps, DriftSteps::StepLayers);
    assert_eq!(
        grounded(&step),
        format!(
            "| certified computation (meaning DriftFamilyRoutes.route_step_checked_height_bound) \
             | premises: {STEP}; exact start"
        )
    );
    let (steps, other) = run_of(|n| {
        if n == 1 {
            Take::OtherStepLayers
        } else {
            Take::StepLayers
        }
    });
    assert_eq!(steps, DriftSteps::CheckedLayers);
    assert_eq!(
        grounded(&other),
        format!(
            "| certified computation ({CHECKED}) | premises: {FAMILY}; layer words; exact start"
        )
    );
}

/// The ground does not branch on the route: a kinetic and an atlas history
/// read the route theorem with the curvature history's premises.
#[test]
fn drift_readouts_read_the_route_theorem_on_every_route() {
    large(route_grounds);
}

fn route_grounds() {
    let model = &*MODEL_10;
    let kinetic = SharpRateForm::Kinetic;
    let p = &search(model, 1).proposal;
    let fast = Proposal {
        words: kinetic_words(model, &p.words),
        matrix: p.matrix.clone(),
        factor: p.factor.clone(),
    };
    let fast = run_in(model, &fast, kinetic).0.unwrap();
    let four = &*super::sharp_radius::FOUR;
    let mixed = [four[0], fast, four[2], four[3]];
    let candidates = words_above(&joint_sum(&mixed));
    let kinetic_history =
        evaluate_sharp_history(&model.basis, &mixed, reserve(), &candidates).unwrap();
    assert_eq!(kinetic_history.route(), SharpHistoryRoute::Kinetic);
    let cells: [AtlasCellAssessment; 4] = std::array::from_fn(|c| {
        let cell = atlas_cell(model, &ATLAS, c, kinetic, true);
        evaluate_atlas_cell(&ATLAS, &model.basis, &cell.words, cell.relaxation, kinetic).unwrap()
    });
    let candidates = words_above(&joint(cells.iter().map(|c| c.words())));
    let atlas_history =
        evaluate_atlas_history(&ATLAS, &model.basis, &cells, reserve(), &candidates).unwrap();
    assert_eq!(atlas_history.route(), SharpHistoryRoute::Atlas);
    let expected = format!(
        "| certified computation ({ROUTE}) | premises: {FAMILY}; assumed drift allowance; exact start"
    );
    for (route, history) in [
        (SharpHistoryRoute::Curvature, history()),
        (SharpHistoryRoute::Kinetic, kinetic_history),
        (SharpHistoryRoute::Atlas, atlas_history),
    ] {
        assert_eq!(history.route(), route);
        let reading = assumed_run(10.0, &history, &WATER, &CHARGES);
        assert_eq!(grounded(&reading), expected, "{route:?}");
    }
}

#[test]
fn a_declared_readout_reads_its_remainder_premise() {
    large(declared_readout);
}

fn declared_readout() {
    let history = history();
    let zero = DeclaredLoadWordsV1::ZERO;
    let (radii, _) = declared_chain(&history, &WATER, &zero, [RadiusWordsV1::ZERO; 2], |_| {
        quiet()
    });
    let last = &radii[4];
    let target = value(history.growth()) * exact(last.words());
    let height = evaluate_declared_readout(last, upper(&target, ratio_to_f64(&target))).unwrap();
    let reading = Reading::declared(wind(10.0), &height);
    // The declared layers are unchecked premises of every declared step:
    // their difference words and the surface words of the traction row.
    assert!(reading.premises().contains(Premise::DeclaredLayer));
    assert!(!reading.premises().contains(Premise::LayerWords));
    let line = reading.to_string();
    eprintln!("{line}");
    assert_eq!(
        line,
        format!(
            "height error root (h, rho, mu, g, gamma, k0 = 1, 1000, 0.001, 9.81, 0.072, 0.7) \
         on [0, 0.5] s: <= 2.246e-1 sqrt(J/m^2) \
             | R2 laminar step drift layer at U10 = 10 m/s, laminar window \
             Re_s 82.9 <= Re_c 360 diagnostic \
             | certified computation (meaning DriftFamilyHeight.family_declared_height_bound \
             over DriftFamilyRoutes.portFamily_of_route) \
             | premises: {FAMILY}; declared layer; projection remainder; history entry"
        )
    );
}

const TRIPLET: usize = 3 * 8;

fn level(p: u32, q: u32, u: u32, w: u32) -> LevelV1 {
    LevelV1 {
        epsilon: FractionV1 {
            numerator: p,
            denominator: q,
        },
        delta: FractionV1 {
            numerator: u,
            denominator: w,
        },
    }
}

/// `S` silent held-out starts of `C` cells, every one covered.
fn calibrated<const S: usize, const C: usize>(
    level: &LevelV1,
) -> navier::free_surface::response::piecewise_flow::charge::radius::kernel::port::calibration::CalibratedAllowance<C>{
    let starts = [HeldOutStartV1 {
        integrals: [[RadiusWordsV1::ZERO; 3]; C],
    }; S];
    let candidates = CalibrationCandidates {
        threshold: words(1.0),
        issued: [words(1.0); C],
    };
    let parameters = Parameters::new(BENCHMARK).unwrap().bits();
    evaluate_calibration(
        level,
        S,
        &parameters,
        &wave_numbers(),
        &starts,
        &[words(1.0); C],
        &candidates,
    )
    .unwrap()
}

#[test]
fn a_calibration_reads_as_its_tolerance_sentence_only() {
    let winds = [wind(5.0), wind(10.0), wind(20.0)];
    let twentieth = level(1, 20, 1, 20);
    let tolerance = Tolerance::triplets(winds, &calibrated::<59, TRIPLET>(&twentieth)).unwrap();
    let line = tolerance.to_string();
    eprintln!("{line}");
    assert_eq!(
        line,
        "residual allowance at U10 = 5, 10, 20 m/s, 8 cells each: with confidence at least \
         1 - 1/20 over 59 held-out starts, a fresh start's allowance is within the issued words \
         on every cell with probability at least 1 - 1/20 \
         | statistical, not an enclosure (meaning ToleranceLevel.certificate_of_check) \
         | premises: IID starts; integral words; triplet score"
    );
    // A looser level admits 22 starts in the kernel; the ledger refuses them.
    let tenth = level(1, 10, 1, 10);
    assert!(matches!(
        Tolerance::triplets(winds, &calibrated::<22, TRIPLET>(&tenth)),
        Err(LedgerRefusal::Starts(22))
    ));
    // Eight cells are not three runs of one length.
    assert!(matches!(
        Tolerance::triplets(winds, &calibrated::<59, 8>(&twentieth)),
        Err(LedgerRefusal::Triplet(8))
    ));
}
