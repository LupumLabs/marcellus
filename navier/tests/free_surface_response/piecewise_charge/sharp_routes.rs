//! The drift radius on every certified growth route (Lean `RouteRows`,
//! `route_height_bound` and the family theorems of `DriftFamilyHeight`), and
//! the declared allowance on checked step layers (Lean
//! `route_step_defect_height_bound`): a step difference only without a
//! surrogate and only on its cell and mode, its surface word under the speed
//! row `k0^2 s1^2 <= s^2`, the same words as assumed. Ignored (run in
//! release): the cheapest fully checked configuration end to end, the
//! atlas, kinetic rate rows, step layers checked against the closed forms,
//! checked allowances and radius cells of 1/32 s inside certificate cells of
//! 1/8 s, at 10 m/s over [0, 2 s] and 5 m/s over [0, 8 s], next to the
//! matrix route of curvature cells. The routes carry the same radius words;
//! only the readout's growth word differs.
use super::declared::large;
use super::declared_step::allowance_candidates;
use super::port::approximate;
use super::sharp::{f, lowered};
use super::sharp_allowance::{NODE, checked_chain, readers, step_pair};
use super::sharp_atlas::joint;
use super::sharp_atlas_support::{ATLAS_INPUT, atlas_cell};
use super::sharp_history::{MODEL_5, joint_sum, reserve, words_above};
use super::sharp_radius::{DURATION, FINE, charged, history, root, water};
use super::sharp_support::*;
use super::*;
use navier::free_surface::response::piecewise_flow::charge::radius::RadiusWordsV1;
use navier::free_surface::response::piecewise_flow::charge::radius::kernel::drift::sharp::*;
use std::time::{Duration, Instant};

/// The least surface word of the speed row on the sharp cell `cell`:
/// `(k0 s)^2 >= k0^2 4 S^2 psi^2 nu t1`, transcribed.
fn least_surface(model: &Model, cell: &SharpCellWordsV1) -> u64 {
    let k0 = &model.alpha;
    let floor = k0
        * k0
        * q(4)
        * &model.shear
        * &model.shear
        * &model.psi
        * &model.psi
        * &model.nu
        * value(cell.end);
    let guess = (super::port_allowance::ratio_to_f64(&floor)).sqrt()
        / f(model.basis.premises.parameters[5]);
    least(guess, |s| (k0 * s).pow(2) >= floor).to_bits()
}

/// The declared allowance on step differences: admitted without a
/// surrogate, with the same words as the same differences assumed; the
/// speed row's least surface word passes and one ulp below refuses, which
/// the assumed route leaves to the premise; a step difference with a
/// surrogate, of another mode or of another cell is refused.
#[test]
fn declared_allowance_reads_step_differences_and_their_speed_row() {
    large(declared_steps);
}

/// The declared layers of both modes at one surface word.
fn layered(difference: [DriftLayer<'_>; 2], surface: u64) -> [DeclaredLayer<'_>; 2] {
    difference.map(|difference| DeclaredLayer {
        difference,
        surface,
    })
}

fn declared_steps() {
    use DeclaredAllowanceRefusal as A;
    let history = history();
    let model = &*MODEL_10;
    let position = 1;
    let packet = &FINE[4 * position + 1].packet;
    let cell = *history.words(position).unwrap();
    let steps = step_pair(&history, model, position, NODE);
    let surface = least_surface(model, &cell);
    let checked = layered(
        [DriftLayer::Step(&steps[0]), DriftLayer::Step(&steps[1])],
        surface,
    );
    let words = steps.map(|step| *step.words());
    let assumed = layered(words.map(DriftLayer::Assumed), surface);
    let zero = DeclaredLoadWordsV1::ZERO;
    let without = ProjectionRemainderPremise::checked_without_surrogate(
        position,
        packet,
        &zero,
        [RadiusWordsV1::ZERO; 2],
    )
    .unwrap();
    let candidates = allowance_candidates(
        packet,
        &assumed,
        [RadiusWordsV1::ZERO; 2],
        RadiusWordsV1::ZERO,
    );
    let run = |layers: &[DeclaredLayer<'_>; 2], remainder: &ProjectionRemainderPremise| {
        evaluate_declared_allowance(
            &history,
            position,
            packet,
            &zero,
            layers,
            remainder,
            &candidates,
        )
    };
    let mine = run(&checked, &without).unwrap();
    let theirs = run(&assumed, &without).unwrap();
    assert_eq!(mine.layers(), [LayerRoute::Step; 2]);
    assert_eq!(theirs.layers(), [LayerRoute::Assumed; 2]);
    assert_eq!(
        (mine.traction(), mine.mismatch(), mine.crosswind()),
        (theirs.traction(), theirs.mismatch(), theirs.crosswind())
    );
    // The speed row reads the surface word of a step difference only.
    for (at, mode) in SHARP_MODES.into_iter().enumerate() {
        let mut low = checked;
        low[at].surface = lowered(surface);
        assert!(
            matches!(run(&low, &without), Err(A::Speed { mode: m }) if m == mode),
            "{mode}"
        );
        let mut low = assumed;
        low[at].surface = lowered(surface);
        let low_candidates =
            allowance_candidates(packet, &low, [RadiusWordsV1::ZERO; 2], RadiusWordsV1::ZERO);
        evaluate_declared_allowance(
            &history,
            position,
            packet,
            &zero,
            &low,
            &without,
            &low_candidates,
        )
        .unwrap();
    }
    // A step difference with a surrogate: the route `Assumed`.
    let surrogate = ProjectionRemainderPremise::assumed(
        position,
        packet.start,
        &zero,
        [RadiusWordsV1::ZERO; 2],
    )
    .unwrap();
    run(&assumed, &surrogate).unwrap();
    let mixed = [checked[0], assumed[1]];
    assert!(matches!(
        run(&mixed, &surrogate),
        Err(A::SurrogateLayer { mode: 0 })
    ));
    assert_eq!(
        run(&mixed, &without).unwrap().layers(),
        [LayerRoute::Step, LayerRoute::Assumed]
    );
    // Another mode's layer in this slot; another cell's layer.
    let swapped = [checked[1], checked[0]];
    assert!(matches!(
        run(&swapped, &without),
        Err(A::Allowance(DriftAllowanceRefusal::ForeignLayer {
            mode: 0
        }))
    ));
    let next = &FINE[4 * (position + 1) + 1].packet;
    let elsewhere = ProjectionRemainderPremise::checked_without_surrogate(
        position + 1,
        next,
        &zero,
        [RadiusWordsV1::ZERO; 2],
    )
    .unwrap();
    assert!(matches!(
        evaluate_declared_allowance(
            &history,
            position + 1,
            next,
            &zero,
            &checked,
            &elsewhere,
            &candidates
        ),
        Err(A::Allowance(DriftAllowanceRefusal::ForeignLayer {
            mode: 0
        }))
    ));
}

/// The declared step admits a declared allowance on step differences only
/// under the basis it was checked on: one checked under a lower shear, with
/// the same parameters, cell words, start and packet, is refused, the own
/// one accepted.
#[test]
fn declared_step_reads_step_differences_of_its_own_basis_only() {
    large(declared_reuse);
}

fn declared_reuse() {
    use super::declared_step::{entry, step_candidates};
    use super::sharp_radius::WATER;
    let history = history();
    let (low, foreign) = super::sharp_layer::lower_shear();
    let solved = &WATER[0];
    let packet = &solved.packet;
    let zero = DeclaredLoadWordsV1::ZERO;
    let none = [RadiusWordsV1::ZERO; 2];
    let prior = entry(&history);
    let charge = evaluate_declared_charge(packet, &solved.dual, &zero).unwrap();
    let mut allowances = Vec::new();
    for (owner, model) in [(&history, &*MODEL_10), (&foreign, low)] {
        let cell = *owner.words(0).unwrap();
        let steps = step_pair(owner, model, 0, NODE);
        let layers = layered(
            [DriftLayer::Step(&steps[0]), DriftLayer::Step(&steps[1])],
            least_surface(model, &cell),
        );
        let remainder =
            ProjectionRemainderPremise::checked_without_surrogate(0, packet, &zero, none).unwrap();
        let candidates = allowance_candidates(packet, &layers, none, RadiusWordsV1::ZERO);
        let allowance =
            evaluate_declared_allowance(owner, 0, packet, &zero, &layers, &remainder, &candidates)
                .unwrap();
        assert_eq!(allowance.layers(), [LayerRoute::Step; 2]);
        allowances.push(allowance);
    }
    let step = |allowance: &DeclaredAllowance| {
        let candidates = step_candidates(prior.words(), packet, &charge, allowance);
        evaluate_declared_step(&prior, packet, &solved.dual, &zero, allowance, &candidates)
    };
    step(&allowances[0]).unwrap();
    assert!(matches!(
        step(&allowances[1]),
        Err(DeclaredStepRefusal::Drift(DriftRadiusRefusal::Allowance {
            step: 0
        }))
    ));
}

/// Radius steps per certificate cell: cells of 1/32 s.
const STEPS: usize = 4;

/// One route's figures.
struct Figures {
    growth: f64,
    radius: RadiusWordsV1,
    height: f64,
    /// Mean time of a cell call.
    cell: Duration,
    /// Mean time of a step layer call.
    layer: Duration,
    /// Mean time of an allowance call, and of a radius step with its
    /// allowance; the chain also checks one assumed allowance per
    /// certificate cell.
    allowance: Duration,
    step: Duration,
}

/// The chain of `C` certificate cells on `history`, with checked layers and
/// allowances at radius cells of `DURATION / STEPS`, and the largest joint
/// root of the reference.
fn figures<const C: usize>(
    history: &SharpHistoryAssessment,
    model: &Model,
    cell: Duration,
) -> (Figures, f64) {
    let steps = C * STEPS;
    let cells = water(DURATION / STEPS as f64, steps);
    let (charges, _) = charged(&cells);
    let moments: Vec<_> = cells.iter().map(|c| readers(&c.packet, NODE)).collect();
    let started = Instant::now();
    for c in 0..C {
        let _ = step_pair(history, model, c, NODE);
    }
    let layer = started.elapsed() / (2 * C) as u32;
    let started = Instant::now();
    let chain = checked_chain(history, model, &cells, &charges, &moments);
    let total = started.elapsed();
    let largest = charges.iter().map(|c| root(&c.energy)).fold(0.0, f64::max);
    let run = Figures {
        growth: f(history.growth()),
        radius: chain.radius,
        height: chain.height,
        cell,
        layer,
        allowance: chain.elapsed / steps as u32,
        step: total / steps as u32,
    };
    (run, largest)
}

fn print(label: &str, route: &str, run: &Figures, largest: f64) {
    eprintln!(
        "{label}, {route}: G {:.8}, R_N {:.6e}, G R_N {:.6e} = {:.4e} of the largest joint root {largest:.4e}; per cell {:?}, per step layer {:?}, per allowance {:?}, per radius step {:?}",
        run.growth,
        approximate(run.radius),
        run.height,
        run.height / largest,
        run.cell,
        run.layer,
        run.allowance,
        run.step,
    );
}

/// The matrix route of curvature cells and the atlas route of kinetic cells
/// over `C` certificate cells of `model`.
fn routes<const C: usize>(label: &str, model: &'static Model, atlas: &'static RelaxationAtlas) {
    let kinetic = SharpRateForm::Kinetic;
    let searched: Vec<Searched> = (0..C).map(|c| search(model, c)).collect();
    let spent: Duration = searched.iter().map(|s| s.elapsed).sum();
    let matrix: &'static [SharpCellAssessment<'static>; C] =
        Box::leak(Box::new(std::array::from_fn(|c| searched[c].assessment)));
    let candidates = words_above(&joint_sum(matrix));
    let landed = evaluate_sharp_history(&model.basis, matrix, reserve(), &candidates).unwrap();
    assert_eq!(landed.route(), SharpHistoryRoute::Curvature);
    let (landed, largest) = figures::<C>(&landed, model, spent / C as u32);
    print(label, "matrix, curvature", &landed, largest);
    let mut spent = Duration::ZERO;
    let cells: &'static [AtlasCellAssessment<'static>; C] =
        Box::leak(Box::new(std::array::from_fn(|index| {
            let cell = atlas_cell(model, atlas, index, kinetic, true);
            let started = Instant::now();
            let out =
                evaluate_atlas_cell(atlas, &model.basis, &cell.words, cell.relaxation, kinetic);
            spent += started.elapsed();
            out.unwrap()
        })));
    let candidates = words_above(&joint(cells.iter().map(|c| c.words())));
    let history =
        evaluate_atlas_history(atlas, &model.basis, cells, reserve(), &candidates).unwrap();
    assert_eq!(history.route(), SharpHistoryRoute::Atlas);
    let (cheap, _) = figures::<C>(&history, model, spent / C as u32);
    print(label, "atlas, kinetic", &cheap, largest);
    assert_eq!(cheap.radius, landed.radius);
    assert!(cheap.growth <= landed.growth);
}

#[test]
#[ignore = "an atlas, 80 matrix cells and 640 checked radius steps per route; run in release"]
fn cheapest_checked_route_at_ten_and_five_meters_per_second() {
    let input = &*ATLAS_INPUT;
    let started = Instant::now();
    let atlas = evaluate_atlas(&MODEL_10.basis, &input.nodes, &input.boxes, &input.factors);
    let built = started.elapsed();
    let atlas: &'static RelaxationAtlas = Box::leak(Box::new(atlas.unwrap()));
    eprintln!(
        "atlas: built once in {built:?}, {:?} per node",
        built / ATLAS_NODES as u32
    );
    routes::<16>("10 m/s over [0, 2 s]", &MODEL_10, atlas);
    routes::<64>("5 m/s over [0, 8 s]", &MODEL_5, atlas);
}
