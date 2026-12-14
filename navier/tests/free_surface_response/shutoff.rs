//! Fixed-history startup/shutoff fidelity. Sampling and corner classes are
//! frozen independently of the native/reference resolution matrix.
use super::reference::{
    Field, HistoryAudit, MixedMoments, OriginalPoint, PRESSURE_MOMENTS, Reference,
};
use super::*;
use navier::free_surface::phase::TurnCoordinate;

const TICKS: usize = 2_048;

#[test]
fn pressure_enclosure_parameter_load_binding_keeps_original_cells_and_words() {
    let original_cells = std::array::from_fn(|cell| loads(cell * 2048, 65_536));
    super::reference::pressure_enclosure::bind_parameter_load_words(parameters(), original_cells)
        .expect("unchanged original load history");
    for (cell, start) in original_cells.into_iter().enumerate() {
        let end = loads((cell + 1) * 2048 - 1, 65_536);
        for mode in 0..3 {
            assert_eq!(
                start[mode].normal.map(f64::to_bits),
                end[mode].normal.map(f64::to_bits)
            );
            assert_eq!(
                start[mode].shear.map(|s| s.map(f64::to_bits)),
                end[mode].shear.map(|s| s.map(f64::to_bits))
            );
        }
    }
    let mut changed = original_cells;
    changed[16][0].normal = [0.005, 0.01]; // A forbidden ramp at shutoff.
    assert!(
        super::reference::pressure_enclosure::bind_parameter_load_words(parameters(), changed)
            .is_err()
    );
    let mut changed = original_cells;
    changed[0][0].normal[0] = f64::from_bits(0.01_f64.to_bits() + 1);
    assert!(
        super::reference::pressure_enclosure::bind_parameter_load_words(parameters(), changed)
            .is_err()
    );
}

#[test]
#[ignore = "one bounded finite contour enclosure; analytic solution-to-contour transfer remains conditional"]
fn shutoff_stored_pressure_finite_enclosure() {
    let stdout = std::io::stdout();
    let original_cells = std::array::from_fn(|cell| loads(cell * 2048, 65_536));
    let binding = super::reference::pressure_enclosure::bind_parameter_load_words(
        parameters(),
        original_cells,
    )
    .expect("parameter/load words and fixed observation binding");
    let completion = super::reference::pressure_enclosure::run(stdout.lock(), binding)
        .expect("finite enclosure refused or incomplete; no conditional comparison completed");
    assert_eq!(completion.candidates, 4);
    assert!(
        completion
            .analytic_contract
            .starts_with("ASSUMED_NOT_FORMALIZED:")
    );
    eprintln!(
        "stored_pressure finite_execution_completed=true counts={:?} continuum_transfer=AssumedNotFormalized",
        completion.counts
    );
}

#[test]
#[ignore = "one bounded continuous-time finite Galerkin audit; no degree ladder or unconditional continuum claim"]
fn shutoff_finite_galerkin_evolution_enclosure() {
    let original_cells = std::array::from_fn(|cell| loads(cell * 2048, 65_536));
    let binding = super::reference::pressure_enclosure::bind_parameter_load_words(
        parameters(),
        original_cells,
    )
    .expect("original parameter/load words and one-point history binding");
    let stdout = std::io::stdout();
    let completion =
        super::reference::pressure_enclosure::finite_evolution::run(stdout.lock(), binding)
            .expect("finite evolution refused or incomplete; no comparison completed");
    assert_eq!(completion.cases, 2);
    assert_eq!(completion.candidates, 4);
    eprintln!(
        "finite_galerkin_evolution execution_completed=true counts={:?} bytes={} continuum_transfer=AssumedNotFormalized higher_degree_ladder=HOLD",
        completion.counts, completion.bytes
    );
}

#[test]
#[ignore = "one separately admitted fixed n80 original-word finite certificate; degree ladder remains HOLD"]
fn shutoff_finite_galerkin_refinement_enclosure() {
    let original_cells = std::array::from_fn(|cell| loads(cell * 2048, 65_536));
    let binding = super::reference::pressure_enclosure::bind_parameter_load_words(
        parameters(),
        original_cells,
    )
    .expect("original parameter/load words and one-point history binding");
    let stdout = std::io::stdout();
    let completion =
        super::reference::pressure_enclosure::finite_refinement::run(stdout.lock(), binding)
            .expect("finite refinement refused or incomplete; no n80 certificate completed");
    assert_eq!(completion.degree, 80);
    assert_eq!(completion.steps, 512);
    eprintln!(
        "finite_galerkin_refinement execution_completed=true counts={:?} bytes={} continuum_transfer=AssumedNotFormalized stored_n80_trajectory=NotQualified higher_degree_ladder=HOLD",
        completion.counts, completion.bytes
    );
}
const ORIGINAL_CELLS: usize = 32;
const SIDE: usize = 8;
const DEPTHS: [f64; 4] = [0.0, 0.25, 0.5, 1.0];
const SPATIAL: usize = DEPTHS.len() * SIDE * SIDE;
const TEMPORAL: usize = 102;
const MAX_REFERENCE_ORDER: usize = 22;
const MAX_REFERENCE_STEPS: usize = 65_536;
const CASE_WORK: u64 = 100_000_000;
const AGGREGATE_WORK: u64 = 500_000_000;
const TARGETS: [f64; 10] = [
    0.005, 0.005, 0.005, 0.01, 0.01, 0.01, 0.01, 0.05, 0.05, 0.01,
];
const ZERO_ABSOLUTE: [f64; 10] = [
    1e-12, 1e-12, 1e-12, 1e-12, 1e-12, 1e-12, 1e-10, 1e-10, 1e-10, 1e-10,
];
// Only mode0 contributes height (ny=0); mode1 is unforced and mode2's shear
// is transverse. A tiny computed y-slope must keep its absolute null budget.
const NULL_CHANNELS: [bool; 10] = [
    false, false, true, false, false, false, false, false, false, false,
];
// Round-trip binary64 peaks from attempt01.log (SHA256 9103a72b...). These
// fix SI budgets for the follow-up; later peaks are reported, never substituted.
const INITIAL_PEAKS: [f64; 10] = [
    0.00414359505934015,
    0.002900516541538105,
    0.0,
    0.02189108018917677,
    0.0034246620984452834,
    0.006036783184663392,
    0.06169219048378782,
    0.00604789133532577,
    0.0015120929913482772,
    0.06383583965470133,
];
const INITIAL_SI_LIMITS: [f64; 10] = [
    2.071797529670075e-5,
    1.4502582707690525e-5,
    1e-12,
    0.00021891080189176773,
    3.4246620984452835e-5,
    6.036783184663392e-5,
    0.0006169219048378782,
    0.0003023945667662885,
    7.560464956741386e-5,
    0.0006383583965470133,
];
const FOLLOWUP_CASES: [(usize, usize); 5] = [
    (14, 2_048),
    (14, 4_096),
    (14, 8_192),
    (16, 8_192),
    (18, 8_192),
];
const FOLLOWUP_MODAL_ADVANCES: usize = 92_160;
const FOLLOWUP_MODAL_READOUTS: usize = 391_680;
const CHANNELS: [&str; 10] = [
    "height_m", "slope_x", "slope_y", "u_x_m_s", "u_y_m_s", "u_z_m_s", "p_Pa", "Txz_Pa", "Tyz_Pa",
    "Tzz_Pa",
];
const ACCOUNT_NAMES: [&str; 7] = [
    "cut_kinetic",
    "cut_potential",
    "endpoint_kinetic",
    "endpoint_potential",
    "normal_work",
    "longitudinal_work",
    "transverse_work",
];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Side {
    Left,
    Right,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Class {
    Export,
    InitialCorner,
    CutLeftCorner,
    CutRightCorner,
    StartupOffset,
    BeforeCutOffset,
    AfterCutOffset,
}

impl Class {
    const ALL: [Self; 7] = [
        Self::Export,
        Self::InitialCorner,
        Self::CutLeftCorner,
        Self::CutRightCorner,
        Self::StartupOffset,
        Self::BeforeCutOffset,
        Self::AfterCutOffset,
    ];

    fn corner(self) -> bool {
        matches!(
            self,
            Self::InitialCorner | Self::CutLeftCorner | Self::CutRightCorner
        )
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Origin {
    Export { cell: usize, twice_theta: usize },
    Startup { offset_ticks: usize },
    BeforeCut { offset_ticks: usize },
    AfterCut { offset_ticks: usize },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Query {
    ticks: usize,
    side: Side,
    class: Class,
    origin: Origin,
}

impl Query {
    fn locate(self, steps: usize) -> (usize, f64) {
        assert!(steps > 0 && steps <= MAX_REFERENCE_STEPS && self.ticks <= TICKS);
        let numerator = self.ticks * steps;
        let step = numerator / TICKS;
        let remainder = numerator % TICKS;
        if step == steps || remainder == 0 && self.side == Side::Left && step > 0 {
            (step - 1, 1.0)
        } else {
            (step, remainder as f64 / TICKS as f64)
        }
    }
}

fn queries() -> Vec<Query> {
    let mut result = Vec::with_capacity(TEMPORAL);
    for cell in 0..ORIGINAL_CELLS {
        for twice_theta in 0..=2 {
            let class = match (cell, twice_theta) {
                (0, 0) => Class::InitialCorner,
                (15, 2) => Class::CutLeftCorner,
                (16, 0) => Class::CutRightCorner,
                _ => Class::Export,
            };
            result.push(Query {
                ticks: cell * 64 + twice_theta * 32,
                side: if twice_theta == 0 {
                    Side::Right
                } else {
                    Side::Left
                },
                class,
                origin: Origin::Export { cell, twice_theta },
            });
        }
    }
    for offset_ticks in [2, 8] {
        result.push(Query {
            ticks: offset_ticks,
            side: Side::Left,
            class: Class::StartupOffset,
            origin: Origin::Startup { offset_ticks },
        });
        result.push(Query {
            ticks: TICKS / 2 - offset_ticks,
            side: Side::Left,
            class: Class::BeforeCutOffset,
            origin: Origin::BeforeCut { offset_ticks },
        });
        result.push(Query {
            ticks: TICKS / 2 + offset_ticks,
            side: Side::Left,
            class: Class::AfterCutOffset,
            origin: Origin::AfterCut { offset_ticks },
        });
    }
    assert_eq!(result.len(), TEMPORAL);
    result
}

fn locations(queries: &[Query], steps: usize) -> Vec<Vec<(usize, f64)>> {
    let mut result = vec![Vec::new(); steps];
    for (index, query) in queries.iter().enumerate() {
        let (step, theta) = query.locate(steps);
        result[step].push((index, theta));
    }
    result
}

fn spatial(index: usize) -> (f64, [usize; 2], [f64; 2], [TurnCoordinate; 2]) {
    let depth = DEPTHS[index / (SIDE * SIDE)];
    let x = index / SIDE % SIDE;
    let y = index % SIDE;
    (
        depth,
        [x, y],
        [x as f64 / 8.0, y as f64 / 8.0],
        [
            TurnCoordinate::from_word((x as u64) << 61),
            TurnCoordinate::from_word((y as u64) << 61),
        ],
    )
}

// The source cell, rather than a shared endpoint load(t), selects both load
// endpoints. Subdivision must not replace the jump by an affine ramp.
fn loads(step: usize, steps: usize) -> Loads {
    assert!(steps.is_multiple_of(ORIGINAL_CELLS) && step < steps);
    let mut result = [Traction::ZERO; MODES];
    if step * ORIGINAL_CELLS / steps < 16 {
        result[0].normal = [0.01, 0.02];
        result[0].shear[0] = [0.002, -0.001];
        result[2].shear = [[-0.002, 0.0], [0.001, 0.0]];
    }
    result
}

#[derive(Clone, Copy, Debug, Default)]
struct Account {
    values: [f64; 7],
    // Native alternate quadrature is not measured by this experiment.
    quadrature_difference: Option<[f64; 7]>,
}

struct Run {
    fields: Vec<Field>,
    account: Account,
}

impl Run {
    fn finish(self, seen: &[bool]) -> Result<Self, String> {
        if seen.iter().any(|seen| !seen)
            || self
                .fields
                .iter()
                .any(|field| field.components().iter().any(|value| !value.is_finite()))
            || self
                .account
                .values
                .iter()
                .chain(self.account.quadrature_difference.iter().flatten())
                .any(|value| !value.is_finite())
        {
            return Err("missing query or nonfinite numerical result".into());
        }
        Ok(self)
    }
}

struct NativeAttempt {
    result: Result<Run, String>,
    credits: u64,
}

fn native(order: usize, steps: usize, queries: &[Query]) -> NativeAttempt {
    let mut allowance = Budget::new(CASE_WORK);
    let result = (|| {
        let operator = Operator::new(
            parameters(),
            VerticalOrder::new(order, order).map_err(|e| e.to_string())?,
        )
        .map_err(|e| e.to_string())?;
        let mut state = operator.rest(0.0).map_err(|e| e.to_string())?;
        let mut run = Run {
            fields: vec![Field::default(); queries.len() * SPATIAL],
            account: Account::default(),
        };
        let mut seen = vec![false; queries.len()];
        for (step, scheduled) in locations(queries, steps).into_iter().enumerate() {
            let load = loads(step, steps);
            let cell = operator
                .traction_cell(state.time(), 1.0 / steps as f64, load, load)
                .map_err(|e| e.to_string())?;
            let receipt = state
                .prepare(&cell, Method::RadauIIA, Limits::default(), &mut allowance)
                .map_err(|e| e.to_string())?
                .commit();
            let diagnostics = receipt.diagnostics();
            for (j, value) in [
                diagnostics.cell_work.normal,
                diagnostics.cell_work.longitudinal,
                diagnostics.cell_work.transverse,
            ]
            .into_iter()
            .enumerate()
            {
                run.account.values[4 + j] += value;
            }
            if step + 1 == steps / 2 || step + 1 == steps {
                let offset = if step + 1 == steps { 2 } else { 0 };
                run.account.values[offset] = diagnostics.endpoint_energy.kinetic;
                run.account.values[offset + 1] = diagnostics.endpoint_energy.potential;
            }
            for (query, theta) in scheduled {
                assert!(!seen[query]);
                for index in 0..SPATIAL {
                    let (depth, _, _, point) = spatial(index);
                    let read = receipt
                        .bulk_readout(theta, point, depth)
                        .map_err(|e| e.to_string())?;
                    run.fields[query * SPATIAL + index] = Field {
                        height: read.spatial.height,
                        gradient: read.spatial.gradient,
                        velocity: read.spatial.velocity,
                        pressure: read.dynamic_pressure,
                        shear: read.spatial.tangential_viscous_stress,
                        normal: read.normal_traction,
                    };
                }
                seen[query] = true;
            }
        }
        run.finish(&seen)
    })();
    NativeAttempt {
        result,
        credits: CASE_WORK - allowance.remaining(),
    }
}

fn independent(order: usize, steps: usize, queries: &[Query]) -> Result<Run, String> {
    if !(2..=MAX_REFERENCE_ORDER).contains(&order)
        || steps > MAX_REFERENCE_STEPS
        || !steps.is_multiple_of(ORIGINAL_CELLS)
        || steps == 0
    {
        return Err("independent case exceeds the bounded degree/time domain".into());
    }
    let mut solvers: Vec<_> = (0..MODES)
        .map(|mode| Reference::new(parameters(), mode, order, 1.0 / steps as f64))
        .collect();
    if !solvers.iter().all(Reference::generator_finite) {
        return Err("nonfinite independent generator".into());
    }
    let mut run = Run {
        fields: vec![Field::default(); queries.len() * SPATIAL],
        account: Account {
            quadrature_difference: Some([0.0; 7]),
            ..Account::default()
        },
    };
    let mut seen = vec![false; queries.len()];
    for (step, scheduled) in locations(queries, steps).into_iter().enumerate() {
        let load = loads(step, steps);
        for mode in 0..MODES {
            solvers[mode].advance(load[mode], load[mode]);
            let work = solvers[mode].boundary_work(load[mode], load[mode], 3);
            let control = solvers[mode].boundary_work(load[mode], load[mode], 4);
            for j in 0..3 {
                run.account.values[4 + j] += work[j];
                run.account.quadrature_difference.as_mut().unwrap()[4 + j] +=
                    (control[j] - work[j]).abs();
            }
            if step + 1 == steps / 2 || step + 1 == steps {
                let offset = if step + 1 == steps { 2 } else { 0 };
                let energy = solvers[mode].energy(40);
                let control = solvers[mode].energy(32);
                for j in 0..2 {
                    run.account.values[offset + j] += energy[j];
                    run.account.quadrature_difference.as_mut().unwrap()[offset + j] +=
                        (control[j] - energy[j]).abs();
                }
            }
        }
        for (query, theta) in scheduled {
            assert!(!seen[query]);
            for index in 0..SPATIAL {
                let (depth, _, turns, _) = spatial(index);
                let mut field = Field::default();
                for solver in &solvers {
                    field.accumulate(solver.readout(theta, turns, depth));
                }
                run.fields[query * SPATIAL + index] = field;
            }
            seen[query] = true;
        }
    }
    run.finish(&seen)
}

fn peaks(reference: &Run, queries: &[Query]) -> [f64; 10] {
    let mut peak = [0.0_f64; 10];
    for (index, field) in reference.fields.iter().enumerate() {
        if !queries[index / SPATIAL].class.corner() {
            for (j, value) in field.components().into_iter().enumerate() {
                peak[j] = peak[j].max(value.abs());
            }
        }
    }
    for j in 0..10 {
        assert!(
            NULL_CHANNELS[j] || peak[j] > 0.0,
            "missing nonzero reference channel {}",
            CHANNELS[j]
        );
    }
    peak
}

#[derive(Debug)]
struct Errors {
    maximum: [f64; 10],
    rms: [f64; 10],
    worst: [usize; 10],
    samples: usize,
}

fn compare(
    actual: &Run,
    reference: &Run,
    queries: &[Query],
    include: impl Fn(Class) -> bool,
) -> Errors {
    assert_eq!(actual.fields.len(), reference.fields.len());
    let mut errors = Errors {
        maximum: [0.0; 10],
        rms: [0.0; 10],
        worst: [usize::MAX; 10],
        samples: 0,
    };
    for (index, (a, b)) in actual.fields.iter().zip(&reference.fields).enumerate() {
        if !include(queries[index / SPATIAL].class) {
            continue;
        }
        errors.samples += 1;
        let a = a.components();
        let b = b.components();
        for j in 0..10 {
            let error = (a[j] - b[j]).abs();
            assert!(error.is_finite());
            if error > errors.maximum[j] || errors.worst[j] == usize::MAX {
                errors.maximum[j] = error;
                errors.worst[j] = index;
            }
            errors.rms[j] += error * error;
        }
    }
    assert!(errors.samples > 0);
    for value in &mut errors.rms {
        *value = (*value / errors.samples as f64).sqrt();
    }
    errors
}

fn limits(peak: [f64; 10], fraction: f64) -> [f64; 10] {
    std::array::from_fn(|j| {
        fraction
            * if NULL_CHANNELS[j] {
                ZERO_ABSOLUTE[j]
            } else {
                assert!(peak[j] > 0.0);
                TARGETS[j] * peak[j]
            }
    })
}

fn passes(errors: &Errors, peak: [f64; 10], fraction: f64, channels: usize) -> bool {
    let limits = limits(peak, fraction);
    (0..channels).all(|j| errors.maximum[j] <= limits[j])
}

fn report(
    label: &str,
    actual: &Run,
    reference: &Run,
    queries: &[Query],
    peak: [f64; 10],
    fraction: f64,
    steps: usize,
) -> bool {
    let regular = compare(actual, reference, queries, |class| !class.corner());
    let corners = compare(actual, reference, queries, Class::corner);
    let regular_ok = passes(&regular, peak, fraction, 10);
    let corners_ok = passes(&corners, peak, fraction, 6);
    eprintln!(
        "{label} noncorner_pass={regular_ok} continuous_corner_pass={corners_ok} normalization_peak={peak:?} limits={:?}",
        limits(peak, fraction)
    );
    for (class_name, include) in std::iter::once(("AllNoncorner".to_string(), None)).chain(
        Class::ALL
            .into_iter()
            .map(|class| (format!("{class:?}"), Some(class))),
    ) {
        let errors = compare(actual, reference, queries, |class| {
            include.map_or_else(|| !class.corner(), |wanted| wanted == class)
        });
        eprintln!(
            "{label} class={class_name} sample_count={} maximum={:?} sample_rms={:?}",
            errors.samples, errors.maximum, errors.rms
        );
        for j in 0..10 {
            let index = errors.worst[j];
            let query = queries[index / SPATIAL];
            let (depth, grid, _, _) = spatial(index % SPATIAL);
            let (cell, theta) = query.locate(steps);
            let scaled = if NULL_CHANNELS[j] {
                errors.maximum[j]
            } else {
                errors.maximum[j] / peak[j]
            };
            let normalization = if NULL_CHANNELS[j] {
                "known_null_absolute"
            } else {
                "fixed_reference_peak"
            };
            eprintln!(
                "{label} class={class_name} channel={} normalization={normalization} scaled_max={scaled:.17e} worst_origin={:?} side={:?} time={:.17e} actual_cell={cell} theta={theta:.17e} r={depth} phase_grid={grid:?}",
                CHANNELS[j],
                query.origin,
                query.side,
                query.ticks as f64 / TICKS as f64
            );
        }
    }
    for j in 0..7 {
        eprintln!(
            "{label} account={} unit=J_m2 actual={:.17e} reference={:.17e} absolute_difference={:.17e} actual_quadrature_difference={:?} reference_quadrature_difference={:?}",
            ACCOUNT_NAMES[j],
            actual.account.values[j],
            reference.account.values[j],
            (actual.account.values[j] - reference.account.values[j]).abs(),
            actual.account.quadrature_difference.map(|values| values[j]),
            reference
                .account
                .quadrature_difference
                .map(|values| values[j])
        );
    }
    regular_ok && corners_ok
}

#[derive(Debug, PartialEq, Eq)]
enum Qualification {
    ReferenceUnresolved,
    NoProfile,
    Qualified { order: usize, steps: usize },
}

fn qualify(reference_resolved: bool, candidates: &[(usize, usize, bool)]) -> Qualification {
    if !reference_resolved {
        return Qualification::ReferenceUnresolved;
    }
    candidates
        .iter()
        .find(|(_, _, passed)| *passed)
        .map_or(Qualification::NoProfile, |&(order, steps, _)| {
            Qualification::Qualified { order, steps }
        })
}

#[test]
fn shutoff_queries_keep_source_identity_sides_and_near_event_samples() {
    let queries = queries();
    assert_eq!(queries.len(), 102);
    assert_eq!(
        queries.iter().filter(|query| query.class.corner()).count(),
        3
    );
    assert_eq!(
        queries
            .iter()
            .filter(|query| query.class == Class::Export)
            .count(),
        93
    );
    for class in [
        Class::StartupOffset,
        Class::BeforeCutOffset,
        Class::AfterCutOffset,
    ] {
        assert_eq!(
            queries.iter().filter(|query| query.class == class).count(),
            2
        );
    }
    for steps in [
        32, 64, 128, 1_024, 2_048, 4_096, 8_192, 16_384, 32_768, 65_536,
    ] {
        assert_eq!(
            locations(&queries, steps)
                .iter()
                .map(Vec::len)
                .sum::<usize>(),
            102
        );
        let left = queries
            .iter()
            .find(|query| query.class == Class::CutLeftCorner)
            .unwrap()
            .locate(steps);
        let right = queries
            .iter()
            .find(|query| query.class == Class::CutRightCorner)
            .unwrap()
            .locate(steps);
        assert_eq!(left, (steps / 2 - 1, 1.0));
        assert_eq!(right, (steps / 2, 0.0));
        assert_ne!(loads(left.0, steps), [Traction::ZERO; MODES]);
        assert_eq!(loads(right.0, steps), [Traction::ZERO; MODES]);
        for query in &queries {
            let (cell, theta) = query.locate(steps);
            close(
                (cell as f64 + theta) / steps as f64,
                query.ticks as f64 / TICKS as f64,
                1e-15,
            );
        }
    }
    for cell in 0..32 {
        for twice_theta in 0..=2 {
            assert_eq!(
                queries
                    .iter()
                    .filter(|query| query.origin == Origin::Export { cell, twice_theta })
                    .count(),
                1
            );
        }
    }
}

#[test]
fn shutoff_subdivision_and_qualification_do_not_ramp_or_hide_failures() {
    assert_eq!(WAVES[0][1], 0);
    let active = loads(0, 32);
    assert_eq!(active[1], Traction::ZERO);
    assert_eq!(active[2].normal, [0.0; 2]);
    for p in 0..2 {
        assert_eq!(
            f64::from(WAVES[2][0]) * active[2].shear[0][p]
                + f64::from(WAVES[2][1]) * active[2].shear[1][p],
            0.0
        );
    }
    for steps in [
        32, 64, 128, 1_024, 2_048, 4_096, 8_192, 16_384, 32_768, 65_536,
    ] {
        for cell in 0..32 {
            for subcell in 0..steps / 32 {
                assert_eq!(loads(cell * (steps / 32) + subcell, steps), loads(cell, 32));
            }
        }
    }
    assert_eq!(
        qualify(false, &[(8, 128, true)]),
        Qualification::ReferenceUnresolved
    );
    assert_eq!(qualify(true, &[(8, 128, false)]), Qualification::NoProfile);
    assert_eq!(
        qualify(true, &[(6, 32, false), (8, 128, true)]),
        Qualification::Qualified {
            order: 8,
            steps: 128
        }
    );
    let zero = Errors {
        maximum: [0.0; 10],
        rms: [0.0; 10],
        worst: [0; 10],
        samples: 1,
    };
    let mut noisy_peak = [1.0; 10];
    noisy_peak[2] = f64::MIN_POSITIVE;
    assert_eq!(limits(noisy_peak, 1.0)[2], ZERO_ABSOLUTE[2]);
    assert!(passes(&zero, noisy_peak, 0.1, 10));
    let mut leak = zero;
    leak.maximum[2] = 2.0 * ZERO_ABSOLUTE[2];
    assert!(!passes(&leak, noisy_peak, 1.0, 10));
}

#[test]
fn shutoff_independent_work_and_energy_match_one_same_order_cell() {
    let op = operator(4);
    let mut state = op.rest(0.0).unwrap();
    let load = loads(0, 32);
    let cell = op.traction_cell(0.0, 1.0 / 32.0, load, load).unwrap();
    let receipt = state
        .prepare(&cell, Method::RadauIIA, Limits::default(), &mut budget())
        .unwrap()
        .commit();
    let mut energy = [0.0; 2];
    let mut work = [0.0; 3];
    for (mode, &mode_load) in load.iter().enumerate() {
        let mut reference = Reference::new(parameters(), mode, 4, 1.0 / 32.0);
        reference.advance(mode_load, mode_load);
        if mode > 0 {
            assert_eq!(reference.height(), [0.0; 2]);
        }
        assert_eq!(reference.readout(0.5, [0.125, 0.375], 0.5).gradient[1], 0.0);
        for (sum, value) in energy.iter_mut().zip(reference.energy(40)) {
            *sum += value;
        }
        for (sum, value) in work
            .iter_mut()
            .zip(reference.boundary_work(mode_load, mode_load, 3))
        {
            *sum += value;
        }
    }
    close(
        energy[0],
        receipt.diagnostics().endpoint_energy.kinetic,
        2e-13,
    );
    close(
        energy[1],
        receipt.diagnostics().endpoint_energy.potential,
        2e-13,
    );
    for (reference, native) in work.into_iter().zip([
        receipt.diagnostics().cell_work.normal,
        receipt.diagnostics().cell_work.longitudinal,
        receipt.diagnostics().cell_work.transverse,
    ]) {
        close(reference, native, 2e-13);
    }
    assert!(work.iter().all(|value| *value > 0.0));
    assert_eq!(
        receipt
            .bulk_readout(0.5, [TurnCoordinate::from_word(1 << 61); 2], 0.5)
            .unwrap()
            .spatial
            .gradient[1],
        0.0
    );
}

#[test]
#[ignore = "explicit bounded release pilot; includes all native/reference cases and failed criteria"]
fn shutoff_bounded_joint_fidelity_pilot() {
    let queries = queries();
    eprintln!(
        "shutoff pilot frozen: queries={} spatial={} field_queries_per_case={} native_work_per_case={} aggregate_work={} relative_targets={TARGETS:?} zero_absolute={ZERO_ABSOLUTE:?} analytic_null_channels={NULL_CHANNELS:?}; exact stress corners diagnostic; sample RMS is unweighted, not a spacetime norm; accounts J/m² normalized area",
        queries.len(),
        SPATIAL,
        queries.len() * SPATIAL,
        CASE_WORK,
        AGGREGATE_WORK
    );
    let reference12 = independent(12, 1_024, &queries).expect("degree12/1024 reference failed");
    let reference14 = independent(14, 1_024, &queries).expect("degree14/1024 reference failed");
    let baseline = independent(14, 2_048, &queries).expect("degree14/2048 reference failed");
    let peak = peaks(&baseline, &queries);
    let degree_ok = report(
        "reference_degree12_14",
        &reference12,
        &reference14,
        &queries,
        peak,
        0.1,
        1_024,
    );
    let time_ok = report(
        "reference_dt1_1024_1_2048",
        &reference14,
        &baseline,
        &queries,
        peak,
        0.1,
        1_024,
    );
    let mut total = 0;
    let mut candidates = Vec::new();
    for (order, steps) in [(4, 32), (6, 32), (8, 32), (8, 64), (8, 128)] {
        let attempt = native(order, steps, &queries);
        total += attempt.credits;
        assert!(total <= AGGREGATE_WORK);
        let label = format!("native_order{order}_steps{steps}");
        let passed = match attempt.result {
            Ok(run) => report(&label, &run, &baseline, &queries, peak, 1.0, steps),
            Err(error) => {
                eprintln!("{label} FAILED {error}");
                false
            }
        };
        eprintln!(
            "{label} conditional_pass={passed} credits={} aggregate_credits={total}",
            attempt.credits
        );
        candidates.push((order, steps, passed));
    }
    eprintln!(
        "shutoff pilot OUTCOME={:?} independent_degree_pass={degree_ok} independent_time_pass={time_ok} aggregate_credits={total}",
        qualify(degree_ok && time_ok, &candidates)
    );
}

#[derive(Debug, Default)]
struct FollowupWork {
    seen: [bool; 5],
    modal_advances: usize,
    modal_readouts: usize,
    maximum_stage_dimension: usize,
}

impl FollowupWork {
    fn charge(&mut self, order: usize, steps: usize, queries: usize) {
        let case = FOLLOWUP_CASES
            .iter()
            .position(|&candidate| candidate == (order, steps))
            .expect("case is outside the approved follow-up matrix");
        assert!(!self.seen[case], "follow-up case must not run twice");
        assert_eq!(queries, TEMPORAL);
        let advances = steps * MODES;
        let readouts = queries * SPATIAL * MODES;
        let dimension = 2 * (2 * order + 1);
        assert!(self.modal_advances + advances <= FOLLOWUP_MODAL_ADVANCES);
        assert!(self.modal_readouts + readouts <= FOLLOWUP_MODAL_READOUTS);
        assert!(dimension <= 74);
        self.seen[case] = true;
        self.modal_advances += advances;
        self.modal_readouts += readouts;
        self.maximum_stage_dimension = self.maximum_stage_dimension.max(dimension);
    }

    fn run(&mut self, order: usize, steps: usize, queries: &[Query]) -> Run {
        self.charge(order, steps, queries.len());
        eprintln!("followup_case_start degree={order} steps={steps} resources={self:?}");
        let started = std::time::Instant::now();
        let run = independent(order, steps, queries)
            .unwrap_or_else(|error| panic!("follow-up degree{order}/steps{steps} failed: {error}"));
        eprintln!(
            "followup_case degree={order} steps={steps} observed_noncorner_peaks={:?} elapsed_s={:.6} resources={self:?}",
            peaks(&run, queries),
            started.elapsed().as_secs_f64()
        );
        run
    }
}

#[test]
fn shutoff_followup_limits_and_resource_forecast_are_fixed() {
    assert_eq!(
        limits(INITIAL_PEAKS, 1.0).map(f64::to_bits),
        INITIAL_SI_LIMITS.map(f64::to_bits)
    );
    let mut work = FollowupWork::default();
    for (order, steps) in FOLLOWUP_CASES {
        work.charge(order, steps, TEMPORAL);
    }
    assert_eq!(work.modal_advances, 92_160);
    assert_eq!(work.modal_readouts, 391_680);
    assert_eq!(work.maximum_stage_dimension, 74);
    assert!(work.seen.into_iter().all(|seen| seen));
}

#[test]
#[ignore = "explicit bounded reference ladder; vertical pair runs only after the final degree14 time control passes"]
fn shutoff_bounded_reference_resolution_ladder() {
    let queries = queries();
    let mut work = FollowupWork::default();
    assert_eq!(
        limits(INITIAL_PEAKS, 1.0).map(f64::to_bits),
        INITIAL_SI_LIMITS.map(f64::to_bits)
    );
    eprintln!(
        "shutoff followup frozen: temporal_queries={} spatial_queries={} initial_peaks={INITIAL_PEAKS:?} native_SI_limits={INITIAL_SI_LIMITS:?} reference_SI_limits={:?} maximum_modal_advances={FOLLOWUP_MODAL_ADVANCES} maximum_modal_readouts={FOLLOWUP_MODAL_READOUTS}; no native profiles; exact stress corners remain diagnostic",
        queries.len(),
        SPATIAL,
        limits(INITIAL_PEAKS, 0.1)
    );
    let coarse = work.run(14, 2_048, &queries);
    let middle = work.run(14, 4_096, &queries);
    let coarse_time_ok = report(
        "followup_degree14_dt1_2048_1_4096",
        &coarse,
        &middle,
        &queries,
        INITIAL_PEAKS,
        0.1,
        2_048,
    );
    drop(coarse);
    let fine = work.run(14, 8_192, &queries);
    let final_time_ok = report(
        "followup_degree14_dt1_4096_1_8192",
        &middle,
        &fine,
        &queries,
        INITIAL_PEAKS,
        0.1,
        4_096,
    );
    drop(middle);
    if !final_time_ok {
        eprintln!(
            "shutoff followup OUTCOME=TimeUnresolved coarse_time_pass={coarse_time_ok} final_time_pass={final_time_ok} vertical_cases_run=0 native_profiles_run=0 resources={work:?}"
        );
        return;
    }
    let degree16 = work.run(16, 8_192, &queries);
    let coarse_degree_ok = report(
        "followup_steps8192_degree14_16",
        &fine,
        &degree16,
        &queries,
        INITIAL_PEAKS,
        0.1,
        8_192,
    );
    drop(fine);
    let degree18 = work.run(18, 8_192, &queries);
    let final_degree_ok = report(
        "followup_steps8192_degree16_18",
        &degree16,
        &degree18,
        &queries,
        INITIAL_PEAKS,
        0.1,
        8_192,
    );
    eprintln!(
        "shutoff followup OUTCOME={} coarse_time_pass={coarse_time_ok} final_time_pass={final_time_ok} coarse_degree_pass={coarse_degree_ok} final_degree_pass={final_degree_ok} higher_degree_time_rechecked=false native_profiles_run=0 resources={work:?}",
        if final_degree_ok {
            "RequestedSensitivitiesPassed"
        } else {
            "VerticalUnresolved"
        }
    );
}

#[test]
#[ignore = "bounded degree14 4096/8192 diagnostic after the time ladder fails; no field grids or native runs"]
fn shutoff_frozen_reference_consistency_diagnostic() {
    let events: Vec<_> = queries()
        .into_iter()
        .filter(|query| {
            matches!(
                query.origin,
                Origin::Startup { offset_ticks: 2 } | Origin::AfterCut { offset_ticks: 2 }
            )
        })
        .collect();
    assert_eq!(events.len(), 2);
    let steps = [4_096, 8_192];
    let advances = steps.iter().sum::<usize>() * MODES;
    let readouts = steps.len() * events.len() * MODES;
    assert_eq!(advances, 36_864);
    assert_eq!(readouts, 12);
    assert!(43_008 + advances <= FOLLOWUP_MODAL_ADVANCES);
    assert!(235_008 + readouts <= FOLLOWUP_MODAL_READOUTS);
    eprintln!(
        "shutoff diagnostic frozen: degree=14 steps={steps:?} events={events:?} r=1 turns=[0.125,0] modal_advances={advances} modal_point_readouts={readouts} stage_dimension=58 full_field_arrays=0; no new qualification or native profiles"
    );
    eprintln!(
        "diagnostic_defect_scales: stage_consistency sectors=[poloidal_m_s,transverse_m2_s,height_m]; mass_form sectors=[poloidal_Pa,transverse_Pa_per_m,kinematic_m_s]; term_scale=sum_absolute_weak_quadrature_or_stage_equation_terms; indices=[stage,phase,row]; not a condition estimate"
    );
    for steps in steps {
        let started = std::time::Instant::now();
        let mut solvers: Vec<_> = (0..MODES)
            .map(|mode| Reference::new(parameters(), mode, 14, 1.0 / steps as f64))
            .collect();
        assert!(solvers.iter().all(Reference::generator_finite));
        let mut seen = [false; 2];
        for (step, scheduled) in locations(&events, steps).into_iter().enumerate() {
            let load = loads(step, steps);
            for mode in 0..MODES {
                solvers[mode].advance(load[mode], load[mode]);
            }
            for (event, theta) in scheduled {
                assert!(!seen[event]);
                let mut physical = [0.0; 6];
                for mode in 0..MODES {
                    let d = solvers[mode].diagnostic(load[mode], load[mode], theta, [0.125, 0.0]);
                    let values = [
                        d.viscous_pressure,
                        d.inertial_pressure,
                        d.normal_viscous,
                        d.restoration,
                        d.applied_normal,
                        d.top_load_defect,
                    ];
                    assert!(values.iter().all(|value| value.is_finite()));
                    for j in 0..physical.len() {
                        physical[j] += values[j];
                    }
                    eprintln!(
                        "diagnostic steps={steps} event={:?} actual_cell={step} theta={theta} mode={mode} viscous_p_Pa={:.17e} inertial_p_Pa={:.17e} highest_poloidal_m_s={:?} stage_consistency={:?} mass_form={:?}",
                        events[event].origin,
                        d.viscous_pressure,
                        d.inertial_pressure,
                        d.highest_poloidal,
                        d.stage_consistency,
                        d.mass_form
                    );
                }
                eprintln!(
                    "diagnostic_physical steps={steps} event={:?} side={:?} time={:.17e} actual_cell={step} theta={theta} r=1 phase_grid=[1,0] signed_values_Pa[viscous_p,inertial_p,normal_viscous,restoration,applied_normal,top_load_defect]={physical:?}",
                    events[event].origin,
                    events[event].side,
                    events[event].ticks as f64 / TICKS as f64
                );
                seen[event] = true;
            }
        }
        assert!(seen.into_iter().all(|seen| seen));
        eprintln!(
            "diagnostic_case_complete degree=14 steps={steps} elapsed_s={:.6}",
            started.elapsed().as_secs_f64()
        );
    }
    eprintln!(
        "shutoff diagnostic OUTCOME=Recorded no_profile_qualification=true modal_advances={advances} modal_point_readouts={readouts}"
    );
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct ResolutionCase {
    degree: usize,
    steps: usize,
}

const fn resolution_case(degree: usize, steps: usize) -> ResolutionCase {
    ResolutionCase { degree, steps }
}

// The union has ten tuples, but the degree16 branch chooses only one adjacent
// time pair. The executed branch may contain at most nine unique runs.
const RESOLUTION_CASES: [ResolutionCase; 10] = [
    resolution_case(18, 16_384),
    resolution_case(18, 32_768),
    resolution_case(18, 65_536),
    resolution_case(16, 16_384),
    resolution_case(16, 32_768),
    resolution_case(16, 65_536),
    resolution_case(20, 32_768),
    resolution_case(20, 65_536),
    resolution_case(22, 32_768),
    resolution_case(22, 65_536),
];
const RESOLUTION_RUNS: usize = 9;
const RESOLUTION_ADVANCES: usize = 1_228_800;
const RESOLUTION_READOUTS: usize = 705_024;

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct ResolutionResources {
    seen: [bool; RESOLUTION_CASES.len()],
    runs: usize,
    modal_advances: usize,
    modal_readouts: usize,
    maximum_stage_dimension: usize,
    retained_arrays: usize,
    maximum_retained_arrays: usize,
}

#[derive(Debug, Default)]
struct ResolutionLedger {
    resources: std::cell::Cell<ResolutionResources>,
}

#[derive(Debug, PartialEq, Eq)]
enum ResolutionLimit {
    Case,
    Duplicate,
    Queries,
    Resources,
    RetainedArrays,
}

struct RetainedFields<'a>(&'a ResolutionLedger);

impl Drop for RetainedFields<'_> {
    fn drop(&mut self) {
        let mut resources = self.0.resources.get();
        assert!(resources.retained_arrays > 0);
        resources.retained_arrays -= 1;
        self.0.resources.set(resources);
    }
}

struct MeasuredReference<'a> {
    case: ResolutionCase,
    data: Run,
    _retained: RetainedFields<'a>,
}

impl ResolutionLedger {
    // Reserve before allocating or solving. Failed admission changes nothing;
    // a numerical failure keeps its charged work but releases its array lease.
    fn reserve(
        &self,
        case: ResolutionCase,
        queries: usize,
    ) -> Result<RetainedFields<'_>, ResolutionLimit> {
        let index = RESOLUTION_CASES
            .iter()
            .position(|&allowed| allowed == case)
            .ok_or(ResolutionLimit::Case)?;
        let mut next = self.resources.get();
        if next.seen[index] {
            return Err(ResolutionLimit::Duplicate);
        }
        if queries != TEMPORAL {
            return Err(ResolutionLimit::Queries);
        }
        if next.retained_arrays == 3 {
            return Err(ResolutionLimit::RetainedArrays);
        }
        next.runs += 1;
        next.modal_advances += case.steps * MODES;
        next.modal_readouts += queries * SPATIAL * MODES;
        next.maximum_stage_dimension = next.maximum_stage_dimension.max(2 * (2 * case.degree + 1));
        if next.runs > RESOLUTION_RUNS
            || next.modal_advances > RESOLUTION_ADVANCES
            || next.modal_readouts > RESOLUTION_READOUTS
            || next.maximum_stage_dimension > 90
        {
            return Err(ResolutionLimit::Resources);
        }
        next.seen[index] = true;
        next.retained_arrays += 1;
        next.maximum_retained_arrays = next.maximum_retained_arrays.max(next.retained_arrays);
        self.resources.set(next);
        Ok(RetainedFields(self))
    }

    fn run(&self, case: ResolutionCase, queries: &[Query]) -> MeasuredReference<'_> {
        let retained = self
            .reserve(case, queries.len())
            .unwrap_or_else(|error| panic!("reference admission {case:?}: {error:?}"));
        eprintln!(
            "controlled_radau_case_start case={case:?} resources={:?}",
            self.resources.get()
        );
        let started = std::time::Instant::now();
        let data = independent(case.degree, case.steps, queries)
            .unwrap_or_else(|error| panic!("controlled Radau {case:?}: {error}"));
        eprintln!(
            "controlled_radau_case_complete case={case:?} observed_noncorner_peaks={:?} elapsed_s={:.6} resources={:?}",
            peaks(&data, queries),
            started.elapsed().as_secs_f64(),
            self.resources.get()
        );
        MeasuredReference {
            case,
            data,
            _retained: retained,
        }
    }
}

/// Admission means only that the fixed empirical time comparison passed. It
/// carries no continuum or conditioning authority and cannot qualify a native
/// profile. Keeping it beside the fine run prevents unchecked spatial pairs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct AcceptedTimeControl {
    coarse: ResolutionCase,
    fine: ResolutionCase,
}

#[derive(Debug, PartialEq, Eq)]
enum ResolutionControlError {
    TimePair,
    TimeUnresolved,
    SpatialPair,
}

impl AcceptedTimeControl {
    fn new(
        coarse: ResolutionCase,
        fine: ResolutionCase,
        passed: bool,
    ) -> Result<Self, ResolutionControlError> {
        if !RESOLUTION_CASES.contains(&coarse)
            || !RESOLUTION_CASES.contains(&fine)
            || coarse.degree != fine.degree
            || 2 * coarse.steps != fine.steps
        {
            return Err(ResolutionControlError::TimePair);
        }
        if !passed {
            return Err(ResolutionControlError::TimeUnresolved);
        }
        Ok(Self { coarse, fine })
    }

    fn spatial_with(self, upper: Self) -> Result<(), ResolutionControlError> {
        if self.fine.degree + 2 != upper.fine.degree || self.fine.steps != upper.fine.steps {
            return Err(ResolutionControlError::SpatialPair);
        }
        Ok(())
    }
}

struct TimeControlledReference<'a> {
    fine: MeasuredReference<'a>,
    control: AcceptedTimeControl,
}

enum TimeComparison<'a> {
    Accepted(TimeControlledReference<'a>),
    Unresolved(MeasuredReference<'a>),
}

fn time_control<'a>(
    coarse: MeasuredReference<'a>,
    fine: MeasuredReference<'a>,
    queries: &[Query],
) -> TimeComparison<'a> {
    let passed = report(
        &format!(
            "controlled_time_degree{}_steps{}_{}",
            coarse.case.degree, coarse.case.steps, fine.case.steps
        ),
        &coarse.data,
        &fine.data,
        queries,
        INITIAL_PEAKS,
        0.1,
        coarse.case.steps,
    );
    match AcceptedTimeControl::new(coarse.case, fine.case, passed) {
        Ok(control) => TimeComparison::Accepted(TimeControlledReference { fine, control }),
        Err(ResolutionControlError::TimeUnresolved) => TimeComparison::Unresolved(fine),
        Err(error) => panic!("invalid reference time comparison: {error:?}"),
    }
}

fn spatial_control(
    lower: &TimeControlledReference<'_>,
    upper: &TimeControlledReference<'_>,
    queries: &[Query],
) -> bool {
    assert_eq!(lower.control.fine, lower.fine.case);
    assert_eq!(upper.control.fine, upper.fine.case);
    lower.control.spatial_with(upper.control).unwrap();
    eprintln!(
        "controlled_spatial_admission lower_time={:?} upper_time={:?}",
        lower.control, upper.control
    );
    report(
        &format!(
            "controlled_space_degrees{}_{}_steps{}",
            lower.fine.case.degree, upper.fine.case.degree, lower.fine.case.steps
        ),
        &lower.fine.data,
        &upper.fine.data,
        queries,
        INITIAL_PEAKS,
        0.1,
        lower.fine.case.steps,
    )
}

#[derive(Debug, PartialEq, Eq)]
enum ResolutionOutcome {
    TimeUnresolved {
        degree: usize,
        coarse_steps: usize,
        fine_steps: usize,
    },
    VerticalUnresolved {
        lower_degree: usize,
        upper_degree: usize,
        steps: usize,
    },
    ReferenceControlsPassed {
        lower_degree: usize,
        upper_degree: usize,
        steps: usize,
    },
}

impl ResolutionOutcome {
    fn time_unresolved(fine: ResolutionCase) -> Self {
        Self::TimeUnresolved {
            degree: fine.degree,
            coarse_steps: fine.steps / 2,
            fine_steps: fine.steps,
        }
    }

    fn ready(upper: ResolutionCase) -> Self {
        Self::ReferenceControlsPassed {
            lower_degree: upper.degree - 2,
            upper_degree: upper.degree,
            steps: upper.steps,
        }
    }
}

fn controlled_radau_ladder(ledger: &ResolutionLedger, queries: &[Query]) -> ResolutionOutcome {
    let first = ledger.run(resolution_case(18, 16_384), queries);
    let second = ledger.run(resolution_case(18, 32_768), queries);
    let degree18 = match time_control(first, second, queries) {
        TimeComparison::Accepted(accepted) => accepted,
        TimeComparison::Unresolved(middle) => {
            let fine = ledger.run(resolution_case(18, 65_536), queries);
            match time_control(middle, fine, queries) {
                TimeComparison::Accepted(accepted) => accepted,
                TimeComparison::Unresolved(failed) => {
                    return ResolutionOutcome::time_unresolved(failed.case);
                }
            }
        }
    };
    let fine_steps = degree18.fine.case.steps;
    let lower_coarse = ledger.run(resolution_case(16, fine_steps / 2), queries);
    let lower_fine = ledger.run(resolution_case(16, fine_steps), queries);
    let degree16 = match time_control(lower_coarse, lower_fine, queries) {
        TimeComparison::Accepted(accepted) => accepted,
        TimeComparison::Unresolved(failed) => {
            return ResolutionOutcome::time_unresolved(failed.case);
        }
    };
    if spatial_control(&degree16, &degree18, queries) {
        return ResolutionOutcome::ready(degree18.fine.case);
    }
    drop(degree16);

    let upper_coarse = ledger.run(resolution_case(20, 32_768), queries);
    let upper_fine = ledger.run(resolution_case(20, 65_536), queries);
    let degree20 = match time_control(upper_coarse, upper_fine, queries) {
        TimeComparison::Accepted(accepted) => accepted,
        TimeComparison::Unresolved(failed) => {
            return ResolutionOutcome::time_unresolved(failed.case);
        }
    };
    // If degree18 stopped at32768, its new fine time must be checked directly;
    // it inherits no temporal authority from degree20's accepted comparison.
    let degree18 = if fine_steps == 32_768 {
        let finer = ledger.run(resolution_case(18, 65_536), queries);
        match time_control(degree18.fine, finer, queries) {
            TimeComparison::Accepted(accepted) => accepted,
            TimeComparison::Unresolved(failed) => {
                return ResolutionOutcome::time_unresolved(failed.case);
            }
        }
    } else {
        degree18
    };
    if spatial_control(&degree18, &degree20, queries) {
        return ResolutionOutcome::ready(degree20.fine.case);
    }
    drop(degree18);

    let upper_coarse = ledger.run(resolution_case(22, 32_768), queries);
    let upper_fine = ledger.run(resolution_case(22, 65_536), queries);
    let degree22 = match time_control(upper_coarse, upper_fine, queries) {
        TimeComparison::Accepted(accepted) => accepted,
        TimeComparison::Unresolved(failed) => {
            return ResolutionOutcome::time_unresolved(failed.case);
        }
    };
    if spatial_control(&degree20, &degree22, queries) {
        ResolutionOutcome::ready(degree22.fine.case)
    } else {
        ResolutionOutcome::VerticalUnresolved {
            lower_degree: 20,
            upper_degree: 22,
            steps: 65_536,
        }
    }
}

#[test]
#[ignore = "bounded reference-only Radau ladder; each spatial degree needs its own accepted time pair"]
fn shutoff_controlled_high_degree_radau_ladder() {
    assert_eq!(
        limits(INITIAL_PEAKS, 1.0).map(f64::to_bits),
        INITIAL_SI_LIMITS.map(f64::to_bits)
    );
    let queries = queries();
    let ledger = ResolutionLedger::default();
    eprintln!(
        "controlled_radau frozen: allowed_union={RESOLUTION_CASES:?} maximum_unique_runs={RESOLUTION_RUNS} maximum_modal_advances={RESOLUTION_ADVANCES} maximum_modal_readouts={RESOLUTION_READOUTS} maximum_stage_dimension=90 maximum_retained_arrays=3 temporal_queries={} spatial_queries={SPATIAL} initial_peaks={INITIAL_PEAKS:?} native_SI_limits={INITIAL_SI_LIMITS:?} reference_SI_limits={:?}; original cell-side history; no native profile or continuum qualification",
        queries.len(),
        limits(INITIAL_PEAKS, 0.1)
    );
    let started = std::time::Instant::now();
    let outcome = controlled_radau_ladder(&ledger, &queries);
    let resources = ledger.resources.get();
    assert_eq!(resources.retained_arrays, 0);
    eprintln!(
        "controlled_radau OUTCOME={outcome:?} elapsed_s={:.6} native_profiles_run=0 continuum_bound=false resources={resources:?}",
        started.elapsed().as_secs_f64()
    );
}

#[test]
fn shutoff_resolution_ledger_refuses_unapproved_duplicate_and_excess_retention() {
    let ledger = ResolutionLedger::default();
    let empty = ledger.resources.get();
    assert_eq!(
        ledger.reserve(resolution_case(18, 131_072), TEMPORAL).err(),
        Some(ResolutionLimit::Case)
    );
    assert_eq!(
        ledger.reserve(RESOLUTION_CASES[0], TEMPORAL - 1).err(),
        Some(ResolutionLimit::Queries)
    );
    assert_eq!(ledger.resources.get(), empty);
    let first = ledger.reserve(RESOLUTION_CASES[0], TEMPORAL).unwrap();
    let charged = ledger.resources.get();
    assert_eq!(
        ledger.reserve(RESOLUTION_CASES[0], TEMPORAL).err(),
        Some(ResolutionLimit::Duplicate)
    );
    assert_eq!(ledger.resources.get(), charged);
    let second = ledger.reserve(RESOLUTION_CASES[1], TEMPORAL).unwrap();
    let third = ledger.reserve(RESOLUTION_CASES[2], TEMPORAL).unwrap();
    let full = ledger.resources.get();
    assert_eq!(full.retained_arrays, 3);
    assert_eq!(
        ledger.reserve(RESOLUTION_CASES[3], TEMPORAL).err(),
        Some(ResolutionLimit::RetainedArrays)
    );
    assert_eq!(ledger.resources.get(), full);
    drop(first);
    let replacement = ledger.reserve(RESOLUTION_CASES[3], TEMPORAL).unwrap();
    assert_eq!(ledger.resources.get().retained_arrays, 3);
    drop((second, third, replacement));
    let released = ledger.resources.get();
    assert_eq!(released.retained_arrays, 0);
    assert_eq!(released.maximum_retained_arrays, 3);
    assert_eq!(released.runs, 4); // Releasing memory never refunds charged work.
}

#[test]
fn shutoff_resolution_branches_keep_the_fixed_unique_run_and_work_caps() {
    for fine in [32_768, 65_536] {
        let mut branch = vec![resolution_case(18, 16_384), resolution_case(18, 32_768)];
        if fine == 65_536 {
            branch.push(resolution_case(18, 65_536));
        }
        branch.extend([resolution_case(16, fine / 2), resolution_case(16, fine)]);
        branch.extend([resolution_case(20, 32_768), resolution_case(20, 65_536)]);
        if fine == 32_768 {
            branch.push(resolution_case(18, 65_536));
        }
        branch.extend([resolution_case(22, 32_768), resolution_case(22, 65_536)]);
        assert_eq!(branch.len(), 9);
        // Every early stop is a prefix: it cannot spend an unvisited branch.
        for prefix in 0..=branch.len() {
            let ledger = ResolutionLedger::default();
            for &case in &branch[..prefix] {
                drop(ledger.reserve(case, TEMPORAL).unwrap());
            }
            let spent = ledger.resources.get();
            assert_eq!(spent.runs, prefix);
            assert_eq!(
                spent.modal_advances,
                branch[..prefix].iter().map(|case| case.steps * MODES).sum()
            );
            assert_eq!(spent.modal_readouts, prefix * 78_336);
            assert!(spent.modal_advances <= 1_228_800);
            assert!(spent.modal_readouts <= 705_024);
            assert_eq!(spent.retained_arrays, 0);
            if prefix == 9 {
                assert_eq!(spent.maximum_stage_dimension, 90);
                assert_eq!(
                    spent.modal_advances,
                    if fine == 65_536 { 1_228_800 } else { 1_081_344 }
                );
                let unused = RESOLUTION_CASES
                    .into_iter()
                    .find(|&case| !branch.contains(&case))
                    .unwrap();
                assert_eq!(
                    ledger.reserve(unused, TEMPORAL).err(),
                    Some(ResolutionLimit::Resources)
                );
                assert_eq!(ledger.resources.get(), spent);
            }
        }
    }
}

#[test]
fn shutoff_spatial_admission_requires_both_own_time_controls_at_the_same_fine_time() {
    let coarse16 = resolution_case(16, 16_384);
    let fine16 = resolution_case(16, 32_768);
    let coarse18 = resolution_case(18, 16_384);
    let fine18 = resolution_case(18, 32_768);
    assert_eq!(
        AcceptedTimeControl::new(coarse18, fine18, false),
        Err(ResolutionControlError::TimeUnresolved)
    );
    assert_eq!(
        AcceptedTimeControl::new(coarse16, fine18, true),
        Err(ResolutionControlError::TimePair)
    );
    assert_eq!(
        AcceptedTimeControl::new(coarse18, resolution_case(18, 65_536), true),
        Err(ResolutionControlError::TimePair)
    );
    let lower = AcceptedTimeControl::new(coarse16, fine16, true).unwrap();
    let upper = AcceptedTimeControl::new(coarse18, fine18, true).unwrap();
    assert_eq!(lower.spatial_with(upper), Ok(()));
    let unmatched = AcceptedTimeControl::new(fine18, resolution_case(18, 65_536), true).unwrap();
    assert_eq!(
        lower.spatial_with(unmatched),
        Err(ResolutionControlError::SpatialPair)
    );
    let lower_finer = AcceptedTimeControl::new(
        resolution_case(16, 32_768),
        resolution_case(16, 65_536),
        true,
    )
    .unwrap();
    let skipped = AcceptedTimeControl::new(
        resolution_case(20, 32_768),
        resolution_case(20, 65_536),
        true,
    )
    .unwrap();
    assert_eq!(
        lower_finer.spatial_with(skipped),
        Err(ResolutionControlError::SpatialPair)
    );
}

const MIXED_STEPS: usize = 65_536;
const MIXED_PREFIX: usize = 64;
const MIXED_DEGREES: [usize; 2] = [20, 22];
const MIXED_ARITHMETIC_FLOOR_PA: f64 = 1e-11;

fn mixed_arithmetic_allowance(term_scale: f64) -> f64 {
    MIXED_ARITHMETIC_FLOOR_PA + 512.0 * f64::EPSILON * term_scale
}

#[derive(Debug, Default)]
struct MixedCalibration {
    maximum_identity_pa: f64,
    identity_at: [usize; 5], // degree, mode, phase, test, rule
    maximum_quadrature_pa: f64,
    quadrature_at: [usize; 5], // degree, mode, phase, test, path
    maximum_allowance_fraction: f64,
    maximum_degree20_high_moment_pa: f64,
    failures: usize,
}

impl MixedCalibration {
    fn inspect(&mut self, degree: usize, mode: usize, coarse: &MixedMoments, fine: &MixedMoments) {
        for j in 0..PRESSURE_MOMENTS {
            for phase in 0..2 {
                let a = coarse.values[j][phase];
                let b = fine.values[j][phase];
                let av = [a.mixed, a.original, a.residual];
                let bv = [b.mixed, b.original, b.residual];
                let difference: [f64; 3] = std::array::from_fn(|path| bv[path] - av[path]);
                let identity = [
                    a.mixed - a.original - a.residual,
                    b.mixed - b.original - b.residual,
                ];
                let allowance = [
                    mixed_arithmetic_allowance(a.term_scale),
                    mixed_arithmetic_allowance(b.term_scale),
                ];
                let quadrature_allowance = mixed_arithmetic_allowance(a.term_scale + b.term_scale);
                for (rule, &defect) in identity.iter().enumerate() {
                    assert!(defect.is_finite());
                    if defect.abs() > self.maximum_identity_pa {
                        self.maximum_identity_pa = defect.abs();
                        self.identity_at =
                            [degree, mode, phase, j, if rule == 0 { 32 } else { 40 }];
                    }
                    self.maximum_allowance_fraction = self
                        .maximum_allowance_fraction
                        .max(defect.abs() / allowance[rule]);
                    self.failures += usize::from(defect.abs() > allowance[rule]);
                }
                for (path, defect) in difference.into_iter().enumerate() {
                    if defect.abs() > self.maximum_quadrature_pa {
                        self.maximum_quadrature_pa = defect.abs();
                        self.quadrature_at = [degree, mode, phase, j, path];
                    }
                    self.maximum_allowance_fraction = self
                        .maximum_allowance_fraction
                        .max(defect.abs() / quadrature_allowance);
                    self.failures += usize::from(defect.abs() > quadrature_allowance);
                }
                if degree == 20 && j >= 23 {
                    self.maximum_degree20_high_moment_pa = self
                        .maximum_degree20_high_moment_pa
                        .max(a.mixed.abs())
                        .max(b.mixed.abs());
                    for (value, limit) in [a.mixed, b.mixed].into_iter().zip(allowance) {
                        self.failures += usize::from(value.abs() > limit);
                    }
                }
                eprintln!(
                    "mixed_moment degree={degree} mode={mode} phase={phase} j={j} M_c_g_rule32_Pa={av:?} M_c_g_rule40_Pa={bv:?} signed_identity_Pa={identity:?} signed_quadrature_difference_Pa={difference:?} sum_abs_terms_Pa={:?} identity_allowance_Pa={allowance:?} quadrature_allowance_Pa={quadrature_allowance:.17e}",
                    [a.term_scale, b.term_scale]
                );
            }
        }
    }
}

#[derive(Clone, Copy, Debug, Default)]
struct MixedPhysicalPoint {
    original: Field,
    original_momentum: [f64; 3],
    mixed_pressure: f64,
    mixed_normal: f64,
    mixed_momentum: [f64; 3],
    restoration: f64,
    mixed_quadrature_difference: [f64; 5], // pressure, normal, R_xyz
}

#[test]
fn shutoff_mixed_prefix_and_arithmetic_budget_preserve_original_query() {
    assert_eq!(MIXED_PREFIX * TICKS / MIXED_STEPS, 2);
    assert_eq!(MIXED_PREFIX * 1_024, MIXED_STEPS);
    let query = queries()
        .into_iter()
        .find(|query| query.origin == Origin::Startup { offset_ticks: 2 })
        .unwrap();
    assert_eq!(query.locate(MIXED_STEPS), (63, 1.0));
    for step in 0..MIXED_PREFIX {
        assert_eq!(loads(step, MIXED_STEPS), loads(0, ORIGINAL_CELLS));
    }
    assert_eq!(MIXED_DEGREES.len() * MIXED_PREFIX * MODES, 384);
    assert_eq!(MIXED_DEGREES.len() * MODES * 2 * PRESSURE_MOMENTS, 300);
    assert_eq!(
        MIXED_DEGREES.len() * MODES * 2 * PRESSURE_MOMENTS * (32 + 40),
        21_600
    );
    assert_eq!(MIXED_DEGREES.len() * MODES * DEPTHS.len() * 2, 48);
    assert!(mixed_arithmetic_allowance(1.0) < limits(INITIAL_PEAKS, 0.1)[6]);
}

#[test]
#[ignore = "one bounded degree20/22 startup replay with independent mixed moments; mixed top balance is not accuracy"]
fn shutoff_startup_mixed_pressure_consistency() {
    let mut advances = 0;
    let mut functionals = [0; 2];
    let mut integrand_rows = 0;
    let mut modal_readouts = 0;
    let mut mixed_point_reconstructions = 0;
    let mut calibration = MixedCalibration::default();
    let mut top_original = [[0.0; 2]; 2];
    eprintln!(
        "mixed_startup frozen: degrees={MIXED_DEGREES:?} full_horizon_steps={MIXED_STEPS} replay_cells={MIXED_PREFIX} dt=1/65536_s time=1/1024_s final_cell=63 theta=1 r={DEPTHS:?} turns=[0.125,0] maximum_modal_advances=384 maximum_stage_dimension=90 no_full_field_arrays=true phase_basis=[sqrt2_cos,sqrt2_sin] horizontal_pairing=A_inverse_mean scalar_test=L2_dr_orthonormal_Legendre_j0_through24 pressure_moments=M_over_h_Pa original_bulk_force=0 arithmetic_floor_Pa={MIXED_ARITHMETIC_FLOOR_PA:.17e} arithmetic_relative=512_epsilon physical_SI_limits_unchanged={INITIAL_SI_LIMITS:?}; mixed_top_balance_and_vertical_momentum_are_imposed_not_accuracy_evidence"
    );
    let started = std::time::Instant::now();
    for (case, degree) in MIXED_DEGREES.into_iter().enumerate() {
        assert!(2 * (2 * degree + 1) <= 90);
        let mut solvers: Vec<_> = (0..MODES)
            .map(|mode| Reference::new(parameters(), mode, degree, 1.0 / MIXED_STEPS as f64))
            .collect();
        assert!(solvers.iter().all(Reference::generator_finite));
        for step in 0..MIXED_PREFIX {
            let load = loads(step, MIXED_STEPS);
            for mode in 0..MODES {
                assert!(advances < 384);
                solvers[mode].advance(load[mode], load[mode]);
                advances += 1;
            }
        }
        let load = loads(MIXED_PREFIX - 1, MIXED_STEPS);
        let mut physical = [MixedPhysicalPoint::default(); 4];
        let mut applied = [0.0; 3];
        for mode in 0..MODES {
            let solver = &solvers[mode];
            let diagnostics = solver.diagnostic(load[mode], load[mode], 1.0, [0.125, 0.0]);
            modal_readouts += 1;
            eprintln!(
                "mixed_retained_stage degree={degree} mode={mode} diagnostics={diagnostics:?}"
            );
            let terms = solver.pressure_terms(1.0, 1.0);
            for (phase, terms) in terms.iter().enumerate() {
                let viscous = terms.iter().map(|term| term.viscous).sum::<f64>();
                let inertial = terms.iter().map(|term| term.inertial).sum::<f64>();
                let largest = terms
                    .iter()
                    .enumerate()
                    .max_by(|(_, a), (_, b)| {
                        (a.viscous + a.inertial)
                            .abs()
                            .total_cmp(&(b.viscous + b.inertial).abs())
                    })
                    .unwrap();
                eprintln!(
                    "mixed_pressure_terms degree={degree} mode={mode} phase={phase} viscous_Pa={viscous:.17e} inertial_Pa={inertial:.17e} highest_four_start_index={} highest_four={:?} largest_absolute_index={} largest_absolute_term={:?}",
                    degree - 4,
                    &terms[degree - 4..],
                    largest.0,
                    largest.1
                );
            }
            let coarse = solver.mixed_moments(1.0, load[mode], 32, None);
            let fine = solver.mixed_moments(1.0, load[mode], 40, None);
            for (rule, points) in [32, 40].into_iter().enumerate() {
                functionals[rule] += 2 * PRESSURE_MOMENTS;
                integrand_rows += 2 * PRESSURE_MOMENTS * points;
            }
            calibration.inspect(degree, mode, &coarse, &fine);
            let angle = 2.0 * std::f64::consts::PI * f64::from(WAVES[mode][0]) * 0.125;
            let phase = [2.0_f64.sqrt() * angle.cos(), 2.0_f64.sqrt() * angle.sin()];
            let value = |a: Phase| phase[0] * a[0] + phase[1] * a[1];
            applied[2] += value(load[mode].normal);
            for (j, out) in applied[..2].iter_mut().enumerate() {
                *out += value(load[mode].shear[j]);
            }
            for (depth, total) in DEPTHS.into_iter().zip(&mut physical) {
                let original = solver.readout(1.0, [0.125, 0.0], depth);
                modal_readouts += 1;
                let point = solver.mixed_point(1.0, depth, &fine, None);
                let control = solver.mixed_point(1.0, depth, &coarse, None);
                mixed_point_reconstructions += 2;
                let allowance =
                    mixed_arithmetic_allowance(original.pressure.abs() + original.normal.abs());
                assert!((value(point.pressure) - original.pressure).abs() <= allowance);
                assert!((value(point.normal) - original.normal).abs() <= allowance);
                for j in 0..2 {
                    assert!((value(point.shear[j]) - original.shear[j]).abs() <= allowance);
                }
                eprintln!(
                    "mixed_modal_point degree={degree} mode={mode} r={depth} fields={point:?}"
                );
                total.original.accumulate(original);
                total.mixed_pressure += value(point.mixed_pressure);
                total.mixed_normal += value(point.mixed_normal);
                total.restoration += value(point.restoration);
                total.mixed_quadrature_difference[0] +=
                    value(point.mixed_pressure) - value(control.mixed_pressure);
                total.mixed_quadrature_difference[1] +=
                    value(point.mixed_normal) - value(control.mixed_normal);
                for j in 0..3 {
                    total.original_momentum[j] += value(point.momentum[j]);
                    total.mixed_momentum[j] += value(point.mixed_momentum[j]);
                    total.mixed_quadrature_difference[2 + j] +=
                        value(point.mixed_momentum[j]) - value(control.mixed_momentum[j]);
                }
            }
        }
        for (depth, point) in DEPTHS.into_iter().zip(physical) {
            eprintln!(
                "mixed_physical_point degree={degree} time=0.0009765625 side=Left cell=63 theta=1 r={depth} phase_grid=[1,0] pressure_stress_unit=Pa momentum_unit=Pa_per_m mixed_quadrature_units=[Pa,Pa,Pa_per_m,Pa_per_m,Pa_per_m] data={point:?}"
            );
        }
        let top = physical[3];
        let original_defect = [
            top.original.shear[0] - applied[0],
            top.original.shear[1] - applied[1],
            top.original.normal + top.restoration - applied[2],
        ];
        let mixed_defect = [
            original_defect[0],
            original_defect[1],
            top.mixed_normal + top.restoration - applied[2],
        ];
        eprintln!(
            "mixed_top_balance degree={degree} applied_Pa={applied:?} original_defect_Pa={original_defect:?} mixed_defect_Pa={mixed_defect:?} mixed_normal_balance_is_imposed=true"
        );
        top_original[case] = [top.original.pressure, top.original.normal];
    }
    assert_eq!(advances, 384);
    assert_eq!(functionals, [300, 300]);
    assert_eq!(integrand_rows, 21_600);
    assert_eq!(modal_readouts, 30);
    assert_eq!(mixed_point_reconstructions, 48);
    let replay_gap =
        std::array::from_fn::<_, 2, _>(|j| (top_original[0][j] - top_original[1][j]).abs());
    let frozen_gap = [0.05365740288693055, 0.05365729744880093];
    for j in 0..2 {
        assert!(
            (replay_gap[j] - frozen_gap[j]).abs()
                <= mixed_arithmetic_allowance(top_original[0][j].abs() + top_original[1][j].abs())
        );
    }
    eprintln!(
        "mixed_startup_calibration replay_original_pressure_normal_gap_Pa={replay_gap:?} frozen_gap_Pa={frozen_gap:?} calibration={calibration:?}"
    );
    assert_eq!(
        calibration.failures, 0,
        "mixed arithmetic calibration failed; no physical interpretation admitted"
    );
    eprintln!(
        "mixed_startup OUTCOME=ArithmeticCalibrationPassed physical_fidelity=VerticalUnresolved native_profiles_run=0 continuum_bound=false modal_advances={advances} functional_entries_per_rule={functionals:?} integrand_rows={integrand_rows} legacy_modal_field_readouts={modal_readouts} mixed_point_reconstructions={mixed_point_reconstructions} elapsed_s={:.6}",
        started.elapsed().as_secs_f64()
    );
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum MassFormulation {
    InvertedState,
    OriginalRate,
}

#[derive(Clone, Copy, Debug, Default)]
struct OriginalPhysicalPoint {
    field: Field,
    momentum: [f64; 3],
    restoration: f64,
}

#[derive(Debug, Default)]
struct FormulationDifferences {
    physical_fields: [f64; 10],
    physical_momentum: [f64; 3],
    modal_pressure_normal: [f64; 2],
    modal_at: [[usize; 4]; 2],    // degree, mode, phase, depth index
    physical_at: [[usize; 2]; 2], // degree, depth index
}

#[test]
fn shutoff_original_mass_screen_and_resource_forecast_keep_the_original_units() {
    assert_eq!(MIXED_DEGREES.len() * 2 * MODES, 12);
    assert_eq!(MIXED_DEGREES.len() * 2 * MODES * MIXED_PREFIX, 768);
    assert_eq!(MIXED_DEGREES.len() * 2 * MODES * MIXED_PREFIX * 2, 1536);
    assert_eq!(MIXED_DEGREES.len() * 2 * MODES * DEPTHS.len(), 48);
    assert_eq!(
        MIXED_PREFIX
            * MODES
            * 2
            * 16
            * MIXED_DEGREES
                .iter()
                .map(|degree| 2 * degree + 1)
                .sum::<usize>(),
        528_384
    );
    assert_eq!(2 * (2 * MIXED_DEGREES[1] + 1), 90);
    let screen = limits(INITIAL_PEAKS, 0.01);
    let reference = limits(INITIAL_PEAKS, 0.1);
    for channel in [6, 9] {
        close(screen[channel], reference[channel] / 10.0, 1e-15);
        assert!(screen[channel] > MIXED_ARITHMETIC_FLOOR_PA);
    }
    assert_eq!(MIXED_PREFIX * 1024, MIXED_STEPS);
}

#[test]
#[ignore = "one bounded current/original-mass startup replay; diagnostic agreement is not conditioning or continuum qualification"]
fn shutoff_original_mass_startup_replay() {
    let started = std::time::Instant::now();
    let mut stage_factorizations = 0;
    let mut legacy_mass_inversions = 0;
    let mut advances = 0;
    let mut phase_rhs_solves = 0;
    let mut cell_diagnostics = 0;
    let mut original_point_reconstructions = 0;
    let mut history_records = 0;
    let mut history_values = 0;
    let mut differences = FormulationDifferences::default();
    let mut top = [[[0.0; 2]; 2]; 2]; // degree, formulation, P/Tzz
    let screen = [
        limits(INITIAL_PEAKS, 0.01)[6],
        limits(INITIAL_PEAKS, 0.01)[9],
    ];
    eprintln!(
        "mass_pair frozen: degrees={MIXED_DEGREES:?} formulations=[InvertedState,OriginalRate] original_parameters={:?} parameter_words={:?} full_horizon_steps={MIXED_STEPS} replay_cells={MIXED_PREFIX} dt=1/65536_s t_final=1/1024_s final_cell=63 theta=1 side=Left depths={DEPTHS:?} turns=[0.125,0] phase_basis=sqrt2_cos_sin horizontal_area=normalized_mean bulk_force=0 maximum_modal_advances=768 maximum_stage_factorizations=12 maximum_phase_rhs_solves=1536 maximum_stage_dimension=90 physical_reference_limits_P_Tzz={:?} diagnostic_agreement_limits_P_Tzz_Pa={screen:?}; no equilibration/fallback/quadrature variant/adjoint/cap change",
        parameters().values(),
        parameters().values().map(f64::to_bits),
        [limits(INITIAL_PEAKS, 0.1)[6], limits(INITIAL_PEAKS, 0.1)[9]]
    );
    eprintln!(
        "mass_pair history_schema: each modal cell streams actual source,stage[1/3,1],rate,forcing,carry vectors; coefficient rows=[0..n:W_m_s,n..2n:B_m2_s,2n:eta_m], rate_units=coefficient_units_per_s; InvertedState forcing=inverse_mass_coefficient_rate_units, OriginalRate forcing=original_weak_rows[Pa,Pa_per_m,m_s]; stage/source/carry defects use coefficient_units; mass_form defects=[Pa,Pa_per_m,m_s]"
    );
    for (degree_index, degree) in MIXED_DEGREES.into_iter().enumerate() {
        let mut baseline_modal = [[OriginalPoint::default(); 4]; MODES];
        let mut physical = [[OriginalPhysicalPoint::default(); 4]; 2];
        for (form_index, formulation) in [
            MassFormulation::InvertedState,
            MassFormulation::OriginalRate,
        ]
        .into_iter()
        .enumerate()
        {
            let mut solvers: Vec<_> = (0..MODES)
                .map(|mode| match formulation {
                    MassFormulation::InvertedState => {
                        Reference::new(parameters(), mode, degree, 1.0 / MIXED_STEPS as f64)
                    }
                    MassFormulation::OriginalRate => Reference::new_original_mass(
                        parameters(),
                        mode,
                        degree,
                        1.0 / MIXED_STEPS as f64,
                    ),
                })
                .collect();
            stage_factorizations += MODES;
            if formulation == MassFormulation::InvertedState {
                legacy_mass_inversions += 2 * MODES;
            }
            assert!(stage_factorizations <= 12);
            assert!(solvers.iter().all(Reference::operator_finite));
            assert!(2 * (2 * degree + 1) <= 90);
            let mut previous: Vec<_> = solvers.iter().map(|solver| solver.values.clone()).collect();
            let mut audits: [HistoryAudit; MODES] =
                std::array::from_fn(|_| HistoryAudit::default());
            for (mode, solver) in solvers.iter().enumerate() {
                if let Some(assembly) = solver.original_assembly() {
                    assert_eq!(assembly.mass.len(), 2 * degree + 1);
                    assert_eq!(assembly.linear.len(), 2 * degree + 1);
                    assert_eq!(assembly.stage_factor_diagonal.len(), 2 * (2 * degree + 1));
                    eprintln!(
                        "mass_pair_original_assembly degree={degree} formulation={formulation:?} mode={mode} unscaled=true data={assembly:?}"
                    );
                }
            }
            for cell in 0..MIXED_PREFIX {
                let load = loads(cell, MIXED_STEPS);
                for mode in 0..MODES {
                    assert!(advances < 768 && phase_rhs_solves + 2 <= 1536);
                    solvers[mode].advance(load[mode], load[mode]);
                    advances += 1;
                    phase_rhs_solves += 2;
                    let diagnostic =
                        solvers[mode].diagnostic(load[mode], load[mode], 1.0, [0.125, 0.0]);
                    cell_diagnostics += 1;
                    let transfer = solvers[mode].transfer_defects(&previous[mode]);
                    audits[mode].observe(cell, &diagnostic, transfer);
                    let history = solvers[mode].cell_history();
                    assert_eq!(history.source.len(), 2);
                    assert_eq!(history.stages.len(), 2);
                    assert_eq!(history.rates.len(), 2);
                    assert_eq!(history.forcing.len(), 2);
                    assert_eq!(history.carry.len(), 2);
                    assert!(
                        history
                            .source
                            .iter()
                            .chain(history.carry)
                            .all(|v| v.len() == 2 * degree + 1)
                    );
                    let source_carry = history.source.iter().chain(history.carry);
                    let stage_rate_force = history
                        .stages
                        .iter()
                        .chain(history.rates)
                        .chain(history.forcing)
                        .flatten();
                    assert!(
                        source_carry
                            .clone()
                            .chain(stage_rate_force.clone())
                            .all(|v| v.len() == 2 * degree + 1
                                && v.iter().all(|value| value.is_finite()))
                    );
                    let values = source_carry
                        .chain(stage_rate_force)
                        .map(Vec::len)
                        .sum::<usize>();
                    assert_eq!(values, 16 * (2 * degree + 1));
                    history_records += 1;
                    history_values += values;
                    eprintln!(
                        "mass_pair_cell_history degree={degree} formulation={formulation:?} mode={mode} cell={cell} start={:.17e} duration={:.17e} start_load={:?} end_load={:?} data={history:?}",
                        cell as f64 / MIXED_STEPS as f64,
                        1.0 / MIXED_STEPS as f64,
                        load[mode],
                        load[mode]
                    );
                    eprintln!(
                        "mass_pair_cell_defects degree={degree} formulation={formulation:?} mode={mode} cell={cell} diagnostic={diagnostic:?} transfer={transfer:?}"
                    );
                    previous[mode] = solvers[mode].values.clone();
                }
            }
            let load = loads(MIXED_PREFIX - 1, MIXED_STEPS);
            let mut applied = [0.0; 3];
            for mode in 0..MODES {
                assert_eq!(audits[mode].cells, 64);
                eprintln!(
                    "mass_pair_history_summary degree={degree} formulation={formulation:?} mode={mode} audit={:?}",
                    audits[mode]
                );
                let angle = 2.0 * std::f64::consts::PI * f64::from(WAVES[mode][0]) * 0.125;
                let phase = [2.0_f64.sqrt() * angle.cos(), 2.0_f64.sqrt() * angle.sin()];
                let value = |a: Phase| phase[0] * a[0] + phase[1] * a[1];
                applied[2] += value(load[mode].normal);
                for (j, out) in applied[..2].iter_mut().enumerate() {
                    *out += value(load[mode].shear[j]);
                }
                let terms = solvers[mode].pressure_terms(1.0, 1.0);
                eprintln!(
                    "mass_pair_pressure_terms degree={degree} formulation={formulation:?} mode={mode} terms={terms:?}"
                );
                for (depth_index, depth) in DEPTHS.into_iter().enumerate() {
                    let point = solvers[mode].original_point(1.0, depth);
                    original_point_reconstructions += 1;
                    let field = solvers[mode].readout(1.0, [0.125, 0.0], depth);
                    let allowance =
                        mixed_arithmetic_allowance(field.pressure.abs() + field.normal.abs());
                    assert!((value(point.pressure) - field.pressure).abs() <= allowance);
                    assert!((value(point.normal) - field.normal).abs() <= allowance);
                    for j in 0..2 {
                        assert!((value(point.shear[j]) - field.shear[j]).abs() <= allowance);
                    }
                    assert!(point.momentum.iter().flatten().all(|v| v.is_finite()));
                    eprintln!(
                        "mass_pair_modal_point degree={degree} formulation={formulation:?} mode={mode} r={depth} data={point:?}"
                    );
                    if formulation == MassFormulation::InvertedState {
                        baseline_modal[mode][depth_index] = point;
                    } else {
                        let baseline = baseline_modal[mode][depth_index];
                        for p in 0..2 {
                            for (channel, (a, b)) in [
                                (point.pressure[p], baseline.pressure[p]),
                                (point.normal[p], baseline.normal[p]),
                            ]
                            .into_iter()
                            .enumerate()
                            {
                                let error = (a - b).abs();
                                if error > differences.modal_pressure_normal[channel] {
                                    differences.modal_pressure_normal[channel] = error;
                                    differences.modal_at[channel] = [degree, mode, p, depth_index];
                                }
                            }
                        }
                    }
                    let total = &mut physical[form_index][depth_index];
                    total.field.accumulate(field);
                    total.restoration += value(point.restoration);
                    for j in 0..3 {
                        total.momentum[j] += value(point.momentum[j]);
                    }
                }
            }
            for (depth, point) in DEPTHS.into_iter().zip(physical[form_index]) {
                eprintln!(
                    "mass_pair_physical_point degree={degree} formulation={formulation:?} time=0.0009765625 cell=63 theta=1 side=Left r={depth} phase_grid=[1,0] pressure_stress_unit=Pa momentum_unit=Pa_per_m data={point:?}"
                );
            }
            let point = physical[form_index][3];
            let defect = [
                point.field.shear[0] - applied[0],
                point.field.shear[1] - applied[1],
                point.field.normal + point.restoration - applied[2],
            ];
            eprintln!(
                "mass_pair_original_top degree={degree} formulation={formulation:?} applied_Pa={applied:?} defect_Pa={defect:?}"
            );
            top[degree_index][form_index] = [point.field.pressure, point.field.normal];
        }
        for (depth, first) in physical[0][..4].iter().enumerate() {
            let second = &physical[1][depth];
            let a = first.field.components();
            let b = second.field.components();
            for channel in 0..10 {
                let error = (a[channel] - b[channel]).abs();
                if error > differences.physical_fields[channel] {
                    differences.physical_fields[channel] = error;
                    if channel == 6 {
                        differences.physical_at[0] = [degree, depth];
                    }
                    if channel == 9 {
                        differences.physical_at[1] = [degree, depth];
                    }
                }
            }
            for j in 0..3 {
                differences.physical_momentum[j] = differences.physical_momentum[j]
                    .max((first.momentum[j] - second.momentum[j]).abs());
            }
        }
    }
    assert_eq!(stage_factorizations, 12);
    assert_eq!(legacy_mass_inversions, 12);
    assert_eq!(advances, 768);
    assert_eq!(phase_rhs_solves, 1536);
    assert_eq!(cell_diagnostics, 768);
    assert_eq!(original_point_reconstructions, 48);
    assert_eq!(history_records, 768);
    assert_eq!(history_values, 528_384);
    let frozen_top = [
        [0.11154621712434956, -0.11149659496508348],
        [0.05788881423741901, -0.05783929751628255],
    ];
    for degree in 0..2 {
        for channel in 0..2 {
            assert!(
                (top[degree][0][channel] - frozen_top[degree][channel]).abs()
                    <= mixed_arithmetic_allowance(frozen_top[degree][channel].abs())
            );
        }
    }
    let degree_gaps: [[f64; 2]; 2] = std::array::from_fn(|form| {
        std::array::from_fn(|channel| (top[0][form][channel] - top[1][form][channel]).abs())
    });
    let physical_error = [
        differences.physical_fields[6],
        differences.physical_fields[9],
    ];
    let agree = (0..2).all(|j| {
        physical_error[j] <= screen[j] && differences.modal_pressure_normal[j] <= screen[j]
    });
    eprintln!(
        "mass_pair_difference_summary values={differences:?} diagnostic_P_Tzz_limits_Pa={screen:?} top_P_Tzz={top:?} degree20_22_gap_by_formulation_Pa={degree_gaps:?}"
    );
    eprintln!(
        "mass_pair OUTCOME={} physical_fidelity=VerticalUnresolved native_profiles_run=0 conditioning_bound=false continuum_bound=false modal_advances={advances} stage_factorizations={stage_factorizations} legacy_GaussJordan_mass_inversions={legacy_mass_inversions} phase_RHS_solves={phase_rhs_solves} cell_diagnostics={cell_diagnostics} stage_phase_weak_quadrature_nodes={} legacy_readouts={} original_point_reconstructions={original_point_reconstructions} history_records={history_records} history_binary64_values={history_values} full_field_arrays=0 elapsed_s={:.6}",
        if agree {
            "DiagnosticAgreement"
        } else {
            "ArithmeticFormulationUnresolved"
        },
        cell_diagnostics * 2 * 2 * 40,
        cell_diagnostics + 48,
        started.elapsed().as_secs_f64()
    );
}
