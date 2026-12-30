//! Exact integration controls for a boundary midpoint split of an annulus.

use std::num::NonZeroU64;

use crate::replay::curl::RationalValue;
use crate::replay::whitney::{
    PlanarCoarseField, PlanarFineField, PlanarHarmonicAmplitude, PlanarHarmonicWitness,
    PlanarLoopCirculation, PlanarLoopObservationError, PlanarLoopObservationWitness,
    PlanarLoopRetention, PlanarLoopWord, PlanarLoopWordError, PlanarLoopWordRetention,
    PlanarMeshLevel, PlanarTimeEdgeError, PlanarTimeEdgeResult, PlanarVacuumEndpoint,
    PlanarVacuumStep, PlanarWhitneyRemap, PlanarWhitneySplit, PlanarWhitneyTriangle,
    PlanarWriteError, PlanarWriteWitness, VerifiedPlanarLoopObservation,
    VerifiedPlanarLoopTimeEdge, VerifiedPlanarLoopWord,
};

const fn rational(numerator: i64, denominator: u64) -> RationalValue {
    RationalValue {
        numerator,
        denominator: NonZeroU64::new(denominator).unwrap(),
    }
}

const ZERO: RationalValue = rational(0, 1);
const MIDPOINT: usize = 8;
const FINE_FACE_COUNT: usize = 9;
const INNER_CYCLE: [usize; 5] = [4, 5, 6, 7, 4];
const COARSE_EDGES: [[usize; 2]; 16] = [
    [0, 1],
    [0, 3],
    [0, 4],
    [0, 7],
    [1, 2],
    [1, 4],
    [1, 5],
    [2, 3],
    [2, 5],
    [2, 6],
    [3, 6],
    [3, 7],
    [4, 5],
    [4, 7],
    [5, 6],
    [6, 7],
];
const FINE_EDGES: [[usize; 2]; 18] = [
    [0, 3],
    [0, 4],
    [0, 7],
    [0, MIDPOINT],
    [1, 2],
    [1, 4],
    [1, 5],
    [1, MIDPOINT],
    [2, 3],
    [2, 5],
    [2, 6],
    [3, 6],
    [3, 7],
    [4, 5],
    [4, 7],
    [4, MIDPOINT],
    [5, 6],
    [6, 7],
];

const fn triangle(
    vertices: [usize; 3],
    [xx, xy, yy]: [i64; 3],
    denominator: u64,
) -> PlanarWhitneyTriangle {
    PlanarWhitneyTriangle {
        vertices,
        electric: [
            rational(xx, denominator),
            rational(xy, denominator),
            rational(yy, denominator),
        ],
        magnetic: rational(1, 1),
    }
}

// The outer square is 0, 1, 2, 3 and the inner diamond is 4, 5, 6, 7.
// The electric tensor entries below are in quarters.
const VERTICES: [[i16; 2]; 8] = [
    [-2, -2],
    [2, -2],
    [2, 2],
    [-2, 2],
    [0, -1],
    [1, 0],
    [0, 1],
    [-1, 0],
];
const CELLS: [PlanarWhitneyTriangle; 8] = [
    triangle([0, 1, 4], [4, 0, 8], 4),
    triangle([1, 5, 4], [112, -116, 121], 4),
    triangle([1, 2, 5], [73, 6, 4], 4),
    triangle([2, 6, 5], [196, 194, 193], 4),
    triangle([2, 3, 6], [4, 2, 65], 4),
    triangle([3, 7, 6], [217, -212, 208], 4),
    triangle([3, 0, 7], [89, -10, 4], 4),
    triangle([0, 4, 7], [292, 302, 313], 4),
];

// The facewise affine maps exchange the square and diamond. Their tensor
// pushforwards preserve the electric mass in the original edge order.
const INNER_SPLIT_VERTICES: [[i16; 2]; 8] = [
    [-1, 0],
    [0, -1],
    [1, 0],
    [0, 1],
    [-2, -2],
    [2, -2],
    [2, 2],
    [-2, 2],
];
const INNER_SPLIT_CELLS: [PlanarWhitneyTriangle; 8] = [
    triangle([0, 4, 1], [73, 71, 73], 12),
    triangle([1, 4, 5], [12, -18, 155], 16),
    triangle([1, 5, 2], [160, -164, 169], 3),
    triangle([2, 5, 6], [259, 6, 12], 16),
    triangle([2, 6, 3], [145, 146, 148], 3),
    triangle([3, 6, 7], [12, 18, 283], 16),
    triangle([3, 7, 0], [208, -200, 193], 3),
    triangle([0, 7, 4], [403, -42, 12], 16),
];

// In canonical coarse edge order, both detail columns have the same row
// numerators. The denominators for the median and paired subedges differ.
const PROJECTED_NUMERATORS: [i64; 16] = [0, 5, -4, 3, 3, -4, 2, -1, -1, 0, 1, -2, 6, 7, 1, -3];

fn annulus() -> PlanarWhitneyRemap {
    register_annulus(&VERTICES, &CELLS)
}

fn register_annulus(vertices: &[[i16; 2]], cells: &[PlanarWhitneyTriangle]) -> PlanarWhitneyRemap {
    let remap = PlanarWhitneyRemap::register(PlanarWhitneySplit {
        vertices,
        cells,
        split_edge: [0, 1],
    })
    .unwrap();
    assert_eq!(remap.coarse_edges(), &COARSE_EDGES);
    assert_eq!(remap.fine_edges(), &FINE_EDGES);
    assert_eq!(
        remap.write_release_layers(),
        &[0, 2, 1, 2, 2, 1, 2, 4, 3, 4, 4, 3, 1, 1, 3, 3],
    );
    remap
}

const FULL_RADIUS: usize = 4;
const LOOP_EXCESS: RationalValue = rational(3_155_771_916, 1_134_075_733_709);
const HARMONIC_EXCESS: RationalValue = rational(286_888_356, 106_988_276_765);
// Harmonic weights for the two correction columns, in 120ths.
const LOOP_WEIGHTS: [i64; 2] = [30, 15];
const HARMONIC_WEIGHTS: [i64; 2] = [27, 18];

// Period-one null vectors of curl and mass-weighted Gauss on each mesh.
const COARSE_HARMONIC_DENOMINATOR: i64 = 64_192_966_059;
const COARSE_HARMONIC: [i64; COARSE_EDGES.len()] = [
    18_354_666_880,
    -16_321_350_781,
    9_464_221_796,
    -8_597_079_243,
    15_173_432_021,
    -8_890_445_084,
    7_906_549_774,
    14_343_516_377,
    -7_266_882_247,
    7_073_098_752,
    -7_270_417_625,
    7_724_271_538,
    16_796_994_858,
    -18_061_301_039,
    14_339_980_999,
    14_994_689_163,
];
const FINE_HARMONIC_DENOMINATOR: i64 = 321_825_495_363;
const FINE_HARMONIC: [i64; FINE_EDGES.len()] = [
    -83_041_195_685,
    48_468_662_404,
    -43_846_061_283,
    48_181_774_048,
    75_006_495_037,
    -43_304_671_996,
    38_958_972_158,
    -43_591_560_352,
    72_004_470_241,
    -36_047_522_879,
    35_365_493_760,
    -36_638_976_481,
    39_195_134_402,
    82_263_644_154,
    -92_314_723_687,
    -286_888_356,
    71_413_016_639,
    75_834_110_883,
];

// M_f^{-1} C_f^T applied to magnetic intensities +1 and -1 on the children.
const MIDPOINT_CHANGE: [i64; FINE_EDGES.len()] = [
    15, -12, 9, 216, 9, -12, 6, 216, -3, -3, 0, 3, -6, 18, 21, -132, 3, -9,
];

fn grid<const N: usize>(numerators: [i64; N], denominator: i64) -> [RationalValue; N] {
    let denominator = u64::try_from(denominator).unwrap();
    numerators.map(|n| rational(n, denominator))
}

fn assert_grid<const N: usize>(values: &[RationalValue], numerators: [i64; N], denominator: i64) {
    assert_eq!(values.len(), N);
    for (row, (&value, expected)) in values.iter().zip(numerators).enumerate() {
        assert_eq!(
            i128::from(value.numerator) * i128::from(denominator),
            i128::from(expected) * i128::from(value.denominator.get()),
            "row {row}"
        );
    }
}

fn annulus_correction(harmonic_weights_in_120ths: [i64; 2]) -> [[RationalValue; 2]; 16] {
    std::array::from_fn(|row| {
        let projected = PROJECTED_NUMERATORS[row] * COARSE_HARMONIC_DENOMINATOR;
        let harmonic = COARSE_HARMONIC[row];
        grid(
            [
                10 * projected + harmonic_weights_in_120ths[0] * harmonic,
                5 * projected + harmonic_weights_in_120ths[1] * harmonic,
            ],
            120 * COARSE_HARMONIC_DENOMINATOR,
        )
    })
}

fn electric_endpoints(
    coarse: [i64; COARSE_EDGES.len()],
    coarse_denominator: i64,
    change_scale: i64,
) -> [[RationalValue; FINE_EDGES.len()]; 2] {
    let split = coarse[edge_row(&COARSE_EDGES, [0, 1])];
    let median = -coarse[edge_row(&COARSE_EDGES, [0, 4])] - coarse[edge_row(&COARSE_EDGES, [1, 4])];
    let injected = FINE_EDGES.map(|edge| match edge {
        [0, MIDPOINT] => split,
        [1, MIDPOINT] => -split,
        [4, MIDPOINT] => median,
        _ => 2 * coarse[edge_row(&COARSE_EDGES, edge)],
    });
    let denominator = 2 * coarse_denominator;
    let advanced = std::array::from_fn(|row| {
        53 * injected[row] + change_scale * MIDPOINT_CHANGE[row] * denominator
    });
    [
        grid(injected, denominator),
        grid(advanced, 53 * denominator),
    ]
}

fn projection() -> [[RationalValue; 2]; 16] {
    PROJECTED_NUMERATORS.map(|n| [rational(n, 12), rational(n, 24)])
}

fn full_loop_time_edge(remap: &PlanarWhitneyRemap) -> VerifiedPlanarLoopTimeEdge<'_> {
    remap
        .verify_loop_time_edge(
            FULL_RADIUS,
            LOOP_EXCESS,
            PlanarWriteWitness {
                projected: &projection(),
                correction: &annulus_correction(LOOP_WEIGHTS),
            },
        )
        .unwrap()
}

fn loop_capture_plan(
    remap: &PlanarWhitneyRemap,
    duration: RationalValue,
    midpoint_gauss: RationalValue,
    retention: PlanarLoopRetention,
) -> VerifiedPlanarLoopObservation<'_> {
    remap
        .verify_loop_observation(
            duration,
            midpoint_gauss,
            retention,
            PlanarLoopObservationWitness {
                projected: &projection(),
                wave: &grid(MIDPOINT_CHANGE, 360),
            },
        )
        .unwrap()
}

fn loop_word_plan<'mesh>(
    remap: &'mesh PlanarWhitneyRemap,
    schedule: PlanarLoopWord<'_>,
    midpoint_gauss: RationalValue,
    retention: PlanarLoopWordRetention<'_>,
) -> Result<VerifiedPlanarLoopWord<'mesh>, PlanarLoopWordError> {
    remap.verify_loop_word(
        schedule,
        midpoint_gauss,
        retention,
        PlanarLoopObservationWitness {
            projected: &projection(),
            wave: &grid(MIDPOINT_CHANGE, 360),
        },
    )
}

fn copies_of_coarse<const N: usize>(coarse: &PlanarCoarseField) -> [PlanarCoarseField; N] {
    std::array::from_fn(|_| PlanarCoarseField {
        electric: coarse.electric.clone(),
        magnetic: coarse.magnetic.clone(),
    })
}

fn edge_row(edges: &[[usize; 2]], endpoints: [usize; 2]) -> usize {
    edges.iter().position(|&edge| edge == endpoints).unwrap()
}

fn midpoint_hat_gradient(remap: &PlanarWhitneyRemap) -> Vec<RationalValue> {
    remap
        .fine_edges()
        .iter()
        .map(|&[tail, head]| rational(i64::from(head == MIDPOINT) - i64::from(tail == MIDPOINT), 1))
        .collect()
}

fn circulation_on_grid(
    edges: &[[usize; 2]],
    electric: &[RationalValue],
    cycle: &[usize],
    denominator: i64,
) -> i64 {
    cycle
        .windows(2)
        .map(|pair| {
            let (endpoints, sign) = if pair[0] < pair[1] {
                ([pair[0], pair[1]], 1)
            } else {
                ([pair[1], pair[0]], -1)
            };
            let value = electric[edge_row(edges, endpoints)];
            let numerator = i128::from(value.numerator) * i128::from(denominator);
            let old_denominator = i128::from(value.denominator.get());
            assert_eq!(numerator % old_denominator, 0);
            sign * i64::try_from(numerator / old_denominator).unwrap()
        })
        .sum()
}

#[test]
fn loop_capture_tests_the_joint_tolerance_and_exact_first_tradeoff() {
    let remap = annulus();
    let fine = PlanarFineField {
        electric: &[ZERO; FINE_EDGES.len()],
        magnetic: &[ZERO; FINE_FACE_COUNT],
    };
    let one = rational(1, 1);
    let keep_current = PlanarLoopRetention::One([one, ZERO]);
    let keep_difference = PlanarLoopRetention::One([one, rational(-1, 1)]);
    for (retention, count, accepted, refused) in [
        (
            PlanarLoopRetention::CoarseOnly,
            0,
            rational(81, 30316),
            rational(9, 4240),
        ),
        (keep_current, 1, rational(81, 40898), rational(9, 5720)),
        (keep_difference, 1, rational(9, 5720), rational(1, 650)),
    ] {
        let plan = loop_capture_plan(&remap, one, ZERO, retention);
        assert_eq!(
            plan.capture(fine, one, refused).unwrap_err(),
            PlanarLoopObservationError::Tolerance
        );
        let captured = plan.capture(fine, one, accepted).unwrap();
        assert_eq!(captured.retained_count(), count);
        let reads = captured.read(captured.coarse()).unwrap();
        assert_grid(&[reads.current(), reads.future()], [0, 0], 1);
        let bound = reads.squared_error_bound();
        assert_eq!(
            (bound.numerator, bound.denominator),
            (accepted.numerator, accepted.denominator)
        );
    }
}

#[test]
fn loop_capture_replays_an_invisible_magnetic_pulse() {
    let remap = annulus();
    let fine = PlanarFineField {
        electric: &[ZERO; FINE_EDGES.len()],
        magnetic: &grid([1, 0, 0, 0, 0, 0, 0, 0, -1], 1),
    };
    let one = rational(1, 1);
    let both = loop_capture_plan(&remap, one, ZERO, PlanarLoopRetention::Both);
    assert_eq!(
        both.capture(fine, one, ZERO).unwrap_err(),
        PlanarLoopObservationError::EnergyBudget
    );
    let captured = both.capture(fine, rational(2, 1), ZERO).unwrap();
    assert_eq!(captured.retained_count(), 2);
    let reads = captured.read(captured.coarse()).unwrap();
    assert_grid(&[reads.current(), reads.future()], [0, -9], 143);

    let current = loop_capture_plan(&remap, one, ZERO, PlanarLoopRetention::One([one, ZERO]));
    let captured = current
        .capture(fine, rational(2, 1), rational(81, 20449))
        .unwrap();
    let reads = captured.read(captured.coarse()).unwrap();
    assert_grid(&[reads.current(), reads.future()], [0, 0], 1);
    assert_grid(&[reads.squared_error_bound()], [81], 20449);

    let difference = loop_capture_plan(
        &remap,
        one,
        ZERO,
        PlanarLoopRetention::One([one, rational(-1, 1)]),
    );
    let captured = difference
        .capture(fine, rational(2, 1), rational(81, 40898))
        .unwrap();
    assert_eq!(captured.retained_count(), 1);
    let reads = captured.read(captured.coarse()).unwrap();
    assert_grid(&[reads.current(), reads.future()], [9, -9], 286);
    assert_grid(&[reads.squared_error_bound()], [81], 40898);
    assert_eq!(
        difference
            .capture(fine, rational(2, 1), rational(1, 505))
            .unwrap_err(),
        PlanarLoopObservationError::Tolerance
    );

    // Exact reads need no determinant calculation even at the word limit.
    both.capture(fine, rational(2, 1), rational(1, u64::MAX))
        .unwrap();
}

#[test]
fn loop_capture_bounds_opposing_fine_reads_with_or_without_exact_current() {
    let remap = annulus();
    let electric = grid(MIDPOINT_CHANGE, 53);
    let reversed = grid(MIDPOINT_CHANGE.map(|coefficient| -coefficient), 53);
    let pulse = grid([-2, 0, 0, 0, 0, 0, 0, 0, 2], 1);
    let fine = PlanarFineField {
        electric: &electric,
        magnetic: &pulse,
    };
    let duration = rational(1, 1);
    let original = full_loop_time_edge(&remap)
        .apply(PlanarVacuumStep {
            duration,
            before: fine,
            after: PlanarFineField {
                electric: &reversed,
                magnetic: &pulse,
            },
        })
        .unwrap();
    assert_grid(
        &[original.before.value(), original.after_midpoint.value()],
        [-9, 9],
        53,
    );

    let plan = loop_capture_plan(&remap, duration, ZERO, PlanarLoopRetention::CoarseOnly);
    let energy = rational(1144, 53);
    let captured = plan.capture(fine, energy, rational(162, 2809)).unwrap();
    assert_eq!(captured.retained_count(), 0);
    let reads = captured.read(captured.coarse()).unwrap();
    assert_grid(&[reads.current(), reads.future()], [0, 0], 1);
    assert_grid(&[reads.squared_error_bound()], [2 * 9 * 9], 53 * 53);
    assert_eq!(
        plan.capture(fine, energy, rational(1, 18)).unwrap_err(),
        PlanarLoopObservationError::Tolerance
    );

    let plan = loop_capture_plan(
        &remap,
        duration,
        ZERO,
        PlanarLoopRetention::One([rational(1, 1), ZERO]),
    );
    let captured = plan.capture(fine, energy, rational(324, 20449)).unwrap();
    let reads = captured.read(captured.coarse()).unwrap();
    assert_grid(&[reads.current(), original.before.value()], [-9, -9], 53);
    assert_grid(&[reads.future()], [333], 7579);
    assert_grid(&[reads.squared_error_bound()], [18 * 18], 143 * 143);
}

#[test]
fn loop_capture_uses_the_registered_inner_split_and_child_mass() {
    let remap = register_annulus(&INNER_SPLIT_VERTICES, &INNER_SPLIT_CELLS);
    let plan = loop_capture_plan(&remap, rational(1, 1), ZERO, PlanarLoopRetention::Both);
    let captured = plan
        .capture(
            PlanarFineField {
                electric: &[ZERO; FINE_EDGES.len()],
                magnetic: &grid([1, 0, 0, 0, 0, 0, 0, 0, -1], 1),
            },
            rational(8, 3),
            ZERO,
        )
        .unwrap();
    let reads = captured.read(captured.coarse()).unwrap();
    assert_grid(&[reads.current(), reads.future()], [0, -12], 173);
}

#[test]
fn loop_capture_restores_the_affine_midpoint_gradient() {
    let remap = annulus();
    let electric = midpoint_hat_gradient(&remap);
    let fine = PlanarFineField {
        electric: &electric,
        magnetic: &[ZERO; FINE_FACE_COUNT],
    };
    let one = rational(1, 1);
    let charge = rational(9, 2);
    let plan = loop_capture_plan(&remap, one, charge, PlanarLoopRetention::CoarseOnly);
    let captured = plan.capture(fine, charge, ZERO).unwrap();
    assert_eq!(
        circulation_on_grid(
            remap.coarse_edges(),
            &captured.coarse().electric,
            &INNER_CYCLE,
            8
        ),
        -3
    );
    let reads = captured.read(captured.coarse()).unwrap();
    assert_grid(&[reads.current(), reads.future()], [0, 0], 1);
    assert_eq!(
        plan.capture(fine, rational(5, 1), ZERO).unwrap_err(),
        PlanarLoopObservationError::Tolerance
    );

    let stale = loop_capture_plan(&remap, one, ZERO, PlanarLoopRetention::CoarseOnly);
    assert_eq!(
        stale.capture(fine, charge, ZERO).unwrap_err(),
        PlanarLoopObservationError::FineMidpointGauss
    );
}

#[test]
fn loop_capture_checks_original_wave_mass_and_the_supplied_coarse_step() {
    let remap = annulus();
    let mut contaminated = MIDPOINT_CHANGE;
    for (row, &edge) in FINE_EDGES.iter().enumerate() {
        if edge[1] == MIDPOINT {
            contaminated[row] += 360;
        }
    }
    assert!(matches!(
        remap.verify_loop_observation(
            rational(2, 1),
            ZERO,
            PlanarLoopRetention::Both,
            PlanarLoopObservationWitness {
                projected: &projection(),
                wave: &grid(contaminated, 360)
            }
        ),
        Err(PlanarLoopObservationError::WaveMass { .. })
    ));

    let mut coarse_seed = [0; COARSE_EDGES.len()];
    coarse_seed[edge_row(&COARSE_EDGES, [0, 4])] = 2;
    let [e0, e1] = electric_endpoints(coarse_seed, 1, 2);
    let b0 = grid([360, 0, 0, 0, 0, 0, 0, 106, -466], 53);
    let b1 = grid([-254, 0, 0, 0, 0, 0, 0, -106, 360], 53);
    let plan = loop_capture_plan(
        &remap,
        rational(2, 1),
        rational(-4, 1),
        PlanarLoopRetention::Both,
    );
    let captured = plan
        .capture(
            PlanarFineField {
                electric: &e0,
                magnetic: &b0,
            },
            rational(1000, 1),
            ZERO,
        )
        .unwrap();
    assert!(matches!(
        captured.read(captured.coarse()),
        Err(PlanarLoopObservationError::CoarseStep(
            PlanarTimeEdgeError::Ampere { .. }
        ))
    ));

    let projected = projection();
    let coarse_after = remap
        .verify(
            FULL_RADIUS,
            ZERO,
            PlanarWriteWitness {
                projected: &projected,
                correction: &projected,
            },
        )
        .unwrap()
        .apply(&e1, &b1)
        .unwrap();
    let reads = captured.read(&coarse_after).unwrap();
    assert_grid(&[reads.current(), reads.future()], [0, -18], 53);
    assert_grid(&[reads.squared_error_bound()], [0], 1);
}

#[test]
fn loop_word_replays_mixed_durations_from_one_affine_capture() {
    let remap = annulus();
    let durations = [rational(1, 1), rational(53, 90)];
    let hat = FINE_EDGES.map(|edge| i64::from(edge[1] == MIDPOINT));
    let electric: [[RationalValue; FINE_EDGES.len()]; 3] = [
        grid(
            std::array::from_fn(|i| 360 * hat[i] + MIDPOINT_CHANGE[i]),
            360,
        ),
        grid(
            std::array::from_fn(|i| 360 * 143 * hat[i] + 323 * MIDPOINT_CHANGE[i]),
            360 * 143,
        ),
        grid(
            std::array::from_fn(|i| 360 * hat[i] - MIDPOINT_CHANGE[i]),
            360,
        ),
    ];
    let magnetic = [
        grid([1, 0, 0, 0, 0, 0, 0, 0, -1], 1),
        grid([-90, 0, 0, 0, 0, 0, 0, 0, 90], 143),
        grid([-1, 0, 0, 0, 0, 0, 0, 0, 1], 1),
    ];
    let fields: [_; 3] = std::array::from_fn(|i| PlanarFineField {
        electric: &electric[i],
        magnetic: &magnetic[i],
    });
    let oracle = full_loop_time_edge(&remap);
    let [first, second] = std::array::from_fn(|i| {
        oracle
            .apply(PlanarVacuumStep {
                duration: durations[i],
                before: fields[i],
                after: fields[i + 1],
            })
            .unwrap()
    });
    let original = [
        first.before.value(),
        first.after_midpoint.value(),
        second.after_midpoint.value(),
    ];
    assert_grid(&original, [-143, -323, 143], 5720);

    let schedule = PlanarLoopWord {
        durations: &durations,
        prefixes: &[0, 1, 2],
    };
    let datum = rational(9, 2);
    let energy = rational(1223, 180);
    let one = rational(1, 1);
    let exact_plan =
        loop_word_plan(&remap, schedule, datum, PlanarLoopWordRetention::Both).unwrap();
    let exact = exact_plan.capture(fields[0], energy, ZERO).unwrap();
    let arrivals = copies_of_coarse::<2>(exact.coarse());
    assert_eq!(exact.retained_count(), 2);
    let estimates = exact.read(&arrivals).unwrap();
    let [initial, middle, last] = estimates.estimates() else {
        panic!("three declared reads")
    };
    assert_eq!([initial.prefix, middle.prefix, last.prefix], [0, 1, 2]);
    assert_grid(
        &[initial.value, middle.value, last.value],
        [-143, -323, 143],
        5720,
    );
    assert_grid(&[estimates.squared_error_bound()], [0], 1);

    let first_plan = loop_word_plan(
        &remap,
        schedule,
        datum,
        PlanarLoopWordRetention::One(&[one, ZERO, ZERO]),
    )
    .unwrap();
    assert_eq!(
        first_plan
            .capture(fields[0], energy, rational(1, 253))
            .unwrap_err(),
        PlanarLoopWordError::Observation(PlanarLoopObservationError::Tolerance),
    );
    let approx = first_plan
        .capture(fields[0], energy, rational(81, 20449))
        .unwrap();
    assert_eq!(approx.retained_count(), 1);
    let estimates = approx.read(&arrivals).unwrap();
    let [initial, middle, last] = estimates.estimates() else {
        panic!("three declared reads")
    };
    assert_grid(
        &[initial.value, middle.value, last.value],
        [-143, 37, 143],
        5720,
    );
    assert_grid(&[estimates.squared_error_bound()], [81], 20449);

    // The signed combination of prefixes one and two cancels the electric wave.
    let mixed_plan = loop_word_plan(
        &remap,
        schedule,
        datum,
        PlanarLoopWordRetention::One(&[ZERO, rational(143, 1), rational(-37, 1)]),
    )
    .unwrap();
    let mixed = mixed_plan
        .capture(fields[0], energy, rational(42267, 32718400))
        .unwrap();
    assert_eq!(mixed.retained_count(), 1);
    let estimates = mixed.read(&arrivals).unwrap();
    let [initial, middle, last] = estimates.estimates() else {
        panic!("three declared reads")
    };
    assert_grid(
        &[initial.value, middle.value, last.value],
        [0, -360, 0],
        5720,
    );
    for [middle, last] in [[original[1], original[2]], [middle.value, last.value]] {
        let middle_denominator = i128::from(middle.denominator.get());
        let last_denominator = i128::from(last.denominator.get());
        assert_eq!(
            143 * i128::from(middle.numerator) * last_denominator
                - 37 * i128::from(last.numerator) * middle_denominator,
            -9 * middle_denominator * last_denominator,
        );
    }

    let reverse = [durations[1], durations[0]];
    let reversed = loop_word_plan(
        &remap,
        PlanarLoopWord {
            durations: &reverse,
            ..schedule
        },
        datum,
        PlanarLoopWordRetention::Both,
    )
    .unwrap();
    let estimates = reversed
        .capture(fields[0], energy, ZERO)
        .unwrap()
        .read(&arrivals)
        .unwrap();
    let [_, middle, last] = estimates.estimates() else {
        panic!("three declared reads")
    };
    assert_grid(&[middle.value, last.value], [-397, 143], 5720);
}

#[test]
fn loop_word_joint_tolerance_charges_every_declared_prefix() {
    let remap = annulus();
    let durations = [rational(1, 1), rational(53, 90)];
    let energy = rational(1, 1);
    let electric = grid(MIDPOINT_CHANGE, 200);
    let fine = PlanarFineField {
        electric: &electric,
        magnetic: &[ZERO; FINE_FACE_COUNT],
    };
    let one_read_tolerance = rational(9, 4240);
    for prefix in 0..=2 {
        let plan = loop_word_plan(
            &remap,
            PlanarLoopWord {
                durations: &durations,
                prefixes: &[prefix],
            },
            ZERO,
            PlanarLoopWordRetention::CoarseOnly,
        )
        .unwrap();
        assert!(plan.capture(fine, energy, one_read_tolerance).is_ok());
    }
    let all = PlanarLoopWord {
        durations: &durations,
        prefixes: &[0, 1, 2],
    };
    let plan = loop_word_plan(&remap, all, ZERO, PlanarLoopWordRetention::CoarseOnly).unwrap();
    // The two diagonal slacks are positive at 1/225, but the determinant fails.
    assert_eq!(
        plan.capture(fine, energy, rational(1, 225)).unwrap_err(),
        PlanarLoopWordError::Observation(PlanarLoopObservationError::Tolerance),
    );
    let capture = plan.capture(fine, energy, rational(1, 220)).unwrap();
    let estimates = capture
        .read(&copies_of_coarse::<2>(capture.coarse()))
        .unwrap();
    assert_eq!(capture.retained_count(), 0);
    assert!(
        estimates
            .estimates()
            .iter()
            .all(|estimate| estimate.value.numerator == 0)
    );

    let endpoints = PlanarLoopWord {
        prefixes: &[0, 2],
        ..all
    };
    let one = rational(1, 1);
    let opposite = loop_word_plan(
        &remap,
        endpoints,
        ZERO,
        PlanarLoopWordRetention::One(&[one, one]),
    );
    assert_eq!(
        opposite.unwrap_err(),
        PlanarLoopWordError::Observation(PlanarLoopObservationError::RedundantRead)
    );
    let plan = loop_word_plan(
        &remap,
        endpoints,
        ZERO,
        PlanarLoopWordRetention::One(&[one, ZERO]),
    )
    .unwrap();
    let capture = plan.capture(fine, energy, ZERO).unwrap();
    let estimates = capture
        .read(&copies_of_coarse::<2>(capture.coarse()))
        .unwrap();
    let [first, last] = estimates.estimates() else {
        panic!("two declared reads")
    };
    assert_eq!([first.prefix, last.prefix], [0, 2]);
    assert_grid(&[first.value, last.value], [-9, 9], 200);
}

#[test]
fn loop_word_checks_an_unobserved_midpoint_from_the_actual_predecessor() {
    let remap = annulus();
    // For the coarse flux q=(-67/8,-17/2) on faces 3 and 4, the
    // electric response v has entries -3 and 4 on [2,3] and [5,6].
    // Apply the signed Cayley numerators for durations 2 and 1 to (0,q).
    let coarse = |scale: i64, b3, b4| {
        let mut electric = vec![ZERO; COARSE_EDGES.len()];
        electric[edge_row(&COARSE_EDGES, [2, 3])] = rational(-3 * scale, 2);
        electric[edge_row(&COARSE_EDGES, [5, 6])] = rational(4 * scale, 2);
        PlanarCoarseField {
            electric,
            magnetic: grid([0, 0, 0, b3, b4, 0, 0, 0], 8).to_vec(),
        }
    };
    let initial = coarse(-3, -51, -56);
    let arrivals = [coarse(1, -83, -80), coarse(3, -51, -56)];
    let mut electric = [ZERO; FINE_EDGES.len()];
    for edge in [[2, 3], [5, 6]] {
        electric[edge_row(&FINE_EDGES, edge)] = initial.electric[edge_row(&COARSE_EDGES, edge)];
    }
    let mut magnetic = [ZERO; FINE_FACE_COUNT];
    magnetic[..CELLS.len()].copy_from_slice(&initial.magnetic);
    let plan = loop_word_plan(
        &remap,
        PlanarLoopWord {
            durations: &[rational(2, 1), rational(1, 1)],
            prefixes: &[0, 2],
        },
        ZERO,
        PlanarLoopWordRetention::CoarseOnly,
    )
    .unwrap();
    let capture = plan
        .capture(
            PlanarFineField {
                electric: &electric,
                magnetic: &magnetic,
            },
            rational(4177, 32),
            ZERO,
        )
        .unwrap();
    let estimates = capture.read(&arrivals).unwrap();
    let [first, last] = estimates.estimates() else {
        panic!("two declared reads")
    };
    assert_eq!([first.prefix, last.prefix], [0, 2]);
    assert_grid(&[first.value, last.value], [-6, 6], 1);
    assert_eq!(
        capture.read(&arrivals[..1]).unwrap_err(),
        PlanarLoopWordError::ArrivalCount {
            expected: 2,
            actual: 1
        },
    );
    let stale = [initial, coarse(3, -51, -56)];
    assert!(matches!(
        capture.read(&stale),
        Err(PlanarLoopWordError::Midpoint { prefix: 1, .. }),
    ));
    let stale = copies_of_coarse::<2>(&arrivals[0]);
    assert!(matches!(
        capture.read(&stale),
        Err(PlanarLoopWordError::Midpoint {
            prefix: 2,
            error: PlanarTimeEdgeError::Ampere { .. }
        }),
    ));
    let mut malformed = arrivals;
    malformed[1].magnetic.pop();
    assert_eq!(
        capture.read(&malformed).unwrap_err(),
        PlanarLoopWordError::Lift {
            prefix: 2,
            error: PlanarLoopObservationError::CoarseMagneticShape,
        },
    );
}

#[test]
fn loop_word_reads_a_sparse_three_step_declaration() {
    let remap = annulus();
    let schedule = PlanarLoopWord {
        durations: &[rational(1, 1), rational(53, 90), rational(2, 1)],
        prefixes: &[1, 3],
    };
    let plan = loop_word_plan(&remap, schedule, ZERO, PlanarLoopWordRetention::Both).unwrap();
    let pulse = grid([1, 0, 0, 0, 0, 0, 0, 0, -1], 1);
    let capture = plan
        .capture(
            PlanarFineField {
                electric: &[ZERO; FINE_EDGES.len()],
                magnetic: &pulse,
            },
            rational(2, 1),
            ZERO,
        )
        .unwrap();
    let estimates = capture
        .read(&copies_of_coarse::<3>(capture.coarse()))
        .unwrap();
    let [first, third] = estimates.estimates() else {
        panic!("two declared reads")
    };
    assert_eq!([first.prefix, third.prefix], [1, 3]);
    assert_grid(&[first.value], [-9], 143);
    assert_grid(&[third.value], [18], 413);
}

#[test]
fn loop_word_validates_the_schedule_and_admits_prefix_zero() {
    let remap = annulus();
    let one = rational(1, 1);
    for (durations, prefixes, error) in [
        (
            &[one][..],
            &[0, 0][..],
            PlanarLoopWordError::InvalidPrefix {
                index: 1,
                prefix: 0,
            },
        ),
        (
            &[one][..],
            &[2][..],
            PlanarLoopWordError::InvalidPrefix {
                index: 0,
                prefix: 2,
            },
        ),
        (&[one][..], &[][..], PlanarLoopWordError::NoPrefixes),
        (
            &[one, ZERO][..],
            &[0][..],
            PlanarLoopWordError::NonPositiveDuration { prefix: 2 },
        ),
        (
            &[one; PlanarLoopWord::MAX_STEPS + 1][..],
            &[0][..],
            PlanarLoopWordError::WordLength {
                steps: PlanarLoopWord::MAX_STEPS + 1,
            },
        ),
    ] {
        let schedule = PlanarLoopWord {
            durations,
            prefixes,
        };
        assert_eq!(
            loop_word_plan(&remap, schedule, ZERO, PlanarLoopWordRetention::CoarseOnly)
                .unwrap_err(),
            error,
        );
    }
    let schedule = PlanarLoopWord {
        durations: &[],
        prefixes: &[0],
    };
    assert_eq!(
        loop_word_plan(&remap, schedule, ZERO, PlanarLoopWordRetention::One(&[])).unwrap_err(),
        PlanarLoopWordError::WeightCount {
            expected: 1,
            actual: 0
        },
    );
    let plan = loop_word_plan(&remap, schedule, ZERO, PlanarLoopWordRetention::CoarseOnly).unwrap();
    let zero = PlanarFineField {
        electric: &[ZERO; FINE_EDGES.len()],
        magnetic: &[ZERO; FINE_FACE_COUNT],
    };
    let capture = plan.capture(zero, ZERO, ZERO).unwrap();
    let estimates = capture.read(&[]).unwrap();
    let [initial] = estimates.estimates() else {
        panic!("prefix zero only")
    };
    assert_eq!(initial.prefix, 0);
    assert_grid(&[initial.value], [0], 1);
    let hidden_wave = PlanarFineField {
        electric: &grid(MIDPOINT_CHANGE, 360),
        magnetic: &[ZERO; FINE_FACE_COUNT],
    };
    assert_eq!(
        plan.capture(hidden_wave, ZERO, ZERO).unwrap_err(),
        PlanarLoopWordError::Observation(PlanarLoopObservationError::EnergyBudget),
    );
    let wide_tolerance = rational((1 << 62) - 1, 1 << 63);
    assert_eq!(
        plan.capture(zero, one, wide_tolerance).unwrap_err(),
        PlanarLoopWordError::Observation(PlanarLoopObservationError::Arithmetic),
    );
}

#[test]
fn loop_word_replays_the_maximum_schedule() {
    let remap = annulus();
    let pair = [rational(1, 1), rational(53, 90)];
    let durations: [_; PlanarLoopWord::MAX_STEPS] = std::array::from_fn(|i| pair[i % 2]);
    let prefixes: [_; PlanarLoopWord::MAX_STEPS + 1] = std::array::from_fn(|i| i);
    let schedule = PlanarLoopWord {
        durations: &durations,
        prefixes: &prefixes,
    };
    let plan = loop_word_plan(&remap, schedule, ZERO, PlanarLoopWordRetention::Both).unwrap();
    let fine = PlanarFineField {
        electric: &grid(MIDPOINT_CHANGE, 360),
        magnetic: &[ZERO; FINE_FACE_COUNT],
    };
    let capture = plan.capture(fine, rational(53, 180), ZERO).unwrap();
    let arrivals = copies_of_coarse::<{ PlanarLoopWord::MAX_STEPS }>(capture.coarse());
    let estimates = capture.read(&arrivals).unwrap();
    assert_eq!(estimates.estimates().len(), prefixes.len());
    assert_grid(&[estimates.squared_error_bound()], [0], 1);
    // Each complementary pair negates the hidden state.
    let numerators = [-143, 37, 143, -37];
    for (prefix, estimate) in estimates.estimates().iter().enumerate() {
        assert_eq!(estimate.prefix, prefix);
        assert_grid(&[estimate.value], [numerators[prefix % 4]], 5720);
    }
}

#[test]
fn radius_zero_accepts_the_sharp_budget() {
    let remap = annulus();
    let witness = PlanarWriteWitness {
        projected: &projection(),
        correction: &[[ZERO; 2]; COARSE_EDGES.len()],
    };

    // Only the split edge is writable. Its parent curl forces its correction
    // to vanish in both columns, so the zero correction is the only choice.
    assert!(remap.verify(0, rational(44, 53), witness).is_ok());
    assert_eq!(
        remap.verify(0, rational(4, 5), witness).err(),
        Some(PlanarWriteError::Budget),
    );
}

#[test]
fn unit_gain_midpoint_hat_gradient_has_nonzero_coarse_period() {
    let remap = annulus();
    let projected = projection();
    let old_edge_integration = remap
        .verify(
            0,
            rational(44, 53),
            PlanarWriteWitness {
                projected: &projected,
                correction: &[[ZERO; 2]; COARSE_EDGES.len()],
            },
        )
        .unwrap();
    let fine = midpoint_hat_gradient(&remap);
    let flux = [ZERO; FINE_FACE_COUNT];
    let old_traces = old_edge_integration.apply(&fine, &flux).unwrap();
    assert!(old_traces.electric.iter().all(|value| value.numerator == 0));

    let fully_released = *remap.write_release_layers().iter().max().unwrap();
    let verified = remap
        .verify(
            fully_released,
            ZERO,
            PlanarWriteWitness {
                projected: &projected,
                correction: &projected,
            },
        )
        .unwrap();
    let coarse = verified.apply(&fine, &flux).unwrap();
    for cell in CELLS {
        let [a, b, c] = cell.vertices;
        assert_eq!(
            circulation_on_grid(remap.coarse_edges(), &coarse.electric, &[a, b, c, a], 8),
            0,
        );
    }
    assert_eq!(
        circulation_on_grid(remap.coarse_edges(), &coarse.electric, &INNER_CYCLE, 8),
        -3,
    );
}

#[test]
fn radius_one_compares_copy_only_and_period_preserving_witnesses() {
    let remap = annulus();
    // The minimum with only the exterior copy constraint gives these rows.
    let correction = [896, 0, -592, 0, 0, -1488, 0, 0, 0, 0, 0, 0, 1488, 592, 0, 0]
        .map(|n| [rational(2 * n, 13053), rational(n, 13053)]);
    let witness = PlanarWriteWitness {
        projected: &projection(),
        correction: &correction,
    };
    let copy_budget = rational(99924, 230603);
    let copy_only = remap.verify(1, copy_budget, witness).unwrap();
    assert_eq!(
        remap.verify(1, rational(2, 5), witness).err(),
        Some(PlanarWriteError::Budget),
    );

    // The full projection would write the protected edge (0, 3).
    assert_eq!(
        remap
            .verify(
                1,
                ZERO,
                PlanarWriteWitness {
                    correction: witness.projected,
                    ..witness
                },
            )
            .err(),
        Some(PlanarWriteError::ExteriorWrite { edge: 1 }),
    );

    // Requiring zero inner period makes the two writable closed coordinates
    // equal. At their common optimum of -16/79, the split-edge terms cancel.
    let preserving_correction = [0, 0, -16, 0, 0, -16, 0, 0, 0, 0, 0, 0, 16, 16, 0, 0]
        .map(|n| [rational(2 * n, 237), rational(n, 237)]);
    let preserving_witness = PlanarWriteWitness {
        correction: &preserving_correction,
        ..witness
    };
    assert_eq!(
        remap.verify(1, copy_budget, preserving_witness).err(),
        Some(PlanarWriteError::Budget),
    );
    let preserving = remap
        .verify(1, rational(2068, 4187), preserving_witness)
        .unwrap();

    let mut fine = midpoint_hat_gradient(&remap);
    let flux = [ZERO; FINE_FACE_COUNT];
    let copy_only_result = copy_only.apply(&fine, &flux).unwrap();
    let preserving_result = preserving.apply(&fine, &flux).unwrap();
    assert_eq!(
        circulation_on_grid(
            remap.coarse_edges(),
            &copy_only_result.electric,
            &INNER_CYCLE,
            4351,
        ),
        896,
    );
    assert_eq!(
        circulation_on_grid(
            remap.coarse_edges(),
            &preserving_result.electric,
            &INNER_CYCLE,
            79,
        ),
        0,
    );

    for detail_edges in [&[[4, MIDPOINT]][..], &[[0, MIDPOINT], [1, MIDPOINT]][..]] {
        let mut detail = vec![ZERO; remap.fine_edges().len()];
        for &edge in detail_edges {
            detail[edge_row(remap.fine_edges(), edge)] = rational(1, 1);
        }
        let result = preserving.apply(&detail, &flux).unwrap();
        assert_eq!(
            circulation_on_grid(remap.coarse_edges(), &result.electric, &INNER_CYCLE, 237),
            circulation_on_grid(remap.fine_edges(), &detail, &INNER_CYCLE, 237),
        );
    }

    let protected = [6, 7];
    let signed_input = rational(-6, 10);
    fine[edge_row(remap.fine_edges(), protected)] = signed_input;
    let result = copy_only.apply(&fine, &flux).unwrap();
    let copy = result.electric[edge_row(remap.coarse_edges(), protected)];
    assert_eq!(
        (copy.numerator, copy.denominator),
        (signed_input.numerator, signed_input.denominator),
    );
}

#[test]
fn annulus_time_edges_preserve_their_distinct_observations_at_sharp_gain() {
    let remap = annulus();
    let projected = projection();
    let loop_correction = annulus_correction(LOOP_WEIGHTS);
    let harmonic_correction = annulus_correction(HARMONIC_WEIGHTS);
    let loop_write = PlanarWriteWitness {
        projected: &projected,
        correction: &loop_correction,
    };
    let harmonic_write = PlanarWriteWitness {
        correction: &harmonic_correction,
        ..loop_write
    };
    let harmonic = PlanarHarmonicWitness {
        coarse: &grid(COARSE_HARMONIC, COARSE_HARMONIC_DENOMINATOR),
        fine: &grid(FINE_HARMONIC, FINE_HARMONIC_DENOMINATOR),
    };
    let loop_edge = remap
        .verify_loop_time_edge(FULL_RADIUS, LOOP_EXCESS, loop_write)
        .unwrap();
    let harmonic_edge = remap
        .verify_harmonic_time_edge(FULL_RADIUS, HARMONIC_EXCESS, harmonic_write, harmonic)
        .unwrap();
    let parts = |v: RationalValue| (v.numerator, v.denominator);
    assert_eq!(parts(loop_edge.excess()), parts(LOOP_EXCESS));
    assert_eq!(parts(harmonic_edge.excess()), parts(HARMONIC_EXCESS));
    let halo_error = Some(PlanarTimeEdgeError::Write(
        PlanarWriteError::ExteriorWrite { edge: 1 },
    ));
    assert_eq!(
        remap
            .verify_loop_time_edge(1, LOOP_EXCESS, loop_write)
            .err(),
        halo_error,
    );
    assert_eq!(
        remap
            .verify_harmonic_time_edge(1, HARMONIC_EXCESS, harmonic_write, harmonic)
            .err(),
        halo_error,
    );
    let budget_error = Some(PlanarTimeEdgeError::Write(PlanarWriteError::Budget));
    assert_eq!(
        remap
            .verify_loop_time_edge(
                FULL_RADIUS,
                rational(3_155_771_915, 1_134_075_733_709),
                loop_write
            )
            .err(),
        budget_error,
    );
    assert_eq!(
        remap
            .verify_harmonic_time_edge(
                FULL_RADIUS,
                rational(286_888_355, 106_988_276_765),
                harmonic_write,
                harmonic,
            )
            .err(),
        budget_error,
    );

    let [e0, e1] = electric_endpoints(COARSE_HARMONIC, COARSE_HARMONIC_DENOMINATOR, 1);
    let b0 = grid([143, 0, 0, 0, 0, 0, 0, 0, -143], 53);
    let b1 = grid([-37, 0, 0, 0, 0, 0, 0, 0, 37], 53);
    let fine_denominator = 2 * 53 * COARSE_HARMONIC_DENOMINATOR;
    assert_eq!(
        circulation_on_grid(&FINE_EDGES, &e1, &[0, MIDPOINT, 4, 0], fine_denominator),
        360 * (fine_denominator / 53),
    );
    assert_eq!(
        circulation_on_grid(
            &FINE_EDGES,
            &e1,
            &[MIDPOINT, 1, 4, MIDPOINT],
            fine_denominator
        ),
        -360 * (fine_denominator / 53),
    );

    let step = PlanarVacuumStep {
        duration: rational(1, 1),
        before: PlanarFineField {
            electric: &e0,
            magnetic: &b0,
        },
        after: PlanarFineField {
            electric: &e1,
            magnetic: &b1,
        },
    };
    let loop_result: PlanarTimeEdgeResult<PlanarLoopCirculation> = loop_edge.apply(step).unwrap();
    let harmonic_result: PlanarTimeEdgeResult<PlanarHarmonicAmplitude> =
        harmonic_edge.apply(step).unwrap();
    assert_grid(
        &[
            loop_result.before.value(),
            loop_result.after_midpoint.value(),
            loop_result.after_coarsening.value(),
        ],
        [53, 44, 44],
        53,
    );
    assert_grid(
        &[
            harmonic_result.before.value(),
            harmonic_result.after_midpoint.value(),
            harmonic_result.after_coarsening.value(),
        ],
        [1, 1, 1],
        1,
    );
    assert_grid(
        &loop_result.coarse.electric,
        COARSE_HARMONIC.map(|n| 44 * n),
        53 * COARSE_HARMONIC_DENOMINATOR,
    );
    assert_grid(
        &harmonic_result.coarse.electric,
        COARSE_HARMONIC,
        COARSE_HARMONIC_DENOMINATOR,
    );
    for coarse in [&loop_result.coarse, &harmonic_result.coarse] {
        assert_grid(&coarse.magnetic, [0; CELLS.len()], 1);
    }

    let stationary = PlanarFineField {
        electric: harmonic.fine,
        magnetic: &[ZERO; FINE_FACE_COUNT],
    };
    let step = PlanarVacuumStep {
        before: stationary,
        after: stationary,
        ..step
    };
    let loop_result = loop_edge.apply(step).unwrap();
    let harmonic_result = harmonic_edge.apply(step).unwrap();
    assert_grid(
        &[
            loop_result.before.value(),
            loop_result.after_midpoint.value(),
            loop_result.after_coarsening.value(),
            harmonic_result.before.value(),
            harmonic_result.after_midpoint.value(),
            harmonic_result.after_coarsening.value(),
        ],
        [1; 6],
        1,
    );
}

#[test]
fn annulus_time_return_preserves_nonzero_curl_and_signed_flux() {
    let remap = annulus();
    let loop_edge = full_loop_time_edge(&remap);

    // The fixed trace on [0, 4] contributes -1 curl to each child and +2 in cell 7.
    let mut coarse_seed = [0; COARSE_EDGES.len()];
    coarse_seed[edge_row(&COARSE_EDGES, [0, 4])] = 2;
    let [e0, e1] = electric_endpoints(coarse_seed, 1, 2);
    let b0 = grid([360, 0, 0, 0, 0, 0, 0, 106, -466], 53);
    let b1 = grid([-254, 0, 0, 0, 0, 0, 0, -106, 360], 53);
    let result = loop_edge
        .apply(PlanarVacuumStep {
            duration: rational(2, 1),
            before: PlanarFineField {
                electric: &e0,
                magnetic: &b0,
            },
            after: PlanarFineField {
                electric: &e1,
                magnetic: &b1,
            },
        })
        .unwrap();
    assert_grid(
        &[
            result.before.value(),
            result.after_midpoint.value(),
            result.after_coarsening.value(),
        ],
        [0, -18, -18],
        53,
    );
    let coarse_denominator = 53 * COARSE_HARMONIC_DENOMINATOR;
    assert_eq!(
        CELLS.map(|cell| {
            let [a, b, c] = cell.vertices;
            circulation_on_grid(
                &COARSE_EDGES,
                &result.coarse.electric,
                &[a, b, c, a],
                coarse_denominator,
            )
        }),
        [-2, 0, 0, 0, 0, 0, 0, 2].map(|n| n * coarse_denominator),
    );
    assert_grid(&result.coarse.magnetic, [2, 0, 0, 0, 0, 0, 0, -2], 1);
}

#[test]
fn annulus_midpoint_uses_magnetic_weight_divided_by_child_area() {
    let vertices = VERTICES.map(|point| point.map(|coordinate| 2 * coordinate));
    let cells = CELLS.map(|cell| PlanarWhitneyTriangle {
        magnetic: rational(8, 1),
        ..cell
    });
    let remap = register_annulus(&vertices, &cells);
    let loop_edge = full_loop_time_edge(&remap);

    // The child area is 4. At duration 1 the weight 8 doubles the electric increment.
    let [e0, e1] = electric_endpoints(COARSE_HARMONIC, COARSE_HARMONIC_DENOMINATOR, 2);
    let b0 = grid([233, 0, 0, 0, 0, 0, 0, 0, -233], 53);
    let b1 = grid([-127, 0, 0, 0, 0, 0, 0, 0, 127], 53);
    let step = PlanarVacuumStep {
        duration: rational(1, 1),
        before: PlanarFineField {
            electric: &e0,
            magnetic: &b0,
        },
        after: PlanarFineField {
            electric: &e1,
            magnetic: &b1,
        },
    };
    let result = loop_edge.apply(step).unwrap();
    assert_grid(
        &[
            result.before.value(),
            result.after_midpoint.value(),
            result.after_coarsening.value(),
        ],
        [53, 35, 35],
        53,
    );

    let [_, old_e1] = electric_endpoints(COARSE_HARMONIC, COARSE_HARMONIC_DENOMINATOR, 1);
    let old_b0 = grid([143, 0, 0, 0, 0, 0, 0, 0, -143], 53);
    let old_b1 = grid([-37, 0, 0, 0, 0, 0, 0, 0, 37], 53);
    let unit_mass_step = PlanarVacuumStep {
        before: PlanarFineField {
            electric: &e0,
            magnetic: &old_b0,
        },
        after: PlanarFineField {
            electric: &old_e1,
            magnetic: &old_b1,
        },
        ..step
    };
    assert_eq!(
        loop_edge.apply(unit_mass_step).err(),
        Some(PlanarTimeEdgeError::Ampere {
            edge: edge_row(&FINE_EDGES, [0, 4])
        }),
    );
}

#[test]
fn annulus_midpoint_uses_each_inherited_faces_magnetic_weight() {
    let mut cells = CELLS;
    cells[3].magnetic = rational(3, 1);
    let remap = register_annulus(&VERTICES, &cells);
    let loop_edge = full_loop_time_edge(&remap);

    // At duration 1/2 the original electric mass gives midpoint intensities
    // -67/6 and -17/2 on the unchanged faces 3 and 4.
    let e0 = [ZERO; FINE_EDGES.len()];
    let mut e1 = e0;
    e1[edge_row(&FINE_EDGES, [2, 3])] = rational(-3, 1);
    e1[edge_row(&FINE_EDGES, [5, 6])] = rational(4, 1);
    let b0 = grid([0, 0, 0, -146, -417, 0, 0, 0, 0], 24);
    let b1 = grid([0, 0, 0, -122, -399, 0, 0, 0, 0], 24);
    let step = PlanarVacuumStep {
        duration: rational(1, 2),
        before: PlanarFineField {
            electric: &e0,
            magnetic: &b0,
        },
        after: PlanarFineField {
            electric: &e1,
            magnetic: &b1,
        },
    };
    let result = loop_edge.apply(step).unwrap();
    assert_grid(&[result.after_coarsening.value()], [4], 1);
    assert_grid(&result.coarse.magnetic, [0, 0, 0, -122, -399, 0, 0, 0], 24);

    let unit_weight = annulus();
    assert_eq!(
        full_loop_time_edge(&unit_weight).apply(step).err(),
        Some(PlanarTimeEdgeError::Ampere {
            edge: edge_row(&FINE_EDGES, [2, 5])
        }),
    );
}

#[test]
fn annulus_time_edge_follows_the_two_subedges_of_a_split_inner_loop() {
    let remap = register_annulus(&INNER_SPLIT_VERTICES, &INNER_SPLIT_CELLS);
    let loop_edge = full_loop_time_edge(&remap);

    // Each child's boundary traverses a subedge from 1 toward 0, giving curl -1/2.
    let mut electric = [ZERO; FINE_EDGES.len()];
    electric[edge_row(&FINE_EDGES, [0, MIDPOINT])] = rational(1, 2);
    electric[edge_row(&FINE_EDGES, [1, MIDPOINT])] = rational(-1, 2);
    assert_eq!(
        circulation_on_grid(&FINE_EDGES, &electric, &[0, MIDPOINT, 1, 2, 3, 0], 2),
        2
    );
    let exterior_cycle = INNER_CYCLE;
    assert_eq!(
        circulation_on_grid(&FINE_EDGES, &electric, &exterior_cycle, 2),
        0
    );

    let b0 = grid([-1, 0, 0, 0, 0, 0, 0, 0, -1], 2);
    let b1 = grid([1, 0, 0, 0, 0, 0, 0, 0, 1], 2);
    let result = loop_edge
        .apply(PlanarVacuumStep {
            duration: rational(2, 1),
            before: PlanarFineField {
                electric: &electric,
                magnetic: &b0,
            },
            after: PlanarFineField {
                electric: &electric,
                magnetic: &b1,
            },
        })
        .unwrap();
    assert_grid(
        &[
            result.before.value(),
            result.after_midpoint.value(),
            result.after_coarsening.value(),
        ],
        [1; 3],
        1,
    );
    let mut expected_electric = [0; COARSE_EDGES.len()];
    expected_electric[edge_row(&COARSE_EDGES, [0, 1])] = 1;
    assert_grid(&result.coarse.electric, expected_electric, 1);
    assert_grid(&result.coarse.magnetic, [1, 0, 0, 0, 0, 0, 0, 0], 1);
}

#[test]
fn annulus_time_edge_rejects_swapped_observations_and_coarse_gauss_defect() {
    let remap = annulus();
    let projected = projection();
    let loop_correction = annulus_correction(LOOP_WEIGHTS);
    let harmonic_correction = annulus_correction(HARMONIC_WEIGHTS);
    let loop_write = PlanarWriteWitness {
        projected: &projected,
        correction: &loop_correction,
    };
    let harmonic_write = PlanarWriteWitness {
        correction: &harmonic_correction,
        ..loop_write
    };
    let harmonic = PlanarHarmonicWitness {
        coarse: &grid(COARSE_HARMONIC, COARSE_HARMONIC_DENOMINATOR),
        fine: &grid(FINE_HARMONIC, FINE_HARMONIC_DENOMINATOR),
    };
    let observation_error = Some(PlanarTimeEdgeError::ObservationDetail { detail: 0 });
    assert_eq!(
        remap
            .verify_loop_time_edge(FULL_RADIUS, HARMONIC_EXCESS, harmonic_write)
            .err(),
        observation_error,
    );
    assert_eq!(
        remap
            .verify_harmonic_time_edge(FULL_RADIUS, LOOP_EXCESS, loop_write, harmonic)
            .err(),
        observation_error,
    );
    assert_eq!(
        remap
            .verify_harmonic_time_edge(
                FULL_RADIUS,
                HARMONIC_EXCESS,
                harmonic_write,
                PlanarHarmonicWitness {
                    fine: &[ZERO; FINE_EDGES.len()],
                    ..harmonic
                },
            )
            .err(),
        Some(PlanarTimeEdgeError::HarmonicPeriod {
            level: PlanarMeshLevel::Fine
        }),
    );

    // Add 1/120 of the vertex-zero hat gradient to the median correction.
    let mut gradient_correction = loop_correction;
    for (row, [tail, _]) in gradient_correction.iter_mut().zip(COARSE_EDGES) {
        if tail == 0 {
            row[0].numerator -= COARSE_HARMONIC_DENOMINATOR;
        }
    }
    let gradient_write = PlanarWriteWitness {
        correction: &gradient_correction,
        ..loop_write
    };
    let budget = rational(1, 1);
    remap.verify(FULL_RADIUS, budget, gradient_write).unwrap();
    assert_eq!(
        remap
            .verify_loop_time_edge(FULL_RADIUS, budget, gradient_write)
            .err(),
        Some(PlanarTimeEdgeError::CoarseGauss {
            vertex: 0,
            detail: 0
        }),
    );
}

#[test]
fn harmonic_time_edge_rejects_nonorthogonal_injected_representative() {
    let remap = annulus();
    let projected = projection();
    let write = PlanarWriteWitness {
        projected: &projected,
        correction: &projected,
    };
    remap.verify(FULL_RADIUS, ZERO, write).unwrap();

    // Injection preserves closedness and period. Its mass pairing with the
    // midpoint hat gradient is nonzero, so the fine field fails harmonic admission.
    let [injected, _] = electric_endpoints(COARSE_HARMONIC, COARSE_HARMONIC_DENOMINATOR, 0);
    let harmonic = PlanarHarmonicWitness {
        coarse: &grid(COARSE_HARMONIC, COARSE_HARMONIC_DENOMINATOR),
        fine: &injected,
    };
    assert_eq!(
        remap
            .verify_harmonic_time_edge(FULL_RADIUS, ZERO, write, harmonic)
            .err(),
        Some(PlanarTimeEdgeError::HarmonicGauss {
            level: PlanarMeshLevel::Fine,
            vertex: 0,
        }),
    );
}

#[test]
fn harmonic_time_edge_rejects_curl_active_representatives() {
    let remap = annulus();
    let projected = projection();
    let mass_projection = PlanarWriteWitness {
        projected: &projected,
        correction: &projected,
    };

    // The sparse vacuum increment divided by four has unit period and zero
    // Gauss pairing. These two fields are related by injection.
    let mut coarse = [ZERO; COARSE_EDGES.len()];
    let mut fine = [ZERO; FINE_EDGES.len()];
    for (edges, field) in [
        (COARSE_EDGES.as_slice(), coarse.as_mut_slice()),
        (FINE_EDGES.as_slice(), fine.as_mut_slice()),
    ] {
        field[edge_row(edges, [2, 3])] = rational(-3, 4);
        field[edge_row(edges, [5, 6])] = rational(1, 1);
    }
    assert_eq!(
        remap
            .verify_harmonic_time_edge(
                FULL_RADIUS,
                ZERO,
                mass_projection,
                PlanarHarmonicWitness {
                    coarse: &coarse,
                    fine: &fine,
                },
            )
            .err(),
        Some(PlanarTimeEdgeError::HarmonicCurl {
            level: PlanarMeshLevel::Coarse,
            cell: 3,
        }),
    );

    // Add the vacuum increment to the true fine harmonic field with
    // coefficient -energy(h)/80, then normalize to unit period. The resulting
    // mass row agrees with the loop writer on the original coarse harmonic row.
    let energy_numerator = 5_100_237_440;
    let numerators: [i64; FINE_EDGES.len()] = std::array::from_fn(|i| {
        4240 * FINE_HARMONIC[i] - 3 * energy_numerator * MIDPOINT_CHANGE[i]
    });
    let curl_active = grid(
        numerators,
        4240 * FINE_HARMONIC_DENOMINATOR + 27 * energy_numerator,
    );
    assert_eq!(
        remap
            .verify_harmonic_time_edge(
                FULL_RADIUS,
                LOOP_EXCESS,
                PlanarWriteWitness {
                    correction: &annulus_correction(LOOP_WEIGHTS),
                    ..mass_projection
                },
                PlanarHarmonicWitness {
                    coarse: &grid(COARSE_HARMONIC, COARSE_HARMONIC_DENOMINATOR),
                    fine: &curl_active,
                },
            )
            .err(),
        Some(PlanarTimeEdgeError::HarmonicCurl {
            level: PlanarMeshLevel::Fine,
            cell: 0,
        }),
    );
}

#[test]
fn annulus_time_edge_refuses_invalid_midpoint_steps() {
    let remap = annulus();
    let loop_edge = full_loop_time_edge(&remap);
    let electric = [ZERO; FINE_EDGES.len()];
    let mut magnetic = [ZERO; FINE_FACE_COUNT];
    magnetic[0] = rational(1, 1);
    let field = PlanarFineField {
        electric: &electric,
        magnetic: &magnetic,
    };
    let ampere = PlanarVacuumStep {
        duration: rational(1, 1),
        before: field,
        after: field,
    };
    assert_eq!(
        loop_edge
            .apply(PlanarVacuumStep {
                duration: ZERO,
                ..ampere
            })
            .err(),
        Some(PlanarTimeEdgeError::NonPositiveDuration),
    );
    assert_eq!(
        loop_edge
            .apply(PlanarVacuumStep {
                before: PlanarFineField {
                    electric: &[],
                    ..field
                },
                ..ampere
            })
            .err(),
        Some(PlanarTimeEdgeError::ElectricShape {
            endpoint: PlanarVacuumEndpoint::Before
        }),
    );
    assert_eq!(
        loop_edge
            .apply(PlanarVacuumStep {
                after: PlanarFineField {
                    magnetic: &[],
                    ..field
                },
                ..ampere
            })
            .err(),
        Some(PlanarTimeEdgeError::MagneticShape {
            endpoint: PlanarVacuumEndpoint::After
        }),
    );
    assert_eq!(
        loop_edge.apply(ampere).err(),
        Some(PlanarTimeEdgeError::Ampere {
            edge: edge_row(&FINE_EDGES, [0, 4])
        }),
    );

    let mut reversed = [ZERO; FINE_FACE_COUNT];
    reversed[0] = rational(-1, 1);
    let faraday = PlanarVacuumStep {
        duration: rational(1, 1),
        before: field,
        after: PlanarFineField {
            magnetic: &reversed,
            ..field
        },
    };
    assert_eq!(
        loop_edge.apply(faraday).err(),
        Some(PlanarTimeEdgeError::Faraday { cell: 0 })
    );
}
