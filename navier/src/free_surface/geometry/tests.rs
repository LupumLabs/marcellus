use super::*;

fn graph(height: [[f64; 2]; 3]) -> Graph {
    Graph::from_words(
        GraphWords {
            height: height.map(|pair| pair.map(f64::to_bits)),
            k0: (std::f64::consts::TAU / 32.0).to_bits(),
        },
        &mut Work::new(1),
    )
    .unwrap()
}

fn requirements() -> Requirements {
    Requirements::from_bits(0.001_f64.to_bits(), 0.001_f64.to_bits()).unwrap()
}

fn query(graph: Graph, direction: [f64; 3], cutoff: f64) -> Query {
    Query::new(
        graph,
        RayWords {
            origin: [0.0, 0.0, 2.0].map(f64::to_bits),
            direction: direction.map(f64::to_bits),
            cutoff: cutoff.to_bits(),
        },
        requirements(),
        &mut Work::new(1),
    )
    .unwrap()
}

fn checked(query: &Query) -> Receipt<'_> {
    let receipt = query.check(Limits::default(), &mut Work::new(1_000));
    let statistics = receipt.statistics();
    assert!(statistics.nodes <= u32::from(MAX_NODES));
    assert!(statistics.point_bundles <= 3 * statistics.nodes);
    assert!(statistics.phase_calls <= 3 * statistics.point_bundles);
    assert_eq!(
        statistics.batches,
        1 + statistics.nodes + statistics.point_bundles
    );
    receipt
}

#[test]
fn flat_nonunit_ray_keeps_parameter_and_includes_the_closed_cutoff() {
    let query = query(graph([[0.0; 2]; 3]), [1.5, 0.0, -0.00390625], 512.0);
    let receipt = checked(&query);
    let Outcome::First(first) = receipt.outcome() else {
        panic!("{:?}", receipt.outcome());
    };
    assert_eq!(first.parameter(), Enclosure::point(512 * SCALE));
    assert_eq!(
        first.normal(),
        [Enclosure::ZERO, Enclosure::ZERO, Enclosure::ONE]
    );
    assert_eq!(first.normal_chord_upper_q48(), 0);
    assert!(std::ptr::eq(receipt.query(), &query));

    let before = super::tests::query(*query.graph(), [1.5, 0.0, -0.00390625], 511.0);
    assert_eq!(checked(&before).outcome(), Outcome::Miss);
    assert_ne!(query.words(), before.words());
}

#[test]
fn height_exclusion_is_closed_and_works_for_up_horizontal_and_tiny_down() {
    let graph = graph([[0.06, 0.0], [0.025, 0.015], [0.02, -0.01]]);
    for direction in [
        [1.0, 0.0, 0.1],
        [1.0, 0.0, -0.0],
        [1.0, 0.0, -f64::from_bits(1)],
    ] {
        let query = query(graph, direction, 512.0);
        assert_eq!(checked(&query).outcome(), Outcome::Miss);
    }
    let short = query(graph, [1.0, 0.0, -1.0], 1.0);
    assert_eq!(checked(&short).outcome(), Outcome::Miss);
}

#[test]
fn snapshot_graph_uses_native_coefficients_once_and_keeps_source_words() {
    let parameters = response::Parameters::new([
        2.0,
        1_025.0,
        0.001_05,
        9.81,
        0.074,
        std::f64::consts::TAU / 32.0,
    ])
    .unwrap();
    let operator = response::Operator::new(parameters, response::VerticalOrder::STARTING).unwrap();
    let mut values = [response::ModeCoefficients::ZERO; 3];
    values[0].height = [0.06, 0.0];
    values[1].height = [0.025, 0.015];
    values[2].height = [0.02, -0.01];
    let producer = response::Producer::new(operator, values, 0.0).unwrap();
    let snapshot = producer.snapshot();
    let graph = Graph::from_snapshot(&snapshot, &mut Work::new(1)).unwrap();
    assert_eq!(graph.words().k0, parameters.bits()[5]);
    assert_eq!(
        graph.words().height,
        snapshot.height_phases().map(|pair| pair.map(f64::to_bits))
    );
    assert_eq!(graph.source(), Some(SnapshotSource { time: 0, steps: 0 }));
    let query = query(graph, [0.2, -0.1, -1.0], 512.0);
    let receipt = checked(&query);
    let Outcome::First(first) = receipt.outcome() else {
        panic!("{:?}", receipt.outcome());
    };
    assert!(first.parameter().width().unwrap() <= query.requirements.parameter);
    assert!(first.normal_chord_upper_q48() <= query.requirements.normal);
    assert_eq!(
        first.normal_chord_upper_q48(),
        first
            .normal()
            .iter()
            .map(|component| component.width().unwrap())
            .sum::<i128>()
    );
    assert!(first.normal()[2].lower_q48() > 0);
}

#[test]
fn malformed_words_and_unsupported_certification_are_distinct() {
    let mut words = graph([[0.0; 2]; 3]).words();
    words.height[1][0] = f64::NAN.to_bits();
    assert!(matches!(
        Graph::from_words(words, &mut Work::new(1)),
        Err(GeometryRefusal::Nonfinite(Field::Height {
            mode: 1,
            phase: 0
        }))
    ));
    words.height[1][0] = 0.2_f64.to_bits();
    assert_eq!(
        Graph::from_words(words, &mut Work::new(1)),
        Err(GeometryRefusal::Unsupported(Profile::HeightEnvelope))
    );
    words.height[1][0] = 0;
    words.k0 = (-1.0_f64).to_bits();
    assert_eq!(
        Graph::from_words(words, &mut Work::new(1)),
        Err(GeometryRefusal::Nonpositive(Field::Wavenumber))
    );
    assert!(matches!(
        Requirements::from_bits(f64::INFINITY.to_bits(), 1.0_f64.to_bits()),
        Err(GeometryRefusal::Nonfinite(Field::ParameterWidth))
    ));
    assert!(matches!(
        Requirements::from_bits(1, 1.0_f64.to_bits()),
        Err(GeometryRefusal::Unsupported(Profile::Tolerance))
    ));
    assert!(matches!(
        Requirements::from_bits(0.0_f64.to_bits(), 1.0_f64.to_bits()),
        Err(GeometryRefusal::Nonpositive(Field::ParameterWidth))
    ));

    let graph = graph([[0.0; 2]; 3]);
    let words = RayWords {
        origin: [0.0, 0.0, 2.0].map(f64::to_bits),
        direction: [0.0, 0.0, -1.0].map(f64::to_bits),
        cutoff: f64::from_bits(1.0_f64.to_bits() + 1).to_bits(),
    };
    assert!(matches!(
        Query::new(graph, words, requirements(), &mut Work::new(1)),
        Err(GeometryRefusal::Unsupported(Profile::ExactCutoffGrid))
    ));
}

#[test]
fn positive_fields_refuse_malformed_words_before_profile_bounds() {
    let mut words = graph([[0.0; 2]; 3]).words();
    let valid = 1.0_f64.to_bits();
    for word in [
        0_u64,
        (-0.0_f64).to_bits(),
        (1_u64 << 63) | 1,
        (-0.25_f64).to_bits(),
        (-1.0_f64).to_bits(),
        (-3.0_f64).to_bits(),
        (-513.0_f64).to_bits(),
        (-f64::MAX).to_bits(),
    ] {
        words.k0 = word;
        assert_eq!(
            Graph::from_words(words, &mut Work::new(1)),
            Err(GeometryRefusal::Nonpositive(Field::Wavenumber))
        );
        assert_eq!(
            Requirements::from_bits(word, valid),
            Err(GeometryRefusal::Nonpositive(Field::ParameterWidth))
        );
        assert_eq!(
            Requirements::from_bits(valid, word),
            Err(GeometryRefusal::Nonpositive(Field::NormalChord))
        );
    }
    for word in [
        f64::INFINITY.to_bits(),
        f64::NEG_INFINITY.to_bits(),
        f64::NAN.to_bits(),
        f64::NAN.to_bits() | (1_u64 << 63),
        0x7ff0_0000_0000_0001,
    ] {
        words.k0 = word;
        assert_eq!(
            Graph::from_words(words, &mut Work::new(1)),
            Err(GeometryRefusal::Nonfinite(Field::Wavenumber))
        );
        assert_eq!(
            Requirements::from_bits(word, valid),
            Err(GeometryRefusal::Nonfinite(Field::ParameterWidth))
        );
        assert_eq!(
            Requirements::from_bits(valid, word),
            Err(GeometryRefusal::Nonfinite(Field::NormalChord))
        );
    }
    words.k0 = 2.0_f64.to_bits();
    assert_eq!(
        Graph::from_words(words, &mut Work::new(1)),
        Err(GeometryRefusal::Unsupported(Profile::Wavenumber))
    );
    assert_eq!(
        Requirements::from_bits(513.0_f64.to_bits(), valid),
        Err(GeometryRefusal::Unsupported(Profile::Tolerance))
    );
    assert_eq!(
        Requirements::from_bits(valid, 3.0_f64.to_bits()),
        Err(GeometryRefusal::Unsupported(Profile::Tolerance))
    );
    assert_eq!(
        Requirements::from_bits((-513.0_f64).to_bits(), f64::NAN.to_bits()),
        Err(GeometryRefusal::Nonpositive(Field::ParameterWidth))
    );
    words.k0 = f64::NAN.to_bits();
    assert_eq!(
        Graph::from_words(words, &mut Work::new(0)),
        Err(GeometryRefusal::Work)
    );
}

#[test]
fn budgets_cancellation_and_normal_requirements_never_become_geometry_success() {
    let query = query(
        graph([[0.06, 0.0], [0.025, 0.015], [0.02, -0.01]]),
        [0.2, -0.1, -1.0],
        512.0,
    );
    let full = checked(&query);
    let spent = full.statistics().batches;
    assert!(matches!(full.outcome(), Outcome::First(_)));
    for allowance in 0..spent {
        let mut work = Work::new(allowance);
        let receipt = query.check(Limits::default(), &mut work);
        assert!(matches!(
            receipt.outcome(),
            Outcome::Unresolved {
                reason: UnresolvedReason::Refused(GeometryRefusal::Work),
                ..
            }
        ));
        assert_eq!(work.remaining(), 0);
    }
    let cancellation = Cancellation::default();
    cancellation.cancel();
    let mut work = Work::with_cancellation(100, &cancellation);
    assert!(matches!(
        query.check(Limits::default(), &mut work).outcome(),
        Outcome::Unresolved {
            reason: UnresolvedReason::Refused(GeometryRefusal::Cancelled),
            ..
        }
    ));
    assert_eq!(work.remaining(), 100);

    let strict = Requirements::from_bits(
        1.0_f64.to_bits(),
        (1.0_f64 / (1_u64 << 47) as f64).to_bits(),
    )
    .unwrap();
    let query = Query::new(query.graph, query.words, strict, &mut Work::new(1)).unwrap();
    assert!(matches!(
        checked(&query).outcome(),
        Outcome::Unresolved { .. }
    ));
}

fn reference_ray_fixture(height: [u64; 2], horizontal: [u64; 2], down: u64) -> Query {
    // The report used mathematical pi/16. This query deliberately uses the
    // native stored k0 instead, so every result rechecks the changed target.
    let graph = Graph::from_words(
        GraphWords {
            height: [[0; 2], [0; 2], height],
            k0: (std::f64::consts::TAU / 32.0).to_bits(),
        },
        &mut Work::new(1),
    )
    .unwrap();
    Query::new(
        graph,
        RayWords {
            origin: [0.0, 0.0, 2.0].map(f64::to_bits),
            direction: [horizontal[0], horizontal[1], down | (1_u64 << 63)],
            cutoff: 512.0_f64.to_bits(),
        },
        requirements(),
        &mut Work::new(1),
    )
    .unwrap()
}

#[test]
fn report_certified_near_miss_is_rechecked_for_native_k0_and_never_a_residual_hit() {
    let query = reference_ray_fixture(
        [0xbf8d_96d4_637a_371b, 0xbfc6_8d37_76e6_1c68],
        [0x3fdc_9f1a_caf0_f140, 0x3fec_9f1a_caf0_f140],
        0x3f6c_0781_45d4_a81b,
    );
    let receipt = checked(&query);
    assert_eq!(
        receipt.outcome(),
        Outcome::Miss,
        "{:?}",
        receipt.statistics()
    );
}

#[test]
fn rounded_tangent_or_unresolved_left_never_skips_to_the_later_crossing() {
    let query = reference_ray_fixture(
        [0xbfc5_a6a6_c6bf_54f1, 0x3faa_4cd1_ab2a_2ecf],
        [0x3fdc_9f0e_5350_1c8e, 0x3fec_9f0e_5350_1c8e],
        0x3f74_7ae1_47ae_147b,
    );
    let receipt = checked(&query);
    // Rounding all words and k0 does not preserve an exact analytic tangency.
    // Precision cannot establish the first contact, so the later root near
    // parameter362 cannot be promoted past the ambiguous prefix near350.
    let Outcome::Unresolved {
        excluded_before_q48,
        ..
    } = receipt.outcome()
    else {
        panic!("{:?}", receipt.outcome());
    };
    assert!(excluded_before_q48 < 351 * SCALE);
}

#[test]
fn scalar_ray_curvature_does_not_replace_full_normal_variation() {
    let graph = graph([[0.05, 0.0], [0.0, 0.0], [-0.05, 0.0]]);
    let query = query(graph, [1.0, 0.0, -0.01], 512.0);
    let mut work = Work::new(10);
    let first = kernel::point(&query.graph, &query.ray, 0, &mut work.meter).unwrap();
    let second = kernel::point(&query.graph, &query.ray, 4 * SCALE, &mut work.meter).unwrap();
    assert!(first.gradient[1].width().unwrap() < SCALE / 1_000_000);
    assert!(second.gradient[1].magnitude().unwrap() > SCALE / 1000);
    let rates = kernel::rates(&query.graph, &query.ray).unwrap();
    assert!(rates.gradient[1] > 0);
}

#[test]
fn fixed_layouts_and_declared_search_limits_are_bounded() {
    assert!(std::mem::size_of::<Graph>() <= 512);
    assert!(std::mem::size_of::<Query>() <= 1024);
    const { assert!(search::STACK_BYTES <= 4096) };
    assert!(Limits::new(MAX_NODES + 1, MAX_DEPTH).is_err());
    assert!(Limits::new(MAX_NODES, MAX_DEPTH + 1).is_err());
}
