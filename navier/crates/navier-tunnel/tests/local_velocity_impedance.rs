use navier_tunnel::{
    Domain, Face, Grid, LOCAL_VELOCITY_SCALE, LocalVelocityBasisCurrent, LocalVelocityBounds,
    LocalVelocityError, LocalVelocityImpedanceError as ImpedanceError, LocalVelocityTrace,
    VelocityComponent as Component,
};

const D: u32 = LOCAL_VELOCITY_SCALE;

fn open_domain(dimensions: [usize; 3]) -> Domain {
    let grid = Grid::new([0.0; 3], dimensions, 1.0).unwrap();
    Domain::new(grid, vec![false; grid.cell_count()]).unwrap()
}

fn current(cell: [usize; 3], face: Face, words: [i64; 2]) -> LocalVelocityBasisCurrent {
    LocalVelocityBasisCurrent { cell, face, words }
}

fn trace(cell: [usize; 3], fraction: u32) -> LocalVelocityTrace {
    LocalVelocityTrace {
        cell,
        fractions: [fraction, D / 2, D / 2],
    }
}

// The two loaded edges and an elevated return make a six-edge floating cycle.
// The energy-minimizing current columns subtract one sixth of its circulation
// from each direct column. An extra circulation does not change divergence.
fn cycle_currents(extra_upper_circulation: i64) -> [LocalVelocityBasisCurrent; 6] {
    let d = i64::from(D);
    let lower = -d / 6;
    let upper = lower + extra_upper_circulation;
    [
        current([0, 0, 0], Face::XMax, [d + lower, upper]),
        current([1, 0, 0], Face::XMax, [lower, d + upper]),
        current([2, 0, 0], Face::YMax, [lower, upper]),
        current([1, 1, 0], Face::XMax, [-lower, -upper]),
        current([0, 1, 0], Face::XMax, [-lower, -upper]),
        current([0, 0, 0], Face::YMax, [-lower, -upper]),
    ]
}

#[test]
fn signed_cross_term_tightens_the_same_candidate_and_reuses_the_basis() {
    let domain = open_domain([4, 2, 1]);
    let cells = [1, 0, 0];
    let midpoint = trace(cells, D / 2);
    let quarter = trace(cells, D / 4);
    let impedance = domain
        .prepare_local_velocity_impedance(cells, Component::X, &cycle_currents(0))
        .unwrap();
    let tree = domain.prepare_local_velocity().unwrap();
    let words = [0, 0, 10, 0, 0, 0, 0, 0];
    let primal = tree.prepare_primal(&words).unwrap();
    // E = 9600 / D², and the midpoint K decreases from 1/2 to 1/3.
    // Dropping the cross term would give K = 5/12 and refuse radius 60.
    assert_eq!(
        primal.certify(midpoint, Component::X, 60),
        Err(LocalVelocityError::RadiusTooSmall),
    );
    let exact = LocalVelocityBounds::DENOMINATOR;
    let scale = i128::from(D);
    assert_eq!(
        primal
            .certify_with_impedance(midpoint, Component::X, 60, &impedance)
            .unwrap()
            .numerators(),
        [exact - 55 * scale, exact + 65 * scale],
    );

    let second_words = words.map(|word| 2 * word);
    let second = tree.prepare_primal(&second_words).unwrap();
    assert_eq!(
        second.certify(quarter, Component::X, 135),
        Err(LocalVelocityError::RadiusTooSmall),
    );
    assert_eq!(
        second
            .certify_with_impedance(quarter, Component::X, 135, &impedance)
            .unwrap()
            .numerators(),
        [exact - 130 * scale, exact + 140 * scale],
    );
}

#[test]
fn fractional_energy_word_refuses_a_radius_that_truncation_would_accept() {
    let domain = open_domain([4, 2, 1]);
    let quarter = trace([1, 0, 0], D / 4);
    let tree = domain.prepare_local_velocity().unwrap();
    // A applied to these words equals 194 * [5, 2, 2, 0, 0, 0, 0, 0].
    let words = [2675, 2108, 1392, 453, 2272, 1869, 1227, 420];
    let primal = tree.prepare_primal(&words).unwrap();
    let exact = domain
        .prepare_local_velocity_impedance(quarter.cell, Component::X, &cycle_currents(0))
        .unwrap();
    let one_word_circulation = domain
        .prepare_local_velocity_impedance(quarter.cell, Component::X, &cycle_currents(1))
        .unwrap();
    // The exact quadratic product meets this radius with equality. The added
    // circulation increases its goal energy word by 12*(1/4)² = 3/4.
    let radius = 11 * 194;
    assert!(
        primal
            .certify_with_impedance(quarter, Component::X, radius, &exact)
            .is_ok()
    );
    assert_eq!(
        primal.certify_with_impedance(quarter, Component::X, radius, &one_word_circulation),
        Err(ImpedanceError::Velocity(LocalVelocityError::RadiusTooSmall)),
    );
    assert!(
        primal
            .certify_with_impedance(quarter, Component::X, radius + 1, &one_word_circulation)
            .is_ok()
    );
}

#[test]
fn validates_separate_columns_canonical_edges_and_real_outlet_weight() {
    let domain = open_domain([2, 1, 1]);
    let outlet = [1, 0, 0];
    let d = i64::from(D);
    let direct = [
        current([0, 0, 0], Face::XMax, [d, 0]),
        current(outlet, Face::XMax, [0, 2 * d]),
    ];
    assert!(
        domain
            .prepare_local_velocity_impedance(outlet, Component::X, &direct)
            .is_ok()
    );

    let mut altered = direct;
    altered[1].words[1] /= 2;
    assert_eq!(
        domain
            .prepare_local_velocity_impedance(outlet, Component::X, &altered)
            .unwrap_err(),
        ImpedanceError::DivergenceMismatch,
    );
    let mut altered = direct;
    altered[0].words = [d - 1, 1]; // The midpoint query still has the right load.
    assert_eq!(
        domain
            .prepare_local_velocity_impedance(outlet, Component::X, &altered)
            .unwrap_err(),
        ImpedanceError::DivergenceMismatch,
    );
    let half = current([0, 0, 0], Face::XMax, [d / 2, 0]);
    for edges in [
        [half, half, direct[1]],
        [half, current(outlet, Face::XMin, [-d / 2, 0]), direct[1]],
        [direct[0], direct[1], current(outlet, Face::YMax, [0, 0])],
    ] {
        assert_eq!(
            domain
                .prepare_local_velocity_impedance(outlet, Component::X, &edges)
                .unwrap_err(),
            ImpedanceError::InvalidEdge,
        );
    }
    assert_eq!(
        domain
            .prepare_local_velocity_impedance([2, 0, 0], Component::X, &direct)
            .unwrap_err(),
        ImpedanceError::Velocity(LocalVelocityError::InvalidTrace),
    );
}

#[test]
fn real_ground_return_tightens_the_outlet_probe() {
    let domain = open_domain([2, 2, 1]);
    let outlet = trace([1, 0, 0], D);
    let d = i64::from(D);
    let impedance = domain
        .prepare_local_velocity_impedance(
            outlet.cell,
            Component::X,
            &[
                current([0, 0, 0], Face::XMax, [d, 0]),
                current([1, 0, 0], Face::XMax, [0, 3 * d / 2]),
                current([1, 0, 0], Face::YMax, [0, d / 2]),
                current([1, 1, 0], Face::XMax, [0, d / 2]),
            ],
        )
        .unwrap();
    let tree = domain.prepare_local_velocity().unwrap();
    let primal = tree.prepare_primal(&[0, 10, 0, 0]).unwrap();
    // E = 3600 / D². Half-weighting the genuine outlet currents gives
    // goal energy 3/2, placing the required radius between 73 and 74.
    assert_eq!(
        primal.certify_with_impedance(outlet, Component::X, 73, &impedance),
        Err(ImpedanceError::Velocity(LocalVelocityError::RadiusTooSmall)),
    );
    assert_eq!(
        primal.certify(outlet, Component::X, 74),
        Err(LocalVelocityError::RadiusTooSmall),
    );
    let exact = LocalVelocityBounds::DENOMINATOR;
    let scale = i128::from(D);
    assert_eq!(
        primal
            .certify_with_impedance(outlet, Component::X, 74, &impedance)
            .unwrap()
            .numerators(),
        [exact - 94 * scale, exact + 54 * scale],
    );
}

#[test]
fn singular_gram_keeps_exact_inlet_and_wall_probes_with_unrepresentable_primal_energy() {
    let domain = open_domain([2, 1, 1]);
    let inlet = [0, 0, 0];
    let inlet_impedance = domain
        .prepare_local_velocity_impedance(
            inlet,
            Component::X,
            &[current(inlet, Face::XMax, [0, i64::from(D)])],
        )
        .unwrap();
    let wall_impedance = domain
        .prepare_local_velocity_impedance(inlet, Component::Z, &[])
        .unwrap();
    let tree = domain.prepare_local_velocity().unwrap();
    let primal = tree.prepare_primal(&[i64::MAX; 2]).unwrap();
    assert_eq!(
        primal
            .certify_with_impedance(trace(inlet, 0), Component::X, 0, &inlet_impedance)
            .unwrap()
            .numerators(),
        [LocalVelocityBounds::DENOMINATOR; 2],
    );
    assert_eq!(
        primal
            .certify_with_impedance(trace(inlet, D / 2), Component::Z, 0, &wall_impedance)
            .unwrap()
            .numerators(),
        [0, 0],
    );
    assert_eq!(
        primal.certify_with_impedance(
            trace(inlet, D / 2),
            Component::X,
            u32::MAX,
            &inlet_impedance
        ),
        Err(ImpedanceError::Velocity(
            LocalVelocityError::ArithmeticRange
        )),
    );
}

#[test]
fn interpolation_overflow_preserves_direct_checks_and_preparation_overflow_refuses() {
    let domain = open_domain([4, 2, 1]);
    let midpoint = trace([1, 0, 0], D / 2);
    let tree = domain.prepare_local_velocity().unwrap();
    let primal = tree.prepare_primal(&[0, 0, 10, 0, 0, 0, 0, 0]).unwrap();
    let impedance = domain
        .prepare_local_velocity_impedance(midpoint.cell, Component::X, &cycle_currents(1 << 55))
        .unwrap();
    assert_eq!(
        primal
            .certify_with_impedance(midpoint, Component::X, 70, &impedance)
            .unwrap(),
        primal.certify(midpoint, Component::X, 70).unwrap(),
    );
    assert_eq!(
        primal.certify_with_impedance(midpoint, Component::X, 60, &impedance),
        Err(ImpedanceError::Velocity(LocalVelocityError::RadiusTooSmall)),
    );
    assert_eq!(
        domain
            .prepare_local_velocity_impedance(midpoint.cell, Component::X, &cycle_currents(1 << 62))
            .unwrap_err(),
        ImpedanceError::Velocity(LocalVelocityError::ArithmeticRange),
    );
}

#[test]
fn checks_scope_and_exact_paired_point_before_using_the_witness() {
    let domain = open_domain([4, 2, 1]);
    let midpoint = trace([1, 0, 0], D / 2);
    let impedance = domain
        .prepare_local_velocity_impedance(midpoint.cell, Component::X, &cycle_currents(0))
        .unwrap();
    let tree = domain.prepare_local_velocity().unwrap();
    let trial = tree.prepare_primal(&[0, 0, 10, 0, 0, 0, 0, 0]).unwrap();
    let exact = tree.prepare_primal(&[0; 8]).unwrap();
    let separate_domain = open_domain([4, 2, 1]);
    let foreign = separate_domain
        .prepare_local_velocity()
        .unwrap()
        .prepare_primal(&[0; 8])
        .unwrap();
    for (primal, trace, component) in [
        (&foreign, midpoint, Component::X),
        (&exact, trace([2, 0, 0], D / 2), Component::X),
        (&exact, midpoint, Component::Y),
    ] {
        assert_eq!(
            primal.certify_with_impedance(trace, component, 0, &impedance),
            Err(ImpedanceError::ProbeMismatch),
        );
    }
    let forward = exact
        .certify_difference_with_impedance(
            &trial,
            midpoint,
            midpoint,
            Component::X,
            [0, 60],
            [None, Some(&impedance)],
        )
        .unwrap()
        .numerators();
    let reversed = trial
        .certify_difference_with_impedance(
            &exact,
            midpoint,
            midpoint,
            Component::X,
            [60, 0],
            [Some(&impedance), None],
        )
        .unwrap()
        .numerators();
    assert_eq!(forward, [-65 * i128::from(D), 55 * i128::from(D)]);
    assert_eq!(reversed, [-forward[1], -forward[0]]);

    let mut shifted = midpoint;
    shifted.fractions[2] += 1;
    assert_eq!(
        exact.certify_difference_with_impedance(
            &trial,
            midpoint,
            shifted,
            Component::X,
            [0, 60],
            [None, Some(&impedance)],
        ),
        Err(ImpedanceError::Velocity(
            LocalVelocityError::DifferentPoints
        )),
    );
}

#[test]
fn paired_impedance_binds_both_witnesses_to_their_voxel_domains() {
    let dimensions = [4, 2, 1];
    let coarse_domain = open_domain(dimensions);
    let fine_grid = Grid::new([0.75, 0.25, 0.25], dimensions, 0.5).unwrap();
    let fine_domain = Domain::new(fine_grid, vec![false; fine_grid.cell_count()]).unwrap();
    // The shifted fine grid places the same trace at [1.5, 0.5, 0.5].
    let midpoint = trace([1, 0, 0], D / 2);
    let currents = cycle_currents(0);
    let [coarse_impedance, fine_impedance] = [&coarse_domain, &fine_domain].map(|domain| {
        domain
            .prepare_local_velocity_impedance(midpoint.cell, Component::X, &currents)
            .unwrap()
    });
    let words = [0, 0, 10, 0, 0, 0, 0, 0];
    let coarse = coarse_domain
        .prepare_local_velocity()
        .unwrap()
        .prepare_primal(&words)
        .unwrap();
    let fine_words = words.map(|word| 2 * word);
    let fine = fine_domain
        .prepare_local_velocity()
        .unwrap()
        .prepare_primal(&fine_words)
        .unwrap();
    let certify = |impedances| {
        coarse.certify_difference_with_impedance(
            &fine,
            midpoint,
            midpoint,
            Component::X,
            [60, 120],
            impedances,
        )
    };
    let coarse_witness = Some(&coarse_impedance);
    let fine_witness = Some(&fine_impedance);
    let scale = i128::from(D);
    assert_eq!(
        certify([coarse_witness, fine_witness])
            .unwrap()
            .numerators(),
        [-185 * scale, 175 * scale],
    );
    for impedances in [[None, fine_witness], [coarse_witness, None]] {
        assert_eq!(
            certify(impedances),
            Err(ImpedanceError::Velocity(LocalVelocityError::RadiusTooSmall)),
        );
    }
    for impedances in [
        [fine_witness, fine_witness],
        [coarse_witness, coarse_witness],
    ] {
        assert_eq!(certify(impedances), Err(ImpedanceError::ProbeMismatch));
    }
}
