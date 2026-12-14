use navier_tunnel::{
    Domain, Grid, LOCAL_VELOCITY_SCALE as D, LocalVelocityBounds, LocalVelocityCandidate,
    LocalVelocityError, LocalVelocityTrace, SolverOptions, VelocityComponent,
    certify_local_velocity, certify_local_velocity_difference, solve,
};

const DEN: i128 = LocalVelocityBounds::DENOMINATOR;

fn domain(shape: [usize; 3], step: f64, obstacles: &[[usize; 3]]) -> Domain {
    let grid = Grid::new([0.0; 3], shape, step).unwrap();
    let mut solid = vec![false; grid.cell_count()];
    for &cell in obstacles {
        solid[grid.index(cell).unwrap()] = true;
    }
    Domain::new(grid, solid).unwrap()
}

fn blocked_lane() -> Domain {
    domain([3, 2, 1], 0.25, &[[1, 1, 0]])
}

fn blocked_lane_solution() -> [i64; 6] {
    // The blocked lane diverts one unit of flux. The outlet splits 3:1,
    // giving corrections of -1/4 and 1/4 at its two half-cell faces.
    [-9, -5, -1, -13, 0, 1].map(|value| value * i64::from(D) / 4)
}

#[test]
fn exact_dual_corrects_the_outlet_trace_with_both_signs() {
    let domain = blocked_lane();
    for (y, dual, expected) in [
        (0, [-3, -3, -3, -3, 0, -1], 3 * DEN / 2),
        (1, [-1, -1, -1, -1, 0, -3], DEN / 2),
    ] {
        // The exact dual is constant on every branch off the two outlet
        // cells. Its outlet equations are 3z0 - z1 and 3z1 - z0.
        let dual = dual.map(|value| value * i64::from(D) / 4);
        let candidate = LocalVelocityCandidate {
            domain: &domain,
            trace: LocalVelocityTrace {
                cell: [2, y, 0],
                fractions: [D, D / 2, D / 2],
            },
            primal: &[0; 6],
            dual: Some(&dual),
            radius: D,
        };
        let bounds = certify_local_velocity(candidate, VelocityComponent::X).unwrap();
        assert_eq!(bounds.numerators(), [expected; 2]);
        assert_eq!(
            certify_local_velocity(
                LocalVelocityCandidate {
                    dual: None,
                    radius: 0,
                    ..candidate
                },
                VelocityComponent::X
            ),
            Err(LocalVelocityError::RadiusTooSmall)
        );
    }
}

#[test]
fn nonzero_dual_residual_keeps_the_signed_shift_and_checks_the_radius() {
    let domain = blocked_lane();
    let primal = blocked_lane_solution().map(|value| 3 * value / 4);
    let dual = [-1, -1, -1, -1, 0, -3].map(|value| value * i64::from(D) / 8);
    let candidate = LocalVelocityCandidate {
        domain: &domain,
        trace: LocalVelocityTrace {
            cell: [2, 1, 0],
            fractions: [D, D / 2, D / 2],
        },
        primal: &primal,
        dual: Some(&dual),
        radius: 3 * D / 8,
    };
    let bounds = certify_local_velocity(candidate, VelocityComponent::X).unwrap();
    // q(c) = 5/8 and z^T r = -1/16. The exact trace is 1/2.
    assert_eq!(bounds.numerators(), [3 * DEN / 16, 15 * DEN / 16]);
    assert_eq!(
        certify_local_velocity(
            LocalVelocityCandidate {
                radius: D / 4,
                ..candidate
            },
            VelocityComponent::X
        ),
        Err(LocalVelocityError::RadiusTooSmall)
    );
}

#[test]
fn direct_observation_current_can_certify_when_the_forest_is_too_loose() {
    let domain = domain([2, 2, 1], 0.25, &[]);
    let primal = [i64::from(D); 4];
    let candidate = LocalVelocityCandidate {
        domain: &domain,
        trace: LocalVelocityTrace {
            cell: [0, 0, 0],
            fractions: [D / 2, D, D / 2],
        },
        primal: &primal,
        dual: None,
        radius: 2 * D,
    };
    // The observed Y face bridges two outlet-rooted branches. The direct
    // load current has energy 1, while the forest routes it with energy 3.
    // The two outlet residuals cost 4, so the exact radius test is tight at 2.
    let bounds = certify_local_velocity(candidate, VelocityComponent::Y).unwrap();
    assert_eq!(bounds.numerators(), [-2 * DEN, 2 * DEN]);
    assert_eq!(
        certify_local_velocity(
            LocalVelocityCandidate {
                radius: 2 * D - 1,
                ..candidate
            },
            VelocityComponent::Y
        ),
        Err(LocalVelocityError::RadiusTooSmall)
    );
}

#[test]
fn paired_traces_require_the_same_exact_position() {
    let domain = blocked_lane();
    let primal = blocked_lane_solution();
    let lower = LocalVelocityCandidate {
        domain: &domain,
        trace: LocalVelocityTrace {
            cell: [1, 0, 0],
            fractions: [D, 3 * D / 4, D / 2],
        },
        primal: &primal,
        dual: None,
        radius: 1,
    };
    let upper = LocalVelocityCandidate {
        trace: LocalVelocityTrace {
            cell: [2, 0, 0],
            fractions: [0, 3 * D / 4, D / 2],
        },
        ..lower
    };
    assert_eq!(
        certify_local_velocity_difference(lower, upper, VelocityComponent::X)
            .unwrap()
            .numerators(),
        [0, 0]
    );
    // The tangential trace jumps even though the two normal traces agree.
    assert_eq!(
        certify_local_velocity_difference(lower, upper, VelocityComponent::Y)
            .unwrap()
            .numerators(),
        [-3 * DEN / 8; 2]
    );
    let shifted = LocalVelocityCandidate {
        trace: LocalVelocityTrace {
            fractions: [0, 3 * D / 4, D / 2 + 1],
            ..upper.trace
        },
        ..upper
    };
    assert_eq!(
        certify_local_velocity_difference(lower, shifted, VelocityComponent::Y),
        Err(LocalVelocityError::DifferentPoints)
    );
}

#[test]
fn half_open_sampling_rejects_the_solid_cell_but_the_adjacent_fluid_trace_is_valid() {
    let h = 0.7;
    let grid = Grid::new([-h, 0.0, 0.0], [5, 2, 1], h).unwrap();
    let mut solid = vec![false; grid.cell_count()];
    solid[grid.index([3, 0, 0]).unwrap()] = true;
    let flow = solve(
        Domain::new(grid, solid).unwrap(),
        1.0,
        SolverOptions::default(),
    )
    .unwrap();
    let point = [1.4, h / 2.0, h / 2.0];
    // Scaling binary64 h by two is exact. This is the shared plane at -h + 3h.
    assert_eq!(point[0], 2.0 * h);
    assert_eq!(flow.grid().cell_at_m(point), Some([3, 0, 0]));
    assert!(flow.sample_velocity_m_s(point).is_none());

    let primal = flow.quantized_correction().unwrap();
    let half_open = LocalVelocityCandidate {
        domain: flow.domain(),
        trace: LocalVelocityTrace {
            cell: [3, 0, 0],
            fractions: [0, D / 2, D / 2],
        },
        primal: &primal,
        dual: None,
        radius: 0,
    };
    assert_eq!(
        certify_local_velocity(half_open, VelocityComponent::X),
        Err(LocalVelocityError::InvalidTrace)
    );

    // The lower voxel's named trace is at the same exact point. Its outward
    // X face is sealed, so its exact normal observation is zero.
    let lower = LocalVelocityCandidate {
        trace: LocalVelocityTrace {
            cell: [2, 0, 0],
            fractions: [D, D / 2, D / 2],
        },
        ..half_open
    };
    assert_eq!(
        certify_local_velocity(lower, VelocityComponent::X).map(LocalVelocityBounds::numerators),
        Ok([0, 0])
    );
}

fn empty_line(origin: [f64; 3], step: f64) -> Domain {
    let grid = Grid::new(origin, [2, 1, 1], step).unwrap();
    Domain::new(grid, vec![false; 2]).unwrap()
}

#[test]
fn translated_grids_accept_coincident_traces_and_refuse_a_one_tick_shift() {
    let translation = f64::EPSILON;
    let coarse = empty_line([translation, 0.0, 0.0], 1.0);
    let fine = empty_line([0.5 + translation, 0.0, 0.0], 0.5);
    let coarse = LocalVelocityCandidate {
        domain: &coarse,
        trace: LocalVelocityTrace {
            cell: [1, 0, 0],
            fractions: [0, D / 4, D / 4],
        },
        primal: &[0; 2],
        dual: None,
        radius: 0,
    };
    let fine = LocalVelocityCandidate {
        domain: &fine,
        trace: LocalVelocityTrace {
            fractions: [0, D / 2, D / 2],
            ..coarse.trace
        },
        ..coarse
    };
    assert_eq!(
        certify_local_velocity_difference(coarse, fine, VelocityComponent::X)
            .map(LocalVelocityBounds::numerators),
        Ok([0, 0])
    );
    let shifted = LocalVelocityCandidate {
        trace: LocalVelocityTrace {
            fractions: [1, D / 2, D / 2],
            ..fine.trace
        },
        ..fine
    };
    assert_eq!(
        certify_local_velocity_difference(coarse, shifted, VelocityComponent::X),
        Err(LocalVelocityError::DifferentPoints)
    );
}

#[test]
fn paired_traces_preserve_subnormal_origins_and_cancel_large_signed_terms() {
    let tiny = f64::from_bits(1);
    let huge = 2.0_f64.powi(500);
    let coarse = empty_line([tiny, -huge / 2.0, -huge / 2.0], huge);
    let fine = empty_line([tiny, -huge / 4.0, -huge / 4.0], huge / 2.0);
    let shifted = empty_line([f64::from_bits(2), -huge / 4.0, -huge / 4.0], huge / 2.0);
    let coarse = LocalVelocityCandidate {
        domain: &coarse,
        trace: LocalVelocityTrace {
            cell: [0, 0, 0],
            fractions: [D / 2; 3],
        },
        primal: &[0; 2],
        dual: None,
        radius: 0,
    };
    let fine = LocalVelocityCandidate {
        domain: &fine,
        trace: LocalVelocityTrace {
            cell: [1, 0, 0],
            fractions: [0, D / 2, D / 2],
        },
        ..coarse
    };
    // The common X point needs over 1500 bits if written at the origin's
    // exponent. The signed Y and Z terms cancel to zero.
    assert_eq!(
        certify_local_velocity_difference(coarse, fine, VelocityComponent::X)
            .map(LocalVelocityBounds::numerators),
        Ok([0, 0])
    );
    assert_eq!(
        certify_local_velocity_difference(
            LocalVelocityCandidate {
                domain: &shifted,
                ..fine
            },
            coarse,
            VelocityComponent::X
        ),
        Err(LocalVelocityError::DifferentPoints)
    );
}

#[test]
fn refuses_invalid_trace_and_candidate_and_excessive_arithmetic() {
    let domain = blocked_lane();
    let candidate = LocalVelocityCandidate {
        domain: &domain,
        trace: LocalVelocityTrace {
            cell: [1, 1, 0],
            fractions: [D / 2; 3],
        },
        primal: &[0; 6],
        dual: None,
        radius: 0,
    };
    assert_eq!(
        certify_local_velocity(candidate, VelocityComponent::X),
        Err(LocalVelocityError::InvalidTrace)
    );
    let candidate = LocalVelocityCandidate {
        trace: LocalVelocityTrace {
            cell: [2, 0, 0],
            fractions: [D / 2; 3],
        },
        ..candidate
    };
    let bad_fraction = LocalVelocityTrace {
        fractions: [D + 1, 0, 0],
        ..candidate.trace
    };
    assert_eq!(
        certify_local_velocity(
            LocalVelocityCandidate {
                trace: bad_fraction,
                ..candidate
            },
            VelocityComponent::X
        ),
        Err(LocalVelocityError::InvalidTrace)
    );
    assert_eq!(
        certify_local_velocity(
            LocalVelocityCandidate {
                dual: Some(&[0; 5]),
                ..candidate
            },
            VelocityComponent::X
        ),
        Err(LocalVelocityError::WrongCandidateLength)
    );
    assert_eq!(
        certify_local_velocity(
            LocalVelocityCandidate {
                primal: &[i64::MAX; 6],
                ..candidate
            },
            VelocityComponent::X
        ),
        Err(LocalVelocityError::ArithmeticRange)
    );
    // On a sealed Z trace, the exact dual is zero. An unused, unrepresentable
    // primal energy need not obstruct that known singleton.
    assert_eq!(
        certify_local_velocity(
            LocalVelocityCandidate {
                primal: &[i64::MAX; 6],
                ..candidate
            },
            VelocityComponent::Z
        )
        .unwrap()
        .numerators(),
        [0, 0]
    );
}

#[test]
fn quantized_solver_output_encloses_both_small_block_oracles() {
    let coarse = solve(
        domain([6, 3, 3], 0.004, &[[2, 1, 1]]),
        2.0,
        SolverOptions::default(),
    )
    .unwrap();
    let fine = solve(
        domain(
            [8, 4, 4],
            0.003,
            &[[3, 1, 1], [3, 1, 2], [3, 2, 1], [3, 2, 2]],
        ),
        2.0,
        SolverOptions::default(),
    )
    .unwrap();
    let primal_coarse = coarse.quantized_correction().unwrap();
    let primal_fine = fine.quantized_correction().unwrap();
    let coarse_primal = coarse
        .domain()
        .prepare_local_velocity()
        .unwrap()
        .prepare_primal(&primal_coarse)
        .unwrap();
    let fine_primal = fine
        .domain()
        .prepare_local_velocity()
        .unwrap()
        .prepare_primal(&primal_fine)
        .unwrap();
    // Exact normalized coarse-minus-fine ratios from the packet's independent
    // Bareiss oracle, `evidence/oracle_results.json`.
    for (component, coarse_trace, fine_trace, numerator, denominator) in [
        (
            VelocityComponent::X,
            LocalVelocityTrace {
                cell: [2, 0, 1],
                fractions: [3 * D / 8, 5 * D / 8, 3 * D / 8],
            },
            LocalVelocityTrace {
                cell: [3, 0, 1],
                fractions: [D / 6, 5 * D / 6, 5 * D / 6],
            },
            -11_853_505_457_945_833_i128,
            54_421_493_193_601_680_i128,
        ),
        (
            VelocityComponent::Y,
            LocalVelocityTrace {
                cell: [3, 2, 1],
                fractions: [D / 8, 3 * D / 8, 5 * D / 8],
            },
            LocalVelocityTrace {
                cell: [4, 3, 2],
                fractions: [D / 6; 3],
            },
            8_237_375_185_803_761,
            43_537_194_554_881_344,
        ),
    ] {
        let coarse = LocalVelocityCandidate {
            domain: coarse.domain(),
            trace: coarse_trace,
            primal: &primal_coarse,
            dual: None,
            radius: D / 1000,
        };
        let fine = LocalVelocityCandidate {
            domain: fine.domain(),
            trace: fine_trace,
            primal: &primal_fine,
            dual: None,
            radius: D / 1000,
        };
        let [lower, upper] = certify_local_velocity_difference(coarse, fine, component)
            .unwrap()
            .numerators();
        assert!(lower * denominator <= numerator * DEN && numerator * DEN <= upper * denominator);
        assert_eq!(lower.signum(), numerator.signum());
        assert_eq!(upper.signum(), numerator.signum());

        let [shared_lower, shared_upper] = coarse_primal
            .certify_difference(
                &fine_primal,
                coarse_trace,
                fine_trace,
                component,
                D / 1000,
                D / 1000,
            )
            .unwrap()
            .numerators();
        assert!(
            shared_lower * denominator <= numerator * DEN
                && numerator * DEN <= shared_upper * denominator
        );
        assert_eq!(shared_lower.signum(), numerator.signum());
        assert_eq!(shared_upper.signum(), numerator.signum());

        let mut shifted = fine_trace;
        shifted.fractions[0] += 1;
        assert_eq!(
            coarse_primal.certify_difference(
                &fine_primal,
                coarse_trace,
                shifted,
                component,
                D / 1000,
                D / 1000,
            ),
            Err(LocalVelocityError::DifferentPoints)
        );
    }
}

#[test]
fn shared_primal_must_be_rechecked_after_candidate_changes() {
    let domain = domain([2, 1, 1], 1.0, &[]);
    let tree = domain.prepare_local_velocity().unwrap();
    assert!(matches!(
        tree.prepare_primal(&[0]),
        Err(LocalVelocityError::WrongCandidateLength)
    ));
    let exact = tree.prepare_primal(&[0, 0]).unwrap();
    let perturbed = tree.prepare_primal(&[-48, -20]).unwrap();
    let trace = LocalVelocityTrace {
        cell: [1, 0, 0],
        fractions: [5 * D / 12, D / 2, D / 2],
    };
    assert_eq!(
        exact
            .certify(trace, VelocityComponent::X, 0)
            .unwrap()
            .numerators(),
        [DEN, DEN]
    );
    assert_eq!(
        perturbed.certify(trace, VelocityComponent::X, 0),
        Err(LocalVelocityError::RadiusTooSmall)
    );
}

#[test]
fn shared_primal_covers_the_forced_narrow_neck_flux() {
    let flow = solve(
        domain([5, 3, 1], 1.0, &[[2, 0, 0], [2, 2, 0]]),
        2.0,
        SolverOptions::default(),
    )
    .unwrap();
    let tree = flow.domain().prepare_local_velocity().unwrap();
    let initial = tree.prepare_primal(&[0; 15]).unwrap();
    let trace = LocalVelocityTrace {
        cell: [2, 1, 0],
        fractions: [D / 2; 3],
    };
    // Conservation forces all three inlet cells' flux through this cell.
    assert_eq!(
        initial.certify(trace, VelocityComponent::X, 2 * D - 1),
        Err(LocalVelocityError::RadiusTooSmall)
    );
    let [lower, upper] = initial
        .certify(trace, VelocityComponent::X, 20 * D)
        .unwrap()
        .numerators();
    assert!(lower <= 3 * DEN && 3 * DEN <= upper);

    let words = flow.quantized_correction().unwrap();
    let settled = tree.prepare_primal(&words).unwrap();
    let [lower, upper] = settled
        .certify(trace, VelocityComponent::X, D / 1000)
        .unwrap()
        .numerators();
    assert!(lower <= 3 * DEN && 3 * DEN <= upper);
}
