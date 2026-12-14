use super::{BlockWitness, Edge, PoissonWitness, Refusal, StationaryLaw};

const fn edge(source: usize, target: usize, weight: i128) -> Edge {
    Edge {
        source,
        target,
        weight,
    }
}

const SKEW_IID_EDGES: [Edge; 4] = [edge(0, 0, 1), edge(0, 1, 3), edge(1, 0, 1), edge(1, 1, 3)];
const SKEW_IID_POISSON: PoissonWitness<'static> = PoissonWitness {
    denominator: 1,
    residual: &[3, -1],
    primal: &[3, -1],
    dual: &[3, -1],
};
const ZERO_TWO_STATE_ORBIT: BlockWitness<'static> = BlockWitness {
    entry_time: 0,
    period: 1,
    prefix: &[0, 0],
    trajectories: &[0, 0, 0, 0],
    heights: &[1],
    coefficient_denominator: 1,
    entry_weights: &[1],
    block_weights: &[1],
};

#[test]
fn skew_stationary_masses_normalize_the_source_bound_rate() {
    let law = StationaryLaw::new(4, &[1, 3], &SKEW_IID_EDGES).unwrap();
    let certificate = law
        .check_equality(SKEW_IID_POISSON, ZERO_TWO_STATE_ORBIT)
        .unwrap();

    assert!(core::ptr::eq(certificate.law(), &law));
    assert_eq!(
        certificate.law().transitions(),
        (SKEW_IID_EDGES.as_slice(), 4)
    );
    assert_eq!(
        certificate.law().stationary_masses(),
        ([1, 3].as_slice(), 4)
    );
    assert_eq!(certificate.residual(), (SKEW_IID_POISSON.residual, 1));
    assert_eq!(certificate.variance_rate_parts(), (12, 4, 1));
}

#[test]
fn nonreversible_rate_uses_the_forward_poisson_potential() {
    let edges: [Edge; 16] = std::array::from_fn(|index| {
        let (source, target) = (index / 4, index % 4);
        // The high source bit couples to the low target bit.
        let weight = if source >> 1 == target & 1 { 5 } else { 3 };
        edge(source, target, weight)
    });
    let law = StationaryLaw::new(16, &[1; 4], &edges).unwrap();
    let poisson = PoissonWitness {
        denominator: 4,
        residual: &[-4, 4, -4, 4],
        primal: &[-5, 3, -3, 5],
        dual: &[-4, 4, -4, 4],
    };
    let orbit = BlockWitness {
        entry_time: 1,
        period: 1,
        prefix: &[-1, -1, 1, 1, 0, 0, 0, 0],
        trajectories: &[0; 8],
        heights: &[4],
        coefficient_denominator: 1,
        entry_weights: &[1],
        block_weights: &[1],
    };

    let certificate = law.check_equality(poisson, orbit).unwrap();
    assert_eq!(certificate.variance_rate_parts(), (64, 4, 4));
}

#[test]
fn refuses_a_primal_that_does_not_reconstruct_the_residual() {
    let law = StationaryLaw::new(4, &[1, 3], &SKEW_IID_EDGES).unwrap();
    // The zero potential reaches the supplied seed, but would claim a zero
    // rate for a residual with horizon-one variance 3.
    let false_primal = PoissonWitness {
        primal: &[0, 0],
        ..SKEW_IID_POISSON
    };
    assert_eq!(
        law.check_equality(false_primal, ZERO_TWO_STATE_ORBIT)
            .unwrap_err(),
        Refusal::Primal(0)
    );
}

const HALVING_EDGES: [Edge; 4] = [edge(0, 0, 3), edge(0, 1, 1), edge(1, 0, 1), edge(1, 1, 3)];
const HALVING_POISSON: PoissonWitness<'static> = PoissonWitness {
    denominator: 4,
    residual: &[4, -4],
    primal: &[8, -8],
    dual: &[8, -8],
};
const HALVING_ORBIT: BlockWitness<'static> = BlockWitness {
    entry_time: 2,
    period: 2,
    prefix: &[4, -4, 2, -2, 1, -1],
    trajectories: &[4, -4, 2, -2, 1, -1, 0, 0, 0, 0, 0, 0],
    heights: &[4, 4],
    coefficient_denominator: 4,
    entry_weights: &[1, 3],
    block_weights: &[1, 3, 0, 4],
};

#[test]
fn refuses_a_seed_that_does_not_follow_the_source_action() {
    let law = StationaryLaw::new(4, &[1, 1], &HALVING_EDGES).unwrap();
    // The fake seed satisfies w - h = r, and the dual equation holds.
    // The actual source action sends w to w/2.
    let poisson = PoissonWitness {
        denominator: 1,
        residual: &[1, -1],
        primal: &[1, -1],
        dual: &[2, -2],
    };
    assert_eq!(
        law.check_equality(poisson, ZERO_TWO_STATE_ORBIT)
            .unwrap_err(),
        Refusal::Primal(0)
    );
}

#[test]
fn positive_threshold_accepts_two_generators_with_a_two_step_block() {
    let law = StationaryLaw::new(4, &[1, 1], &HALVING_EDGES).unwrap();
    // The endpoint threshold is 2. The first generator attains it at residue
    // zero, and its block image is a quarter of itself plus the zero vector.
    let certificate = law.check_equality(HALVING_POISSON, HALVING_ORBIT).unwrap();
    assert_eq!(certificate.variance_rate_parts(), (96, 2, 4));
    assert!(core::ptr::eq(certificate.law(), &law));
    assert_eq!(certificate.residual(), (HALVING_POISSON.residual, 4));
}

#[test]
fn row_stochastic_law_rejects_nonstationary_masses() {
    assert_eq!(
        StationaryLaw::new(4, &[1, 2], &HALVING_EDGES).unwrap_err(),
        Refusal::Stationarity(0)
    );
}

#[test]
fn stationary_incoming_totals_cannot_substitute_for_normalized_rows() {
    let edges = [edge(0, 0, 3), edge(0, 1, 2), edge(1, 0, 1), edge(1, 1, 2)];
    assert_eq!(
        StationaryLaw::new(4, &[1, 1], &edges).unwrap_err(),
        Refusal::Row(0)
    );
}

#[test]
fn zero_mass_is_refused_even_for_the_identity_law() {
    let edges = [edge(0, 0, 1), edge(1, 1, 1)];
    assert_eq!(
        StationaryLaw::new(1, &[1, 0], &edges).unwrap_err(),
        Refusal::Mass(1)
    );
}

#[test]
fn duplicate_edges_are_refused_even_when_totals_are_normalized() {
    let edges = [edge(0, 0, 1), edge(0, 0, 1)];
    assert_eq!(
        StationaryLaw::new(2, &[1], &edges).unwrap_err(),
        Refusal::Edge(1)
    );
}

#[test]
fn zero_denominators_are_refused_at_each_input_scale() {
    assert_eq!(
        StationaryLaw::new(0, &[1], &[]).unwrap_err(),
        Refusal::Denominator
    );
    let edges = [edge(0, 0, 1)];
    let law = StationaryLaw::new(1, &[1], &edges).unwrap();
    let poisson = PoissonWitness {
        denominator: 1,
        residual: &[0],
        primal: &[0],
        dual: &[0],
    };
    let orbit = BlockWitness {
        entry_time: 0,
        period: 1,
        prefix: &[0],
        trajectories: &[0, 0],
        heights: &[1],
        coefficient_denominator: 1,
        entry_weights: &[1],
        block_weights: &[1],
    };
    let zero_coordinates = PoissonWitness {
        denominator: 0,
        ..poisson
    };
    let zero_height = BlockWitness {
        heights: &[0],
        ..orbit
    };
    assert_eq!(
        law.check_equality(zero_coordinates, zero_height)
            .unwrap_err(),
        Refusal::Denominator
    );

    let zero_coefficients = BlockWitness {
        coefficient_denominator: 0,
        entry_weights: &[0],
        block_weights: &[0],
        ..orbit
    };
    assert_eq!(
        law.check_equality(poisson, zero_coefficients).unwrap_err(),
        Refusal::Denominator
    );
}

#[test]
fn refuses_wrong_entry_height_with_exact_state_words() {
    let law = StationaryLaw::new(4, &[1, 1], &HALVING_EDGES).unwrap();
    let orbit = BlockWitness {
        heights: &[5, 5],
        ..HALVING_ORBIT
    };
    assert_eq!(
        law.check_equality(HALVING_POISSON, orbit).unwrap_err(),
        Refusal::Entry
    );
}

#[test]
fn refuses_wrong_block_height_with_exact_state_words() {
    let law = StationaryLaw::new(4, &[1, 1], &HALVING_EDGES).unwrap();
    let orbit = BlockWitness {
        block_weights: &[1, 3, 0, 5],
        ..HALVING_ORBIT
    };
    assert_eq!(
        law.check_equality(HALVING_POISSON, orbit).unwrap_err(),
        Refusal::Block(1)
    );
}

const SWAP_EDGES: [Edge; 2] = [edge(0, 1, 1), edge(1, 0, 1)];
const SWAP_POISSON: PoissonWitness<'static> = PoissonWitness {
    denominator: 1,
    residual: &[2, -2],
    primal: &[1, -1],
    dual: &[1, -1],
};

#[test]
fn refuses_negative_cone_entry_even_when_state_and_height_match() {
    let law = StationaryLaw::new(1, &[1, 1], &SWAP_EDGES).unwrap();
    // A signed entry reaches the seed at height one, but would certify a
    // zero rate for a residual with variance 4 at horizon one.
    let orbit = BlockWitness {
        entry_time: 0,
        period: 2,
        prefix: &[-1, 1],
        trajectories: &[1, -1, -1, 1, 1, -1],
        heights: &[-1],
        coefficient_denominator: 1,
        entry_weights: &[-1],
        block_weights: &[1],
    };
    assert_eq!(
        law.check_equality(SWAP_POISSON, orbit).unwrap_err(),
        Refusal::NegativeCoefficient
    );
}

#[test]
fn refuses_negative_block_coefficients_even_when_images_match() {
    let law = StationaryLaw::new(1, &[1, 1], &SWAP_EDGES).unwrap();
    // The two generators have the same state vector and different heights.
    // Signed combinations reproduce both one-step images and both heights.
    let orbit = BlockWitness {
        entry_time: 0,
        period: 1,
        prefix: &[-1, 1],
        trajectories: &[-1, 1, 1, -1, -1, 1, 1, -1],
        heights: &[1, 0],
        coefficient_denominator: 1,
        entry_weights: &[1, 0],
        block_weights: &[1, -2, 0, -1],
    };
    assert_eq!(
        law.check_equality(SWAP_POISSON, orbit).unwrap_err(),
        Refusal::NegativeCoefficient
    );
}

#[test]
fn refuses_residue_exceedance_at_a_half_height_generator() {
    let law = StationaryLaw::new(1, &[1, 1], &SWAP_EDGES).unwrap();
    let poisson = PoissonWitness {
        denominator: 2,
        residual: &[4, -4],
        primal: &[6, 2],
        dual: &[6, 2],
    };
    let orbit = BlockWitness {
        entry_time: 0,
        period: 2,
        prefix: &[2, 6],
        trajectories: &[1, 3, 3, 1, 1, 3],
        heights: &[1],
        coefficient_denominator: 1,
        entry_weights: &[2],
        block_weights: &[1],
    };
    // At residue one the scaled pairing is 40 and the height bound is 24.
    // Substituting the coordinate denominator for height raises the bound to 48.
    assert_eq!(
        law.check_equality(poisson, orbit).unwrap_err(),
        Refusal::UnsafeResidue {
            generator: 0,
            residue: 1,
        }
    );
}

#[test]
fn refuses_missing_or_inconsistent_orbit_rows() {
    let law = StationaryLaw::new(4, &[1, 1], &HALVING_EDGES).unwrap();
    let short_prefix = BlockWitness {
        prefix: &HALVING_ORBIT.prefix[..4],
        ..HALVING_ORBIT
    };
    let short_trajectory = BlockWitness {
        trajectories: &HALVING_ORBIT.trajectories[..10],
        ..HALVING_ORBIT
    };
    for orbit in [short_prefix, short_trajectory] {
        assert_eq!(
            law.check_equality(HALVING_POISSON, orbit).unwrap_err(),
            Refusal::Shape
        );
    }

    let mut words = HALVING_ORBIT.trajectories.to_vec();
    words[2] = words[0];
    let wrong_step = BlockWitness {
        trajectories: &words,
        ..HALVING_ORBIT
    };
    assert_eq!(
        law.check_equality(HALVING_POISSON, wrong_step).unwrap_err(),
        Refusal::GeneratorStep {
            generator: 0,
            step: 1,
            state: 0,
        }
    );
}

#[test]
fn refuses_a_cone_entry_that_only_matches_after_integer_truncation() {
    let law = StationaryLaw::new(4, &[1, 1], &HALVING_EDGES).unwrap();
    let orbit = BlockWitness {
        coefficient_denominator: 8,
        // The height is exact, but the proposed entry words are ±3/2.
        entry_weights: &[3, 5],
        block_weights: &[2, 6, 0, 8],
        ..HALVING_ORBIT
    };
    assert_eq!(
        law.check_equality(HALVING_POISSON, orbit).unwrap_err(),
        Refusal::Entry
    );
}

#[test]
fn refuses_a_plain_transpose_witness_for_skew_masses() {
    let masses = [1, 2, 3];
    let edges: [Edge; 9] = std::array::from_fn(|i| edge(i / 3, i % 3, masses[i % 3]));
    let law = StationaryLaw::new(6, &masses, &edges).unwrap();
    let poisson = PoissonWitness {
        denominator: 1,
        residual: &[1, -2, 1],
        primal: &[1, -2, 1],
        // K^T v = (1, 2, 3), but K* v is the constant vector 7/3.
        dual: &[2, 0, 4],
    };
    let orbit = BlockWitness {
        entry_time: 0,
        period: 1,
        prefix: &[0; 3],
        trajectories: &[0; 6],
        heights: &[1],
        coefficient_denominator: 1,
        entry_weights: &[1],
        block_weights: &[1],
    };
    assert_eq!(
        law.check_equality(poisson, orbit).unwrap_err(),
        Refusal::Adjoint(0)
    );
}

fn register_vector(coefficients: [i128; 4]) -> [i128; 16] {
    std::array::from_fn(|state| {
        coefficients
            .into_iter()
            .enumerate()
            .map(|(axis, coefficient)| {
                if state & (1 << (3 - axis)) == 0 {
                    -coefficient
                } else {
                    coefficient
                }
            })
            .sum()
    })
}

#[test]
fn source_register_exposes_residue_exceedance_and_forged_prefix() {
    // Each transition either shifts the signs and appends a fair sign or
    // refreshes all four signs, with equal probability for the two choices.
    let edges: [Edge; 256] = std::array::from_fn(|i| {
        let (source, target) = (i / 16, i % 16);
        edge(
            source,
            target,
            if source & 7 == target >> 1 { 9 } else { 1 },
        )
    });
    let law = StationaryLaw::new(32, &[1; 16], &edges).unwrap();
    let residual = register_vector([32, -96, -168, 32]);
    let primal = register_vector([32, -80, -208, -72]);
    let dual = register_vector([-54, -172, -152, 32]);
    let poisson = PoissonWitness {
        denominator: 32,
        residual: &residual,
        primal: &primal,
        dual: &dual,
    };
    let seed = register_vector([0, 16, -40, -104]);
    let first = register_vector([0, 0, 8, -20]);
    let second = register_vector([0, 0, 0, 4]);
    let zero = [0; 16];
    let prefix = [seed, first].concat();
    let trajectories = [first, second, zero, zero, zero, zero, zero, zero].concat();
    let orbit = BlockWitness {
        entry_time: 1,
        period: 3,
        prefix: &prefix,
        trajectories: &trajectories,
        heights: &[32, 32],
        coefficient_denominator: 1,
        entry_weights: &[1, 0],
        block_weights: &[0, 1, 0, 1],
    };
    // C = 0, a_1 = -29/16, and a_2 = 1/8. A residue-zero check would pass.
    assert_eq!(
        law.check_equality(poisson, orbit).unwrap_err(),
        Refusal::UnsafeResidue {
            generator: 0,
            residue: 1,
        }
    );

    let short_trajectories = [first, second, zero, zero].concat();
    let false_block = BlockWitness {
        period: 1,
        trajectories: &short_trajectories,
        ..orbit
    };
    // The weights preserve height but claim that the first generator maps
    // to zero. Its checked one-step image is the distinct second vector.
    assert_eq!(
        law.check_equality(poisson, false_block).unwrap_err(),
        Refusal::Block(0)
    );

    let prefix = [seed, first, second, zero].concat();
    let trajectories = [zero, zero, zero, zero].concat();
    let later_entry = BlockWitness {
        entry_time: 3,
        prefix: &prefix,
        trajectories: &trajectories,
        heights: &[32],
        entry_weights: &[1],
        block_weights: &[1],
        ..orbit
    };
    assert_eq!(
        law.check_equality(poisson, later_entry).unwrap_err(),
        Refusal::PrefixExceeds(2)
    );

    // A forged entry at zero would hide the same exceedance.
    let prefix = [seed, zero].concat();
    let forged_entry = BlockWitness {
        entry_time: 1,
        period: 1,
        prefix: &prefix,
        trajectories: &trajectories[..32],
        ..later_entry
    };
    assert_eq!(
        law.check_equality(poisson, forged_entry).unwrap_err(),
        Refusal::PrefixStep {
            horizon: 1,
            state: 0
        }
    );
}

#[test]
fn stationary_admission_refuses_capacity_and_arithmetic_exhaustion() {
    assert_eq!(
        StationaryLaw::new(1, &[1; 129], &[]).unwrap_err(),
        Refusal::Capacity
    );
    assert_eq!(
        StationaryLaw::new(i128::MAX, &[2], &[edge(0, 0, i128::MAX)]).unwrap_err(),
        Refusal::Arithmetic
    );
}

#[test]
fn aggregate_work_counts_entry_and_block_combinations() {
    const STATES: usize = 64;
    const OVER_CAP_PERIOD: usize = 61;
    let edges: Vec<_> = (0..STATES * STATES)
        .map(|index| edge(index / STATES, index % STATES, 1))
        .collect();
    let law = StationaryLaw::new(64, &[1; STATES], &edges).unwrap();
    let zero = [0; STATES];
    let trajectory = [0; (OVER_CAP_PERIOD + 1) * STATES];
    let poisson = PoissonWitness {
        denominator: 1,
        residual: &zero,
        primal: &zero,
        dual: &zero,
    };
    let orbit = BlockWitness {
        entry_time: 0,
        period: OVER_CAP_PERIOD - 1,
        prefix: &zero,
        trajectories: &trajectory[..OVER_CAP_PERIOD * STATES],
        heights: &[1],
        coefficient_denominator: 1,
        entry_weights: &[1],
        block_weights: &[1],
    };
    let certificate = law.check_equality(poisson, orbit).unwrap();
    assert_eq!(certificate.variance_rate_parts(), (0, 64, 1));

    // At period 61, edge visits and pairings alone reach 262,144.
    // The entry and block combinations add another 130 terms.
    let over_cap = BlockWitness {
        period: OVER_CAP_PERIOD,
        trajectories: &trajectory,
        ..orbit
    };
    assert_eq!(
        law.check_equality(poisson, over_cap).unwrap_err(),
        Refusal::Capacity
    );
}
