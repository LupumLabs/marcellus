use navier_tunnel::{
    Domain, Face, Grid, GroundedFaceSign, GroundedFaceSignError, GroundedFaceSignWitness,
    certify_grounded_face_sign,
};

fn tube() -> Domain {
    let grid = Grid::new([0.0; 3], [2, 1, 1], 1.0).unwrap();
    Domain::new(grid, vec![false; grid.cell_count()]).unwrap()
}

const fn tube_currents(shared: i64, outlet: i64) -> [[i64; 4]; 2] {
    [[shared, 0, 0, 0], [0, 0, 0, outlet]]
}

#[test]
fn original_sign_is_recovered_from_a_wrong_trial_and_can_be_left_unresolved() {
    let domain = tube();
    // The original solution is (3/2, 1/2). This trial gives the opposite sign.
    let evidence = GroundedFaceSignWitness {
        denominator: 2,
        primal: &[1, 3],
        dual: &[2, 0],
        primal_currents: &tube_currents(4, -4),
        dual_currents: &tube_currents(0, 0),
    };
    assert_eq!(
        certify_grounded_face_sign(&domain, [0, 0, 0], Face::XMax, evidence),
        Ok(GroundedFaceSign::Positive),
    );
    let coarse = GroundedFaceSignWitness {
        dual: &[0, 0],
        dual_currents: &tube_currents(2, 0),
        ..evidence
    };
    assert_eq!(
        certify_grounded_face_sign(&domain, [0, 0, 0], Face::XMax, coarse),
        Ok(GroundedFaceSign::Unresolved),
    );

    // Reversing the face reverses the dual row and the resulting sign.
    let reversed = GroundedFaceSignWitness {
        dual: &[-2, 0],
        ..evidence
    };
    assert_eq!(
        certify_grounded_face_sign(&domain, [1, 0, 0], Face::XMin, reversed),
        Ok(GroundedFaceSign::Negative),
    );
    assert_eq!(
        certify_grounded_face_sign(&domain, [1, 0, 0], Face::XMin, evidence),
        Err(GroundedFaceSignError::InfeasibleDual { cell: [0, 0, 0] }),
    );
}

#[test]
fn the_signed_gram_certifies_a_rate_that_the_unshifted_bound_cannot_decide() {
    let domain = tube();
    let evidence = GroundedFaceSignWitness {
        denominator: 2,
        primal: &[1, 0],
        dual: &[0, 0],
        primal_currents: &tube_currents(1, 2),
        dual_currents: &tube_currents(2, 0),
    };
    // C=2, L00=6, L01=4 and L11=8. The shifted square is 144 > 48.
    // The unshifted product test would require 16 > 48.
    assert_eq!(
        certify_grounded_face_sign(&domain, [0, 0, 0], Face::XMax, evidence),
        Ok(GroundedFaceSign::Positive),
    );

    let touching = GroundedFaceSignWitness {
        primal: &[1, 1],
        primal_currents: &tube_currents(2, 0),
        ..evidence
    };
    assert_eq!(
        certify_grounded_face_sign(&domain, [0, 0, 0], Face::XMax, touching),
        Ok(GroundedFaceSign::Unresolved),
    );
}

#[test]
fn a_negative_outlet_cross_term_keeps_the_reversed_face_unresolved() {
    let domain = tube();
    let witness = GroundedFaceSignWitness {
        denominator: 2,
        primal: &[0, -2],
        dual: &[0, 2],
        primal_currents: &tube_currents(0, 6),
        dual_currents: &tube_currents(0, -4),
    };
    // C = 8 and the signed outlet term is −24, so N = 8 and N² ≤ 36 · 16.
    // Omitting the outlet or using |L01| would certify + on a face with rate −1.
    assert_eq!(
        certify_grounded_face_sign(&domain, [1, 0, 0], Face::XMin, witness),
        Ok(GroundedFaceSign::Unresolved),
    );
}

#[test]
fn a_lateral_face_has_certified_zero_in_each_orientation() {
    let grid = Grid::new([0.0; 3], [2, 2, 1], 1.0).unwrap();
    let domain = Domain::new(grid, vec![false; grid.cell_count()]).unwrap();
    for (cell, face, current) in [([0, 0, 0], Face::YMax, 2), ([0, 1, 0], Face::YMin, -2)] {
        let mut dual_currents = [[0; 4]; 4];
        dual_currents[0][1] = current;
        let evidence = GroundedFaceSignWitness {
            denominator: 2,
            primal: &[3, 1, 3, 1],
            dual: &[0; 4],
            primal_currents: &[[0; 4]; 4],
            dual_currents: &dual_currents,
        };
        assert_eq!(
            certify_grounded_face_sign(&domain, cell, face, evidence),
            Ok(GroundedFaceSign::ExactZero),
        );
    }
}

#[test]
fn checks_both_current_columns_against_the_original_outlet_row() {
    let domain = tube();
    let evidence = GroundedFaceSignWitness {
        denominator: 2,
        primal: &[1, 3],
        dual: &[2, 0],
        primal_currents: &tube_currents(4, -4),
        dual_currents: &tube_currents(0, 0),
    };
    let check = |evidence: GroundedFaceSignWitness<'_>| {
        certify_grounded_face_sign(&domain, [0, 0, 0], Face::XMax, evidence)
    };
    for outlet in [-1, 0, 4] {
        // Respectively a unit shunt, omitted outlet current, and opposite sign.
        assert_eq!(
            check(GroundedFaceSignWitness {
                primal_currents: &tube_currents(4, outlet),
                ..evidence
            }),
            Err(GroundedFaceSignError::InfeasiblePrimal { cell: [1, 0, 0] }),
        );
    }
    assert_eq!(
        check(GroundedFaceSignWitness {
            primal_currents: evidence.dual_currents,
            dual_currents: evidence.primal_currents,
            ..evidence
        }),
        Err(GroundedFaceSignError::InfeasiblePrimal { cell: [0, 0, 0] }),
    );
    assert_eq!(
        check(GroundedFaceSignWitness {
            dual_currents: &tube_currents(0, 1),
            ..evidence
        }),
        Err(GroundedFaceSignError::InfeasibleDual { cell: [1, 0, 0] }),
    );
}

#[test]
fn requires_full_domain_shape_and_zero_words_on_absent_arcs() {
    let domain = tube();
    let evidence = GroundedFaceSignWitness {
        denominator: 2,
        primal: &[1, 3],
        dual: &[2, 0],
        primal_currents: &tube_currents(4, -4),
        dual_currents: &tube_currents(0, 0),
    };
    let check = |evidence: GroundedFaceSignWitness<'_>| {
        certify_grounded_face_sign(&domain, [0, 0, 0], Face::XMax, evidence)
    };
    assert_eq!(
        check(GroundedFaceSignWitness {
            denominator: 0,
            ..evidence
        }),
        Err(GroundedFaceSignError::ZeroDenominator),
    );
    assert_eq!(
        check(GroundedFaceSignWitness {
            primal: &[1],
            ..evidence
        }),
        Err(GroundedFaceSignError::WrongLength {
            expected: 2,
            actual: 1,
        }),
    );
    assert_eq!(
        certify_grounded_face_sign(&domain, [1, 0, 0], Face::XMax, evidence),
        Err(GroundedFaceSignError::NotSharedFace {
            cell: [1, 0, 0],
            face: Face::XMax,
        }),
    );
    assert_eq!(
        check(GroundedFaceSignWitness {
            primal_currents: &[[4, 1, 0, 0], [0, 0, 0, -4]],
            ..evidence
        }),
        Err(GroundedFaceSignError::UnexpectedCurrent {
            cell: [0, 0, 0],
            slot: 1,
        }),
    );
}

#[test]
fn inactive_cells_cannot_supply_potentials_or_currents() {
    let grid = Grid::new([0.0; 3], [3, 2, 1], 1.0).unwrap();
    let domain = Domain::new(grid, vec![false, false, false, false, true, false]).unwrap();
    let evidence = GroundedFaceSignWitness {
        denominator: 1,
        primal: &[0; 6],
        dual: &[0; 6],
        primal_currents: &[
            [2, -1, 0, 0],
            [2, 0, 0, 0],
            [0, 0, 0, 2],
            [0; 4],
            [0; 4],
            [0; 4],
        ],
        dual_currents: &[[1, 0, 0, 0], [0; 4], [0; 4], [0; 4], [0; 4], [0; 4]],
    };
    let check = |evidence: GroundedFaceSignWitness<'_>| {
        certify_grounded_face_sign(&domain, [0, 0, 0], Face::XMax, evidence)
    };
    assert_eq!(check(evidence), Ok(GroundedFaceSign::Unresolved));
    assert_eq!(
        check(GroundedFaceSignWitness {
            primal: &[0, 0, 0, 0, 1, 0],
            ..evidence
        }),
        Err(GroundedFaceSignError::InactiveEvidence { cell: [1, 1, 0] }),
    );
    let mut currents: [[i64; 4]; 6] = evidence.dual_currents.try_into().unwrap();
    currents[4][0] = 1;
    assert_eq!(
        check(GroundedFaceSignWitness {
            dual_currents: &currents,
            ..evidence
        }),
        Err(GroundedFaceSignError::InactiveEvidence { cell: [1, 1, 0] }),
    );
}

#[test]
fn a_feasible_witness_can_exceed_the_integer_budget() {
    let domain = tube();
    let large = i64::MAX;
    let evidence = GroundedFaceSignWitness {
        denominator: large.unsigned_abs(),
        primal: &[0, 0],
        dual: &[0, 0],
        primal_currents: &tube_currents(large, large),
        dual_currents: &tube_currents(large, 0),
    };
    assert_eq!(
        certify_grounded_face_sign(&domain, [0, 0, 0], Face::XMax, evidence),
        Err(GroundedFaceSignError::ArithmeticRange),
    );
}
