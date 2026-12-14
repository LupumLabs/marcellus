//! Adversarial, refusal-order, and property-based soundness tests for `navier-action`.

use navier_action::benchmarks::{anisotropic_corner_model, forced_jump_model};
use navier_action::checker::{
    CertifiedBracket, DualArcCertificate, DualArcPiece, DualArcRefusal, PrimalPathWitness,
    PrimalPiece, PrimalRefusal, SignEvidence, SignRefusal, verify_dual_arc, verify_primal_path,
};
use navier_action::model::{HalfSpace, ModelError, Point2, RatTerm, SlabModel};
use navier_action::poly::{PolyInputError, RatPoly, RationalError, try_rat, try_rat128};
use navier_action::producer::{
    ProducerError, RawDualPiece, RawPrimalPiece, certify_raw_dual, certify_raw_primal,
    chebyshev_fit_unit, lift_piece_envelope, quantize_f64, synthesize_sign_evidence,
};
use navier_core::{Verdict, WorkBudget};
use num_bigint::BigInt;
use num_rational::BigRational;
use proptest::prelude::*;

fn rat(num: i64, den: i64) -> BigRational {
    try_rat(num, den).expect("nonzero test denominator")
}

#[test]
fn anisotropic_corner_controls_separate_valid_nontight_from_refused() {
    let model = anisotropic_corner_model();
    let budget = WorkBudget::new(200_000_000, 500, 10);

    // delta = 12: P_1 = (12, 6 - 12) = (12, -6), valid lower bound 19/3 < 20/3.
    let valid_nontight = vec![
        RawDualPiece {
            stop: rat(1, 4),
            costate: [RatPoly::constant(rat(12, 1)), RatPoly::constant(rat(-6, 1))],
            tests: vec![[RatPoly::constant(rat(3, 1)), RatPoly::zero()]],
            envelope: RatPoly::constant(rat(18, 1)),
        },
        RawDualPiece {
            stop: rat(1, 1),
            costate: [RatPoly::constant(rat(4, 1)), RatPoly::constant(rat(10, 3))],
            tests: vec![[RatPoly::constant(rat(1, 3)), RatPoly::constant(rat(4, 3))]],
            envelope: RatPoly::constant(rat(26, 9)),
        },
    ];
    let (bound, _) = certify_raw_dual(&model, 1, valid_nontight, budget).unwrap();
    assert_eq!(bound.price(), &rat(19, 3));

    // delta = -1: P_1 = (12, 7) violates y rate test 2*S*z_1 - P_1 = (0, -1) < 0.
    let invalid_rate = DualArcCertificate {
        cut: 1,
        pieces: vec![
            DualArcPiece {
                stop: rat(1, 4),
                costate: [RatPoly::constant(rat(12, 1)), RatPoly::constant(rat(7, 1))],
                tests: vec![[RatPoly::constant(rat(3, 1)), RatPoly::zero()]],
                envelope: RatPoly::constant(rat(18, 1)),
                rate_evidence: [
                    SignEvidence::zero_nonnegative(),
                    SignEvidence::zero_nonnegative(),
                ],
                vertex_evidence: vec![SignEvidence::zero_nonnegative(); 5],
            },
            DualArcPiece {
                stop: rat(1, 1),
                costate: [RatPoly::constant(rat(4, 1)), RatPoly::constant(rat(10, 3))],
                tests: vec![[RatPoly::constant(rat(1, 3)), RatPoly::constant(rat(4, 3))]],
                envelope: RatPoly::constant(rat(26, 9)),
                rate_evidence: [
                    SignEvidence::zero_nonnegative(),
                    SignEvidence::zero_nonnegative(),
                ],
                vertex_evidence: vec![SignEvidence::zero_nonnegative(); 4],
            },
        ],
    };
    let res = verify_dual_arc(&model, &invalid_rate, budget);
    assert!(matches!(
        res.verdict,
        Verdict::Refused(DualArcRefusal::RateSignRefused {
            piece: 0,
            coord: 1,
            ..
        })
    ));

    // Tampering with envelope Q_1 -> 18 - 1/1000 is refused at vertex test.
    let mut tampered = invalid_rate.clone();
    tampered.pieces[0].costate[1] = RatPoly::constant(rat(6, 1));
    tampered.pieces[0].envelope = RatPoly::constant(rat(17_999, 1000));
    let res2 = verify_dual_arc(&model, &tampered, budget);
    assert!(matches!(
        res2.verdict,
        Verdict::Refused(DualArcRefusal::VertexSignRefused { piece: 0, .. })
    ));
}

#[test]
fn primal_checker_refuses_every_admissibility_violation() {
    let model = forced_jump_model();
    let budget = WorkBudget::new(200_000_000, 500, 10);
    let pos_mass = synthesize_sign_evidence(&RatPoly::constant(rat(1, 1)), true).unwrap();
    let pos_half = synthesize_sign_evidence(&RatPoly::constant(rat(1, 2)), false).unwrap();

    // Base valid witness on forced_jump.
    let base = PrimalPathWitness {
        cut: 1,
        pieces: vec![
            PrimalPiece {
                stop: rat(1, 4),
                path: [
                    RatPoly::from_coeffs(vec![rat(0, 1), rat(1, 2)]),
                    RatPoly::from_coeffs(vec![rat(0, 1), rat(1, 2)]),
                ],
                term_upper: vec![RatPoly::constant(rat(1, 2))],
                rate_evidence: [pos_half.clone(), pos_half.clone()],
                hull_evidence: vec![
                    synthesize_sign_evidence(
                        &RatPoly::from_coeffs(vec![rat(0, 1), rat(1, 2)]),
                        false,
                    )
                    .unwrap(),
                    synthesize_sign_evidence(
                        &RatPoly::from_coeffs(vec![rat(1, 1), rat(-1, 1)]),
                        false,
                    )
                    .unwrap(),
                    synthesize_sign_evidence(
                        &RatPoly::from_coeffs(vec![rat(0, 1), rat(1, 2)]),
                        false,
                    )
                    .unwrap(),
                ],
                mass_pos_evidence: vec![pos_mass.clone()],
                upper_evidence: vec![SignEvidence::zero_nonnegative()],
            },
            PrimalPiece {
                stop: rat(1, 1),
                path: [
                    RatPoly::from_coeffs(vec![rat(1, 2), rat(1, 2)]),
                    RatPoly::from_coeffs(vec![rat(1, 2), rat(1, 2)]),
                ],
                term_upper: vec![RatPoly::constant(rat(1, 2))],
                rate_evidence: [pos_half.clone(), pos_half],
                hull_evidence: vec![
                    synthesize_sign_evidence(
                        &RatPoly::from_coeffs(vec![rat(1, 2), rat(1, 2)]),
                        false,
                    )
                    .unwrap(),
                    synthesize_sign_evidence(
                        &RatPoly::from_coeffs(vec![rat(1, 2), rat(-1, 2)]),
                        false,
                    )
                    .unwrap(),
                    synthesize_sign_evidence(
                        &RatPoly::from_coeffs(vec![rat(1, 2), rat(-1, 2)]),
                        false,
                    )
                    .unwrap(),
                    synthesize_sign_evidence(
                        &RatPoly::from_coeffs(vec![rat(1, 2), rat(1, 2)]),
                        false,
                    )
                    .unwrap(),
                ],
                mass_pos_evidence: vec![pos_mass],
                upper_evidence: vec![SignEvidence::zero_nonnegative()],
            },
        ],
    };
    assert!(matches!(
        verify_primal_path(&model, &base, budget).verdict,
        Verdict::Certified(_)
    ));

    // 1. Seam discontinuity at cut 1.
    let mut bad_seam = base.clone();
    bad_seam.pieces[1].path[0] = RatPoly::from_coeffs(vec![rat(1, 4), rat(3, 4)]);
    assert!(matches!(
        verify_primal_path(&model, &bad_seam, budget).verdict,
        Verdict::Refused(PrimalRefusal::SeamDiscontinuity { cut: 1 })
    ));

    // 2. Contact point outside guard Z (x + y = 1): shift contact to (1/4, 1/4).
    let mut bad_guard = base.clone();
    bad_guard.pieces[0].path = [
        RatPoly::from_coeffs(vec![rat(0, 1), rat(1, 4)]),
        RatPoly::from_coeffs(vec![rat(0, 1), rat(1, 4)]),
    ];
    bad_guard.pieces[1].path = [
        RatPoly::from_coeffs(vec![rat(1, 4), rat(3, 4)]),
        RatPoly::from_coeffs(vec![rat(1, 4), rat(3, 4)]),
    ];
    assert!(matches!(
        verify_primal_path(&model, &bad_guard, budget).verdict,
        Verdict::Refused(PrimalRefusal::ContactOutsideGuard)
    ));

    // 3. Under-reported action envelope (1/4 instead of 1/2).
    let mut bad_upper = base.clone();
    bad_upper.pieces[0].term_upper[0] = RatPoly::constant(rat(1, 4));
    assert!(matches!(
        verify_primal_path(&model, &bad_upper, budget).verdict,
        Verdict::Refused(PrimalRefusal::UpperSignRefused {
            piece: 0,
            term: 0,
            ..
        })
    ));

    // 4. Budget zero refuses immediately without panic or certification.
    assert!(matches!(
        verify_primal_path(&model, &base, WorkBudget::ZERO).verdict,
        Verdict::Refused(PrimalRefusal::Budget(_))
    ));
}

#[test]
fn invalid_models_are_refused() {
    let mut bad_psd = forced_jump_model();
    bad_psd.terms[0].s12 = rat(2, 1); // s12^2 = 4 > s11*s22 = 1
    assert_eq!(
        bad_psd.validate(),
        Err(ModelError::NotPosSemidef { index: 0 })
    );

    let mut bad_mass = forced_jump_model();
    bad_mass.terms[0].base = rat(0, 1);
    assert_eq!(
        bad_mass.validate(),
        Err(ModelError::NonPositiveMass {
            slab: "first",
            vertex: 0,
            term: 0,
        })
    );

    let mut bad_time = forced_jump_model();
    bad_time.contact = rat(1, 1);
    assert_eq!(bad_time.validate(), Err(ModelError::InvalidTimes));
}

#[test]
fn non_canonical_raw_rationals_are_refused_before_framing_or_arithmetic() {
    let mut neg_den = forced_jump_model();
    neg_den.terms[0].base = BigRational::new_raw(BigInt::from(3), BigInt::from(1));
    neg_den.terms[0].slope.x = BigRational::new_raw(BigInt::from(1), BigInt::from(-1));
    assert_eq!(
        neg_den.validate(),
        Err(ModelError::InvalidRational {
            field: "term.slope",
            error: RationalError::NegativeDenominator,
        })
    );
    assert!(matches!(
        neg_den.canonical_id(),
        Err(ModelError::InvalidRational {
            error: RationalError::NegativeDenominator,
            ..
        })
    ));

    let mut zero_den = forced_jump_model();
    zero_den.contact = BigRational::new_raw(BigInt::from(1), BigInt::from(0));
    assert_eq!(
        zero_den.validate(),
        Err(ModelError::InvalidRational {
            field: "contact",
            error: RationalError::ZeroDenominator,
        })
    );

    let mut unreduced = forced_jump_model();
    unreduced.horizon = BigRational::new_raw(BigInt::from(2), BigInt::from(2));
    assert_eq!(
        unreduced.validate(),
        Err(ModelError::InvalidRational {
            field: "horizon",
            error: RationalError::Unreduced,
        })
    );
}

#[test]
fn oversized_cancelling_auxiliary_poly_is_charged_and_refused_before_squaring() {
    let mut model = forced_jump_model();
    // Add a zero PSD term so z^T S z cancels identically to zero.
    model.terms.push(RatTerm {
        s11: rat(0, 1),
        s12: rat(0, 1),
        s22: rat(0, 1),
        base: rat(1, 1),
        slope: Point2::new(rat(0, 1), rat(0, 1)),
    });
    let dense_over_cap = RatPoly::from_coeffs(vec![rat(1, 1); 40]);
    let zero_ev = SignEvidence::zero_nonnegative();
    let cert_over = DualArcCertificate {
        cut: 1,
        pieces: vec![
            DualArcPiece {
                stop: rat(1, 4),
                costate: [RatPoly::constant(rat(4, 1)), RatPoly::constant(rat(4, 1))],
                tests: vec![
                    [RatPoly::constant(rat(2, 1)), RatPoly::constant(rat(2, 1))],
                    [dense_over_cap, RatPoly::zero()],
                ],
                envelope: RatPoly::constant(rat(8, 1)),
                rate_evidence: [zero_ev.clone(), zero_ev.clone()],
                vertex_evidence: vec![zero_ev.clone(); 3],
            },
            DualArcPiece {
                stop: rat(1, 1),
                costate: [RatPoly::constant(rat(4, 3)), RatPoly::constant(rat(4, 3))],
                tests: vec![
                    [RatPoly::constant(rat(2, 3)), RatPoly::constant(rat(2, 3))],
                    [RatPoly::zero(), RatPoly::zero()],
                ],
                envelope: RatPoly::constant(rat(8, 9)),
                rate_evidence: [zero_ev.clone(), zero_ev.clone()],
                vertex_evidence: vec![zero_ev.clone(); 4],
            },
        ],
    };
    let res = verify_dual_arc(&model, &cert_over, WorkBudget::new(100_000, 500, 10));
    assert!(matches!(
        res.verdict,
        Verdict::Refused(DualArcRefusal::InvalidInputPoly {
            piece: 0,
            field: "tests",
            error: PolyInputError::DegreeCap { degree: 39, .. },
        })
    ));

    // Even within the degree cap (deg 30), a cancelling dense test pays strictly more
    // read-word work than a zero test and is refused when budget is tight.
    let mut cert_dense = cert_over;
    cert_dense.pieces[0].tests[1][0] = RatPoly::from_coeffs(vec![rat(1, 1); 31]);
    let tight = WorkBudget::new(500, 500, 10);
    let tight_res = verify_dual_arc(&model, &cert_dense, tight);
    assert!(matches!(
        tight_res.verdict,
        Verdict::Refused(DualArcRefusal::Budget(_))
    ));
}

#[test]
fn producer_entry_points_return_typed_errors_instead_of_panicking() {
    let mut empty_slab = forced_jump_model();
    empty_slab.first.clear();
    let err = certify_raw_primal(&empty_slab, 1, vec![], WorkBudget::UNBOUNDED).unwrap_err();
    assert!(matches!(
        err,
        ProducerError::Model(ModelError::EmptySlab { slab: "first" })
    ));

    let model = forced_jump_model();
    let zero_dur = lift_piece_envelope(
        &model,
        true,
        &rat(0, 1),
        &[RatPoly::zero(), RatPoly::zero()],
        &[[RatPoly::zero(), RatPoly::zero()]],
        4,
        1000,
    )
    .unwrap_err();
    assert!(matches!(zero_dur, ProducerError::InvalidInput(_)));

    let huge_deg = chebyshev_fit_unit(|u| u, usize::MAX, 1000).unwrap_err();
    assert!(matches!(huge_deg, ProducerError::InvalidInput(_)));

    // Zero-denominator raw rational polynomial must return typed Err without panicking.
    let bad_poly =
        RatPoly::from_coeffs(vec![BigRational::new_raw(BigInt::from(1), BigInt::from(0))]);
    assert!(matches!(
        synthesize_sign_evidence(&bad_poly, false),
        Err(ProducerError::ClearDenom(
            navier_action::poly::ClearDenomError::InvalidRational {
                coeff_index: 0,
                error: RationalError::ZeroDenominator,
            }
        ))
    ));
}

#[test]
fn model_validation_and_huge_unreduced_coeffs_respect_budget_before_gcd_or_mass_loop() {
    let mut big_model = forced_jump_model();
    big_model.terms = vec![big_model.terms[0].clone(); 50];
    big_model.first = vec![Point2::new(rat(0, 1), rat(0, 1)); 50];
    // 50 terms * (50 + 4 + 2) = 2800 mass checks; zero rounds must refuse immediately.
    let empty_dual = DualArcCertificate {
        cut: 1,
        pieces: vec![],
    };
    let res = verify_dual_arc(&big_model, &empty_dual, WorkBudget::new(100_000, 0, 10));
    assert!(matches!(
        res.verdict,
        Verdict::Refused(DualArcRefusal::Budget(_))
    ));

    // Huge unreduced coefficient must hit the read-word budget before GCD validation runs.
    let model = forced_jump_model();
    let huge: BigInt = BigInt::from(1u64) << 10_000usize;
    let huge_unreduced = BigRational::new_raw(huge.clone(), huge);
    let zero_ev = SignEvidence::zero_nonnegative();
    let cert = DualArcCertificate {
        cut: 1,
        pieces: vec![
            DualArcPiece {
                stop: rat(1, 4),
                costate: [RatPoly::from_coeffs(vec![huge_unreduced]), RatPoly::zero()],
                tests: vec![[RatPoly::zero(), RatPoly::zero()]],
                envelope: RatPoly::zero(),
                rate_evidence: [zero_ev.clone(), zero_ev.clone()],
                vertex_evidence: vec![zero_ev.clone(); 3],
            },
            DualArcPiece {
                stop: rat(1, 1),
                costate: [RatPoly::zero(), RatPoly::zero()],
                tests: vec![[RatPoly::zero(), RatPoly::zero()]],
                envelope: RatPoly::zero(),
                rate_evidence: [zero_ev.clone(), zero_ev.clone()],
                vertex_evidence: vec![zero_ev.clone(); 4],
            },
        ],
    };
    let tight = WorkBudget::new(120, 500, 10);
    let res2 = verify_dual_arc(&model, &cert, tight);
    assert!(matches!(
        res2.verdict,
        Verdict::Refused(DualArcRefusal::Budget(_))
    ));
}

#[test]
fn lift_piece_envelope_catches_narrow_interior_peak_between_grid_samples() {
    let model = forced_jump_model();
    // P'_x(u) = (u - 1/2)(129/256 - u) = -129/512 + (257/256) u - u^2
    // Antiderivative P_x(u) = -(129/512) u + (257/512) u^2 - (1/3) u^3
    // Peak at u = 257/512 equals 1/262144 > 0, strictly between grid points 128/256 and 129/256.
    let px = RatPoly::from_coeffs(vec![rat(0, 1), rat(-129, 512), rat(257, 512), rat(-1, 3)]);
    let q = lift_piece_envelope(
        &model,
        true,
        &rat(1, 1),
        &[px.clone(), RatPoly::zero()],
        &[[RatPoly::zero(), RatPoly::zero()]],
        0,
        1_000_000_000,
    )
    .expect("lift_piece_envelope must lift above narrow interior peak");
    let dpx = px.try_derivative().unwrap();
    // At vertex (1, 0), Q(u) - P'_x(u) must be >= 0 at the peak u = 257/512.
    let u_peak = rat(257, 512);
    assert!(q.try_eval(&u_peak).unwrap() >= dpx.try_eval(&u_peak).unwrap());
}

#[test]
fn raw_zero_over_zero_is_never_stripped_from_polynomials() {
    let raw_zero = BigRational::new_raw(BigInt::from(0), BigInt::from(0));
    let c_poly = RatPoly::constant(raw_zero.clone());
    assert!(!c_poly.is_zero());
    assert_eq!(
        c_poly.validate_input(32),
        Err(PolyInputError::InvalidRational {
            coeff_index: 0,
            error: RationalError::ZeroDenominator,
        })
    );

    let trailing = RatPoly::from_coeffs(vec![rat(1, 1), raw_zero]);
    assert_eq!(trailing.len(), 2);
    assert_eq!(
        trailing.validate_input(32),
        Err(PolyInputError::InvalidRational {
            coeff_index: 1,
            error: RationalError::ZeroDenominator,
        })
    );
}

#[test]
fn guard_endpoint_outside_slab_positive_mass_matches_lean_contract() {
    // Unit-square slabs with mass m(x) = 3/2 - x > 0 on [0, 1]^2, guard from (1/2, 0) to (2, 0).
    let model = SlabModel {
        terms: vec![RatTerm {
            s11: rat(1, 1),
            s12: rat(0, 1),
            s22: rat(1, 1),
            base: rat(3, 2),
            slope: Point2::new(rat(-1, 1), rat(0, 1)),
        }],
        start: Point2::new(rat(0, 1), rat(0, 1)),
        finish: Point2::new(rat(1, 1), rat(0, 1)),
        contact: rat(1, 2),
        horizon: rat(1, 1),
        first: vec![
            Point2::new(rat(0, 1), rat(0, 1)),
            Point2::new(rat(1, 1), rat(0, 1)),
            Point2::new(rat(1, 1), rat(1, 1)),
            Point2::new(rat(0, 1), rat(1, 1)),
        ],
        second: vec![
            Point2::new(rat(0, 1), rat(0, 1)),
            Point2::new(rat(1, 1), rat(0, 1)),
            Point2::new(rat(1, 1), rat(1, 1)),
            Point2::new(rat(0, 1), rat(1, 1)),
        ],
        touch: vec![
            Point2::new(rat(1, 2), rat(0, 1)),
            Point2::new(rat(2, 1), rat(0, 1)),
        ],
    };
    assert_eq!(model.validate(), Ok(()));
}

#[test]
fn relative_gap_is_zero_for_exact_zero_bracket_and_none_for_open_zero_upper_bracket() {
    // Stationary model: start == finish == (0, 0), touch == {(0, 0)}, minimum action == 0.
    let mut model = forced_jump_model();
    model.start = Point2::new(rat(0, 1), rat(0, 1));
    model.finish = Point2::new(rat(0, 1), rat(0, 1));
    model.touch = vec![Point2::new(rat(0, 1), rat(0, 1))];
    let budget = WorkBudget::new(200_000_000, 500, 10);

    let primal = vec![
        RawPrimalPiece {
            stop: rat(1, 4),
            path: [RatPoly::zero(), RatPoly::zero()],
            term_upper: vec![RatPoly::zero()],
        },
        RawPrimalPiece {
            stop: rat(1, 1),
            path: [RatPoly::zero(), RatPoly::zero()],
            term_upper: vec![RatPoly::zero()],
        },
    ];
    let (upper, _) = certify_raw_primal(&model, 1, primal, budget).unwrap();
    assert_eq!(upper.action(), &rat(0, 1));

    // Exact [0, 0] bracket.
    let dual_exact = vec![
        RawDualPiece {
            stop: rat(1, 4),
            costate: [RatPoly::zero(), RatPoly::zero()],
            tests: vec![[RatPoly::zero(), RatPoly::zero()]],
            envelope: RatPoly::zero(),
        },
        RawDualPiece {
            stop: rat(1, 1),
            costate: [RatPoly::zero(), RatPoly::zero()],
            tests: vec![[RatPoly::zero(), RatPoly::zero()]],
            envelope: RatPoly::zero(),
        },
    ];
    let (lower_exact, _) = certify_raw_dual(&model, 1, dual_exact, budget).unwrap();
    let exact_bracket = CertifiedBracket::new(lower_exact, upper.clone()).unwrap();
    assert!(exact_bracket.is_exact());
    assert_eq!(exact_bracket.relative_gap(), Some(rat(0, 1)));
    assert_eq!(exact_bracket.display_f64().2, Some(0.0));

    // Open [-1, 0] bracket (positive envelope Q = 1 with zero costate -> price = -1).
    let dual_open = vec![
        RawDualPiece {
            stop: rat(1, 4),
            costate: [RatPoly::zero(), RatPoly::zero()],
            tests: vec![[RatPoly::zero(), RatPoly::zero()]],
            envelope: RatPoly::constant(rat(1, 1)),
        },
        RawDualPiece {
            stop: rat(1, 1),
            costate: [RatPoly::zero(), RatPoly::zero()],
            tests: vec![[RatPoly::zero(), RatPoly::zero()]],
            envelope: RatPoly::constant(rat(1, 1)),
        },
    ];
    let (lower_open, _) = certify_raw_dual(&model, 1, dual_open, budget).unwrap();
    assert_eq!(lower_open.price(), &rat(-1, 1));
    let open_bracket = CertifiedBracket::new(lower_open, upper).unwrap();
    assert!(!open_bracket.is_exact());
    assert_eq!(open_bracket.absolute_gap(), rat(1, 1));
    assert_eq!(open_bracket.relative_gap(), None);
    assert_eq!(open_bracket.display_f64().2, None);
}

proptest! {
    #[test]
    fn weak_duality_holds_across_random_constant_metric_models(
        s11 in 1i64..6,
        s22 in 1i64..6,
        tau_num in 1i64..5,
        zx_num in 0i64..5,
        p1x in -4i64..8,
        p1y in -4i64..8,
        p2x in -4i64..8,
        p2y in -4i64..8,
    ) {
        // Diagonal metric G = diag(s11, s22), guard x + y = 1, tau = tau_num / 6, T = 1.
        let tau = rat(tau_num, 6);
        let model = SlabModel {
            terms: vec![RatTerm {
                s11: rat(s11, 1),
                s12: rat(0, 1),
                s22: rat(s22, 1),
                base: rat(1, 1),
                slope: Point2::new(rat(0, 1), rat(0, 1)),
            }],
            start: Point2::new(rat(0, 1), rat(0, 1)),
            finish: Point2::new(rat(1, 1), rat(1, 1)),
            contact: tau.clone(),
            horizon: rat(1, 1),
            first: vec![
                Point2::new(rat(0, 1), rat(0, 1)),
                Point2::new(rat(1, 1), rat(0, 1)),
                Point2::new(rat(0, 1), rat(1, 1)),
            ],
            second: vec![
                Point2::new(rat(0, 1), rat(0, 1)),
                Point2::new(rat(1, 1), rat(0, 1)),
                Point2::new(rat(1, 1), rat(1, 1)),
                Point2::new(rat(0, 1), rat(1, 1)),
            ],
            touch: vec![
                Point2::new(rat(1, 1), rat(0, 1)),
                Point2::new(rat(0, 1), rat(1, 1)),
            ],
        };
        let budget = WorkBudget::new(200_000_000, 500, 10);

        // Any valid primal chord to z = (zx, 1 - zx) on guard x + y = 1.
        let zx = rat(zx_num, 4);
        let zy = rat(1, 1) - &zx;
        let dx2 = rat(1, 1) - &zx;
        let dy2 = rat(1, 1) - &zy;
        let u1 = rat(s11, 1) * &zx * &zx + rat(s22, 1) * &zy * &zy;
        let u2 = rat(s11, 1) * &dx2 * &dx2 + rat(s22, 1) * &dy2 * &dy2;
        let primal = vec![
            RawPrimalPiece {
                stop: tau.clone(),
                path: [
                    RatPoly::from_coeffs(vec![rat(0, 1), zx.clone()]),
                    RatPoly::from_coeffs(vec![rat(0, 1), zy.clone()]),
                ],
                term_upper: vec![RatPoly::constant(u1)],
            },
            RawPrimalPiece {
                stop: rat(1, 1),
                path: [
                    RatPoly::from_coeffs(vec![zx, dx2]),
                    RatPoly::from_coeffs(vec![zy, dy2]),
                ],
                term_upper: vec![RatPoly::constant(u2)],
            },
        ];
        let (upper, _) = certify_raw_primal(&model, 1, primal, budget).unwrap();

        // Any valid constant dual: pick z_i = max(0, P_i) / (2 s_ii), Q = z^T S z.
        let z1x = if p1x > 0 { rat(p1x, 2 * s11) } else { rat(0, 1) };
        let z1y = if p1y > 0 { rat(p1y, 2 * s22) } else { rat(0, 1) };
        let z2x = if p2x > 0 { rat(p2x, 2 * s11) } else { rat(0, 1) };
        let z2y = if p2y > 0 { rat(p2y, 2 * s22) } else { rat(0, 1) };
        let q1 = rat(s11, 1) * &z1x * &z1x + rat(s22, 1) * &z1y * &z1y;
        let q2 = rat(s11, 1) * &z2x * &z2x + rat(s22, 1) * &z2y * &z2y;
        let dual = vec![
            RawDualPiece {
                stop: tau,
                costate: [RatPoly::constant(rat(p1x, 1)), RatPoly::constant(rat(p1y, 1))],
                tests: vec![[RatPoly::constant(z1x), RatPoly::constant(z1y)]],
                envelope: RatPoly::constant(q1),
            },
            RawDualPiece {
                stop: rat(1, 1),
                costate: [RatPoly::constant(rat(p2x, 1)), RatPoly::constant(rat(p2y, 1))],
                tests: vec![[RatPoly::constant(z2x), RatPoly::constant(z2y)]],
                envelope: RatPoly::constant(q2),
            },
        ];
        let (lower, _) = certify_raw_dual(&model, 1, dual, budget).unwrap();

        let bracket = CertifiedBracket::new(lower, upper).unwrap();
        prop_assert!(bracket.lower().price() <= bracket.upper().action());
    }
}

#[test]
fn budget_exhausted_before_first_vertex_and_upper_gap_stops_immediately() {
    let model = forced_jump_model();
    let (_, mass_checks) = model.min_validation_work();
    let base_rounds = mass_checks.max(1);

    // Construct a dual certificate whose rate obligations succeed (2 rounds),
    // while its test polynomials have degree 16 (expensive quadratic) and large limbs.
    let big_coeff = BigRational::new(BigInt::from(1u128 << 100), BigInt::from(1u128 << 99 | 1));
    let mut z_coeffs = vec![rat(0, 1); 17];
    z_coeffs[0] = big_coeff.clone();
    z_coeffs[16] = big_coeff;
    let big_z = RatPoly::from_coeffs(z_coeffs);
    // Match costate[0] = 2 * big_z so both rate_test polynomials are identically
    // zero and pass cleanly, reaching the exact vertex-0 round boundary.
    let zero_ev = SignEvidence::zero_nonnegative();
    let cert = DualArcCertificate {
        cut: 1,
        pieces: vec![
            DualArcPiece {
                stop: rat(1, 4),
                costate: [big_z.try_scale(&rat(2, 1)).unwrap(), RatPoly::zero()],
                tests: vec![[big_z.clone(), RatPoly::zero()]],
                envelope: RatPoly::zero(),
                rate_evidence: [zero_ev.clone(), zero_ev.clone()],
                vertex_evidence: vec![zero_ev.clone(); model.first.len()],
            },
            DualArcPiece {
                stop: rat(1, 1),
                costate: [RatPoly::zero(), RatPoly::zero()],
                tests: vec![[RatPoly::zero(), RatPoly::zero()]],
                envelope: RatPoly::zero(),
                rate_evidence: [zero_ev.clone(), zero_ev.clone()],
                vertex_evidence: vec![zero_ev.clone(); model.second.len()],
            },
        ],
    };
    // Exact round budget for model validation + 2 rate replays, leaving 0 rounds
    // for the first vertex obligation: must refuse with Budget BEFORE constructing term_quads.
    let tight_dual_budget = WorkBudget::new(10_000_000, base_rounds + 2, 10);
    let dual_res = verify_dual_arc(&model, &cert, tight_dual_budget);
    assert!(
        matches!(
            dual_res.verdict,
            Verdict::Refused(DualArcRefusal::Budget(_))
        ),
        "expected Budget refusal before vertex construction, got {:?}",
        dual_res.verdict
    );
    assert_eq!(dual_res.usage.rounds, base_rounds + 2);

    // Same principle for primal upper-gap obligation: exhaust rounds right after
    // forward rates (2) + hull halfspaces + mass positivity (1), leaving 0 rounds
    // for the upper-gap polynomial construction.
    let first_hs_count = navier_action::model::convex_hull_halfspaces(&model.first)
        .unwrap()
        .len();
    let exact_raw_primal = vec![
        RawPrimalPiece {
            stop: rat(1, 4),
            path: [
                RatPoly::from_coeffs(vec![rat(0, 1), rat(1, 1)]),
                RatPoly::zero(),
            ],
            term_upper: vec![RatPoly::constant(rat(1, 1))],
        },
        RawPrimalPiece {
            stop: rat(1, 1),
            path: [
                RatPoly::constant(rat(1, 1)),
                RatPoly::from_coeffs(vec![rat(0, 1), rat(1, 1)]),
            ],
            term_upper: vec![RatPoly::constant(rat(1, 1))],
        },
    ];
    let tight_primal_rounds = base_rounds + 2 + (first_hs_count as u64) + 1;
    let tight_primal_budget = WorkBudget::new(10_000_000, tight_primal_rounds, 10);
    let primal_err = certify_raw_primal(&model, 1, exact_raw_primal, tight_primal_budget)
        .expect_err("must refuse on Budget before upper-gap obligation");
    assert!(
        matches!(
            primal_err,
            ProducerError::PrimalRejected {
                refusal: PrimalRefusal::Budget(_),
                ..
            }
        ),
        "expected Budget refusal before upper-gap construction, got {primal_err:?}"
    );
}

#[test]
fn lift_piece_envelope_propagates_degree_cap_refusal_instead_of_retrying() {
    let model = forced_jump_model();
    // Degree-17 test polynomial is within MAX_PRODUCER_DEGREE (32), so its
    // quadratic z^T S z has degree 34 > UNIT_SIGN_MAX_DEGREE (32).
    let mut z17_coeffs = vec![rat(0, 1); 18];
    z17_coeffs[17] = rat(1, 1);
    let z17 = RatPoly::from_coeffs(z17_coeffs);

    let err = lift_piece_envelope(
        &model,
        true,
        &rat(1, 4),
        &[RatPoly::zero(), RatPoly::zero()],
        &[[z17, RatPoly::zero()]],
        0,
        1024,
    )
    .expect_err("degree-34 vertex polynomial must fail with ClearDenom::DegreeExceeded");
    assert!(
        matches!(
            err,
            ProducerError::ClearDenom(navier_action::poly::ClearDenomError::DegreeCap {
                degree: 34,
                max_degree: 32,
            })
        ),
        "expected structural ClearDenom::DegreeCap, got {err:?}"
    );
}

#[test]
fn growing_rational_accumulator_charges_quadratically_and_exhausts_budget() {
    // Stationary model: start == finish == (0, 0), touch == {(0, 0)}, mass == 1.
    let mut model = forced_jump_model();
    model.start = Point2::new(rat(0, 1), rat(0, 1));
    model.finish = Point2::new(rat(0, 1), rat(0, 1));
    model.touch = vec![Point2::new(rat(0, 1), rat(0, 1))];

    // 24 pieces with distinct large one-word primes as denominators so each addition
    // grows the accumulator denominator by ~32 bits (~12 words by piece 24).
    let primes: [i64; 24] = [
        1_000_000_007,
        1_000_000_009,
        1_000_000_021,
        1_000_000_033,
        1_000_000_087,
        1_000_000_093,
        1_000_000_097,
        1_000_000_103,
        1_000_000_123,
        1_000_000_181,
        1_000_000_207,
        1_000_000_223,
        1_000_000_241,
        1_000_000_271,
        1_000_000_289,
        1_000_000_297,
        1_000_000_321,
        1_000_000_349,
        1_000_000_363,
        1_000_000_403,
        1_000_000_409,
        1_000_000_411,
        1_000_000_427,
        1_000_000_433,
    ];
    model.contact = rat(1, 1);
    model.horizon = rat(primes.len() as i64, 1);

    let mut raw_primal = Vec::with_capacity(primes.len());
    let mut raw_dual = Vec::with_capacity(primes.len());
    let mut const_primal = Vec::with_capacity(primes.len());
    for (i, &p) in primes.iter().enumerate() {
        let stop = rat((i + 1) as i64, 1);
        raw_primal.push(RawPrimalPiece {
            stop: stop.clone(),
            path: [RatPoly::zero(), RatPoly::zero()],
            term_upper: vec![RatPoly::constant(rat(1, p))],
        });
        const_primal.push(RawPrimalPiece {
            stop: stop.clone(),
            path: [RatPoly::zero(), RatPoly::zero()],
            term_upper: vec![RatPoly::constant(rat(1, 2))],
        });
        raw_dual.push(RawDualPiece {
            stop,
            costate: [RatPoly::zero(), RatPoly::zero()],
            tests: vec![[RatPoly::zero(), RatPoly::zero()]],
            envelope: RatPoly::constant(rat(1, p)),
        });
    }

    let generous = WorkBudget::new(2_000_000_000, 10_000, 10);
    let (_, const_usage) = certify_raw_primal(&model, 1, const_primal, generous).unwrap();
    let (_, prime_usage) = certify_raw_primal(&model, 1, raw_primal.clone(), generous).unwrap();
    assert!(
        prime_usage.read_words > const_usage.read_words + 150,
        "growing prime-product accumulator must charge significantly more read words ({} vs {})",
        prime_usage.read_words,
        const_usage.read_words
    );

    // Budget sufficient for constant-denominator replay must reject the growing prime accumulator.
    let tight = WorkBudget::new(const_usage.read_words + 50, 10_000, 10);
    let primal_err = certify_raw_primal(&model, 1, raw_primal, tight).unwrap_err();
    assert!(matches!(
        primal_err,
        ProducerError::PrimalRejected {
            refusal: PrimalRefusal::Budget(_),
            ..
        }
    ));

    // Dual integral accumulator must likewise reflect growing denominator words.
    let (_, dual_usage) = certify_raw_dual(&model, 1, raw_dual.clone(), generous).unwrap();
    let tight_dual = WorkBudget::new(dual_usage.read_words - 10, 10_000, 10);
    let dual_err = certify_raw_dual(&model, 1, raw_dual, tight_dual).unwrap_err();
    assert!(matches!(
        dual_err,
        ProducerError::DualRejected {
            refusal: DualArcRefusal::Budget(_),
            ..
        }
    ));
}

#[test]
fn over_cap_model_is_refused_before_mass_loop() {
    let mut model = forced_jump_model();
    // Single slope integer > 16 KiB exceeds MAX_MODEL_ID_BYTES before any mass loop runs.
    let huge = BigInt::from(1u8) << (17 * 1024 * 8);
    model.terms[0].slope.x = BigRational::from_integer(huge);
    assert!(matches!(
        model.validate(),
        Err(ModelError::Framing(
            navier_core::FrameError::CapacityExceeded
        ))
    ));
}

#[test]
fn identity_cap_preflight_matches_exact_encoded_bytes_around_16kib() {
    // 1,000 copies of the origin across three generator lists encodes to 12,112 bytes
    // (12 bytes per origin point, NOT 20 bytes), so it must be accepted.
    let origin = Point2::new(rat(0, 1), rat(0, 1));
    let model_1k = SlabModel {
        terms: vec![RatTerm {
            s11: rat(0, 1),
            s12: rat(0, 1),
            s22: rat(0, 1),
            base: rat(1, 1),
            slope: origin.clone(),
        }],
        start: origin.clone(),
        finish: origin.clone(),
        contact: rat(1, 2),
        horizon: rat(1, 1),
        first: vec![origin.clone(); 400],
        second: vec![origin.clone(); 400],
        touch: vec![origin.clone(); 200],
    };
    assert_eq!(model_1k.check_identity_byte_cap(), Ok(()));
    let id_1k = model_1k.canonical_id().expect("12 KiB model must encode");
    assert!(id_1k.as_bytes().len() <= navier_action::model::MAX_MODEL_ID_BYTES);
    assert_eq!(model_1k.validate(), Ok(()));

    // Craft exact boundary models: just below, exactly at (16_384), and 1 byte above (16_385).
    let base_model = forced_jump_model();
    let base_len = base_model.canonical_id().unwrap().as_bytes().len();
    let base_slope_bytes = 0usize; // forced_jump_model has slope.x == 0/1 (0 num bytes)
    let room = navier_action::model::MAX_MODEL_ID_BYTES - base_len + base_slope_bytes;

    // A non-zero positive integer with exactly `k` big-endian bytes: `1 << (8*(k-1))`.
    let make_with_slope_bytes = |k: usize| {
        let mut m = base_model.clone();
        let val = BigInt::from(1u8) << (8 * (k - 1));
        m.terms[0].slope.x = BigRational::from_integer(val);
        m
    };

    let below = make_with_slope_bytes(room - 1);
    assert_eq!(below.check_identity_byte_cap(), Ok(()));
    assert_eq!(
        below.canonical_id().unwrap().as_bytes().len(),
        navier_action::model::MAX_MODEL_ID_BYTES - 1
    );

    let exact = make_with_slope_bytes(room);
    assert_eq!(exact.check_identity_byte_cap(), Ok(()));
    assert_eq!(
        exact.canonical_id().unwrap().as_bytes().len(),
        navier_action::model::MAX_MODEL_ID_BYTES
    );

    let above = make_with_slope_bytes(room + 1);
    assert_eq!(
        above.check_identity_byte_cap(),
        Err(ModelError::Framing(
            navier_core::FrameError::CapacityExceeded
        ))
    );
    assert_eq!(
        above.canonical_id(),
        Err(ModelError::Framing(
            navier_core::FrameError::CapacityExceeded
        ))
    );
}

#[test]
fn long_continued_fraction_stop_times_do_not_overflow_stack() {
    // Two consecutive Fibonacci convergents F_{n+1}/F_n and F_{n+2}/F_{n+1} share
    // a continued-fraction prefix of length ~n; num_rational::BigRational::cmp
    // recurses once per continued-fraction term and overflows stacks for large n,
    // whereas cross-multiplication runs in O(1) stack depth.
    let mut a = BigInt::from(1u8);
    let mut b = BigInt::from(1u8);
    for _ in 0..8_000 {
        let next = &a + &b;
        a = b;
        b = next;
    }
    let c = &a + &b;
    // Both ratios are canonical (consecutive Fibonacci numbers are coprime) and lie in (1, 2).
    let r1 = BigRational::new_raw(b.clone(), a);
    let r2 = BigRational::new_raw(c, b);
    assert!(navier_action::poly::cmp_canonical_rational(&r1, &r2).is_ne());

    // Run dual checker stop-time ordering with r1 and r2 on a small 256 KiB stack thread.
    let handle = std::thread::Builder::new()
        .stack_size(256 * 1024)
        .spawn(move || {
            let mut model = forced_jump_model();
            model.contact = rat(1, 2);
            model.horizon = rat(3, 1);
            let zero_ev = SignEvidence::zero_nonnegative();
            let cert = DualArcCertificate {
                cut: 1,
                pieces: vec![
                    DualArcPiece {
                        stop: r1,
                        costate: [RatPoly::zero(), RatPoly::zero()],
                        tests: vec![[RatPoly::zero(), RatPoly::zero()]],
                        envelope: RatPoly::zero(),
                        rate_evidence: [zero_ev.clone(), zero_ev.clone()],
                        vertex_evidence: vec![zero_ev.clone(); model.first.len()],
                    },
                    DualArcPiece {
                        stop: r2,
                        costate: [RatPoly::zero(), RatPoly::zero()],
                        tests: vec![[RatPoly::zero(), RatPoly::zero()]],
                        envelope: RatPoly::zero(),
                        rate_evidence: [zero_ev.clone(), zero_ev.clone()],
                        vertex_evidence: vec![zero_ev.clone(); model.second.len()],
                    },
                ],
            };
            let res = verify_dual_arc(&model, &cert, WorkBudget::new(10_000_000, 10_000, 10));
            // Must return a clean refusal (NonIncreasingStop or ContactTimeMismatch), never abort.
            assert!(matches!(res.verdict, Verdict::Refused(_)));
        })
        .expect("spawn small-stack thread");
    handle.join().expect("thread must not overflow stack");
}

#[test]
fn primal_budget_exhausted_at_end_of_preflight_refuses_before_endpoint_and_guard_checks() {
    let model = forced_jump_model();
    let first_hs_count = navier_action::model::convex_hull_halfspaces(&model.first)
        .unwrap()
        .len();
    let second_hs_count = navier_action::model::convex_hull_halfspaces(&model.second)
        .unwrap()
        .len();
    let zero_ev = SignEvidence::zero_nonnegative();
    // Deliberately wrong start point (99, 99) so if endpoint evaluation ran without
    // charging, it would return StartMismatch instead of Budget.
    let bad_start_witness = PrimalPathWitness {
        cut: 1,
        pieces: vec![
            PrimalPiece {
                stop: rat(1, 4),
                path: [RatPoly::constant(rat(99, 1)), RatPoly::constant(rat(99, 1))],
                term_upper: vec![RatPoly::constant(rat(1, 1))],
                rate_evidence: [zero_ev.clone(), zero_ev.clone()],
                hull_evidence: vec![zero_ev.clone(); first_hs_count],
                mass_pos_evidence: vec![zero_ev.clone()],
                upper_evidence: vec![zero_ev.clone()],
            },
            PrimalPiece {
                stop: rat(1, 1),
                path: [RatPoly::constant(rat(99, 1)), RatPoly::constant(rat(99, 1))],
                term_upper: vec![RatPoly::constant(rat(1, 1))],
                rate_evidence: [zero_ev.clone(), zero_ev.clone()],
                hull_evidence: vec![zero_ev.clone(); second_hs_count],
                mass_pos_evidence: vec![zero_ev.clone()],
                upper_evidence: vec![zero_ev.clone()],
            },
        ],
    };

    // Measure exact usage when StartMismatch triggers under a generous budget,
    // then trim read_words by 1 so budget runs out BEFORE endpoint evaluation.
    let generous = verify_primal_path(
        &model,
        &bad_start_witness,
        WorkBudget::new(100_000, 1000, 10),
    );
    assert_eq!(
        generous.verdict,
        Verdict::Refused(PrimalRefusal::StartMismatch)
    );

    let tight = verify_primal_path(
        &model,
        &bad_start_witness,
        WorkBudget::new(generous.usage.read_words - 1, 1000, 10),
    );
    assert!(
        matches!(tight.verdict, Verdict::Refused(PrimalRefusal::Budget(_))),
        "expected Budget before endpoint check, got {:?}",
        tight.verdict
    );
}

#[test]
fn psd_validation_with_long_continued_fraction_does_not_overflow_stack() {
    let mut a = BigInt::from(1u8);
    let mut b = BigInt::from(1u8);
    for _ in 0..8_000 {
        let next = &a + &b;
        a = b;
        b = next;
    }
    let c = &a + &b;
    let r1 = BigRational::new_raw(b.clone(), a);
    let r2 = BigRational::new_raw(c, b);
    let handle = std::thread::Builder::new()
        .stack_size(256 * 1024)
        .spawn(move || {
            let mut model = forced_jump_model();
            // s11 = r1, s22 = r1, s12 = r2 => determinant compares r2^2 vs r1^2
            // (both positive, sharing thousands of continued-fraction steps).
            model.terms[0].s11 = r1.clone();
            model.terms[0].s22 = r1;
            model.terms[0].s12 = r2;
            let _ = model.validate();
        })
        .expect("spawn small-stack PSD thread");
    handle
        .join()
        .expect("PSD validation must not overflow stack");
}

#[test]
fn primal_budget_exhausted_before_slab_hull_refuses_before_shape_mismatch() {
    let model = forced_jump_model();
    let zero_ev = SignEvidence::zero_nonnegative();
    // Deliberately wrong hull_evidence count (0 instead of 4) so if slab hulls
    // were built before charging, HullEvidenceCountMismatch would be returned.
    let bad_shape_witness = PrimalPathWitness {
        cut: 1,
        pieces: vec![
            PrimalPiece {
                stop: rat(1, 4),
                path: [RatPoly::zero(), RatPoly::zero()],
                term_upper: vec![RatPoly::zero()],
                rate_evidence: [zero_ev.clone(), zero_ev.clone()],
                hull_evidence: vec![],
                mass_pos_evidence: vec![zero_ev.clone()],
                upper_evidence: vec![zero_ev.clone()],
            },
            PrimalPiece {
                stop: rat(1, 1),
                path: [RatPoly::zero(), RatPoly::zero()],
                term_upper: vec![RatPoly::zero()],
                rate_evidence: [zero_ev.clone(), zero_ev.clone()],
                hull_evidence: vec![],
                mass_pos_evidence: vec![zero_ev.clone()],
                upper_evidence: vec![zero_ev.clone()],
            },
        ],
    };

    let generous = verify_primal_path(
        &model,
        &bad_shape_witness,
        WorkBudget::new(100_000, 1000, 10),
    );
    assert!(matches!(
        generous.verdict,
        Verdict::Refused(PrimalRefusal::HullEvidenceCountMismatch { .. })
    ));

    // Trim read_words by 1: must refuse with Budget BEFORE slab hull construction.
    let tight = verify_primal_path(
        &model,
        &bad_shape_witness,
        WorkBudget::new(generous.usage.read_words - 1, 1000, 10),
    );
    assert!(
        matches!(tight.verdict, Verdict::Refused(PrimalRefusal::Budget(_))),
        "expected Budget before slab hull build, got {:?}",
        tight.verdict
    );
}

#[test]
fn synthesized_sign_evidence_retains_compact_leaf_capacity() {
    let ev = synthesize_sign_evidence(&RatPoly::constant(rat(1, 1)), true).unwrap();
    let SignEvidence::Subdivision { leaves, .. } = ev else {
        panic!("expected subdivision evidence");
    };
    assert_eq!(leaves.len(), 1);
    assert_eq!(
        leaves.capacity(),
        leaves.len(),
        "SignEvidence must not retain 4096-leaf scratch capacity"
    );
}

#[test]
fn wide_seam_jump_over_large_guard_charges_jump_width_per_generator() {
    let mut model = forced_jump_model();
    // 200 small guard generators (each 12 bytes => ~2.5 KiB total, well below 16 KiB).
    model.touch = vec![Point2::new(rat(1, 1), rat(0, 1)); 200];

    let wide_neg = BigRational::from_integer(-(BigInt::from(1u8) << 2048usize));
    let small_neg = rat(-1, 1);
    let make_dual = |p0_val: BigRational| {
        vec![
            RawDualPiece {
                stop: rat(1, 4),
                costate: [RatPoly::constant(p0_val), RatPoly::zero()],
                tests: vec![[RatPoly::zero(), RatPoly::zero()]],
                envelope: RatPoly::zero(),
            },
            RawDualPiece {
                stop: rat(1, 1),
                costate: [RatPoly::zero(), RatPoly::zero()],
                tests: vec![[RatPoly::zero(), RatPoly::zero()]],
                envelope: RatPoly::zero(),
            },
        ]
    };

    let generous = WorkBudget::new(1_000_000_000, 10_000, 10);
    let (_, small_usage) = certify_raw_dual(&model, 1, make_dual(small_neg), generous).unwrap();
    let (_, wide_usage) =
        certify_raw_dual(&model, 1, make_dual(wide_neg.clone()), generous).unwrap();

    // 200 generators * ~32 jump words must add thousands of billed read words.
    assert!(
        wide_usage.read_words > small_usage.read_words + 4_000,
        "wide jump over 200 guard generators must charge per-generator jump width ({} vs {})",
        wide_usage.read_words,
        small_usage.read_words
    );

    let tight = WorkBudget::new(wide_usage.read_words - 100, 10_000, 10);
    let err = certify_raw_dual(&model, 1, make_dual(wide_neg), tight).unwrap_err();
    assert!(matches!(
        err,
        ProducerError::DualRejected {
            refusal: DualArcRefusal::Budget(_),
            ..
        }
    ));
}

#[test]
fn pairwise_coprime_denominators_abort_early_and_empty_hull_returns_none() {
    // 20 distinct large 31-bit primes: full LCM is ~620 bits, but early WidthCap
    // aborts as soon as partial LCM exceeds max_den_bits + 128 (~159 bits).
    let primes: [i64; 20] = [
        1_000_000_007,
        1_000_000_009,
        1_000_000_021,
        1_000_000_033,
        1_000_000_087,
        1_000_000_093,
        1_000_000_097,
        1_000_000_103,
        1_000_000_123,
        1_000_000_181,
        1_000_000_207,
        1_000_000_223,
        1_000_000_241,
        1_000_000_271,
        1_000_000_289,
        1_000_000_297,
        1_000_000_321,
        1_000_000_349,
        1_000_000_363,
        1_000_000_403,
    ];
    let poly = RatPoly::from_coeffs(primes.iter().map(|&p| rat(1, p)).collect());
    let mut charged = 0u64;
    let res = poly.to_primitive_i128_metered(32, |w| {
        charged += w;
        Ok::<(), ()>(())
    });
    assert!(matches!(
        res,
        Err(Err(navier_action::poly::ClearDenomError::WidthCap { .. }))
    ));
    // Early abort stops around 6 primes (<100 billed words), far below full 20-prime LCM work.
    assert!(
        charged > 0 && charged < 200,
        "unexpected LCM work: {charged}"
    );

    // Public geometry helpers return None instead of panicking on empty slices.
    assert_eq!(navier_action::model::convex_hull_halfspaces(&[]), None);
    assert_eq!(
        navier_action::model::support(&[], &Point2::new(rat(1, 1), rat(0, 1))),
        None
    );

    // Equivalent unreduced vertices (1/2, 0) and new_raw(2, 4) must normalize
    // and deduplicate to a singleton rather than emitting vacuous segment half-spaces.
    let v1 = Point2::new(rat(1, 2), rat(0, 1));
    let v2 = Point2::new(
        BigRational::new_raw(BigInt::from(2), BigInt::from(4)),
        BigRational::new_raw(BigInt::from(0), BigInt::from(-3)),
    );
    let hull = navier_action::model::convex_hull_halfspaces(&[v1.clone(), v2.clone()])
        .expect("normalized singleton hull");
    assert_eq!(hull.len(), 4);
    assert!(navier_action::model::point_in_hull(
        &[v1.clone(), v2.clone()],
        &v1
    ));
    assert!(!navier_action::model::point_in_hull(
        &[v1.clone(), v2.clone()],
        &Point2::new(rat(10, 1), rat(10, 1))
    ));
    // Zero-denominator coordinate is rejected cleanly without panicking.
    let bad_pt = Point2::new(
        BigRational::new_raw(BigInt::from(1), BigInt::from(0)),
        rat(0, 1),
    );
    assert_eq!(
        navier_action::model::convex_hull_halfspaces(std::slice::from_ref(&bad_pt)),
        None
    );
    assert!(!navier_action::model::point_in_hull(&[v1], &bad_pt));
}

#[test]
fn nonzero_psd_cancelling_wide_products_charge_quadratic_operand_widths() {
    // Nonzero rank-1 PSD matrix S = [[1, -1], [-1, 1]] (det = 0):
    // for z = (w, w), S z = (0, 0) and z^T S z = w^2 - 2 w^2 + w^2 = 0,
    // so wide rational products cancel to zero after multiplication.
    let mut model = forced_jump_model();
    model.terms = vec![RatTerm {
        s11: rat(1, 1),
        s12: rat(-1, 1),
        s22: rat(1, 1),
        base: rat(1, 1),
        slope: Point2::new(rat(0, 1), rat(0, 1)),
    }];

    let small_w = BigRational::from_integer(BigInt::from(1u8) << 64usize);
    let wide_w = BigRational::from_integer(BigInt::from(1u8) << 2048usize);
    let make_cert = |w: BigRational| {
        let z = [RatPoly::constant(w.clone()), RatPoly::constant(w)];
        let zero_ev = SignEvidence::zero_nonnegative();
        DualArcCertificate {
            cut: 1,
            pieces: vec![
                DualArcPiece {
                    stop: rat(1, 4),
                    costate: [RatPoly::zero(), RatPoly::zero()],
                    tests: vec![z],
                    envelope: RatPoly::zero(),
                    rate_evidence: [zero_ev.clone(), zero_ev.clone()],
                    vertex_evidence: vec![zero_ev.clone(); model.first.len()],
                },
                DualArcPiece {
                    stop: rat(1, 1),
                    costate: [RatPoly::zero(), RatPoly::zero()],
                    tests: vec![[RatPoly::zero(), RatPoly::zero()]],
                    envelope: RatPoly::zero(),
                    rate_evidence: [zero_ev.clone(), zero_ev.clone()],
                    vertex_evidence: vec![zero_ev.clone(); model.second.len()],
                },
            ],
        }
    };

    let generous = WorkBudget::new(200_000_000, 10_000, 10);
    let small_res = verify_dual_arc(&model, &make_cert(small_w), generous);
    let wide_res = verify_dual_arc(&model, &make_cert(wide_w.clone()), generous);
    assert!(matches!(small_res.verdict, Verdict::Certified(_)));
    assert!(matches!(wide_res.verdict, Verdict::Certified(_)));

    // 2048-bit operand has ~33 words => z_words ~ 66 => quadratic precharge ~ 4356 words,
    // far above linear width (~66 words).
    assert!(
        wide_res.usage.read_words > small_res.usage.read_words + 3_000,
        "cancelling wide products must charge quadratically ({} vs {})",
        wide_res.usage.read_words,
        small_res.usage.read_words
    );

    let tight = WorkBudget::new(wide_res.usage.read_words - 500, 10_000, 10);
    let refused = verify_dual_arc(&model, &make_cert(wide_w), tight);
    assert!(matches!(
        refused.verdict,
        Verdict::Refused(DualArcRefusal::Budget(_))
    ));
}

#[test]
fn wide_canonical_stop_and_coeff_charge_quadratic_gcd_work_before_gcd() {
    let model = forced_jump_model();
    // Canonical 1 / (2^4096 - 1): 65 words => quadratic GCD charge ~ 4225 words.
    let den = (BigInt::from(1u8) << 4096usize) - BigInt::from(1u8);
    let expensive_stop = BigRational::new_raw(BigInt::from(1u8), den);
    let zero_ev = SignEvidence::zero_nonnegative();
    let cert = DualArcCertificate {
        cut: 1,
        pieces: vec![
            DualArcPiece {
                stop: expensive_stop.clone(),
                costate: [RatPoly::zero(), RatPoly::zero()],
                tests: vec![[RatPoly::zero(), RatPoly::zero()]],
                envelope: RatPoly::zero(),
                rate_evidence: [zero_ev.clone(), zero_ev.clone()],
                vertex_evidence: vec![zero_ev.clone(); model.first.len()],
            },
            DualArcPiece {
                stop: rat(1, 1),
                costate: [RatPoly::zero(), RatPoly::zero()],
                tests: vec![[RatPoly::zero(), RatPoly::zero()]],
                envelope: RatPoly::zero(),
                rate_evidence: [zero_ev.clone(), zero_ev.clone()],
                vertex_evidence: vec![zero_ev.clone(); model.second.len()],
            },
        ],
    };
    // Linear-sized budget (1,000 words) easily covers model validation (~200 words)
    // and linear stop width (65 words), but MUST refuse quadratic GCD work (~4225 words).
    let linear_budget = WorkBudget::new(1_000, 10_000, 10);
    let dual_res = verify_dual_arc(&model, &cert, linear_budget);
    assert!(
        matches!(
            dual_res.verdict,
            Verdict::Refused(DualArcRefusal::Budget(_))
        ),
        "expected Budget refusal before stop GCD, got {:?}",
        dual_res.verdict
    );

    // Same quadratic GCD refusal for an expensive witness polynomial coefficient.
    let first_hs_count = navier_action::model::convex_hull_halfspaces(&model.first)
        .unwrap()
        .len();
    let second_hs_count = navier_action::model::convex_hull_halfspaces(&model.second)
        .unwrap()
        .len();
    let primal_witness = PrimalPathWitness {
        cut: 1,
        pieces: vec![
            PrimalPiece {
                stop: rat(1, 4),
                path: [RatPoly::zero(), RatPoly::zero()],
                term_upper: vec![RatPoly::constant(expensive_stop)],
                rate_evidence: [zero_ev.clone(), zero_ev.clone()],
                hull_evidence: vec![zero_ev.clone(); first_hs_count],
                mass_pos_evidence: vec![zero_ev.clone()],
                upper_evidence: vec![zero_ev.clone()],
            },
            PrimalPiece {
                stop: rat(1, 1),
                path: [RatPoly::zero(), RatPoly::zero()],
                term_upper: vec![RatPoly::zero()],
                rate_evidence: [zero_ev.clone(), zero_ev.clone()],
                hull_evidence: vec![zero_ev.clone(); second_hs_count],
                mass_pos_evidence: vec![zero_ev.clone()],
                upper_evidence: vec![zero_ev.clone()],
            },
        ],
    };
    let primal_res = verify_primal_path(&model, &primal_witness, linear_budget);
    assert!(
        matches!(
            primal_res.verdict,
            Verdict::Refused(PrimalRefusal::Budget(_))
        ),
        "expected Budget refusal before coeff GCD, got {:?}",
        primal_res.verdict
    );
}

#[test]
fn certified_bounds_equality_does_not_overflow_stack_on_fibonacci_actions() {
    let mut a = BigInt::from(1u8);
    let mut b = BigInt::from(1u8);
    for _ in 0..8_000 {
        let next = &a + &b;
        a = b;
        b = next;
    }
    let c = &a + &b;
    let r1 = BigRational::new_raw(b.clone(), a);
    let r2 = BigRational::new_raw(c, b);

    let handle = std::thread::Builder::new()
        .stack_size(256 * 1024)
        .spawn(move || {
            // Stationary model with unit-duration pieces and constant positive
            // envelopes `r1` / `r2`: total action equals `r1` / `r2`.
            let mut model = forced_jump_model();
            model.start = Point2::new(rat(0, 1), rat(0, 1));
            model.finish = Point2::new(rat(0, 1), rat(0, 1));
            model.touch = vec![Point2::new(rat(0, 1), rat(0, 1))];
            model.contact = rat(1, 1);
            model.horizon = rat(2, 1);

            let make_upper = |env: BigRational| {
                let raw = vec![
                    RawPrimalPiece {
                        stop: rat(1, 1),
                        path: [RatPoly::zero(), RatPoly::zero()],
                        term_upper: vec![RatPoly::constant(env)],
                    },
                    RawPrimalPiece {
                        stop: rat(2, 1),
                        path: [RatPoly::zero(), RatPoly::zero()],
                        term_upper: vec![RatPoly::zero()],
                    },
                ];
                certify_raw_primal(&model, 1, raw, WorkBudget::new(100_000_000, 10_000, 10))
                    .expect("valid constant Fibonacci envelope")
                    .0
            };

            let u1 = make_upper(r1.clone());
            let u1_copy = make_upper(r1);
            let u2 = make_upper(r2);
            assert_eq!(u1, u1_copy);
            assert_ne!(u1, u2);
        })
        .expect("spawn small-stack equality thread");
    handle
        .join()
        .expect("CertifiedUpperBound equality must not overflow stack");
}

#[test]
fn wide_path_on_hull_edge_cancelling_to_zero_slack_is_charged_before_eval() {
    // Model with a wide normal edge: first slab has vertices (0, 0), (0, 1), (W, 0)
    // and we put a path right along the diagonal edge x + W*y = W (slack == 0)
    // using a wide rational coordinate so slack cancels to 0 identically.
    let mut model = forced_jump_model();
    let w_big = BigInt::from(1u8) << 1024usize;
    let inv_w = BigRational::new(BigInt::from(1u8), w_big.clone());
    // Slab `first` is triangle {(0, 0), (1, 0), (1, inv_w)} -> edge y = inv_w * x has wide normal.
    model.start = Point2::new(rat(0, 1), rat(0, 1));
    model.finish = Point2::new(rat(1, 1), inv_w.clone());
    model.first = vec![
        Point2::new(rat(0, 1), rat(0, 1)),
        Point2::new(rat(1, 1), rat(0, 1)),
        Point2::new(rat(1, 1), inv_w.clone()),
    ];
    model.second = model.first.clone();
    model.touch = vec![Point2::new(rat(1, 1), inv_w.clone())];

    let raw_small = vec![
        RawPrimalPiece {
            stop: rat(1, 4),
            path: [
                RatPoly::from_coeffs(vec![rat(0, 1), rat(1, 1)]),
                RatPoly::from_coeffs(vec![rat(0, 1), inv_w.clone()]),
            ],
            term_upper: vec![RatPoly::constant(rat(2, 1))],
        },
        RawPrimalPiece {
            stop: rat(1, 1),
            path: [RatPoly::constant(rat(1, 1)), RatPoly::constant(inv_w)],
            term_upper: vec![RatPoly::zero()],
        },
    ];
    let generous = WorkBudget::new(200_000_000, 10_000, 10);
    let (_, usage) = certify_raw_primal(&model, 1, raw_small.clone(), generous).unwrap();
    // Operand-width product charge on the wide edge must be substantial (> 1,000 words).
    assert!(
        usage.read_words > 1_000,
        "wide hull edge slack must charge operand widths ({})",
        usage.read_words
    );
    let tight = WorkBudget::new(usage.read_words - 50, 10_000, 10);
    let err = certify_raw_primal(&model, 1, raw_small, tight).unwrap_err();
    assert!(matches!(
        err,
        ProducerError::PrimalRejected {
            refusal: PrimalRefusal::Budget(_),
            ..
        }
    ));
}

#[test]
fn metered_clear_denom_charges_before_first_gcd() {
    // Even on an unreduced or zero-denominator coefficient, a callback that
    // refuses every charge MUST stop BEFORE validate_rational runs GCD.
    let unreduced = RatPoly::constant(BigRational::new_raw(BigInt::from(2), BigInt::from(4)));
    let res = unreduced.to_primitive_i128_metered(32, |_| Err("budget"));
    assert_eq!(res, Err(Ok("budget")));

    let zero_den = RatPoly::constant(BigRational::new_raw(BigInt::from(1), BigInt::from(0)));
    let res2 = zero_den.to_primitive_i128_metered(32, |_| Err("budget"));
    assert_eq!(res2, Err(Ok("budget")));
}

#[test]
fn public_input_equality_handles_wide_fibonacci_and_zero_denom_without_panic() {
    let mut a = BigInt::from(1u8);
    let mut b = BigInt::from(1u8);
    for _ in 0..8_000 {
        let next = &a + &b;
        a = b;
        b = next;
    }
    let c = &a + &b;
    let r1 = BigRational::new_raw(b.clone(), a);
    let r2 = BigRational::new_raw(c, b);

    let handle = std::thread::Builder::new()
        .stack_size(256 * 1024)
        .spawn(move || {
            let p1 = RatPoly::constant(r1.clone());
            let p2 = RatPoly::constant(r2.clone());
            assert_ne!(p1, p2);
            assert_eq!(p1, p1.clone());

            let pt1 = Point2::new(r1.clone(), rat(0, 1));
            let pt2 = Point2::new(r2, rat(0, 1));
            assert_ne!(pt1, pt2);
            assert_eq!(pt1, pt1.clone());

            // Malformed zero-denominator raw rational compared with finite rational
            // must return false cleanly instead of dividing by zero.
            let bad = BigRational::new_raw(BigInt::from(1), BigInt::from(0));
            let bad_same = BigRational::new_raw(BigInt::from(1), BigInt::from(0));
            let bad_diff = BigRational::new_raw(BigInt::from(2), BigInt::from(0));
            let poly_bad = RatPoly::constant(bad.clone());
            let poly_bad_same = RatPoly::constant(bad_same);
            let poly_bad_diff = RatPoly::constant(bad_diff);
            let poly_fin = RatPoly::constant(r1);
            assert_ne!(poly_bad, poly_fin);
            assert_eq!(poly_bad, poly_bad_same);
            assert_ne!(poly_bad, poly_bad_diff);

            let pt_bad = Point2::new(bad, rat(0, 1));
            assert_ne!(pt_bad, pt1);
        })
        .expect("spawn small-stack input equality thread");
    handle
        .join()
        .expect("public input equality must neither overflow stack nor divide by zero");
}

#[test]
fn upper_synthesis_failure_after_lower_replay_preserves_prior_replay_usage() {
    let model = forced_jump_model();
    let dual_pieces = vec![
        RawDualPiece {
            stop: rat(1, 4),
            costate: [RatPoly::constant(rat(4, 1)), RatPoly::constant(rat(4, 1))],
            tests: vec![[RatPoly::constant(rat(2, 1)), RatPoly::constant(rat(2, 1))]],
            envelope: RatPoly::constant(rat(8, 1)),
        },
        RawDualPiece {
            stop: rat(1, 1),
            costate: [RatPoly::constant(rat(4, 3)), RatPoly::constant(rat(4, 3))],
            tests: vec![[RatPoly::constant(rat(2, 3)), RatPoly::constant(rat(2, 3))]],
            envelope: RatPoly::constant(rat(8, 9)),
        },
    ];
    let generous = WorkBudget::new(200_000_000, 1000, 10);
    let (_, u_lo) = certify_raw_dual(&model, 1, dual_pieces, generous).unwrap();
    assert!(u_lo.read_words > 0);

    // Simulate an upper synthesis failure (e.g. invalid cut = 0 -> InvalidInput)
    // after lower replay already succeeded, then verify `with_prior_usage` retains `u_lo`.
    let upper_err = certify_raw_primal(&model, 0, vec![], generous)
        .unwrap_err()
        .with_prior_usage(u_lo);
    assert_eq!(upper_err.replay_usage(), u_lo);
    assert!(matches!(
        upper_err,
        ProducerError::AfterReplay {
            usage,
            source,
        } if usage == u_lo && matches!(*source, ProducerError::InvalidInput(_))
    ));
}

#[test]
fn accumulator_quadratic_reservation_exhausts_before_last_prime_addition() {
    // Stationary model with 20 distinct large prime envelopes: at the 20th piece,
    // the accumulated denominator has ~10 words so the quadratic accumulator
    // reservation (~100+ words) exceeds a budget trimmed just below the final
    // accumulator charge, refusing with Budget BEFORE performing the addition.
    let mut model = forced_jump_model();
    model.start = Point2::new(rat(0, 1), rat(0, 1));
    model.finish = Point2::new(rat(0, 1), rat(0, 1));
    model.touch = vec![Point2::new(rat(0, 1), rat(0, 1))];
    let primes: [i64; 20] = [
        1_000_000_007,
        1_000_000_009,
        1_000_000_021,
        1_000_000_033,
        1_000_000_087,
        1_000_000_093,
        1_000_000_097,
        1_000_000_103,
        1_000_000_123,
        1_000_000_181,
        1_000_000_207,
        1_000_000_223,
        1_000_000_241,
        1_000_000_271,
        1_000_000_289,
        1_000_000_297,
        1_000_000_321,
        1_000_000_349,
        1_000_000_363,
        1_000_000_403,
    ];
    model.contact = rat(1, 1);
    model.horizon = rat(primes.len() as i64, 1);

    let raw_primal: Vec<RawPrimalPiece> = primes
        .iter()
        .enumerate()
        .map(|(i, &p)| RawPrimalPiece {
            stop: rat((i + 1) as i64, 1),
            path: [RatPoly::zero(), RatPoly::zero()],
            term_upper: vec![RatPoly::constant(rat(1, p))],
        })
        .collect();

    let generous = WorkBudget::new(1_000_000_000, 10_000, 10);
    let (_, full_usage) = certify_raw_primal(&model, 1, raw_primal.clone(), generous).unwrap();
    // Trimming 1 word below full_usage hits the final accumulator reservation
    // right after the last upper-gap sign replay succeeds.
    let tight = WorkBudget::new(full_usage.read_words - 1, 10_000, 10);
    let err = certify_raw_primal(&model, 1, raw_primal, tight).unwrap_err();
    assert!(matches!(
        err,
        ProducerError::PrimalRejected {
            refusal: PrimalRefusal::Budget(_),
            ..
        }
    ));
}

#[test]
fn wide_rank_one_matrix_cancelling_across_multiple_pieces_bills_quadratic_per_piece() {
    // Rank-1 PSD matrix S = [[w, w], [w, w]] where w = 1 / (2^1024 - 1) (~17 words)
    // and constant narrow test z = (1, -1): S z = (0, 0) and z^T S z = 0, so both
    // apply() and quad() run wide GCD reductions before cancelling to zero.
    let mut model = forced_jump_model();
    let w = BigRational::new(
        BigInt::from(1u8),
        (BigInt::from(1u8) << 1024usize) - BigInt::from(1u8),
    );
    model.terms = vec![RatTerm {
        s11: w.clone(),
        s12: w.clone(),
        s22: w,
        base: rat(1, 1),
        slope: Point2::new(rat(0, 1), rat(0, 1)),
    }];
    model.contact = rat(1, 1);
    model.horizon = rat(8, 1);

    let zero_ev = SignEvidence::zero_nonnegative();
    let make_cert = |n_pieces: usize| DualArcCertificate {
        cut: 1,
        pieces: (0..n_pieces)
            .map(|j| DualArcPiece {
                stop: rat((j + 1) as i64, 1),
                costate: [RatPoly::zero(), RatPoly::zero()],
                tests: vec![[RatPoly::constant(rat(1, 1)), RatPoly::constant(rat(-1, 1))]],
                envelope: RatPoly::zero(),
                rate_evidence: [zero_ev.clone(), zero_ev.clone()],
                vertex_evidence: vec![
                    zero_ev.clone();
                    if j < 1 {
                        model.first.len()
                    } else {
                        model.second.len()
                    }
                ],
            })
            .collect(),
    };

    let generous = WorkBudget::new(1_000_000_000, 10_000, 10);
    let cert2 = {
        let mut m2 = model.clone();
        m2.horizon = rat(2, 1);
        verify_dual_arc(&m2, &make_cert(2), generous)
    };
    let cert8 = verify_dual_arc(&model, &make_cert(8), generous);
    assert!(matches!(cert2.verdict, Verdict::Certified(_)));
    assert!(matches!(cert8.verdict, Verdict::Certified(_)));
    // Each of the 6 extra pieces must pay quadratic matrix-width work (~2 * 51^2 > 5,000 words/piece).
    assert!(
        cert8.usage.read_words > cert2.usage.read_words + 20_000,
        "extra pieces with wide cancelling matrix must bill quadratic work per piece ({} vs {})",
        cert8.usage.read_words,
        cert2.usage.read_words
    );

    let tight = WorkBudget::new(cert8.usage.read_words - 5_000, 10_000, 10);
    let refused = verify_dual_arc(&model, &make_cert(8), tight);
    assert!(matches!(
        refused.verdict,
        Verdict::Refused(DualArcRefusal::Budget(_))
    ));
}

#[test]
fn fallible_poly_arithmetic_rejects_zero_denominator_without_panicking() {
    let raw_bad = RatPoly::constant(BigRational::new_raw(BigInt::from(1), BigInt::from(0)));
    assert_eq!(
        raw_bad.try_add(&raw_bad),
        Err(RationalError::ZeroDenominator)
    );
    assert_eq!(
        raw_bad.try_sub(&raw_bad),
        Err(RationalError::ZeroDenominator)
    );
    assert_eq!(
        raw_bad.try_mul(&raw_bad),
        Err(RationalError::ZeroDenominator)
    );
    assert_eq!(
        raw_bad.try_scale(&rat(2, 1)),
        Err(RationalError::ZeroDenominator)
    );
    assert_eq!(
        raw_bad.try_derivative(),
        Err(RationalError::ZeroDenominator)
    );
    assert_eq!(
        raw_bad.try_eval(&rat(1, 2)),
        Err(RationalError::ZeroDenominator)
    );
    assert_eq!(raw_bad.try_mean(), Err(RationalError::ZeroDenominator));
}

#[test]
fn dual_repeated_generators_with_wide_mass_and_duration_cancelling_bill_quadratic_per_vertex() {
    // Wide constant mass `m = 1 + 1/(2^1024 - 1)` (~17 words) and wide piece
    // duration `d = 1 / (2^1024 - 3)` (~17 words), with constant test z = (1, 0)
    // and envelope Q = m so `d * Q - d * m * z^T S z = 0` identically at every
    // vertex while every repeated generator recomputes `d * m`.
    let mut model = forced_jump_model();
    let d1 = (BigInt::from(1u8) << 1024usize) - BigInt::from(1u8);
    let d2 = (BigInt::from(1u8) << 1024usize) - BigInt::from(3u8);
    let wide_mass = BigRational::new(&d1 + BigInt::from(1u8), d1);
    let wide_dur = BigRational::new(BigInt::from(1u8), d2);

    model.terms = vec![RatTerm {
        s11: rat(1, 1),
        s12: rat(0, 1),
        s22: rat(1, 1),
        base: wide_mass.clone(),
        slope: Point2::new(rat(0, 1), rat(0, 1)),
    }];
    model.contact = wide_dur.clone();
    model.horizon = &wide_dur + BigRational::from_integer(1.into());
    model.first = vec![Point2::new(rat(0, 1), rat(0, 1)); 8];
    model.second = vec![Point2::new(rat(0, 1), rat(0, 1))];
    model.start = Point2::new(rat(0, 1), rat(0, 1));
    model.finish = Point2::new(rat(0, 1), rat(0, 1));
    model.touch = vec![Point2::new(rat(0, 1), rat(0, 1))];

    let zero_ev = SignEvidence::zero_nonnegative();
    let make_cert = |n_first_verts: usize| DualArcCertificate {
        cut: 1,
        pieces: vec![
            DualArcPiece {
                stop: wide_dur.clone(),
                costate: [RatPoly::zero(), RatPoly::zero()],
                tests: vec![[RatPoly::constant(rat(1, 1)), RatPoly::zero()]],
                envelope: RatPoly::constant(wide_mass.clone()),
                rate_evidence: [
                    synthesize_sign_evidence(&RatPoly::constant(rat(2, 1)), false).unwrap(),
                    zero_ev.clone(),
                ],
                vertex_evidence: vec![zero_ev.clone(); n_first_verts],
            },
            DualArcPiece {
                stop: model.horizon.clone(),
                costate: [RatPoly::zero(), RatPoly::zero()],
                tests: vec![[RatPoly::constant(rat(1, 1)), RatPoly::zero()]],
                envelope: RatPoly::constant(wide_mass.clone()),
                rate_evidence: [
                    synthesize_sign_evidence(&RatPoly::constant(rat(2, 1)), false).unwrap(),
                    zero_ev.clone(),
                ],
                vertex_evidence: vec![zero_ev.clone()],
            },
        ],
    };

    let generous = WorkBudget::new(100_000_000, 10_000, 10);
    let cert1 = {
        let mut m1 = model.clone();
        m1.first = vec![Point2::new(rat(0, 1), rat(0, 1)); 1];
        verify_dual_arc(&m1, &make_cert(1), generous)
    };
    let cert8 = verify_dual_arc(&model, &make_cert(8), generous);
    assert!(matches!(cert1.verdict, Verdict::Certified(_)));
    assert!(matches!(cert8.verdict, Verdict::Certified(_)));
    // Each of the 7 extra repeated vertices must pay quadratic duration-times-mass
    // and cancellation subtraction work (> 5,000 words per extra vertex).
    assert!(
        cert8.usage.read_words > cert1.usage.read_words + 35_000,
        "repeated generators with wide cancelling vertex work must bill quadratic per vertex ({} vs {})",
        cert8.usage.read_words,
        cert1.usage.read_words
    );

    let tight = WorkBudget::new(cert8.usage.read_words - 5_000, 10_000, 10);
    let refused = verify_dual_arc(&model, &make_cert(8), tight);
    assert!(matches!(
        refused.verdict,
        Verdict::Refused(DualArcRefusal::Budget(_))
    ));
}

#[test]
fn fallible_model_arithmetic_rejects_zero_denominator_without_panicking() {
    let raw_bad = BigRational::new_raw(BigInt::from(1), BigInt::from(0));
    let bad_pt = Point2::new(raw_bad.clone(), rat(0, 1));
    let one_pt = Point2::new(rat(1, 1), rat(0, 1));
    assert_eq!(bad_pt.try_dot(&one_pt), Err(RationalError::ZeroDenominator));
    assert_eq!(bad_pt.try_sub(&one_pt), Err(RationalError::ZeroDenominator));
    assert_eq!(
        bad_pt.try_cross(&one_pt),
        Err(RationalError::ZeroDenominator)
    );

    let bad_term = RatTerm {
        s11: raw_bad.clone(),
        s12: rat(0, 1),
        s22: rat(1, 1),
        base: rat(1, 1),
        slope: one_pt.clone(),
    };
    let ok_pair = [RatPoly::constant(rat(1, 1)), RatPoly::zero()];
    assert_eq!(
        bad_term.try_mass(&one_pt),
        Err(RationalError::ZeroDenominator)
    );
    assert_eq!(
        bad_term.try_is_pos_semidef(),
        Err(RationalError::ZeroDenominator)
    );
    assert_eq!(
        bad_term.try_apply(&ok_pair),
        Err(RationalError::ZeroDenominator)
    );
    assert_eq!(
        bad_term.try_quad(&ok_pair),
        Err(RationalError::ZeroDenominator)
    );
    let bad_slope_term = RatTerm {
        s11: rat(1, 1),
        s12: rat(0, 1),
        s22: rat(1, 1),
        base: rat(1, 1),
        slope: bad_pt.clone(),
    };
    assert_eq!(
        bad_slope_term.try_mass_along(&ok_pair),
        Err(RationalError::ZeroDenominator)
    );

    let bad_hs = HalfSpace {
        normal: bad_pt,
        offset: rat(1, 1),
    };
    assert_eq!(
        bad_hs.try_slack(&one_pt),
        Err(RationalError::ZeroDenominator)
    );
    assert_eq!(
        bad_hs.try_slack_along(&ok_pair),
        Err(RationalError::ZeroDenominator)
    );
}

#[test]
fn synthesize_sign_evidence_reports_not_strictly_positive_for_zero_polynomial() {
    assert_eq!(
        synthesize_sign_evidence(&RatPoly::zero(), true),
        Err(ProducerError::NotStrictlyPositive)
    );
    assert_eq!(
        synthesize_sign_evidence(&RatPoly::zero(), false),
        Ok(SignEvidence::zero_nonnegative())
    );
}

#[test]
fn wide_term_mass_over_many_narrow_generators_bills_quadratic_per_generator() {
    // Wide base and slope (~17 words each -> ~51 words per term) paired with
    // repeated narrow generators: each extra generator must pay quadratic mass
    // normalization work (~(51 + 4)^2 = ~3,025 words) during model preflight.
    let mut model = forced_jump_model();
    let d1 = (BigInt::from(1u8) << 1024usize) - BigInt::from(1u8);
    let d2 = (BigInt::from(1u8) << 1024usize) - BigInt::from(3u8);
    let wide_base = BigRational::new(&d1 + BigInt::from(1u8), d1);
    let wide_slope = BigRational::new(BigInt::from(1u8), d2);

    model.terms = vec![RatTerm {
        s11: rat(1, 1),
        s12: rat(0, 1),
        s22: rat(1, 1),
        base: wide_base,
        slope: Point2::new(wide_slope.clone(), wide_slope),
    }];
    model.start = Point2::new(rat(0, 1), rat(0, 1));
    model.finish = Point2::new(rat(0, 1), rat(0, 1));
    model.touch = vec![Point2::new(rat(0, 1), rat(0, 1))];
    model.first = vec![Point2::new(rat(1, 1), rat(1, 1)); 16];
    model.second = vec![Point2::new(rat(1, 1), rat(1, 1))];

    let zero_ev = SignEvidence::zero_nonnegative();
    let make_cert = |n_first: usize| DualArcCertificate {
        cut: 1,
        pieces: vec![
            DualArcPiece {
                stop: model.contact.clone(),
                costate: [RatPoly::zero(), RatPoly::zero()],
                tests: vec![[RatPoly::zero(), RatPoly::zero()]],
                envelope: RatPoly::zero(),
                rate_evidence: [zero_ev.clone(), zero_ev.clone()],
                vertex_evidence: vec![zero_ev.clone(); n_first],
            },
            DualArcPiece {
                stop: model.horizon.clone(),
                costate: [RatPoly::zero(), RatPoly::zero()],
                tests: vec![[RatPoly::zero(), RatPoly::zero()]],
                envelope: RatPoly::zero(),
                rate_evidence: [zero_ev.clone(), zero_ev.clone()],
                vertex_evidence: vec![zero_ev.clone()],
            },
        ],
    };

    let generous = WorkBudget::new(500_000_000, 10_000, 10);
    let cert1 = {
        let mut m1 = model.clone();
        m1.first = vec![Point2::new(rat(1, 1), rat(1, 1)); 1];
        verify_dual_arc(&m1, &make_cert(1), generous)
    };
    let cert16 = verify_dual_arc(&model, &make_cert(16), generous);
    assert!(matches!(cert1.verdict, Verdict::Certified(_)));
    assert!(matches!(cert16.verdict, Verdict::Certified(_)));
    // 15 extra narrow generators must bill > 40,000 extra read words in quadratic
    // mass validation alone (plus per-vertex replay), well above linear ~1,000.
    assert!(
        cert16.usage.read_words > cert1.usage.read_words + 40_000,
        "wide term over repeated narrow generators must bill quadratic per generator ({} vs {})",
        cert16.usage.read_words,
        cert1.usage.read_words
    );

    let tight = WorkBudget::new(cert16.usage.read_words - 5_000, 10_000, 10);
    let refused = verify_dual_arc(&model, &make_cert(16), tight);
    assert!(matches!(
        refused.verdict,
        Verdict::Refused(DualArcRefusal::Budget(_))
    ));
}

#[test]
fn dual_wide_seam_jump_over_unequal_narrow_generators_meters_support_comparisons() {
    // Wide rational seam jump (~17 words) evaluated over narrow guard generators
    // with distinct support values `(k, 0)`: every generator runs a wide dot
    // product and a wide-by-wide cross-multiplication comparison against `best`.
    let mut model = forced_jump_model();
    let d1 = (BigInt::from(1u8) << 1024usize) - BigInt::from(1u8);
    let wide_jump = BigRational::new(BigInt::from(1u8), d1);

    model.terms = vec![RatTerm {
        s11: rat(1, 1),
        s12: rat(0, 1),
        s22: rat(1, 1),
        base: rat(1, 1),
        slope: Point2::new(rat(0, 1), rat(0, 1)),
    }];
    model.start = Point2::new(rat(0, 1), rat(0, 1));
    model.finish = Point2::new(rat(0, 1), rat(0, 1));
    model.first = vec![Point2::new(rat(0, 1), rat(0, 1))];
    model.second = vec![Point2::new(rat(0, 1), rat(0, 1))];
    model.touch = (1..=16)
        .map(|k| Point2::new(rat(k, 1), rat(0, 1)))
        .collect();

    let zero_ev = SignEvidence::zero_nonnegative();
    let pos_ev = synthesize_sign_evidence(&RatPoly::constant(rat(1, 1)), false).unwrap();
    // Piece 0 has costate (-wide_jump, 0), piece 1 has costate (0, 0), so
    // jump = right - left = (+wide_jump, 0), rate = 2*S*0 - P >= 0 on both pieces,
    // and vertices are at (0, 0) so vertex obligation is identically 0.
    let cert = DualArcCertificate {
        cut: 1,
        pieces: vec![
            DualArcPiece {
                stop: model.contact.clone(),
                costate: [RatPoly::constant(-&wide_jump), RatPoly::zero()],
                tests: vec![[RatPoly::zero(), RatPoly::zero()]],
                envelope: RatPoly::zero(),
                rate_evidence: [pos_ev, zero_ev.clone()],
                vertex_evidence: vec![zero_ev.clone()],
            },
            DualArcPiece {
                stop: model.horizon.clone(),
                costate: [RatPoly::zero(), RatPoly::zero()],
                tests: vec![[RatPoly::zero(), RatPoly::zero()]],
                envelope: RatPoly::zero(),
                rate_evidence: [zero_ev.clone(), zero_ev.clone()],
                vertex_evidence: vec![zero_ev],
            },
        ],
    };

    let generous = WorkBudget::new(100_000_000, 10_000, 10);
    let cert2 = {
        let mut m2 = model.clone();
        m2.touch = vec![
            Point2::new(rat(1, 1), rat(0, 1)),
            Point2::new(rat(2, 1), rat(0, 1)),
        ];
        verify_dual_arc(&m2, &cert, generous)
    };
    let cert16 = verify_dual_arc(&model, &cert, generous);
    assert!(matches!(cert2.verdict, Verdict::Certified(_)));
    assert!(matches!(cert16.verdict, Verdict::Certified(_)));
    // 14 extra narrow guard generators each pay quadratic dot + comparison work
    // (~(19 + 2)^2 + (19 + 19)^2 > 1,800 words/generator -> > 25,000 extra words).
    assert!(
        cert16.usage.read_words > cert2.usage.read_words + 20_000,
        "wide seam jump over unequal guard generators must meter quadratic support comparisons ({} vs {})",
        cert16.usage.read_words,
        cert2.usage.read_words
    );

    let tight = WorkBudget::new(cert16.usage.read_words - 2_000, 10_000, 10);
    let refused = verify_dual_arc(&model, &cert, tight);
    assert!(matches!(
        refused.verdict,
        Verdict::Refused(DualArcRefusal::Budget(_))
    ));
}

#[test]
fn fallible_rat_constructors_reject_zero_denominator_without_panicking() {
    assert_eq!(try_rat(1, 0), Err(RationalError::ZeroDenominator));
    assert_eq!(try_rat(0, 0), Err(RationalError::ZeroDenominator));
    assert_eq!(try_rat128(1, 0), Err(RationalError::ZeroDenominator));
    assert_eq!(try_rat128(0, 0), Err(RationalError::ZeroDenominator));
    assert_eq!(
        try_rat(-6, -4).unwrap(),
        BigRational::new(BigInt::from(3), BigInt::from(2))
    );
    assert_eq!(
        try_rat128(10, -4).unwrap(),
        BigRational::new(BigInt::from(-5), BigInt::from(2))
    );
}

#[test]
fn over_cap_model_is_refused_by_verifiers_before_nested_mass_reservation() {
    // 400 terms x 400 vertices = 160,000 pairs and >> 16 KiB canonical size.
    // Both verifiers must refuse on `CapacityExceeded` right after the O(1)
    // baseline charge without walking the nested term-vertex reservation loop.
    let mut model = forced_jump_model();
    let unit_term = RatTerm {
        s11: rat(1, 1),
        s12: rat(0, 1),
        s22: rat(1, 1),
        base: rat(1, 1),
        slope: Point2::new(rat(0, 1), rat(0, 1)),
    };
    model.terms = vec![unit_term; 400];
    model.first = vec![Point2::new(rat(0, 1), rat(0, 1)); 400];
    model.second = vec![Point2::new(rat(0, 1), rat(0, 1)); 400];

    let zero_ev = SignEvidence::zero_nonnegative();
    let dual = DualArcCertificate {
        cut: 1,
        pieces: vec![
            DualArcPiece {
                stop: model.contact.clone(),
                costate: [RatPoly::zero(), RatPoly::zero()],
                tests: vec![],
                envelope: RatPoly::zero(),
                rate_evidence: [zero_ev.clone(), zero_ev.clone()],
                vertex_evidence: vec![],
            },
            DualArcPiece {
                stop: model.horizon.clone(),
                costate: [RatPoly::zero(), RatPoly::zero()],
                tests: vec![],
                envelope: RatPoly::zero(),
                rate_evidence: [zero_ev.clone(), zero_ev.clone()],
                vertex_evidence: vec![],
            },
        ],
    };
    let primal = PrimalPathWitness {
        cut: 1,
        pieces: vec![
            PrimalPiece {
                stop: model.contact.clone(),
                path: [RatPoly::zero(), RatPoly::zero()],
                term_upper: vec![],
                rate_evidence: [zero_ev.clone(), zero_ev.clone()],
                hull_evidence: vec![],
                mass_pos_evidence: vec![],
                upper_evidence: vec![],
            },
            PrimalPiece {
                stop: model.horizon.clone(),
                path: [RatPoly::zero(), RatPoly::zero()],
                term_upper: vec![],
                rate_evidence: [zero_ev.clone(), zero_ev.clone()],
                hull_evidence: vec![],
                mass_pos_evidence: vec![],
                upper_evidence: vec![],
            },
        ],
    };

    let (min_words, _) = model.min_validation_work();
    let expected_baseline_words = min_words + 2 * 4;
    let generous = WorkBudget::new(100_000_000, 10_000_000, 10);

    let dual_res = verify_dual_arc(&model, &dual, generous);
    assert!(matches!(
        dual_res.verdict,
        Verdict::Refused(DualArcRefusal::Model(ModelError::Framing(
            navier_core::FrameError::CapacityExceeded
        )))
    ));
    assert_eq!(
        dual_res.usage.read_words, expected_baseline_words,
        "over-cap dual refusal must stop before nested quadratic reservation"
    );

    let primal_res = verify_primal_path(&model, &primal, generous);
    assert!(matches!(
        primal_res.verdict,
        Verdict::Refused(PrimalRefusal::Model(ModelError::Framing(
            navier_core::FrameError::CapacityExceeded
        )))
    ));
    assert_eq!(
        primal_res.usage.read_words, expected_baseline_words,
        "over-cap primal refusal must stop before nested quadratic reservation"
    );
}

#[test]
fn quantize_f64_handles_full_i128_range_and_boundaries() {
    let pow2_126 = 2.0_f64.powi(126);
    assert_eq!(
        quantize_f64(pow2_126, 1).unwrap(),
        BigRational::from_integer(BigInt::from(1i128 << 126))
    );

    let neg_pow2_127 = -(2.0_f64.powi(127));
    assert_eq!(
        quantize_f64(neg_pow2_127, 1).unwrap(),
        BigRational::from_integer(BigInt::from(i128::MIN))
    );

    let pos_pow2_127 = 2.0_f64.powi(127);
    assert_eq!(
        quantize_f64(pos_pow2_127, 1),
        Err(ProducerError::NonFiniteFloat)
    );

    let largest_in_range = f64::from_bits(pos_pow2_127.to_bits() - 1);
    assert!(largest_in_range < pos_pow2_127);
    assert_eq!(
        quantize_f64(largest_in_range, 1).unwrap(),
        BigRational::from_integer(BigInt::from(largest_in_range as i128))
    );

    let below_min = f64::from_bits(neg_pow2_127.to_bits() + 1);
    assert!(below_min < neg_pow2_127);
    assert_eq!(
        quantize_f64(below_min, 1),
        Err(ProducerError::NonFiniteFloat)
    );

    // Exact integer multiplication without casting `den` through f64:
    let den_53_plus_1 = (1i128 << 53) + 1;
    assert_eq!(
        quantize_f64(1.0, den_53_plus_1).unwrap(),
        BigRational::from_integer(BigInt::from(1u8))
    );
    assert_eq!(
        quantize_f64(1.0, i128::MAX).unwrap(),
        BigRational::from_integer(BigInt::from(1u8))
    );
    assert_eq!(
        quantize_f64(-1.0, i128::MAX).unwrap(),
        BigRational::from_integer(BigInt::from(-1i8))
    );
    // Exact ties away from zero:
    assert_eq!(quantize_f64(0.5, 1).unwrap(), rat(1, 1));
    assert_eq!(quantize_f64(-0.5, 1).unwrap(), rat(-1, 1));
    assert_eq!(quantize_f64(1.5, 1).unwrap(), rat(2, 1));
    assert_eq!(quantize_f64(-1.5, 1).unwrap(), rat(-2, 1));
    // Subnormal and huge floats handled cleanly without overflow or giant allocations:
    assert_eq!(quantize_f64(f64::MIN_POSITIVE, 1).unwrap(), rat(0, 1));
    assert_eq!(quantize_f64(1e300, 1), Err(ProducerError::NonFiniteFloat));
    // Non-positive denominators report InvalidInput rather than NonFiniteFloat:
    assert_eq!(
        quantize_f64(1.0, 0),
        Err(ProducerError::InvalidInput(
            "quantization denominator must be positive"
        ))
    );
    assert_eq!(
        quantize_f64(1.0, -4),
        Err(ProducerError::InvalidInput(
            "quantization denominator must be positive"
        ))
    );
    assert_eq!(
        quantize_f64(f64::NAN, 1),
        Err(ProducerError::NonFiniteFloat)
    );
}

#[test]
fn primal_shuffled_hull_vertices_reserve_n_log_n_comparison_work() {
    use navier_core::{BudgetExceeded, WorkResource};

    // Compare primal hull reservation for 4 vs 64 shuffled distinct equal-width
    // rational vertices along a parabola (all width-4 points): both fixtures use
    // deliberately mismatched hull_evidence so replay stops at
    // HullEvidenceCountMismatch right after the atomic slab-hull charge,
    // isolating `slab_hull_words` from model validation and sign replay.
    let make_shuffled = |n: usize| -> Vec<Point2> {
        let mut pts = Vec::with_capacity(n);
        for k in 0..n {
            // Deterministic permutation via coprime stride modulo n.
            let idx = ((k * 37 + 13) % n) as i64;
            let x = rat(idx + 1, (n as i64) + 1);
            let y = rat(idx * idx + 1, ((n as i64) + 1) * ((n as i64) + 1));
            pts.push(Point2::new(x, y));
        }
        pts
    };

    let make_mismatched_fixture = |n: usize| {
        let mut model = forced_jump_model();
        let verts = make_shuffled(n);
        model.start = verts[0].clone();
        model.finish = verts[0].clone();
        model.touch = vec![verts[0].clone()];
        model.first = verts;
        model.second = vec![model.start.clone()];
        model.terms = vec![RatTerm {
            s11: rat(1, 1),
            s12: rat(0, 1),
            s22: rat(1, 1),
            base: rat(1, 1),
            slope: Point2::new(rat(0, 1), rat(0, 1)),
        }];
        let path = [
            RatPoly::constant(model.start.x.clone()),
            RatPoly::constant(model.start.y.clone()),
        ];
        let zero_ev = SignEvidence::zero_nonnegative();
        let piece_for = |stop: BigRational| PrimalPiece {
            stop,
            path: path.clone(),
            term_upper: vec![RatPoly::zero()],
            rate_evidence: [zero_ev.clone(), zero_ev.clone()],
            // Empty evidence triggers HullEvidenceCountMismatch right after
            // slab hull construction, before any sign replay runs.
            hull_evidence: Vec::new(),
            mass_pos_evidence: vec![zero_ev.clone()],
            upper_evidence: vec![zero_ev.clone()],
        };
        let witness = PrimalPathWitness {
            cut: 1,
            pieces: vec![
                piece_for(model.contact.clone()),
                piece_for(model.horizon.clone()),
            ],
        };
        (model, witness)
    };

    let isolate_hull_charge = |n: usize| -> u64 {
        let generous = WorkBudget::new(1_000_000_000, 10_000, 10);
        let (model, witness) = make_mismatched_fixture(n);
        let full = verify_primal_path(&model, &witness, generous);
        assert_eq!(
            full.verdict,
            Verdict::Refused(PrimalRefusal::HullEvidenceCountMismatch {
                piece: 0,
                expected: n,
                actual: 0,
            })
        );

        // One word short of the total (validation + slab_hull_words) must fail
        // on the atomic slab-hull charge itself, exposing its exact `requested`
        // amount while leaving all prior validation work billed.
        let one_short = WorkBudget::new(full.usage.read_words - 1, 10_000, 10);
        let refused = verify_primal_path(&model, &witness, one_short);
        let Verdict::Refused(PrimalRefusal::Budget(BudgetExceeded {
            resource,
            requested,
            remaining,
        })) = refused.verdict
        else {
            panic!("expected BudgetExceeded one word below hull reservation");
        };
        assert_eq!(resource, WorkResource::ReadWords);
        assert_eq!(remaining, requested - 1);
        assert_eq!(refused.usage.read_words + requested, full.usage.read_words);
        requested
    };

    let hull_charge_4 = isolate_hull_charge(4);
    let hull_charge_64 = isolate_hull_charge(64);
    // For width-4 vertices on a convex arc:
    // n=4  -> first: 4*4*4 + 4*3*16 = 256,  second(1 pt): 32 -> 288 words.
    // n=64 -> first: 64*4*4 + 64*7*16 = 8192, second(1 pt): 32 -> 8224 words.
    // Scaling exceeds 16x linear (8224 > 25 * 288), proving the n log n term.
    assert_eq!(hull_charge_4, 288);
    assert_eq!(hull_charge_64, 8_224);
    assert!(
        hull_charge_64 > 25 * hull_charge_4,
        "64-vertex hull reservation must scale superlinearly ({hull_charge_64} vs {hull_charge_4})"
    );
}

#[test]
fn costly_deep_unit_sign_cover_on_zero_obligation_is_refused_before_entering_kernel() {
    use navier_arith::unit_sign::{DyadicLeaf, UNIT_SIGN_MAX_DEGREE};

    // An identically zero obligation can pass `scale * root^2 * factor == 0`
    // with `root = []`, while still forcing `verify_unit_sign` to evaluate a
    // degree-32 Bernstein cover across deep dyadic leaves. Pre-kernel metering
    // must bill degree/depth/leaf work and refuse under a tight budget BEFORE
    // entering `verify_unit_sign`.
    let mut model = forced_jump_model();
    model.start = Point2::new(rat(0, 1), rat(0, 1));
    model.finish = Point2::new(rat(0, 1), rat(0, 1));
    model.first = vec![Point2::new(rat(0, 1), rat(0, 1))];
    model.second = vec![Point2::new(rat(0, 1), rat(0, 1))];
    model.touch = vec![Point2::new(rat(0, 1), rat(0, 1))];

    let depth: u32 = 8;
    let n_leaves = 1u64 << depth;
    let deep_leaves: Vec<DyadicLeaf> = (0..n_leaves)
        .map(|index| DyadicLeaf { depth, index })
        .collect();
    let costly_ev = SignEvidence::Subdivision {
        scale: 1,
        left_order: 0,
        right_order: 0,
        root: vec![],
        factor: vec![1i128; UNIT_SIGN_MAX_DEGREE + 1],
        leaves: deep_leaves,
    };
    let cheap_ev = SignEvidence::zero_nonnegative();

    let cert = DualArcCertificate {
        cut: 1,
        pieces: vec![
            DualArcPiece {
                stop: model.contact.clone(),
                costate: [RatPoly::zero(), RatPoly::zero()],
                tests: vec![[RatPoly::zero(), RatPoly::zero()]],
                envelope: RatPoly::zero(),
                rate_evidence: [costly_ev, cheap_ev.clone()],
                vertex_evidence: vec![cheap_ev.clone()],
            },
            DualArcPiece {
                stop: model.horizon.clone(),
                costate: [RatPoly::zero(), RatPoly::zero()],
                tests: vec![[RatPoly::zero(), RatPoly::zero()]],
                envelope: RatPoly::zero(),
                rate_evidence: [cheap_ev.clone(), cheap_ev.clone()],
                vertex_evidence: vec![cheap_ev],
            },
        ],
    };

    // Under a tight budget (far above the raw ~550 evidence words, yet far below
    // the ~7.7M Bernstein arithmetic words for 256 depth-8 degree-32 leaves), the
    // checker must refuse with `Budget` before entering `verify_unit_sign`.
    let tight = WorkBudget::new(100_000, 1_000, 10);
    let res = verify_dual_arc(&model, &cert, tight);
    assert!(
        matches!(res.verdict, Verdict::Refused(DualArcRefusal::Budget(_))),
        "expected Budget refusal before kernel, got {:?}",
        res.verdict
    );
}

#[test]
fn canonical_zero_evidence_reserves_fixed_kernel_convolution_cost_and_refuses_tight_budget() {
    use navier_arith::unit_sign::UNIT_SIGN_COEFFICIENTS;

    let mut model = forced_jump_model();
    model.start = Point2::new(rat(0, 1), rat(0, 1));
    model.finish = Point2::new(rat(0, 1), rat(0, 1));
    model.first = vec![Point2::new(rat(0, 1), rat(0, 1))];
    model.second = vec![Point2::new(rat(0, 1), rat(0, 1))];
    model.touch = vec![Point2::new(rat(0, 1), rat(0, 1))];

    let zero_ev = SignEvidence::zero_nonnegative();
    let cert = DualArcCertificate {
        cut: 1,
        pieces: vec![
            DualArcPiece {
                stop: model.contact.clone(),
                costate: [RatPoly::zero(), RatPoly::zero()],
                tests: vec![[RatPoly::zero(), RatPoly::zero()]],
                envelope: RatPoly::zero(),
                rate_evidence: [zero_ev.clone(), zero_ev.clone()],
                vertex_evidence: vec![zero_ev.clone()],
            },
            DualArcPiece {
                stop: model.horizon.clone(),
                costate: [RatPoly::zero(), RatPoly::zero()],
                tests: vec![[RatPoly::zero(), RatPoly::zero()]],
                envelope: RatPoly::zero(),
                rate_evidence: [zero_ev.clone(), zero_ev.clone()],
                vertex_evidence: vec![zero_ev],
            },
        ],
    };

    let n = UNIT_SIGN_COEFFICIENTS as u64;
    // Two N x N convolutions alone perform >= 2 * 33^2 * (21 * 35) = 1,600,830
    // fixed-width 35-limb operations per obligation.
    let fixed_conv_per_check = 2 * n * n * (21 * 35);
    let generous = WorkBudget::new(100_000_000, 1_000, 10);
    let ok = verify_dual_arc(&model, &cert, generous);
    assert!(matches!(ok.verdict, Verdict::Certified(_)));
    assert!(
        ok.usage.read_words >= 6 * fixed_conv_per_check,
        "canonical zero evidence must reserve fixed kernel limb-op cost ({} < {})",
        ok.usage.read_words,
        6 * fixed_conv_per_check
    );

    // Budget big enough for model + raw evidence + naive slot count (~100,000),
    // yet below a single kernel convolution limb reservation (~1.65M), must refuse.
    let tight = WorkBudget::new(100_000, 1_000, 10);
    let refused = verify_dual_arc(&model, &cert, tight);
    assert!(matches!(
        refused.verdict,
        Verdict::Refused(DualArcRefusal::Budget(_))
    ));
}

#[test]
fn valid_deep_cover_exact_budget_boundary_certifies_at_exact_and_refuses_one_below() {
    use navier_arith::unit_sign::DyadicLeaf;

    // Valid degree-16 positive polynomial `1 + u + ... + u^16` certified on a
    // valid 64-leaf depth-6 uniform dyadic cover (zero root, positive factor).
    // At exact `usage.read_words` the checker certifies; at `usage.read_words - 1`
    // it refuses with Budget, and the 64-leaf cover bills strictly more than the
    // 1-leaf depth-0 cover by the exact per-leaf Bernstein limb-op cost.
    let mut model = forced_jump_model();
    model.start = Point2::new(rat(0, 1), rat(0, 1));
    model.finish = Point2::new(rat(0, 1), rat(0, 1));
    model.first = vec![Point2::new(rat(0, 1), rat(0, 1))];
    model.second = vec![Point2::new(rat(0, 1), rat(0, 1))];
    model.touch = vec![Point2::new(rat(0, 1), rat(0, 1))];

    let factor_coeffs = vec![1i128; 17]; // degree 16, strictly positive on [0, 1]
    let neg_poly = RatPoly::from_coeffs(vec![rat(-1, 1); 17]);
    let depth: u32 = 6;
    let leaves_64: Vec<DyadicLeaf> = (0..(1u64 << depth))
        .map(|index| DyadicLeaf { depth, index })
        .collect();
    let deep_ev = SignEvidence::Subdivision {
        scale: 1,
        left_order: 0,
        right_order: 0,
        root: vec![1],
        factor: factor_coeffs.clone(),
        leaves: leaves_64,
    };
    let shallow_ev = SignEvidence::Subdivision {
        scale: 1,
        left_order: 0,
        right_order: 0,
        root: vec![1],
        factor: factor_coeffs,
        leaves: vec![DyadicLeaf { depth: 0, index: 0 }],
    };
    let zero_ev = SignEvidence::zero_nonnegative();

    let make_cert = |ev: SignEvidence| DualArcCertificate {
        cut: 1,
        pieces: vec![
            DualArcPiece {
                stop: model.contact.clone(),
                costate: [neg_poly.clone(), RatPoly::zero()],
                tests: vec![[RatPoly::zero(), RatPoly::zero()]],
                envelope: RatPoly::zero(),
                rate_evidence: [ev, zero_ev.clone()],
                vertex_evidence: vec![zero_ev.clone()],
            },
            DualArcPiece {
                stop: model.horizon.clone(),
                costate: [RatPoly::zero(), RatPoly::zero()],
                tests: vec![[RatPoly::zero(), RatPoly::zero()]],
                envelope: RatPoly::zero(),
                rate_evidence: [zero_ev.clone(), zero_ev.clone()],
                vertex_evidence: vec![zero_ev.clone()],
            },
        ],
    };

    let generous = WorkBudget::new(1_000_000_000, 10_000, 10);
    let shallow_res = verify_dual_arc(&model, &make_cert(shallow_ev), generous);
    let deep_cert = make_cert(deep_ev);
    let deep_res = verify_dual_arc(&model, &deep_cert, generous);
    assert!(matches!(shallow_res.verdict, Verdict::Certified(_)));
    assert!(matches!(deep_res.verdict, Verdict::Certified(_)));
    // 63 extra depth-6 degree-16 leaves each bill ~800k limb ops (~50M total).
    assert!(
        deep_res.usage.read_words > shallow_res.usage.read_words + 40_000_000,
        "valid 64-leaf depth-6 cover must reserve full Bernstein limb work ({} vs {})",
        deep_res.usage.read_words,
        shallow_res.usage.read_words
    );

    let exact_ok = verify_dual_arc(
        &model,
        &deep_cert,
        WorkBudget::new(deep_res.usage.read_words, 10_000, 10),
    );
    assert!(matches!(exact_ok.verdict, Verdict::Certified(_)));

    let one_below = verify_dual_arc(
        &model,
        &deep_cert,
        WorkBudget::new(deep_res.usage.read_words - 1, 10_000, 10),
    );
    assert!(matches!(
        one_below.verdict,
        Verdict::Refused(DualArcRefusal::Budget(_))
    ));
}

#[test]
fn mixed_sign_degree_32_evidence_reserves_at_least_source_derived_kernel_limb_accesses() {
    use navier_arith::unit_sign::DyadicLeaf;

    // Exact mixed-sign witness: `root = [1]`, `factor = 33 - (u + u^2 + ... + u^32)`,
    // 1 leaf at depth 0 (strictly positive on [0, 1] since `33 - sum_{k=1}^{32} u^k >= 1`).
    // Every negative coefficient triggers opposite-sign `word_add` (`magnitude_less` +
    // `magnitude_sub` + `signed::length`) and `mul_row` reads/writes inside the kernel.
    let mut model = forced_jump_model();
    model.start = Point2::new(rat(0, 1), rat(0, 1));
    model.finish = Point2::new(rat(0, 1), rat(0, 1));
    model.first = vec![Point2::new(rat(0, 1), rat(0, 1))];
    model.second = vec![Point2::new(rat(0, 1), rat(0, 1))];
    model.touch = vec![Point2::new(rat(0, 1), rat(0, 1))];

    let mut factor = vec![-1i128; 33];
    factor[0] = 33;
    let mut neg_poly_coeffs = vec![rat(1, 1); 33];
    neg_poly_coeffs[0] = rat(-33, 1);
    let neg_poly = RatPoly::from_coeffs(neg_poly_coeffs);

    let mixed_ev = SignEvidence::Subdivision {
        scale: 1,
        left_order: 0,
        right_order: 0,
        root: vec![1],
        factor,
        leaves: vec![DyadicLeaf { depth: 0, index: 0 }],
    };
    let zero_ev = SignEvidence::zero_nonnegative();

    let cert_zero_only = DualArcCertificate {
        cut: 1,
        pieces: vec![
            DualArcPiece {
                stop: model.contact.clone(),
                costate: [RatPoly::zero(), RatPoly::zero()],
                tests: vec![[RatPoly::zero(), RatPoly::zero()]],
                envelope: RatPoly::zero(),
                rate_evidence: [zero_ev.clone(), zero_ev.clone()],
                vertex_evidence: vec![zero_ev.clone()],
            },
            DualArcPiece {
                stop: model.horizon.clone(),
                costate: [RatPoly::zero(), RatPoly::zero()],
                tests: vec![[RatPoly::zero(), RatPoly::zero()]],
                envelope: RatPoly::zero(),
                rate_evidence: [zero_ev.clone(), zero_ev.clone()],
                vertex_evidence: vec![zero_ev.clone()],
            },
        ],
    };
    let cert_mixed = DualArcCertificate {
        cut: 1,
        pieces: vec![
            DualArcPiece {
                stop: model.contact.clone(),
                costate: [neg_poly, RatPoly::zero()],
                tests: vec![[RatPoly::zero(), RatPoly::zero()]],
                envelope: RatPoly::zero(),
                rate_evidence: [mixed_ev, zero_ev.clone()],
                vertex_evidence: vec![zero_ev.clone()],
            },
            DualArcPiece {
                stop: model.horizon.clone(),
                costate: [RatPoly::zero(), RatPoly::zero()],
                tests: vec![[RatPoly::zero(), RatPoly::zero()]],
                envelope: RatPoly::zero(),
                rate_evidence: [zero_ev.clone(), zero_ev.clone()],
                vertex_evidence: vec![zero_ev],
            },
        ],
    };

    let generous = WorkBudget::new(1_000_000_000, 10_000, 10);
    let base_res = verify_dual_arc(&model, &cert_zero_only, generous);
    let mixed_res = verify_dual_arc(&model, &cert_mixed, generous);
    assert!(matches!(base_res.verdict, Verdict::Certified(_)));
    assert!(matches!(mixed_res.verdict, Verdict::Certified(_)));

    // Source-derived lower bound on limb reads and writes for one `verify_unit_sign`
    // call with root = [1], degree-32 mixed-sign factor, and 1 depth-0 leaf is
    // >= 3,561,236. The mixed-sign obligation alone (beyond the other 5 zero
    // obligations) must reserve strictly more than this count.
    let single_zero_cost = base_res.usage.read_words / 6;
    let mixed_obligation_cost = mixed_res
        .usage
        .read_words
        .saturating_sub(base_res.usage.read_words.saturating_sub(single_zero_cost));
    assert!(
        mixed_obligation_cost >= 3_561_236,
        "mixed-sign degree-32 obligation must reserve >= 3,561,236 limb ops, got {mixed_obligation_cost}"
    );

    // Trimming 1 word below the total reservation must refuse with Budget.
    let tight = verify_dual_arc(
        &model,
        &cert_mixed,
        WorkBudget::new(mixed_res.usage.read_words - 1, 10_000, 10),
    );
    assert!(matches!(
        tight.verdict,
        Verdict::Refused(DualArcRefusal::Budget(_))
    ));
}

#[test]
fn metered_bracket_pairing_charges_comparison_work_and_refuses_exhausted_budget() {
    use navier_action::benchmarks::run_forced_jump;
    use navier_action::checker::ActionError;

    let generous = WorkBudget::new(500_000_000, 1_000, 10);
    let (bracket, u_lo, u_hi) = run_forced_jump(generous).unwrap();
    let pair_cost = CertifiedBracket::pair_work(bracket.lower(), bracket.upper());
    assert!(pair_cost > 0);

    // Direct metered pairing certifies at exact `pair_cost` and refuses 1 word below.
    let ok_pair = CertifiedBracket::new_metered(
        bracket.lower().clone(),
        bracket.upper().clone(),
        WorkBudget::new(pair_cost, 0, 0),
    );
    assert!(matches!(ok_pair.verdict, Verdict::Certified(_)));
    assert_eq!(ok_pair.usage.read_words, pair_cost);

    let refused_pair = CertifiedBracket::new_metered(
        bracket.lower().clone(),
        bracket.upper().clone(),
        WorkBudget::new(pair_cost - 1, 0, 0),
    );
    assert!(matches!(
        refused_pair.verdict,
        Verdict::Refused(ActionError::Budget(_))
    ));

    // In the shared-budget benchmark workflow, trimming 1 word below total
    // `u_lo + u_hi` exhausts budget specifically at bracket pairing while
    // retaining all prior dual + primal replay usage on the returned error.
    let total_words = u_lo.read_words + u_hi.read_words;
    let total_rounds = u_lo.rounds + u_hi.rounds;
    let err = run_forced_jump(WorkBudget::new(total_words - 1, total_rounds, 10)).unwrap_err();
    assert!(
        matches!(
            err,
            ProducerError::Bracket {
                error: ActionError::Budget(_),
                ..
            }
        ),
        "expected Bracket(Budget) refusal at pairing stage, got {err:?}"
    );
    assert_eq!(
        err.replay_usage().read_words,
        total_words - pair_cost,
        "prior dual + primal replay usage must be preserved when pairing refuses"
    );
}

#[test]
fn right_endpoint_extraction_handles_intermediate_i128_overflow_when_final_factor_fits() {
    use navier_arith::unit_sign::{UnitSignCertificate, UnitSignClaim, verify_unit_sign};

    // Counterexample: t = floor(i128::MAX / 6) - 1,
    // q(u) = (5t + 1) + 4tu - 3tu^2 - 4tu^3 (strictly positive on [0, 1]),
    // p(u) = (1 - u)^2 * q(u).
    // Both p and q fit in i128, but the intermediate quotient (1 - u) * q(u)
    // has coefficient -7t which overflows i128. BigInt extraction must still
    // recover right_order = 2 and q(u) and produce a kernel-accepted proof.
    let t = (i128::MAX / 6) - 1;
    let q = RatPoly::from_coeffs(vec![
        BigRational::from_integer(BigInt::from(5 * t + 1)),
        BigRational::from_integer(BigInt::from(4 * t)),
        BigRational::from_integer(BigInt::from(-3 * t)),
        BigRational::from_integer(BigInt::from(-4 * t)),
    ]);
    let one_minus_u = RatPoly::from_coeffs(vec![rat(1, 1), rat(-1, 1)]);
    let one_minus_u_sq = one_minus_u.try_mul(&one_minus_u).unwrap();
    let p = one_minus_u_sq.try_mul(&q).unwrap();

    let p_i128 = p.to_primitive_i128(32).unwrap();
    let ev = synthesize_sign_evidence(&p, false).expect("BigInt extraction must succeed");
    let SignEvidence::Subdivision {
        scale,
        left_order,
        right_order,
        root,
        factor,
        leaves,
    } = ev
    else {
        panic!("expected subdivision evidence");
    };
    assert_eq!(right_order, 2);
    assert_eq!(factor, vec![5 * t + 1, 4 * t, -3 * t, -4 * t]);

    let cert = UnitSignCertificate {
        scale,
        left_order,
        right_order,
        root: &root,
        factor: &factor,
        leaves: &leaves,
    };
    verify_unit_sign(UnitSignClaim::Nonnegative, &p_i128, &cert)
        .expect("unit_sign kernel must accept extracted right_order=2 certificate");
}

#[test]
fn metered_clear_denom_rejects_huge_quotient_by_bit_length_and_charges_quadratic_division() {
    use navier_action::poly::ClearDenomError;

    // 1. Huge numerator over gcd=1 (1024 bits >> 128) is refused with WidthCap
    //    via bit-length check without charging or performing multi-limb division.
    let huge_num = BigRational::from_integer(BigInt::from(1u8) << 1024usize);
    let one = BigRational::from_integer(BigInt::from(1u8));
    let p_huge = RatPoly::from_coeffs(vec![one, huge_num]);
    let mut charged_huge = 0u64;
    let res = p_huge.to_primitive_i128_metered(32, |w| {
        charged_huge = charged_huge.saturating_add(w);
        Ok::<(), ()>(())
    });
    assert_eq!(res, Err(Err(ClearDenomError::WidthCap { coeff_index: 1 })));

    // 2. Wide common factor g (~17 words) dividing wide numerators (g and 2g)
    //    must charge quadratic num_words * gcd_words division work BEFORE dividing.
    let g = (BigInt::from(1u8) << 1024usize) - BigInt::from(1u8);
    let p_wide_gcd = RatPoly::from_coeffs(vec![
        BigRational::from_integer(g.clone()),
        BigRational::from_integer(&g * BigInt::from(2u8)),
    ]);
    let mut charged_div = 0u64;
    let ok = p_wide_gcd
        .to_primitive_i128_metered(32, |w| {
            charged_div = charged_div.saturating_add(w);
            Ok::<(), ()>(())
        })
        .unwrap();
    assert_eq!(ok, vec![1, 2]);
    // 17-word gcd + two 17x17 divisions must bill well over 500 words (quadratic).
    assert!(
        charged_div > 1_000,
        "multi-limb division must bill quadratic operand words, got {charged_div}"
    );
    let refused = p_wide_gcd.to_primitive_i128_metered(32, {
        let mut used = 0u64;
        move |w| {
            used += w;
            if used >= charged_div {
                Err("budget")
            } else {
                Ok(())
            }
        }
    });
    assert_eq!(refused, Err(Ok("budget")));
}

#[test]
fn oversized_leaf_count_evidence_refuses_with_leaf_count_without_billing_leaf_work() {
    use navier_arith::unit_sign::{
        DyadicLeaf, UNIT_SIGN_MAX_DEGREE, UNIT_SIGN_MAX_DEPTH, UNIT_SIGN_MAX_LEAVES,
        UnitSignRefusal,
    };

    // Degree-32 factor with 4,097 depth-60 leaves (> UNIT_SIGN_MAX_LEAVES):
    // must immediately return `RateSignRefused { refusal: LeafCount }` under a
    // modest budget WITHOUT billing ~16.7B words of per-leaf Bernstein work.
    let mut model = forced_jump_model();
    model.start = Point2::new(rat(0, 1), rat(0, 1));
    model.finish = Point2::new(rat(0, 1), rat(0, 1));
    model.first = vec![Point2::new(rat(0, 1), rat(0, 1))];
    model.second = vec![Point2::new(rat(0, 1), rat(0, 1))];
    model.touch = vec![Point2::new(rat(0, 1), rat(0, 1))];

    let oversized_leaves = vec![
        DyadicLeaf {
            depth: UNIT_SIGN_MAX_DEPTH,
            index: 0,
        };
        UNIT_SIGN_MAX_LEAVES + 1
    ];
    let oversized_ev = SignEvidence::Subdivision {
        scale: 1,
        left_order: 0,
        right_order: 0,
        root: vec![],
        factor: vec![1i128; UNIT_SIGN_MAX_DEGREE + 1],
        leaves: oversized_leaves,
    };
    let zero_ev = SignEvidence::zero_nonnegative();
    let cert = DualArcCertificate {
        cut: 1,
        pieces: vec![
            DualArcPiece {
                stop: model.contact.clone(),
                costate: [RatPoly::zero(), RatPoly::zero()],
                tests: vec![[RatPoly::zero(), RatPoly::zero()]],
                envelope: RatPoly::zero(),
                rate_evidence: [oversized_ev, zero_ev.clone()],
                vertex_evidence: vec![zero_ev.clone()],
            },
            DualArcPiece {
                stop: model.horizon.clone(),
                costate: [RatPoly::zero(), RatPoly::zero()],
                tests: vec![[RatPoly::zero(), RatPoly::zero()]],
                envelope: RatPoly::zero(),
                rate_evidence: [zero_ev.clone(), zero_ev.clone()],
                vertex_evidence: vec![zero_ev],
            },
        ],
    };

    let modest = WorkBudget::new(100_000, 1_000, 10);
    let res = verify_dual_arc(&model, &cert, modest);
    assert!(
        matches!(
            res.verdict,
            Verdict::Refused(DualArcRefusal::RateSignRefused {
                piece: 0,
                coord: 0,
                refusal: SignRefusal::Subdivision(UnitSignRefusal::LeafCount),
            })
        ),
        "expected typed LeafCount refusal before leaf billing, got {:?}",
        res.verdict
    );
    assert!(
        res.usage.read_words < 10_000,
        "oversized leaf-count refusal must not bill leaf work, billed {} words",
        res.usage.read_words
    );
}

#[test]
fn metered_polynomial_squaring_with_distinct_prime_denominators_refuses_before_wide_addition() {
    // Degree-32 polynomial with 33 distinct ~30-bit prime denominators: squaring
    // creates pairwise-coprime intermediate denominators at every middle
    // convolution step. `quad_metered` must meter growing accumulator widths
    // live and refuse with Budget BEFORE completing wide intermediate additions.
    let primes: [i64; 33] = [
        1_000_000_007,
        1_000_000_009,
        1_000_000_021,
        1_000_000_033,
        1_000_000_087,
        1_000_000_093,
        1_000_000_097,
        1_000_000_103,
        1_000_000_123,
        1_000_000_181,
        1_000_000_207,
        1_000_000_223,
        1_000_000_241,
        1_000_000_271,
        1_000_000_289,
        1_000_000_297,
        1_000_000_321,
        1_000_000_349,
        1_000_000_363,
        1_000_000_403,
        1_000_000_409,
        1_000_000_411,
        1_000_000_427,
        1_000_000_433,
        1_000_000_439,
        1_000_000_447,
        1_000_000_453,
        1_000_000_459,
        1_000_000_483,
        1_000_000_513,
        1_000_000_531,
        1_000_000_579,
        1_000_000_607,
    ];
    let prime_poly = RatPoly::from_coeffs(primes.iter().map(|&p| rat(1, p)).collect());

    // Build a dual certificate where rate check passes identically (2 * (1/2) * z - P = 0)
    // and piece 0 vertex check squares `prime_poly` inside `t.quad_metered(z)`.
    let mut model = forced_jump_model();
    model.terms = vec![RatTerm {
        s11: rat(1, 2),
        s12: rat(0, 1),
        s22: rat(1, 2),
        base: rat(1, 1),
        slope: Point2::new(rat(0, 1), rat(0, 1)),
    }];
    model.start = Point2::new(rat(0, 1), rat(0, 1));
    model.finish = Point2::new(rat(0, 1), rat(0, 1));
    model.first = vec![Point2::new(rat(0, 1), rat(0, 1))];
    model.second = vec![Point2::new(rat(0, 1), rat(0, 1))];
    model.touch = vec![Point2::new(rat(0, 1), rat(0, 1))];

    let zero_ev = SignEvidence::zero_nonnegative();
    let cert = DualArcCertificate {
        cut: 1,
        pieces: vec![
            DualArcPiece {
                stop: model.contact.clone(),
                costate: [prime_poly.clone(), RatPoly::zero()],
                tests: vec![[prime_poly, RatPoly::zero()]],
                envelope: RatPoly::zero(),
                rate_evidence: [zero_ev.clone(), zero_ev.clone()],
                vertex_evidence: vec![zero_ev.clone()],
            },
            DualArcPiece {
                stop: model.horizon.clone(),
                costate: [RatPoly::zero(), RatPoly::zero()],
                tests: vec![[RatPoly::zero(), RatPoly::zero()]],
                envelope: RatPoly::zero(),
                rate_evidence: [zero_ev.clone(), zero_ev.clone()],
                vertex_evidence: vec![zero_ev],
            },
        ],
    };

    // Baseline cost for a narrow degree-0 test polynomial on the same model:
    // 3 obligations reached (2 rate + 1 vertex reservation) ~ 3 * 3.66M = 11M.
    // The prime-denominator squaring adds > 100,000 intermediate convolution words
    // (far beyond the ~4,356 input-width-squared floor of 66^2).
    let narrow_cert = DualArcCertificate {
        cut: 1,
        pieces: vec![
            DualArcPiece {
                stop: model.contact.clone(),
                costate: [RatPoly::zero(), RatPoly::zero()],
                tests: vec![[RatPoly::zero(), RatPoly::zero()]],
                envelope: RatPoly::zero(),
                rate_evidence: [
                    SignEvidence::zero_nonnegative(),
                    SignEvidence::zero_nonnegative(),
                ],
                vertex_evidence: vec![SignEvidence::zero_nonnegative()],
            },
            DualArcPiece {
                stop: model.horizon.clone(),
                costate: [RatPoly::zero(), RatPoly::zero()],
                tests: vec![[RatPoly::zero(), RatPoly::zero()]],
                envelope: RatPoly::zero(),
                rate_evidence: [
                    SignEvidence::zero_nonnegative(),
                    SignEvidence::zero_nonnegative(),
                ],
                vertex_evidence: vec![SignEvidence::zero_nonnegative()],
            },
        ],
    };

    let generous = WorkBudget::new(1_000_000_000, 10_000, 10);
    let narrow_res = verify_dual_arc(&model, &narrow_cert, generous);
    let prime_res = verify_dual_arc(&model, &cert, generous);
    assert!(matches!(narrow_res.verdict, Verdict::Certified(_)));
    assert!(matches!(
        prime_res.verdict,
        Verdict::Refused(
            DualArcRefusal::VertexClearDenom { .. } | DualArcRefusal::VertexSignRefused { .. }
        )
    ));
    // Budget trimmed well above the 3 reserved rounds + 66^2 input-width floor,
    // yet below the metered intermediate convolution cost, must refuse with
    // `Budget` BEFORE finishing `quad_metered`.
    let mid_budget = WorkBudget::new(prime_res.usage.read_words - 50_000, 10_000, 10);
    let refused = verify_dual_arc(&model, &cert, mid_budget);
    assert!(
        matches!(refused.verdict, Verdict::Refused(DualArcRefusal::Budget(_))),
        "wide prime-denominator squaring must refuse with Budget during metered convolution, got {:?}",
        refused.verdict
    );
}

#[test]
fn primal_endpoint_eval_one_meters_growing_cancelling_coprime_sum_before_sign_replay() {
    // Degree-32 polynomial `p(u)` with `p(0) = 0`, 16 positive terms `1 / d_k`
    // where `d_k` are pairwise-coprime ~128-bit values, followed by 16 matching
    // negative terms `-1 / d_k` so `p(1) = 0` identically, while the running sum
    // reaches ~2,048 bits (~32 words) at term 16 before cancelling back to 0.
    // Primal finish/seam evaluation at `u = 1` must meter every addition at its
    // live accumulator width and refuse on a tight budget during the growing sum.
    let mut model = forced_jump_model();
    model.start = Point2::new(rat(0, 1), rat(0, 1));
    model.finish = Point2::new(rat(0, 1), rat(0, 1));
    model.first = vec![Point2::new(rat(0, 1), rat(0, 1))];
    model.second = vec![Point2::new(rat(0, 1), rat(0, 1))];
    model.touch = vec![Point2::new(rat(0, 1), rat(0, 1))];

    let primes: [i64; 16] = [
        1_000_000_007,
        1_000_000_009,
        1_000_000_021,
        1_000_000_033,
        1_000_000_087,
        1_000_000_093,
        1_000_000_097,
        1_000_000_103,
        1_000_000_123,
        1_000_000_181,
        1_000_000_207,
        1_000_000_223,
        1_000_000_241,
        1_000_000_271,
        1_000_000_289,
        1_000_000_297,
    ];
    // Raise each 30-bit prime to the 4th power (~120 bits, pairwise coprime, 3 words each).
    let mut coeffs = vec![rat(0, 1)];
    let dens: Vec<BigInt> = primes
        .iter()
        .map(|&p| {
            let b = BigInt::from(p);
            &b * &b * &b * &b
        })
        .collect();
    for d in &dens {
        coeffs.push(BigRational::new(BigInt::from(1u8), d.clone()));
    }
    for d in &dens {
        coeffs.push(BigRational::new(BigInt::from(-1i8), d.clone()));
    }
    let cancelling = RatPoly::from_coeffs(coeffs);
    assert_eq!(cancelling.try_eval(&rat(1, 1)).unwrap(), rat(0, 1));

    let zero_ev = SignEvidence::zero_nonnegative();
    let pos_ev = synthesize_sign_evidence(&RatPoly::constant(rat(1, 1)), true).unwrap();
    let hs1 = navier_action::model::convex_hull_halfspaces(&model.first).unwrap();
    let hs2 = navier_action::model::convex_hull_halfspaces(&model.second).unwrap();
    let witness = PrimalPathWitness {
        cut: 1,
        pieces: vec![
            PrimalPiece {
                stop: model.contact.clone(),
                path: [RatPoly::zero(), RatPoly::zero()],
                term_upper: vec![RatPoly::zero()],
                rate_evidence: [zero_ev.clone(), zero_ev.clone()],
                hull_evidence: vec![zero_ev.clone(); hs1.len()],
                mass_pos_evidence: vec![pos_ev.clone()],
                upper_evidence: vec![zero_ev.clone()],
            },
            PrimalPiece {
                stop: model.horizon.clone(),
                path: [cancelling, RatPoly::zero()],
                term_upper: vec![RatPoly::zero()],
                rate_evidence: [zero_ev.clone(), zero_ev.clone()],
                hull_evidence: vec![zero_ev.clone(); hs2.len()],
                mass_pos_evidence: vec![pos_ev],
                upper_evidence: vec![zero_ev],
            },
        ],
    };

    // With 0 rounds available after model validation, wait: use enough rounds for
    // validation (model mass checks) + 0 replay rounds so we stop right at the
    // first sign replay after endpoint/seam evaluation, measuring exact preflight
    // + `eval_one_metered` read words.
    let (_, mass_checks) = model.min_validation_work();
    let stop_at_replay = verify_primal_path(
        &model,
        &witness,
        WorkBudget::new(100_000_000, mass_checks.max(1), 10),
    );
    assert!(matches!(
        stop_at_replay.verdict,
        Verdict::Refused(PrimalRefusal::Budget(_))
    ));
    // Growing sum over 16 coprime ~120-bit denominators (~32-word peak accumulator)
    // followed by 16 cancellations bills > 15,000 read words in `eval_one_metered`
    // alone, strictly exceeding the ~9,600 squared-input-width bound (98^2).
    assert!(
        stop_at_replay.usage.read_words > 15_000,
        "metered u=1 sum over cancelling coprime denominators must bill live growing widths, got {}",
        stop_at_replay.usage.read_words
    );

    // Trimming 5,000 words below `stop_at_replay.usage.read_words` exhausts the
    // read-word budget INSIDE `eval_one_metered` before reaching sign replay.
    let mid_eval_refused = verify_primal_path(
        &model,
        &witness,
        WorkBudget::new(stop_at_replay.usage.read_words - 5_000, 10_000, 10),
    );
    assert!(matches!(
        mid_eval_refused.verdict,
        Verdict::Refused(PrimalRefusal::Budget(navier_core::BudgetExceeded {
            resource: navier_core::WorkResource::ReadWords,
            ..
        }))
    ));
}

#[test]
fn dual_wide_scalar_scaling_many_narrow_coefficients_refuses_before_unaffordable_coeff() {
    // 33-coefficient narrow quadratic form `q_poly` (from degree-16 test `z`
    // squared, so `q_poly` has 33 nonzero ~2-word coefficients) scaled by a
    // wide 4,096-bit (~65-word) constant mass `m_w`:
    // - Aggregate `(q_words + m_w_words)^2` would reserve only `(66 + 65)^2 = ~17k` words.
    // - Per-coefficient `scale_metered` bills `33 * (2 + 65)^2 = ~148k` words for
    //   `q_poly.scale_metered(&m_w)` alone (plus `duration` scaling and subtraction).
    // A tight budget well above the old aggregate reservation, yet below the
    // per-coefficient scaling total, must refuse with `Budget` before completing
    // the unaffordable coefficient operation.
    let mut model = forced_jump_model();
    let d = (BigInt::from(1u8) << 4096usize) - BigInt::from(1u8);
    let wide_mass = BigRational::new(&d + BigInt::from(1u8), d);
    model.terms = vec![RatTerm {
        s11: rat(1, 2),
        s12: rat(0, 1),
        s22: rat(1, 2),
        base: wide_mass,
        slope: Point2::new(rat(0, 1), rat(0, 1)),
    }];
    model.start = Point2::new(rat(0, 1), rat(0, 1));
    model.finish = Point2::new(rat(0, 1), rat(0, 1));
    model.first = vec![Point2::new(rat(0, 1), rat(0, 1))];
    model.second = vec![Point2::new(rat(0, 1), rat(0, 1))];
    model.touch = vec![Point2::new(rat(0, 1), rat(0, 1))];

    let deg16 = RatPoly::from_coeffs(vec![rat(1, 1); 17]);
    let zero_ev = SignEvidence::zero_nonnegative();
    let cert = DualArcCertificate {
        cut: 1,
        pieces: vec![
            DualArcPiece {
                stop: model.contact.clone(),
                costate: [deg16.clone(), RatPoly::zero()],
                tests: vec![[deg16, RatPoly::zero()]],
                envelope: RatPoly::zero(),
                rate_evidence: [zero_ev.clone(), zero_ev.clone()],
                vertex_evidence: vec![zero_ev.clone()],
            },
            DualArcPiece {
                stop: model.horizon.clone(),
                costate: [RatPoly::zero(), RatPoly::zero()],
                tests: vec![[RatPoly::zero(), RatPoly::zero()]],
                envelope: RatPoly::zero(),
                rate_evidence: [zero_ev.clone(), zero_ev.clone()],
                vertex_evidence: vec![zero_ev],
            },
        ],
    };

    let generous = WorkBudget::new(1_000_000_000, 10_000, 10);
    let full = verify_dual_arc(&model, &cert, generous);
    assert!(matches!(
        full.verdict,
        Verdict::Refused(
            DualArcRefusal::VertexClearDenom { .. } | DualArcRefusal::VertexSignRefused { .. }
        )
    ));

    // Compare against the same certificate with narrow mass `m = 1`: the wide
    // 65-word mass scaling 33 coefficients must add > 120,000 extra words
    // (well beyond the ~17,000 aggregate `(66 + 65)^2` estimate).
    let mut narrow_model = model.clone();
    narrow_model.terms[0].base = rat(1, 1);
    let narrow_full = verify_dual_arc(&narrow_model, &cert, generous);
    assert!(
        full.usage.read_words > narrow_full.usage.read_words + 120_000,
        "wide scalar scaling 33 coefficients must bill per-coefficient quadratic work ({} vs {})",
        full.usage.read_words,
        narrow_full.usage.read_words
    );

    // Budget trimmed 60,000 words below `full.usage.read_words` (still > 60,000
    // words above the old aggregate estimate) refuses with `Budget` during the
    // per-coefficient scale loop before reaching `VertexClearDenom`/`VertexSignRefused`.
    let tight = WorkBudget::new(full.usage.read_words - 60_000, 10_000, 10);
    let refused = verify_dual_arc(&model, &cert, tight);
    assert!(matches!(
        refused.verdict,
        Verdict::Refused(DualArcRefusal::Budget(navier_core::BudgetExceeded {
            resource: navier_core::WorkResource::ReadWords,
            ..
        }))
    ));
}

#[test]
fn constant_factor_max_leaf_cover_reserves_unconditional_leaf_setup_limb_work() {
    use navier_arith::unit_sign::{DyadicLeaf, UNIT_SIGN_MAX_LEAVES};

    // Valid constant-factor cover: `factor = [1]` (degree 0) with 4,096 depth-12
    // leaves tiling [0, 1]. Even at degree 0, `leaf_controls` unconditionally
    // initializes three 33x35-limb arrays and `first_bad_control` scans 33x35
    // limbs per leaf (>= 31,969,280 source-level limb reads/writes for the leaf
    // loop alone). Verify the obligation reserves strictly more than that bound
    // and refuses under a budget below the leaf loop's limb count.
    let mut model = forced_jump_model();
    model.start = Point2::new(rat(0, 1), rat(0, 1));
    model.finish = Point2::new(rat(0, 1), rat(0, 1));
    model.first = vec![Point2::new(rat(0, 1), rat(0, 1))];
    model.second = vec![Point2::new(rat(0, 1), rat(0, 1))];
    model.touch = vec![Point2::new(rat(0, 1), rat(0, 1))];

    let depth: u32 = 12;
    let leaves_4096: Vec<DyadicLeaf> = (0..(UNIT_SIGN_MAX_LEAVES as u64))
        .map(|index| DyadicLeaf { depth, index })
        .collect();
    let max_leaf_ev = SignEvidence::Subdivision {
        scale: 1,
        left_order: 0,
        right_order: 0,
        root: vec![1],
        factor: vec![1],
        leaves: leaves_4096,
    };
    let zero_ev = SignEvidence::zero_nonnegative();

    let cert = DualArcCertificate {
        cut: 1,
        pieces: vec![
            DualArcPiece {
                stop: model.contact.clone(),
                costate: [RatPoly::constant(rat(-1, 1)), RatPoly::zero()],
                tests: vec![[RatPoly::zero(), RatPoly::zero()]],
                envelope: RatPoly::zero(),
                rate_evidence: [max_leaf_ev, zero_ev.clone()],
                vertex_evidence: vec![zero_ev.clone()],
            },
            DualArcPiece {
                stop: model.horizon.clone(),
                costate: [RatPoly::zero(), RatPoly::zero()],
                tests: vec![[RatPoly::zero(), RatPoly::zero()]],
                envelope: RatPoly::zero(),
                rate_evidence: [zero_ev.clone(), zero_ev.clone()],
                vertex_evidence: vec![zero_ev.clone()],
            },
        ],
    };
    let baseline_cert = DualArcCertificate {
        cut: 1,
        pieces: vec![
            DualArcPiece {
                stop: model.contact.clone(),
                costate: [RatPoly::zero(), RatPoly::zero()],
                tests: vec![[RatPoly::zero(), RatPoly::zero()]],
                envelope: RatPoly::zero(),
                rate_evidence: [zero_ev.clone(), zero_ev.clone()],
                vertex_evidence: vec![zero_ev.clone()],
            },
            DualArcPiece {
                stop: model.horizon.clone(),
                costate: [RatPoly::zero(), RatPoly::zero()],
                tests: vec![[RatPoly::zero(), RatPoly::zero()]],
                envelope: RatPoly::zero(),
                rate_evidence: [zero_ev.clone(), zero_ev.clone()],
                vertex_evidence: vec![zero_ev],
            },
        ],
    };

    let generous = WorkBudget::new(1_000_000_000, 10_000, 10);
    let base_res = verify_dual_arc(&model, &baseline_cert, generous);
    let full_res = verify_dual_arc(&model, &cert, generous);
    assert!(matches!(base_res.verdict, Verdict::Certified(_)));
    assert!(matches!(full_res.verdict, Verdict::Certified(_)));

    // Isolate the single 4,096-leaf obligation's reserved work beyond the other 5
    // zero obligations and verify it exceeds the 31,969,280 source-level limb
    // reads/writes of the 4,096-leaf constant-factor loop.
    let single_zero = base_res.usage.read_words / 6;
    let max_leaf_obligation = full_res
        .usage
        .read_words
        .saturating_sub(base_res.usage.read_words.saturating_sub(single_zero));
    assert!(
        max_leaf_obligation >= 31_969_280,
        "4,096-leaf constant-factor obligation must reserve >= 31,969,280 limb ops, got {max_leaf_obligation}"
    );

    // Budget below the source-level leaf-loop count must refuse with Budget.
    let tight = verify_dual_arc(&model, &cert, WorkBudget::new(31_969_280, 10_000, 10));
    assert!(matches!(
        tight.verdict,
        Verdict::Refused(DualArcRefusal::Budget(_))
    ));
}

#[test]
fn depth_60_dyadic_cover_reserves_mul_row_array_transfers_and_refuses_tight_budget() {
    use navier_arith::unit_sign::{DyadicLeaf, UNIT_SIGN_MAX_DEPTH};

    // Valid 61-leaf dyadic cover tiling [0, 1] with two depth-60 leaves at
    // [0, 2^-60] and [2^-60, 2^-59], followed by [2^-d, 2^-(d-1)] for d=59..1.
    // Independently sum source-level limb accesses per leaf:
    // - `pow2(depth)`: `depth` calls to `word_mul(val, TWO)`, each moving the
    //   70-limb `wide` array in and out of `mul_row` (140 limbs) plus fixed scans
    //   (2 * 35 length + 70 wide init + 35 high_zero + 105 low_half + 35 signed = 315)
    //   => >= 455 limb accesses per doubling step
    // - `leaf_controls`: 3 * 33 * 35 = 3,465 limb array initializations
    // - `first_bad_control`: 33 * 35 = 1,155 limb scans
    let mut model = forced_jump_model();
    model.start = Point2::new(rat(0, 1), rat(0, 1));
    model.finish = Point2::new(rat(0, 1), rat(0, 1));
    model.first = vec![Point2::new(rat(0, 1), rat(0, 1))];
    model.second = vec![Point2::new(rat(0, 1), rat(0, 1))];
    model.touch = vec![Point2::new(rat(0, 1), rat(0, 1))];

    let mut leaves = vec![
        DyadicLeaf {
            depth: UNIT_SIGN_MAX_DEPTH,
            index: 0,
        },
        DyadicLeaf {
            depth: UNIT_SIGN_MAX_DEPTH,
            index: 1,
        },
    ];
    for d in (1..UNIT_SIGN_MAX_DEPTH).rev() {
        leaves.push(DyadicLeaf { depth: d, index: 1 });
    }
    let independent_leaf_limb_ops: u64 = leaves
        .iter()
        .map(|l| (l.depth as u64) * 455 + 3 * 33 * 35 + 33 * 35)
        .sum();
    // Depth-60 leaf alone contributes >= 60 * 455 + 3,465 + 1,155 = 31,920 >= 28,965.
    assert!(independent_leaf_limb_ops > 1_000_000);

    let deep_ev = SignEvidence::Subdivision {
        scale: 1,
        left_order: 0,
        right_order: 0,
        root: vec![1],
        factor: vec![1],
        leaves,
    };
    let zero_ev = SignEvidence::zero_nonnegative();
    let cert_deep = DualArcCertificate {
        cut: 1,
        pieces: vec![
            DualArcPiece {
                stop: model.contact.clone(),
                costate: [RatPoly::constant(rat(-1, 1)), RatPoly::zero()],
                tests: vec![[RatPoly::zero(), RatPoly::zero()]],
                envelope: RatPoly::zero(),
                rate_evidence: [deep_ev, zero_ev.clone()],
                vertex_evidence: vec![zero_ev.clone()],
            },
            DualArcPiece {
                stop: model.horizon.clone(),
                costate: [RatPoly::zero(), RatPoly::zero()],
                tests: vec![[RatPoly::zero(), RatPoly::zero()]],
                envelope: RatPoly::zero(),
                rate_evidence: [zero_ev.clone(), zero_ev.clone()],
                vertex_evidence: vec![zero_ev.clone()],
            },
        ],
    };
    let cert_one_leaf = DualArcCertificate {
        cut: 1,
        pieces: vec![
            DualArcPiece {
                stop: model.contact.clone(),
                costate: [RatPoly::constant(rat(-1, 1)), RatPoly::zero()],
                tests: vec![[RatPoly::zero(), RatPoly::zero()]],
                envelope: RatPoly::zero(),
                rate_evidence: [
                    SignEvidence::Subdivision {
                        scale: 1,
                        left_order: 0,
                        right_order: 0,
                        root: vec![1],
                        factor: vec![1],
                        leaves: vec![DyadicLeaf { depth: 0, index: 0 }],
                    },
                    zero_ev.clone(),
                ],
                vertex_evidence: vec![zero_ev.clone()],
            },
            DualArcPiece {
                stop: model.horizon.clone(),
                costate: [RatPoly::zero(), RatPoly::zero()],
                tests: vec![[RatPoly::zero(), RatPoly::zero()]],
                envelope: RatPoly::zero(),
                rate_evidence: [zero_ev.clone(), zero_ev.clone()],
                vertex_evidence: vec![zero_ev],
            },
        ],
    };

    let generous = WorkBudget::new(1_000_000_000, 10_000, 10);
    let one_res = verify_dual_arc(&model, &cert_one_leaf, generous);
    let deep_res = verify_dual_arc(&model, &cert_deep, generous);
    assert!(matches!(one_res.verdict, Verdict::Certified(_)));
    assert!(matches!(deep_res.verdict, Verdict::Certified(_)));

    let extra_leaf_reserved = deep_res
        .usage
        .read_words
        .saturating_sub(one_res.usage.read_words);
    assert!(
        extra_leaf_reserved >= independent_leaf_limb_ops,
        "depth-60 cover must reserve >= {independent_leaf_limb_ops} extra limb ops, got {extra_leaf_reserved}"
    );

    let tight = verify_dual_arc(
        &model,
        &cert_deep,
        WorkBudget::new(
            one_res.usage.read_words + independent_leaf_limb_ops - 1,
            10_000,
            10,
        ),
    );
    assert!(matches!(
        tight.verdict,
        Verdict::Refused(DualArcRefusal::Budget(_))
    ));
}

#[test]
fn producer_rejects_invalid_stop_schedule_before_synthesizing_evidence() {
    use navier_action::producer::{synthesize_dual_certificate, synthesize_primal_witness};

    let mut model = forced_jump_model();
    model.start = Point2::new(rat(0, 1), rat(0, 1));
    model.finish = Point2::new(rat(0, 1), rat(0, 1));
    model.touch = vec![Point2::new(rat(0, 1), rat(0, 1))];
    // model.contact = 1/4, model.horizon = 1.

    let mk_primal = |s0: BigRational, s1: BigRational| {
        vec![
            RawPrimalPiece {
                stop: s0,
                path: [RatPoly::zero(), RatPoly::zero()],
                term_upper: vec![RatPoly::zero()],
            },
            RawPrimalPiece {
                stop: s1,
                path: [RatPoly::zero(), RatPoly::zero()],
                term_upper: vec![RatPoly::zero()],
            },
        ]
    };
    let mk_dual = |s0: BigRational, s1: BigRational| {
        vec![
            RawDualPiece {
                stop: s0,
                costate: [RatPoly::zero(), RatPoly::zero()],
                tests: vec![[RatPoly::zero(), RatPoly::zero()]],
                envelope: RatPoly::zero(),
            },
            RawDualPiece {
                stop: s1,
                costate: [RatPoly::zero(), RatPoly::zero()],
                tests: vec![[RatPoly::zero(), RatPoly::zero()]],
                envelope: RatPoly::zero(),
            },
        ]
    };

    for (s0, s1) in [
        (rat(1, 4), rat(1, 4)), // duplicate stop
        (rat(0, 1), rat(1, 1)), // non-positive first stop
        (rat(1, 2), rat(1, 1)), // mismatched contact time
        (rat(1, 4), rat(2, 1)), // mismatched horizon time
    ] {
        assert!(matches!(
            synthesize_primal_witness(&model, 1, mk_primal(s0.clone(), s1.clone())),
            Err(ProducerError::InvalidInput(_))
        ));
        assert!(matches!(
            certify_raw_primal(
                &model,
                1,
                mk_primal(s0.clone(), s1.clone()),
                WorkBudget::ZERO
            ),
            Err(ProducerError::InvalidInput(_))
        ));
        assert!(matches!(
            synthesize_dual_certificate(&model, 1, mk_dual(s0.clone(), s1.clone())),
            Err(ProducerError::InvalidInput(_))
        ));
        assert!(matches!(
            certify_raw_dual(&model, 1, mk_dual(s0, s1), WorkBudget::ZERO),
            Err(ProducerError::InvalidInput(_))
        ));
    }
}

#[test]
fn metered_clear_denom_bills_quadratic_stein_gcd_on_unequal_widths_and_short_circuits_one() {
    use navier_action::poly::ClearDenomError;

    let wide_odd = (BigInt::from(1u8) << 2048usize) - BigInt::from(1u8); // 32 words, divisible by 3 (2^2048 - 1)
    let wide_coprime = &wide_odd - BigInt::from(2u8); // 32 words, odd and not divisible by 3

    // 1. Unequal-width nontrivial numerator GCD: gcd(3, 2^2048 - 3) (1 word vs 32 words).
    //    Stein's binary GCD takes quadratic work ~(1 + 32)^2 = 1,089 words (NOT 1 * 32 = 32),
    //    on top of the rational_gcd_work validation charge (33^2 = 1,089).
    let p_unequal_gcd = RatPoly::from_coeffs(vec![
        BigRational::from_integer(BigInt::from(3u8)),
        BigRational::from_integer(wide_coprime.clone()),
    ]);
    let mut charged_unequal_gcd = 0u64;
    let res = p_unequal_gcd.to_primitive_i128_metered(32, |w| {
        charged_unequal_gcd = charged_unequal_gcd.saturating_add(w);
        Ok::<(), ()>(())
    });
    assert_eq!(res, Err(Err(ClearDenomError::WidthCap { coeff_index: 1 })));
    // Validation alone for 3 (4 words) + wide_coprime (33^2 = 1,089) = ~1,094 words;
    // quadratic Stein GCD adds (1 + 32)^2 = 1,089 words -> total > 2,100 words.
    assert!(
        charged_unequal_gcd > 2_100,
        "unequal-width Stein GCD must reserve quadratic work, got {charged_unequal_gcd}"
    );
    // Budget covering validation + linear 1*32 = 32 (~1,200 words), yet below
    // the quadratic Stein GCD charge, must refuse with Budget BEFORE the GCD.
    let mut used = 0u64;
    let refused = p_unequal_gcd.to_primitive_i128_metered(32, |w| {
        used += w;
        if used > 1_500 { Err("budget") } else { Ok(()) }
    });
    assert_eq!(refused, Err(Ok("budget")));

    // 2. Short-circuit when numerator GCD is already 1: `a_0 = 1, a_1 = 2^2048 - 3`
    //    skips Stein's gcd(1, wide) and therefore bills strictly less than `gcd(3, wide)`.
    let p_short_gcd = RatPoly::from_coeffs(vec![
        BigRational::from_integer(BigInt::from(1u8)),
        BigRational::from_integer(wide_coprime.clone()),
    ]);
    let mut charged_short = 0u64;
    let res_short = p_short_gcd.to_primitive_i128_metered(32, |w| {
        charged_short = charged_short.saturating_add(w);
        Ok::<(), ()>(())
    });
    assert_eq!(
        res_short,
        Err(Err(ClearDenomError::WidthCap { coeff_index: 1 }))
    );
    assert!(
        charged_short + 1_000 < charged_unequal_gcd,
        "gcd==1 short-circuit must skip Stein GCD ({charged_short} vs {charged_unequal_gcd})"
    );

    // 3. Unequal-width nontrivial denominator LCM: lcm(3, 2^2048 - 3) (1 word vs 32 words)
    //    reserves quadratic (1 + 32)^2 = 1,089 words before calling `lcm`, so a tight
    //    budget above validation + linear 32 refuses with Budget before LCM.
    let p_unequal_lcm = RatPoly::from_coeffs(vec![
        rat(1, 3),
        BigRational::new(BigInt::from(1u8), wide_coprime),
    ]);
    let mut charged_lcm = 0u64;
    let res_lcm = p_unequal_lcm.to_primitive_i128_metered(32, |w| {
        charged_lcm = charged_lcm.saturating_add(w);
        Ok::<(), ()>(())
    });
    assert_eq!(
        res_lcm,
        Err(Err(ClearDenomError::WidthCap { coeff_index: 0 }))
    );
    assert!(
        charged_lcm > 2_100,
        "unequal-width LCM must reserve quadratic Stein GCD/LCM work, got {charged_lcm}"
    );
    let mut used_lcm = 0u64;
    let refused_lcm = p_unequal_lcm.to_primitive_i128_metered(32, |w| {
        used_lcm += w;
        if used_lcm > 1_500 {
            Err("budget")
        } else {
            Ok(())
        }
    });
    assert_eq!(refused_lcm, Err(Ok("budget")));
}

#[test]
fn wide_reduced_polynomial_derivative_is_charged_before_differentiation_in_both_checkers() {
    // Wide reduced coefficients `1 / (2^1024 - 2k - 1)` (~17 words each) on
    // higher-degree terms: differentiating triggers multi-limb rational
    // reductions, so both dual and primal checkers must charge derivative work
    // before constructing `derivative()` and refuse under a tight budget.
    let mut model = forced_jump_model();
    model.start = Point2::new(rat(0, 1), rat(0, 1));
    model.finish = Point2::new(rat(0, 1), rat(0, 1));
    model.first = vec![Point2::new(rat(0, 1), rat(0, 1))];
    model.second = vec![Point2::new(rat(0, 1), rat(0, 1))];
    model.touch = vec![Point2::new(rat(0, 1), rat(0, 1))];

    let mut coeffs = vec![rat(0, 1)];
    for k in 1..=8u32 {
        let den = (BigInt::from(1u8) << 1024usize) - BigInt::from(2 * k + 1);
        coeffs.push(BigRational::new(BigInt::from(1u8), den));
    }
    let wide_poly = RatPoly::from_coeffs(coeffs);
    let zero_ev = SignEvidence::zero_nonnegative();
    let pos_ev = synthesize_sign_evidence(&RatPoly::constant(rat(1, 1)), true).unwrap();

    // Primal: piece 0 starts at (0, 0) via `eval_zero` (ignores higher coeffs),
    // hits finish = (0, 0) on piece 1, and triggers `path[0].derivative()` in
    // piece 0 rate check. Set piece 0 finish = eval(1) = seam = piece 1 const.
    let seam_x = wide_poly.try_eval(&rat(1, 1)).unwrap();
    model.finish = Point2::new(seam_x.clone(), rat(0, 1));
    model.touch = vec![Point2::new(seam_x.clone(), rat(0, 1))];
    model.first = vec![
        Point2::new(rat(0, 1), rat(0, 1)),
        Point2::new(seam_x.clone(), rat(0, 1)),
    ];
    model.second = vec![Point2::new(seam_x.clone(), rat(0, 1))];
    let hs1 = navier_action::model::convex_hull_halfspaces(&model.first).unwrap();
    let hs2 = navier_action::model::convex_hull_halfspaces(&model.second).unwrap();
    let primal = PrimalPathWitness {
        cut: 1,
        pieces: vec![
            PrimalPiece {
                stop: model.contact.clone(),
                path: [wide_poly.clone(), RatPoly::zero()],
                term_upper: vec![RatPoly::zero()],
                rate_evidence: [zero_ev.clone(), zero_ev.clone()],
                hull_evidence: vec![zero_ev.clone(); hs1.len()],
                mass_pos_evidence: vec![pos_ev.clone()],
                upper_evidence: vec![zero_ev.clone()],
            },
            PrimalPiece {
                stop: model.horizon.clone(),
                path: [RatPoly::constant(seam_x), RatPoly::zero()],
                term_upper: vec![RatPoly::zero()],
                rate_evidence: [zero_ev.clone(), zero_ev.clone()],
                hull_evidence: vec![zero_ev.clone(); hs2.len()],
                mass_pos_evidence: vec![pos_ev],
                upper_evidence: vec![zero_ev.clone()],
            },
        ],
    };

    // Capture total words up to the rate refusal (wide derivative fails zero_ev
    // identity, which is AFTER `derivative_work` is charged).
    let generous = WorkBudget::new(100_000_000, 10_000, 10);
    let p_full = verify_primal_path(&model, &primal, generous);
    assert!(matches!(
        p_full.verdict,
        Verdict::Refused(
            PrimalRefusal::RateClearDenom { .. } | PrimalRefusal::RateSignRefused { .. }
        )
    ));
    // Derivative charge for 8 wide (~17-word) coefficients adds > 2,000 words;
    // trimming below the derivative charge must refuse with Budget BEFORE
    // constructing the derivative or entering ClearDenom/SignRefused.
    let p_tight = WorkBudget::new(p_full.usage.read_words - 500, 10_000, 10);
    let p_refused = verify_primal_path(&model, &primal, p_tight);
    assert!(matches!(
        p_refused.verdict,
        Verdict::Refused(PrimalRefusal::Budget(_))
    ));

    // Dual: piece 0 has wide costate `(-wide_poly, 0)` with zero tests/envelope
    // so rate passes (`2*0 - (-wide_poly) = wide_poly` fails zero_ev only if we
    // test vertex; set tests so rate = 0 identically: S = I, z_0 = (-1/2) wide_poly).
    // Even simpler: use S = [[2, 0], [0, 2]] and z_0 = (-1/4) wide_poly? No,
    // use S = [[1/2, 0], [0, 1/2]] and z = (wide_poly, 0) so 2 S z = wide_poly = P!
    let mut d_model = forced_jump_model();
    d_model.terms = vec![RatTerm {
        s11: rat(1, 2),
        s12: rat(0, 1),
        s22: rat(1, 2),
        base: rat(1, 1),
        slope: Point2::new(rat(0, 1), rat(0, 1)),
    }];
    d_model.start = Point2::new(rat(0, 1), rat(0, 1));
    d_model.finish = Point2::new(rat(0, 1), rat(0, 1));
    d_model.first = vec![Point2::new(rat(0, 1), rat(0, 1))];
    d_model.second = vec![Point2::new(rat(0, 1), rat(0, 1))];
    d_model.touch = vec![Point2::new(rat(0, 1), rat(0, 1))];
    let dual = DualArcCertificate {
        cut: 1,
        pieces: vec![
            DualArcPiece {
                stop: d_model.contact.clone(),
                costate: [wide_poly.clone(), RatPoly::zero()],
                tests: vec![[wide_poly, RatPoly::zero()]],
                envelope: RatPoly::zero(),
                rate_evidence: [zero_ev.clone(), zero_ev.clone()],
                vertex_evidence: vec![zero_ev.clone()],
            },
            DualArcPiece {
                stop: d_model.horizon.clone(),
                costate: [RatPoly::zero(), RatPoly::zero()],
                tests: vec![[RatPoly::zero(), RatPoly::zero()]],
                envelope: RatPoly::zero(),
                rate_evidence: [zero_ev.clone(), zero_ev.clone()],
                vertex_evidence: vec![zero_ev],
            },
        ],
    };
    let d_full = verify_dual_arc(&d_model, &dual, generous);
    assert!(matches!(
        d_full.verdict,
        Verdict::Refused(
            DualArcRefusal::VertexClearDenom { .. } | DualArcRefusal::VertexSignRefused { .. }
        )
    ));
    let d_tight = WorkBudget::new(d_full.usage.read_words - 500, 10_000, 10);
    let d_refused = verify_dual_arc(&d_model, &dual, d_tight);
    assert!(matches!(
        d_refused.verdict,
        Verdict::Refused(DualArcRefusal::Budget(_))
    ));
}

#[test]
fn prepare_and_producer_error_chains_expose_replay_budget_exceeded() {
    use std::error::Error;

    use navier_action::ActionError;
    use navier_action::benchmarks::run_forced_jump;
    use navier_action::producer::ProducerError;
    use navier_core::{BudgetExceeded, Owner, PrepareError, WorkResource, WorkUsage};

    fn find_budget_source(err: &(dyn Error + 'static)) -> Option<BudgetExceeded> {
        let mut cur: Option<&(dyn Error + 'static)> = Some(err);
        while let Some(e) = cur {
            if let Some(b) = e.downcast_ref::<BudgetExceeded>() {
                return Some(*b);
            }
            cur = e.source();
        }
        None
    }

    // End-to-end replay budget exhaustion wrapped through Owner::prepare -> PrepareError::Rejected -> ProducerError::DualRejected -> DualArcRefusal::Budget -> BudgetExceeded.
    let mut owner = Owner::new((), WorkBudget::new(100, 10, 4));
    let Err(prep_err) = owner.prepare::<(), ProducerError>(|_, meter| {
        let remaining = meter.remaining_budget();
        match run_forced_jump(remaining) {
            Ok(_) => Ok(((), ())),
            Err(err) => Err(PrepareError::Rejected(err)),
        }
    }) else {
        panic!("tight budget must refuse forced_jump replay");
    };
    assert!(matches!(
        prep_err,
        PrepareError::Rejected(ProducerError::DualRejected {
            refusal: DualArcRefusal::Budget(_),
            ..
        })
    ));
    let found = find_budget_source(&prep_err).expect(
        "PrepareError::Rejected(DualRejected) must expose BudgetExceeded via Error::source",
    );
    assert_eq!(found.resource, WorkResource::ReadWords);

    // Direct source chain checks for PrimalRejected, Bracket, and AfterReplay.
    let exceeded = BudgetExceeded {
        resource: WorkResource::Rounds,
        requested: 1,
        remaining: 0,
    };
    let primal_wrapped: PrepareError<ProducerError> =
        PrepareError::Rejected(ProducerError::PrimalRejected {
            refusal: PrimalRefusal::Budget(exceeded),
            usage: WorkUsage::ZERO,
        });
    assert_eq!(find_budget_source(&primal_wrapped), Some(exceeded));

    let bracket_wrapped: PrepareError<ProducerError> =
        PrepareError::Rejected(ProducerError::Bracket {
            error: ActionError::Budget(exceeded),
            usage: WorkUsage::ZERO,
        });
    assert_eq!(find_budget_source(&bracket_wrapped), Some(exceeded));

    let after_wrapped: PrepareError<ProducerError> =
        PrepareError::Rejected(ProducerError::AfterReplay {
            usage: WorkUsage::ZERO,
            source: Box::new(ProducerError::Bracket {
                error: ActionError::Budget(exceeded),
                usage: WorkUsage::ZERO,
            }),
        });
    assert_eq!(find_budget_source(&after_wrapped), Some(exceeded));
}

#[test]
fn raw_input_eq_distinguishes_canonical_from_unreduced_or_negative_denom_copies() {
    let canonical = forced_jump_model();
    assert!(canonical.canonical_id().is_ok());

    let mut unreduced_model = canonical.clone();
    unreduced_model.horizon = BigRational::new_raw(BigInt::from(2u8), BigInt::from(2u8));
    assert_ne!(canonical, unreduced_model);
    assert_eq!(
        unreduced_model.canonical_id(),
        Err(ModelError::InvalidRational {
            field: "canonical_id",
            error: navier_action::poly::RationalError::Unreduced,
        })
    );

    let mut neg_denom_model = canonical.clone();
    neg_denom_model.horizon = BigRational::new_raw(BigInt::from(-1i8), BigInt::from(-1i8));
    assert_ne!(canonical, neg_denom_model);
    assert_eq!(
        neg_denom_model.canonical_id(),
        Err(ModelError::InvalidRational {
            field: "canonical_id",
            error: navier_action::poly::RationalError::NegativeDenominator,
        })
    );

    let p_canonical = RatPoly::constant(rat(1, 1));
    let p_unreduced = RatPoly::constant(BigRational::new_raw(BigInt::from(2u8), BigInt::from(2u8)));
    assert_ne!(p_canonical, p_unreduced);
}

#[test]
fn weighted_sos_certifies_grazing_irrational_zero_in_dual_arc_and_checks_refusals() {
    use navier_arith::unit_sign::{
        DyadicLeaf, UNIT_SIGN_COEFFICIENTS, UNIT_SIGN_MAX_TERMS, UnitMultiplier, UnitSignRefusal,
        UnitSignShape, UnitSquareTerm, UnitWeightedRefusal,
    };

    let big_budget = WorkBudget::new(u64::MAX / 2, 10_000, 10_000);

    // Minimal 1-term model on [0, 2] with contact at 1 and single vertex (0, 0).
    // Piece 0 has rate test 2 S z - P = ((2u^2 - 1)^2, 0) >= 0 with irrational grazing zero
    // at u = 1 / sqrt(2); piece 1 connects continuously at P_1(1) = -1 = P_1(0) with
    // rate test ((1 + u)(2u^2 - 1)^2, 0) >= 0. Both certify directly via
    // `SignEvidence::Weighted` with trivial `root = [1]` and no root factoring.
    let mut model = forced_jump_model();
    model.horizon = rat(2, 1);
    model.contact = rat(1, 1);
    model.start = Point2::new(rat(0, 1), rat(0, 1));
    model.finish = Point2::new(rat(0, 1), rat(0, 1));
    model.first = vec![Point2::new(rat(0, 1), rat(0, 1))];
    model.second = vec![Point2::new(rat(0, 1), rat(0, 1))];
    model.touch = vec![Point2::new(rat(0, 1), rat(0, 1))];
    model.terms = vec![RatTerm {
        base: rat(1, 1),
        slope: Point2::new(rat(0, 1), rat(0, 1)),
        s11: rat(1, 1),
        s12: rat(0, 1),
        s22: rat(1, 1),
    }];

    // -g(u)^2 = -1 + 4u^2 - 4u^4.
    let neg_g_sq = RatPoly::from_coeffs(vec![
        rat(-1, 1),
        rat(0, 1),
        rat(4, 1),
        rat(0, 1),
        rat(-4, 1),
    ]);
    // -(1 + u) g(u)^2 = -1 - u + 4u^2 + 4u^3 - 4u^4 - 4u^5.
    let neg_one_plus_u_g_sq = RatPoly::from_coeffs(vec![
        rat(-1, 1),
        rat(-1, 1),
        rat(4, 1),
        rat(4, 1),
        rat(-4, 1),
        rat(-4, 1),
    ]);

    let mut g_arr = [0i128; UNIT_SIGN_COEFFICIENTS];
    g_arr[0] = -1;
    g_arr[2] = 2;
    let term_one = UnitSquareTerm {
        weight: 1,
        multiplier: UnitMultiplier::One,
        square: g_arr,
    };
    let term_left = UnitSquareTerm {
        weight: 1,
        multiplier: UnitMultiplier::Left,
        square: g_arr,
    };
    let ev_piece0 = SignEvidence::Weighted {
        scale: 1,
        left_order: 0,
        right_order: 0,
        root: vec![1],
        offset: 0,
        terms: vec![term_one],
    };
    let ev_piece1 = SignEvidence::Weighted {
        scale: 1,
        left_order: 0,
        right_order: 0,
        root: vec![1],
        offset: 0,
        terms: vec![term_one, term_left],
    };

    let zero_pair = [RatPoly::zero(), RatPoly::zero()];
    let cert = DualArcCertificate {
        cut: 1,
        pieces: vec![
            DualArcPiece {
                stop: rat(1, 1),
                costate: [neg_g_sq, RatPoly::zero()],
                tests: vec![zero_pair.clone()],
                envelope: RatPoly::zero(),
                rate_evidence: [ev_piece0, SignEvidence::zero_nonnegative()],
                vertex_evidence: vec![SignEvidence::zero_nonnegative()],
            },
            DualArcPiece {
                stop: rat(2, 1),
                costate: [neg_one_plus_u_g_sq, RatPoly::zero()],
                tests: vec![zero_pair],
                envelope: RatPoly::zero(),
                rate_evidence: [ev_piece1, SignEvidence::zero_nonnegative()],
                vertex_evidence: vec![SignEvidence::zero_nonnegative()],
            },
        ],
    };

    let checked = verify_dual_arc(&model, &cert, big_budget);
    assert!(
        matches!(checked.verdict, Verdict::Certified(_)),
        "weighted SOS must certify grazing irrational zeros: {:?}",
        checked.verdict
    );

    // Weighted preflight refusal precedence matches `verify_weighted_unit_sign`:
    let mut bad = cert.clone();
    bad.pieces[0].rate_evidence[0] = SignEvidence::Weighted {
        scale: 1,
        left_order: 0,
        right_order: 0,
        root: vec![0],
        offset: 0,
        terms: vec![term_one],
    };
    assert!(matches!(
        verify_dual_arc(&model, &bad, big_budget).verdict,
        Verdict::Refused(DualArcRefusal::RateSignRefused {
            piece: 0,
            coord: 0,
            refusal: SignRefusal::Weighted(UnitWeightedRefusal::ClaimShape {
                shape: UnitSignShape::Root,
            }),
        })
    ));

    bad.pieces[0].rate_evidence[0] = SignEvidence::Weighted {
        scale: 1,
        left_order: 0,
        right_order: 0,
        root: vec![1],
        offset: -1,
        terms: vec![term_one],
    };
    assert!(matches!(
        verify_dual_arc(&model, &bad, big_budget).verdict,
        Verdict::Refused(DualArcRefusal::RateSignRefused {
            piece: 0,
            coord: 0,
            refusal: SignRefusal::Weighted(UnitWeightedRefusal::Offset),
        })
    ));

    bad.pieces[0].rate_evidence[0] = SignEvidence::Weighted {
        scale: 1,
        left_order: 0,
        right_order: 0,
        root: vec![1],
        offset: 0,
        terms: vec![term_one; UNIT_SIGN_MAX_TERMS + 1],
    };
    assert!(matches!(
        verify_dual_arc(&model, &bad, WorkBudget::new(10_000, 100, 100)).verdict,
        Verdict::Refused(DualArcRefusal::RateSignRefused {
            piece: 0,
            coord: 0,
            refusal: SignRefusal::Weighted(UnitWeightedRefusal::TermCount),
        })
    ));

    let mut neg_term = term_one;
    neg_term.weight = -1;
    bad.pieces[0].rate_evidence[0] = SignEvidence::Weighted {
        scale: 1,
        left_order: 0,
        right_order: 0,
        root: vec![1],
        offset: 0,
        terms: vec![neg_term],
    };
    assert!(matches!(
        verify_dual_arc(&model, &bad, big_budget).verdict,
        Verdict::Refused(DualArcRefusal::RateSignRefused {
            piece: 0,
            coord: 0,
            refusal: SignRefusal::Weighted(UnitWeightedRefusal::Weight { term: 0 }),
        })
    ));

    bad.pieces[0].rate_evidence[0] = SignEvidence::Weighted {
        scale: 0,
        left_order: 0,
        right_order: 0,
        root: vec![1],
        offset: 0,
        terms: vec![term_one],
    };
    assert!(matches!(
        verify_dual_arc(&model, &bad, big_budget).verdict,
        Verdict::Refused(DualArcRefusal::RateSignRefused {
            piece: 0,
            coord: 0,
            refusal: SignRefusal::Weighted(UnitWeightedRefusal::Scale),
        })
    ));

    bad.pieces[0].rate_evidence[0] = SignEvidence::Weighted {
        scale: 2,
        left_order: 0,
        right_order: 0,
        root: vec![1],
        offset: 0,
        terms: vec![term_one],
    };
    assert!(matches!(
        verify_dual_arc(&model, &bad, big_budget).verdict,
        Verdict::Refused(DualArcRefusal::RateSignRefused {
            piece: 0,
            coord: 0,
            refusal: SignRefusal::Weighted(UnitWeightedRefusal::Identity { .. }),
        })
    ));

    // Metered weighted preflight: measure the exact read words consumed to reach
    // weighted preflight (using empty `terms` + `scale = 0`), then feed a
    // 256-term `scale = 1` certificate whose FINAL term has negative weight.
    // With budget above model validation but below the 256-term read charge,
    // replay MUST refuse with `Budget` BEFORE scanning `terms` (moving the read
    // charge after the term scan would emit `Weight { term: 255 }` instead).
    bad.pieces[0].rate_evidence[0] = SignEvidence::Weighted {
        scale: 0,
        left_order: 0,
        right_order: 0,
        root: vec![1],
        offset: 0,
        terms: Vec::new(),
    };
    let baseline = verify_dual_arc(&model, &bad, big_budget);
    assert!(matches!(
        baseline.verdict,
        Verdict::Refused(DualArcRefusal::RateSignRefused {
            piece: 0,
            coord: 0,
            refusal: SignRefusal::Weighted(UnitWeightedRefusal::Scale),
        })
    ));
    let baseline_words = baseline.usage.read_words;
    let baseline_rounds = baseline.usage.rounds;

    // Oversized-root Nonnegative branch must charge the 8-word weighted header
    // before reading `offset`: `baseline_words` includes `8` header words + `2`
    // root words = 10; subtracting 10 leaves the exact read words right after
    // the 1-word round-entry charge.
    let pre_weighted_words = baseline_words - 10;
    bad.pieces[0].rate_evidence[0] = SignEvidence::Weighted {
        scale: 1,
        left_order: 0,
        right_order: 0,
        root: vec![1; UNIT_SIGN_COEFFICIENTS + 1],
        offset: -1,
        terms: Vec::new(),
    };
    let oversized_root_tight = verify_dual_arc(
        &model,
        &bad,
        WorkBudget::new(pre_weighted_words + 7, baseline_rounds, 100),
    );
    assert!(
        matches!(
            oversized_root_tight.verdict,
            Verdict::Refused(DualArcRefusal::Budget(_))
        ),
        "oversized-root branch must charge weighted header before reading offset: {:?}",
        oversized_root_tight.verdict
    );
    assert_eq!(oversized_root_tight.usage.rounds, baseline_rounds);

    let oversized_root_neg_offset = verify_dual_arc(
        &model,
        &bad,
        WorkBudget::new(pre_weighted_words + 8, baseline_rounds, 100),
    );
    assert!(matches!(
        oversized_root_neg_offset.verdict,
        Verdict::Refused(DualArcRefusal::RateSignRefused {
            piece: 0,
            coord: 0,
            refusal: SignRefusal::Weighted(UnitWeightedRefusal::Offset),
        })
    ));

    bad.pieces[0].rate_evidence[0] = SignEvidence::Weighted {
        scale: 1,
        left_order: 0,
        right_order: 0,
        root: vec![1; UNIT_SIGN_COEFFICIENTS + 1],
        offset: 0,
        terms: Vec::new(),
    };
    let oversized_root_zero_offset = verify_dual_arc(
        &model,
        &bad,
        WorkBudget::new(pre_weighted_words + 8, baseline_rounds, 100),
    );
    assert!(matches!(
        oversized_root_zero_offset.verdict,
        Verdict::Refused(DualArcRefusal::RateSignRefused {
            piece: 0,
            coord: 0,
            refusal: SignRefusal::Weighted(UnitWeightedRefusal::DegreeCap {
                operand: navier_arith::unit_sign::UnitWeightedOperand::Root,
            }),
        })
    ));

    let mut terms_neg_last = vec![term_one; UNIT_SIGN_MAX_TERMS];
    terms_neg_last[UNIT_SIGN_MAX_TERMS - 1].weight = -1;
    bad.pieces[0].rate_evidence[0] = SignEvidence::Weighted {
        scale: 1,
        left_order: 0,
        right_order: 0,
        root: vec![1],
        offset: 0,
        terms: terms_neg_last,
    };
    let underfunded_preflight = verify_dual_arc(
        &model,
        &bad,
        WorkBudget::new(baseline_words + 100, baseline_rounds + 10, 100),
    );
    assert!(
        matches!(
            underfunded_preflight.verdict,
            Verdict::Refused(DualArcRefusal::Budget(_))
        ),
        "256-term weighted preflight must exhaust budget before scanning terms: {:?}",
        underfunded_preflight.verdict
    );
    let funded_preflight = verify_dual_arc(
        &model,
        &bad,
        WorkBudget::new(baseline_words + 30_000, baseline_rounds + 10, 100),
    );
    assert!(matches!(
        funded_preflight.verdict,
        Verdict::Refused(DualArcRefusal::RateSignRefused {
            piece: 0,
            coord: 0,
            refusal: SignRefusal::Weighted(UnitWeightedRefusal::Weight { term }),
        }) if term == UNIT_SIGN_MAX_TERMS - 1
    ));

    // Differential per-term weighted arithmetic reservation: compare `cert`
    // against an otherwise identical valid certificate with 16 zero-weight
    // terms appended to piece 0's weighted evidence. Subtracting the added
    // evidence-read words isolates the per-term kernel arithmetic billing.
    const EXTRA_ZERO_TERMS: usize = 16;
    let base_certified = verify_dual_arc(&model, &cert, big_budget);
    assert!(matches!(base_certified.verdict, Verdict::Certified(_)));
    let base_words = base_certified.usage.read_words;
    let base_rounds = base_certified.usage.rounds;

    let mut zero_term = term_one;
    zero_term.weight = 0;
    let mut padded_cert = cert.clone();
    let SignEvidence::Weighted { ref mut terms, .. } = padded_cert.pieces[0].rate_evidence[0]
    else {
        unreachable!("piece 0 rate_evidence[0] is Weighted");
    };
    terms.extend(std::iter::repeat_n(zero_term, EXTRA_ZERO_TERMS));

    let n = UNIT_SIGN_COEFFICIENTS as u64;
    let extra_read_words = (EXTRA_ZERO_TERMS as u64) * (3 + 2 * n);
    // Independent source-derived per-term limb-operation budget from
    // `navier_arith::unit_sign::kernel` (LIMBS = 35, PRODUCT_LIMBS = 70):
    //   - setup/copies (`weight` init + write, `widen` init + N writes + return, `sum = next`):
    //     (5 * N + 1) * LIMBS
    //   - `convolve` overhead per call (`acc` init + N copies + right[j] reads + return):
    //     (N * N + 3 * N) * LIMBS
    //   - `power` pair fixed overhead (2 calls x (`zero` init + `acc = *poly` + return)):
    //     6 * N * LIMBS
    //   - F * F square convolution + F^2 * weight convolution + up to 2 multiplier power steps
    //     (including `acc = next` copy per step) + accumulation into `sum`.
    let limbs = 35u64;
    let prod_limbs = 2 * limbs;
    let word_add = 11 * limbs;
    let word_mul_fixed = 12 * limbs;
    let step_fixed = 3 * word_mul_fixed + 2 * word_add + 4 * limbs;
    let mul_row = |a: u64, b: u64| a * (2 * prod_limbs + 3 * b + 2);
    let convolve_overhead = (n * n + 3 * n) * limbs;
    let power_pair_fixed = 6 * n * limbs;
    let setup_ops = (5 * n + 1) * limbs;
    let square_conv_ops = convolve_overhead + n * n * (step_fixed + mul_row(1, 5) + mul_row(2, 2));
    let weight_conv_ops = convolve_overhead + n * n * (step_fixed + mul_row(1, 7) + mul_row(2, 5));
    let power_ops = power_pair_fixed + 2 * n * (step_fixed + limbs + 2 * mul_row(1, 8));
    let accum_ops = n * (step_fixed + 2 * mul_row(1, limbs));
    let expected_per_term_arith =
        setup_ops + square_conv_ops + weight_conv_ops + power_ops + accum_ops;
    let min_extra_arith_words = (EXTRA_ZERO_TERMS as u64) * expected_per_term_arith;
    // Dropping either convolution charge leaves strictly less than this bound.
    let single_conv_shortfall = (EXTRA_ZERO_TERMS as u64) * square_conv_ops.min(weight_conv_ops);
    assert!(min_extra_arith_words - single_conv_shortfall < min_extra_arith_words);

    let padded_certified = verify_dual_arc(&model, &padded_cert, big_budget);
    assert!(
        matches!(padded_certified.verdict, Verdict::Certified(_)),
        "padded 17-term weighted certificate must certify under sufficient budget: {:?}",
        padded_certified.verdict
    );
    let delta_words = padded_certified.usage.read_words.saturating_sub(base_words);
    assert!(
        delta_words >= extra_read_words + min_extra_arith_words,
        "per-term weighted arithmetic delta {} (minus {} read words) must be at least {}",
        delta_words,
        extra_read_words,
        min_extra_arith_words
    );

    // Measure the exact read words needed through completing round 1 on `cert`
    // by forcing an O(1) `ZeroScale` refusal on piece 0's `rate_evidence[1]`
    // (round 2). Then budget `padded_cert` with `round1_base_words` plus the
    // 16 extra terms' read words and `min_extra_arith_words - single_conv_shortfall / 2`:
    // this budget would PASS round 1 if either per-term convolution charge were
    // dropped, so refusing at `baseline_rounds` proves both convolutions are billed.
    let mut stop_at_round2 = cert.clone();
    stop_at_round2.pieces[0].rate_evidence[1] = SignEvidence::Subdivision {
        scale: 0,
        left_order: 0,
        right_order: 0,
        root: Vec::new(),
        factor: vec![1],
        leaves: vec![DyadicLeaf { depth: 0, index: 0 }],
    };
    let round1_probe = verify_dual_arc(&model, &stop_at_round2, big_budget);
    assert!(matches!(
        round1_probe.verdict,
        Verdict::Refused(DualArcRefusal::RateSignRefused {
            piece: 0,
            coord: 1,
            refusal: SignRefusal::Subdivision(UnitSignRefusal::ZeroScale),
        })
    ));
    assert_eq!(
        round1_probe.usage.rounds,
        baseline_rounds + 1,
        "stopping at rate_evidence[1] must advance exactly one round past rate_evidence[0]"
    );
    let round1_base_words = round1_probe.usage.read_words;

    let underfunded_arith = verify_dual_arc(
        &model,
        &padded_cert,
        WorkBudget::new(
            round1_base_words + extra_read_words + min_extra_arith_words
                - single_conv_shortfall / 2,
            base_rounds,
            100,
        ),
    );
    assert!(
        matches!(
            underfunded_arith.verdict,
            Verdict::Refused(DualArcRefusal::Budget(_))
        ),
        "padded weighted certificate must refuse with Budget at per-term reservation: {:?}",
        underfunded_arith.verdict
    );
    assert_eq!(
        underfunded_arith.usage.rounds, baseline_rounds,
        "budget refusal must fire during piece 0's weighted reservation (same round as baseline)"
    );

    let exact_padded = verify_dual_arc(
        &model,
        &padded_cert,
        WorkBudget::new(
            padded_certified.usage.read_words,
            padded_certified.usage.rounds,
            100,
        ),
    );
    assert!(matches!(exact_padded.verdict, Verdict::Certified(_)));
    let one_short_padded = verify_dual_arc(
        &model,
        &padded_cert,
        WorkBudget::new(
            padded_certified.usage.read_words - 1,
            padded_certified.usage.rounds,
            100,
        ),
    );
    assert!(matches!(
        one_short_padded.verdict,
        Verdict::Refused(DualArcRefusal::Budget(_))
    ));
}

#[test]
fn weighted_sos_certifies_strict_positive_primal_mass_and_refuses_zero_offset() {
    use navier_action::producer::synthesize_primal_witness;
    use navier_arith::unit_sign::{
        UNIT_SIGN_COEFFICIENTS, UnitMultiplier, UnitSquareTerm, UnitWeightedRefusal,
    };

    let big_budget = WorkBudget::new(u64::MAX / 2, 10_000, 10_000);
    let mut model = forced_jump_model();
    model.start = Point2::new(rat(0, 1), rat(0, 1));
    model.finish = Point2::new(rat(0, 1), rat(0, 1));
    model.touch = vec![Point2::new(rat(0, 1), rat(0, 1))];
    // Constant mass m(u) = base = 1 > 0 on stationary path x(u) = (0, 0).
    let raw_primal = vec![
        RawPrimalPiece {
            stop: rat(1, 4),
            path: [RatPoly::zero(), RatPoly::zero()],
            term_upper: vec![RatPoly::zero()],
        },
        RawPrimalPiece {
            stop: rat(1, 1),
            path: [RatPoly::zero(), RatPoly::zero()],
            term_upper: vec![RatPoly::zero()],
        },
    ];
    let mut witness = synthesize_primal_witness(&model, 1, raw_primal).unwrap();
    // Replace piece 0 mass-positivity evidence with a strict Weighted SOS witness:
    // 1 * 1 = 1^2 * (1 + 0).
    let weighted_pos = SignEvidence::Weighted {
        scale: 1,
        left_order: 0,
        right_order: 0,
        root: vec![1],
        offset: 1,
        terms: Vec::new(),
    };
    witness.pieces[0].mass_pos_evidence[0] = weighted_pos;
    let ok = verify_primal_path(&model, &witness, big_budget);
    assert!(
        matches!(ok.verdict, Verdict::Certified(_)),
        "strict Positive weighted evidence must certify primal mass: {:?}",
        ok.verdict
    );

    // Zero offset on Positive claim must be refused with UnitWeightedRefusal::Offset.
    let mut sq = [0i128; UNIT_SIGN_COEFFICIENTS];
    sq[0] = 1;
    witness.pieces[0].mass_pos_evidence[0] = SignEvidence::Weighted {
        scale: 1,
        left_order: 0,
        right_order: 0,
        root: vec![1],
        offset: 0,
        terms: vec![UnitSquareTerm {
            weight: 1,
            multiplier: UnitMultiplier::One,
            square: sq,
        }],
    };
    let refused = verify_primal_path(&model, &witness, big_budget);
    assert!(matches!(
        refused.verdict,
        Verdict::Refused(PrimalRefusal::MassSignRefused {
            piece: 0,
            term: 0,
            refusal: SignRefusal::Weighted(UnitWeightedRefusal::Offset),
        })
    ));

    // Tight-budget strict-Positive preflight:
    //   1. Measure exact read words after the 1-word round-entry charge via
    //      `SignEvidence::Subdivision` with `left_order = 1` (refuses before
    //      charging subdivision `read_words`).
    //   2. Supply `SignEvidence::Weighted` with `left_order = 0, right_order = 1`:
    //      budgeting 7 extra words (< 8 weighted header words) MUST refuse with
    //      `Budget`; budgeting 8 extra words returns `ClaimShape { shape: RightOrder }`.
    //   3. Supply `SignEvidence::Weighted` with `left_order = 0, right_order = 0,
    //      root = [0]`: budgeting 8 extra words (header only) MUST refuse with
    //      `Budget` BEFORE reading `root[0]`; budgeting 10 extra words reads
    //      `root[0]` and returns `ClaimShape { shape: Root }`.
    let mut sub_left = witness.clone();
    sub_left.pieces[0].mass_pos_evidence[0] = SignEvidence::Subdivision {
        scale: 1,
        left_order: 1,
        right_order: 0,
        root: vec![1],
        factor: vec![1],
        leaves: Vec::new(),
    };
    let entry_probe = verify_primal_path(&model, &sub_left, big_budget);
    assert!(matches!(
        entry_probe.verdict,
        Verdict::Refused(PrimalRefusal::MassSignRefused {
            piece: 0,
            term: 0,
            refusal: SignRefusal::Subdivision(
                navier_arith::unit_sign::UnitSignRefusal::ClaimShape {
                    shape: navier_arith::unit_sign::UnitSignShape::LeftOrder,
                }
            ),
        })
    ));
    let entry_words = entry_probe.usage.read_words;
    let entry_rounds = entry_probe.usage.rounds;

    let mut bad_right = witness.clone();
    bad_right.pieces[0].mass_pos_evidence[0] = SignEvidence::Weighted {
        scale: 1,
        left_order: 0,
        right_order: 1,
        root: vec![1],
        offset: 1,
        terms: Vec::new(),
    };
    let tight_orders = verify_primal_path(
        &model,
        &bad_right,
        WorkBudget::new(entry_words + 7, entry_rounds, 100),
    );
    assert!(
        matches!(
            tight_orders.verdict,
            Verdict::Refused(PrimalRefusal::Budget(_))
        ),
        "strict Positive weighted preflight must charge endpoint orders before inspecting them: {:?}",
        tight_orders.verdict
    );
    assert_eq!(tight_orders.usage.rounds, entry_rounds);

    let funded_orders = verify_primal_path(
        &model,
        &bad_right,
        WorkBudget::new(entry_words + 8, entry_rounds, 100),
    );
    assert!(matches!(
        funded_orders.verdict,
        Verdict::Refused(PrimalRefusal::MassSignRefused {
            piece: 0,
            term: 0,
            refusal: SignRefusal::Weighted(UnitWeightedRefusal::ClaimShape {
                shape: navier_arith::unit_sign::UnitSignShape::RightOrder,
            }),
        })
    ));

    let mut zero_root = witness.clone();
    zero_root.pieces[0].mass_pos_evidence[0] = SignEvidence::Weighted {
        scale: 1,
        left_order: 0,
        right_order: 0,
        root: vec![0],
        offset: 1,
        terms: Vec::new(),
    };
    let tight_root = verify_primal_path(
        &model,
        &zero_root,
        WorkBudget::new(entry_words + 8, entry_rounds, 100),
    );
    assert!(
        matches!(
            tight_root.verdict,
            Verdict::Refused(PrimalRefusal::Budget(_))
        ),
        "strict Positive weighted preflight must charge before reading root[0]: {:?}",
        tight_root.verdict
    );
    assert_eq!(tight_root.usage.rounds, entry_rounds);

    let funded_root = verify_primal_path(
        &model,
        &zero_root,
        WorkBudget::new(entry_words + 10, entry_rounds, 100),
    );
    assert!(matches!(
        funded_root.verdict,
        Verdict::Refused(PrimalRefusal::MassSignRefused {
            piece: 0,
            term: 0,
            refusal: SignRefusal::Weighted(UnitWeightedRefusal::ClaimShape {
                shape: navier_arith::unit_sign::UnitSignShape::Root,
            }),
        })
    ));

    // Zero-term, zero-order weighted product fixed-cost verification:
    // measure read words consumed up through piece 0's `mass_pos_evidence[0]`
    // by forcing an O(1) `ZeroScale` refusal on the very next sign obligation
    // (piece 0 `upper_evidence[0]`), and verify the delta over `entry_words + 10`
    // covers the independent source-derived zero-order product fixed cost
    // (including both `convolve` overheads and both zero-order `power` setups).
    let mut stop_after_mass = witness.clone();
    stop_after_mass.pieces[0].mass_pos_evidence[0] = SignEvidence::Weighted {
        scale: 1,
        left_order: 0,
        right_order: 0,
        root: vec![1],
        offset: 1,
        terms: Vec::new(),
    };
    stop_after_mass.pieces[0].upper_evidence[0] = SignEvidence::Subdivision {
        scale: 0,
        left_order: 0,
        right_order: 0,
        root: Vec::new(),
        factor: vec![1],
        leaves: vec![navier_arith::unit_sign::DyadicLeaf { depth: 0, index: 0 }],
    };
    let after_mass = verify_primal_path(&model, &stop_after_mass, big_budget);
    assert!(matches!(
        after_mass.verdict,
        Verdict::Refused(PrimalRefusal::UpperSignRefused {
            piece: 0,
            term: 0,
            refusal: SignRefusal::Subdivision(navier_arith::unit_sign::UnitSignRefusal::ZeroScale),
        })
    ));
    let n = UNIT_SIGN_COEFFICIENTS as u64;
    let limbs = 35u64;
    let prod_limbs = 2 * limbs;
    let word_add = 11 * limbs;
    let word_mul_fixed = 12 * limbs;
    let step_fixed = 3 * word_mul_fixed + 2 * word_add + 4 * limbs;
    let mul_row = |a: u64, b: u64| a * (2 * prod_limbs + 3 * b + 2);
    let convolve_overhead = (n * n + 3 * n) * limbs;
    let power_pair_fixed = 6 * n * limbs;
    let zero_order_fixed_ops = (6 * n + 1) * limbs
        + n * (step_fixed + mul_row(2, 2))
        + (convolve_overhead + n * n * (step_fixed + mul_row(1, 5) + mul_row(2, 2)))
        + (convolve_overhead + n * n * (step_fixed + mul_row(1, limbs) + mul_row(limbs, 5)))
        + power_pair_fixed
        + 2 * n * limbs;
    let mass_round_words = after_mass.usage.read_words.saturating_sub(entry_words + 10);
    assert!(
        mass_round_words >= zero_order_fixed_ops,
        "zero-order weighted round delta {} must cover source-derived fixed ops {}",
        mass_round_words,
        zero_order_fixed_ops
    );
    // Budget just short of `entry_words + 10 + zero_order_fixed_ops` with plenty
    // of rounds to enter the upper obligation: the exact single arithmetic charge
    // MUST fail with `requested == zero_order_fixed_ops`, `remaining == zero_order_fixed_ops - 1`,
    // and `usage` stopping right after the 8-word header + 2-word root charges.
    let tight_zero_order = verify_primal_path(
        &model,
        &stop_after_mass,
        WorkBudget::new(
            entry_words + 10 + zero_order_fixed_ops - 1,
            entry_rounds + 10,
            100,
        ),
    );
    assert_eq!(
        tight_zero_order.verdict,
        Verdict::Refused(PrimalRefusal::Budget(navier_core::BudgetExceeded {
            resource: navier_core::WorkResource::ReadWords,
            requested: zero_order_fixed_ops,
            remaining: zero_order_fixed_ops - 1,
        })),
        "zero-order weighted product must request exact source-derived fixed ops"
    );
    assert_eq!(tight_zero_order.usage.read_words, entry_words + 10);
    assert_eq!(tight_zero_order.usage.rounds, entry_rounds);

    // Degree-boundary preflight check: degree-16 square has degree 32 under `One`
    // (passes preflight, runs out of tight budget at arithmetic reservation) vs
    // degree 34 > 32 under `Both` (`u(1-u)`), which must return `ProductDegreeCap`
    // during preflight under the same tight budget.
    let mut deg16_sq = [0i128; UNIT_SIGN_COEFFICIENTS];
    deg16_sq[16] = 1;
    let tight_deg_budget = WorkBudget::new(entry_words + 1_000, entry_rounds, 100);

    let mut deg32_case = witness.clone();
    deg32_case.pieces[0].mass_pos_evidence[0] = SignEvidence::Weighted {
        scale: 1,
        left_order: 0,
        right_order: 0,
        root: vec![1],
        offset: 1,
        terms: vec![UnitSquareTerm {
            weight: 1,
            multiplier: UnitMultiplier::One,
            square: deg16_sq,
        }],
    };
    assert!(matches!(
        verify_primal_path(&model, &deg32_case, tight_deg_budget).verdict,
        Verdict::Refused(PrimalRefusal::Budget(_))
    ));

    let mut deg34_case = witness;
    deg34_case.pieces[0].mass_pos_evidence[0] = SignEvidence::Weighted {
        scale: 1,
        left_order: 0,
        right_order: 0,
        root: vec![1],
        offset: 1,
        terms: vec![UnitSquareTerm {
            weight: 1,
            multiplier: UnitMultiplier::Both,
            square: deg16_sq,
        }],
    };
    assert!(matches!(
        verify_primal_path(&model, &deg34_case, tight_deg_budget).verdict,
        Verdict::Refused(PrimalRefusal::MassSignRefused {
            piece: 0,
            term: 0,
            refusal: SignRefusal::Weighted(UnitWeightedRefusal::ProductDegreeCap),
        })
    ));
}

#[test]
fn weighted_sos_certifies_nonprimitive_rational_with_endpoint_root_and_full_i128_scale() {
    use navier_arith::unit_sign::UnitWeightedRefusal;

    let big_budget = WorkBudget::new(u64::MAX / 2, 10_000, 10_000);
    let mut model = forced_jump_model();
    model.horizon = rat(2, 1);
    model.contact = rat(1, 1);
    model.start = Point2::new(rat(0, 1), rat(0, 1));
    model.finish = Point2::new(rat(0, 1), rat(0, 1));
    model.first = vec![Point2::new(rat(0, 1), rat(0, 1))];
    model.second = vec![Point2::new(rat(0, 1), rat(0, 1))];
    model.touch = vec![Point2::new(rat(0, 1), rat(0, 1))];
    model.terms = vec![RatTerm {
        base: rat(1, 1),
        slope: Point2::new(rat(0, 1), rat(0, 1)),
        s11: rat(1, 1),
        s12: rat(0, 1),
        s22: rat(1, 1),
    }];

    // Non-primitive rational obligation: (3/5) * u * (2u^2 - 1)^2
    //   = (3/5) u - (12/5) u^3 + (12/5) u^5.
    // Piece 0 has costate P_1(u) = -(3/5) u (2u^2 - 1)^2 so P_1(1) = -3/5;
    // piece 1 connects continuously with constant P_1(u) = -3/5.
    // Primitive integer normalization clears 5 and divides out 3, yielding
    // `p(u) = u * (2u^2 - 1)^2`, certified with `left_order = 1`,
    // `root = [-1, 0, 2]`, and full-width `i128` `scale = offset = 2^64 > u64::MAX`.
    let neg_rat_poly = RatPoly::from_coeffs(vec![
        rat(0, 1),
        rat(-3, 5),
        rat(0, 1),
        rat(12, 5),
        rat(0, 1),
        rat(-12, 5),
    ]);
    let big_scale: i128 = 1i128 << 64;
    let ev_piece0 = SignEvidence::Weighted {
        scale: big_scale,
        left_order: 1,
        right_order: 0,
        root: vec![-1, 0, 2],
        offset: big_scale,
        terms: Vec::new(),
    };
    let ev_piece1 = SignEvidence::Weighted {
        scale: big_scale,
        left_order: 0,
        right_order: 0,
        root: vec![1],
        offset: big_scale,
        terms: Vec::new(),
    };

    let zero_pair = [RatPoly::zero(), RatPoly::zero()];
    let cert = DualArcCertificate {
        cut: 1,
        pieces: vec![
            DualArcPiece {
                stop: rat(1, 1),
                costate: [neg_rat_poly, RatPoly::zero()],
                tests: vec![zero_pair.clone()],
                envelope: RatPoly::zero(),
                rate_evidence: [ev_piece0, SignEvidence::zero_nonnegative()],
                vertex_evidence: vec![SignEvidence::zero_nonnegative()],
            },
            DualArcPiece {
                stop: rat(2, 1),
                costate: [RatPoly::constant(rat(-3, 5)), RatPoly::zero()],
                tests: vec![zero_pair],
                envelope: RatPoly::zero(),
                rate_evidence: [ev_piece1, SignEvidence::zero_nonnegative()],
                vertex_evidence: vec![SignEvidence::zero_nonnegative()],
            },
        ],
    };

    let ok = verify_dual_arc(&model, &cert, big_budget);
    assert!(
        matches!(ok.verdict, Verdict::Certified(_)),
        "non-primitive rational weighted replay with endpoint order and 2^64 scale must certify: {:?}",
        ok.verdict
    );

    // Dropping the outer endpoint factor (`left_order = 0`) must refuse with `Identity`.
    let mut dropped_endpoint = cert;
    let SignEvidence::Weighted {
        ref mut left_order, ..
    } = dropped_endpoint.pieces[0].rate_evidence[0]
    else {
        unreachable!();
    };
    *left_order = 0;
    let refused = verify_dual_arc(&model, &dropped_endpoint, big_budget);
    assert!(matches!(
        refused.verdict,
        Verdict::Refused(DualArcRefusal::RateSignRefused {
            piece: 0,
            coord: 0,
            refusal: SignRefusal::Weighted(UnitWeightedRefusal::Identity { .. }),
        })
    ));
}

#[test]
fn certified_bracket_relative_gap_vs_lower_handles_positive_nonexact_and_zero_lower() {
    use num_traits::Signed;

    let big_budget = WorkBudget::new(u64::MAX / 2, 10_000, 10_000);

    // 1. Exact positive bracket on forced_jump_model (lower == upper == 8/3 > 0) -> Some(0).
    let (exact_bracket, _, _) =
        navier_action::benchmarks::run_forced_jump(big_budget).expect("forced jump certifies");
    assert!(exact_bracket.lower().price().is_positive());
    assert_eq!(exact_bracket.relative_gap_vs_lower(), Some(rat(0, 1)));

    // 2. Non-exact positive bracket on forced_jump_model: raising piece 0's `term_upper`
    //    by +1 on duration 1/4 adds 1 / (1/4) = 4 to the upper action, so
    //    upper = 8/3 + 4 = 20/3 while lower = 8/3 -> relative_gap_vs_lower = 4 / (8/3) = 3/2.
    let model = forced_jump_model();
    let loose_primal = vec![
        RawPrimalPiece {
            stop: rat(1, 4),
            path: [
                RatPoly::from_coeffs(vec![rat(0, 1), rat(1, 2)]),
                RatPoly::from_coeffs(vec![rat(0, 1), rat(1, 2)]),
            ],
            term_upper: vec![RatPoly::constant(rat(3, 2))],
        },
        RawPrimalPiece {
            stop: rat(1, 1),
            path: [
                RatPoly::from_coeffs(vec![rat(1, 2), rat(1, 2)]),
                RatPoly::from_coeffs(vec![rat(1, 2), rat(1, 2)]),
            ],
            term_upper: vec![RatPoly::constant(rat(1, 2))],
        },
    ];
    let (loose_upper, _) = certify_raw_primal(&model, 1, loose_primal, big_budget).unwrap();
    let loose_bracket = CertifiedBracket::new(exact_bracket.lower().clone(), loose_upper).unwrap();
    assert_eq!(loose_bracket.upper().action(), &rat(20, 3));
    assert_eq!(loose_bracket.relative_gap_vs_lower(), Some(rat(3, 2)));

    // 3. Zero bracket [0, 0] and negative-lower bracket [-1, 0]: `relative_gap_vs_lower()` is None.
    let mut zero_model = forced_jump_model();
    zero_model.start = Point2::new(rat(0, 1), rat(0, 1));
    zero_model.finish = Point2::new(rat(0, 1), rat(0, 1));
    zero_model.touch = vec![Point2::new(rat(0, 1), rat(0, 1))];
    let zero_pair = [RatPoly::zero(), RatPoly::zero()];
    let zero_primal = vec![
        RawPrimalPiece {
            stop: rat(1, 4),
            path: zero_pair.clone(),
            term_upper: vec![RatPoly::zero()],
        },
        RawPrimalPiece {
            stop: rat(1, 1),
            path: zero_pair.clone(),
            term_upper: vec![RatPoly::zero()],
        },
    ];
    let (zero_hi, _) = certify_raw_primal(&zero_model, 1, zero_primal, big_budget).unwrap();
    let zero_dual = vec![
        RawDualPiece {
            stop: rat(1, 4),
            costate: zero_pair.clone(),
            tests: vec![zero_pair.clone()],
            envelope: RatPoly::zero(),
        },
        RawDualPiece {
            stop: rat(1, 1),
            costate: zero_pair.clone(),
            tests: vec![zero_pair.clone()],
            envelope: RatPoly::zero(),
        },
    ];
    let (zero_lo, _) = certify_raw_dual(&zero_model, 1, zero_dual, big_budget).unwrap();
    let zero_bracket = CertifiedBracket::new(zero_lo, zero_hi.clone()).unwrap();
    assert_eq!(zero_bracket.relative_gap(), Some(rat(0, 1)));
    assert_eq!(zero_bracket.relative_gap_vs_lower(), None);

    let neg_dual = vec![
        RawDualPiece {
            stop: rat(1, 4),
            costate: zero_pair.clone(),
            tests: vec![zero_pair.clone()],
            envelope: RatPoly::constant(rat(1, 1)),
        },
        RawDualPiece {
            stop: rat(1, 1),
            costate: zero_pair.clone(),
            tests: vec![zero_pair],
            envelope: RatPoly::constant(rat(1, 1)),
        },
    ];
    let (neg_lo, _) = certify_raw_dual(&zero_model, 1, neg_dual, big_budget).unwrap();
    let neg_bracket = CertifiedBracket::new(neg_lo, zero_hi).unwrap();
    assert!(neg_bracket.lower().price() < &rat(0, 1));
    assert_eq!(neg_bracket.relative_gap_vs_lower(), None);
}
