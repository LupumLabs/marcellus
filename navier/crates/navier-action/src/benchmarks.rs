//! Exact physical calibration benchmarks matching the Lean `ActionLedger`.
//!
//! Includes three instances whose exact optimum closes with rational polynomial
//! evidence (gap `0`) and one irrational-optimum radial instance closed to tight
//! relative gap by the untrusted Chebyshev producer + exact `unit_sign` checker.

use navier_core::{Verdict, WorkBudget, WorkUsage};

use crate::checker::CertifiedBracket;
use crate::model::{Point2, RatTerm, SlabModel};
use crate::poly::{RatPoly, rat, rat128};
use crate::producer::{
    ProducerError, RawDualPiece, RawPrimalPiece, certify_raw_dual, certify_raw_primal,
    chebyshev_fit_unit, lift_piece_envelope, quantize_f64,
};

fn remaining_budget(budget: WorkBudget, used: WorkUsage) -> WorkBudget {
    WorkBudget::new(
        budget.max_read_words.saturating_sub(used.read_words),
        budget.max_rounds.saturating_sub(used.rounds),
        budget.max_actions.saturating_sub(used.actions),
    )
}

fn sum_usage(a: WorkUsage, b: WorkUsage) -> WorkUsage {
    WorkUsage {
        read_words: a.read_words.saturating_add(b.read_words),
        rounds: a.rounds.saturating_add(b.rounds),
        actions: a.actions.saturating_add(b.actions),
    }
}

fn certify_benchmark_pair(
    model: &SlabModel,
    cut: usize,
    dual_pieces: Vec<RawDualPiece>,
    primal_pieces: Vec<RawPrimalPiece>,
    budget: WorkBudget,
) -> Result<(CertifiedBracket, WorkUsage, WorkUsage), ProducerError> {
    let (lower, u_lo) = certify_raw_dual(model, cut, dual_pieces, budget)?;
    let (upper, u_hi) =
        certify_raw_primal(model, cut, primal_pieces, remaining_budget(budget, u_lo))
            .map_err(|err| err.with_prior_usage(u_lo))?;
    let prior = sum_usage(u_lo, u_hi);
    let paired = CertifiedBracket::new_metered(lower, upper, remaining_budget(budget, prior));
    match paired.verdict {
        Verdict::Certified(bracket) => Ok((bracket, u_lo, sum_usage(u_hi, paired.usage))),
        Verdict::Refused(error) => Err(ProducerError::Bracket {
            error,
            usage: sum_usage(prior, paired.usage),
        }),
        Verdict::Refuted(never) | Verdict::Inconclusive(never) => match never {},
    }
}

fn unit_square() -> Vec<Point2> {
    vec![
        Point2::new(rat(0, 1), rat(0, 1)),
        Point2::new(rat(1, 1), rat(0, 1)),
        Point2::new(rat(1, 1), rat(1, 1)),
        Point2::new(rat(0, 1), rat(1, 1)),
    ]
}

/// Benchmark 1: Forced-jump diagonal guard (`G = I`, `tau = 1/4`, `T = 1`, `x + y = 1`).
///
/// Exact optimum: `8/3` (energy `8` on `[0, 1/4]` and `8/9` on `[1/4, 1]`, jump `(-8/3, -8/3)`).
pub fn forced_jump_model() -> SlabModel {
    SlabModel {
        terms: vec![RatTerm {
            s11: rat(1, 1),
            s12: rat(0, 1),
            s22: rat(1, 1),
            base: rat(1, 1),
            slope: Point2::new(rat(0, 1), rat(0, 1)),
        }],
        start: Point2::new(rat(0, 1), rat(0, 1)),
        finish: Point2::new(rat(1, 1), rat(1, 1)),
        contact: rat(1, 4),
        horizon: rat(1, 1),
        first: vec![
            Point2::new(rat(0, 1), rat(0, 1)),
            Point2::new(rat(1, 1), rat(0, 1)),
            Point2::new(rat(0, 1), rat(1, 1)),
        ],
        second: unit_square(),
        touch: vec![
            Point2::new(rat(1, 1), rat(0, 1)),
            Point2::new(rat(0, 1), rat(1, 1)),
        ],
    }
}

/// Produces and verifies the exact `[8/3, 8/3]` bracket for [`forced_jump_model`].
pub fn run_forced_jump(
    budget: WorkBudget,
) -> Result<(CertifiedBracket, WorkUsage, WorkUsage), ProducerError> {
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
    let primal_pieces = vec![
        RawPrimalPiece {
            stop: rat(1, 4),
            path: [
                RatPoly::from_coeffs(vec![rat(0, 1), rat(1, 2)]),
                RatPoly::from_coeffs(vec![rat(0, 1), rat(1, 2)]),
            ],
            term_upper: vec![RatPoly::constant(rat(1, 2))],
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
    certify_benchmark_pair(&model, 1, dual_pieces, primal_pieces, budget)
}

/// Benchmark 2: Anisotropic corner guard (`G = [[2, 1], [1, 1]]`, `tau = 1/4`, `x - y = 3/4`).
///
/// Exact optimum: `20/3` at contact `(3/4, 0)`.
pub fn anisotropic_corner_model() -> SlabModel {
    SlabModel {
        terms: vec![RatTerm {
            s11: rat(2, 1),
            s12: rat(1, 1),
            s22: rat(1, 1),
            base: rat(1, 1),
            slope: Point2::new(rat(0, 1), rat(0, 1)),
        }],
        start: Point2::new(rat(0, 1), rat(0, 1)),
        finish: Point2::new(rat(1, 1), rat(1, 1)),
        contact: rat(1, 4),
        horizon: rat(1, 1),
        first: vec![
            Point2::new(rat(0, 1), rat(0, 1)),
            Point2::new(rat(3, 4), rat(0, 1)),
            Point2::new(rat(1, 1), rat(1, 4)),
            Point2::new(rat(1, 1), rat(1, 1)),
            Point2::new(rat(0, 1), rat(1, 1)),
        ],
        second: unit_square(),
        touch: vec![
            Point2::new(rat(3, 4), rat(0, 1)),
            Point2::new(rat(1, 1), rat(1, 4)),
        ],
    }
}

/// Produces and verifies the exact `[20/3, 20/3]` bracket for [`anisotropic_corner_model`].
pub fn run_anisotropic_corner(
    budget: WorkBudget,
) -> Result<(CertifiedBracket, WorkUsage, WorkUsage), ProducerError> {
    let model = anisotropic_corner_model();
    // Normalized costate: P_1 = (12, 6), P_2 = (4, 10/3); jump = (-8, -8/3).
    let dual_pieces = vec![
        RawDualPiece {
            stop: rat(1, 4),
            costate: [RatPoly::constant(rat(12, 1)), RatPoly::constant(rat(6, 1))],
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
    let primal_pieces = vec![
        RawPrimalPiece {
            stop: rat(1, 4),
            path: [
                RatPoly::from_coeffs(vec![rat(0, 1), rat(3, 4)]),
                RatPoly::zero(),
            ],
            // dr = (3/4, 0), dr^T S dr = 2 * 9/16 = 9/8; action = (9/8)/(1/4) = 9/2.
            term_upper: vec![RatPoly::constant(rat(9, 8))],
        },
        RawPrimalPiece {
            stop: rat(1, 1),
            path: [
                RatPoly::from_coeffs(vec![rat(3, 4), rat(1, 4)]),
                RatPoly::from_coeffs(vec![rat(0, 1), rat(1, 1)]),
            ],
            // dr = (1/4, 1), dr^T S dr = 2/16 + 2/4 + 1 = 13/8; action = (13/8)/(3/4) = 13/6.
            term_upper: vec![RatPoly::constant(rat(13, 8))],
        },
    ];
    certify_benchmark_pair(&model, 1, dual_pieces, primal_pieces, budget)
}

/// Benchmark 3: Two-cell stopping family (`G = diag(1/(1+y), 1)`, endpoint `(1, 1/64)`, `T = 1`).
///
/// Exact stopping time `t_* = 195/769`, exact action `591361/599040`, affine costate
/// `P(t) = (2k, 2k/8 - k^2 t)` with `k = 769/780`.
pub fn two_cell_stopping_model() -> SlabModel {
    let t_star = rat(195, 769);
    SlabModel {
        terms: vec![
            RatTerm {
                s11: rat(1, 1),
                s12: rat(0, 1),
                s22: rat(0, 1),
                base: rat(1, 1),
                slope: Point2::new(rat(0, 1), rat(1, 1)),
            },
            RatTerm {
                s11: rat(0, 1),
                s12: rat(0, 1),
                s22: rat(1, 1),
                base: rat(1, 1),
                slope: Point2::new(rat(0, 1), rat(0, 1)),
            },
        ],
        start: Point2::new(rat(0, 1), rat(0, 1)),
        finish: Point2::new(rat(1, 1), rat(1, 64)),
        contact: t_star,
        horizon: rat(1, 1),
        first: unit_square(),
        second: unit_square(),
        touch: unit_square(),
    }
}

/// Produces and verifies the exact `[591361/599040, 591361/599040]` bracket for
/// [`two_cell_stopping_model`].
pub fn run_two_cell_stopping(
    budget: WorkBudget,
) -> Result<(CertifiedBracket, WorkUsage, WorkUsage), ProducerError> {
    let model = two_cell_stopping_model();
    let eps = rat(1, 8);
    let k = rat(769, 780);
    let t_star = rat(195, 769);
    let d1 = t_star.clone();
    let d2 = rat(1, 1) - &t_star;
    let k2 = &k * &k;
    let two = rat(2, 1);
    let four = rat(4, 1);

    // Piece 1: t = d1 * u, u in [0, 1].
    // P_1(u) = 2k, P_2(u) = 2k*eps - k^2 * d1 * u = 2k*eps * (1 - u).
    let p1_x = RatPoly::constant(&two * &k);
    let p1_y = RatPoly::from_coeffs(vec![&two * &k * &eps, -(&k2 * &d1)]);
    // z_1 = (k, 0), z_2 = (0, k*eps - k^2*d1*u / 2) = (0, k*eps*(1 - u)).
    let z1_1 = [RatPoly::constant(k.clone()), RatPoly::zero()];
    let z1_2 = [
        RatPoly::zero(),
        RatPoly::from_coeffs(vec![&k * &eps, -(&k2 * &d1 / &two)]),
    ];
    // Q_1(u) = k^2 + (k*eps - k^2*d1*u/2)^2.
    let q1 = RatPoly::constant(k2.clone()).add(&z1_2[1].mul(&z1_2[1]));

    // Piece 2: t = t_star + d2 * u, u in [0, 1].
    // P_1(u) = 2k, P_2(u) = -k^2 * d2 * u.
    // z_1 = (k, 0), z_2 = (0, 0), Q_2(u) = k^2.
    let p2_x = RatPoly::constant(&two * &k);
    let p2_y = RatPoly::from_coeffs(vec![rat(0, 1), -(&k2 * &d2)]);
    let z2_1 = [RatPoly::constant(k.clone()), RatPoly::zero()];
    let z2_2 = [RatPoly::zero(), RatPoly::zero()];
    let q2 = RatPoly::constant(k2.clone());

    let dual_pieces = vec![
        RawDualPiece {
            stop: t_star.clone(),
            costate: [p1_x, p1_y],
            tests: vec![z1_1, z1_2],
            envelope: q1,
        },
        RawDualPiece {
            stop: rat(1, 1),
            costate: [p2_x, p2_y],
            tests: vec![z2_1, z2_2],
            envelope: q2,
        },
    ];

    // Exact primal trajectory:
    // On [0, t_star] (t = d1 * u):
    //   y(u) = k*eps*d1*u - (k^2*d1^2/4)*u^2
    //   x(u) = k*d1*u + (k^2*eps*d1^2/2)*u^2 - (k^3*d1^3/12)*u^3
    // Note x'(u) = d1 * k * (1 + y(u)), so x'(u)^2 / (1 + y(u)) = d1^2 * k^2 * (1 + y(u)) EXACTLY!
    let d1_2 = &d1 * &d1;
    let d1_3 = &d1_2 * &d1;
    let k3 = &k2 * &k;
    let y1 = RatPoly::from_coeffs(vec![rat(0, 1), &k * &eps * &d1, -(&k2 * &d1_2 / &four)]);
    let x1 = RatPoly::from_coeffs(vec![
        rat(0, 1),
        &k * &d1,
        &k2 * &eps * &d1_2 / &two,
        -(&k3 * &d1_3 / rat(12, 1)),
    ]);
    let upper1_term1 = RatPoly::constant(rat(1, 1)).add(&y1).scale(&(&d1_2 * &k2));
    let dy1 = y1.derivative();
    let upper1_term2 = dy1.mul(&dy1);

    // On [t_star, 1] (t = t_star + d2 * u):
    //   y(u) = eps^2, x(u) = x1(1) + d2 * k * (1 + eps^2) * u.
    let eps2 = &eps * &eps;
    let x_mid = x1.eval(&rat(1, 1));
    let dx2 = &d2 * &k * (rat(1, 1) + &eps2);
    let x2 = RatPoly::from_coeffs(vec![x_mid, dx2]);
    let y2 = RatPoly::constant(eps2.clone());
    let upper2_term1 = RatPoly::constant(&d2 * &d2 * &k2 * (rat(1, 1) + &eps2));
    let upper2_term2 = RatPoly::zero();

    let primal_pieces = vec![
        RawPrimalPiece {
            stop: t_star,
            path: [x1, y1],
            term_upper: vec![upper1_term1, upper1_term2],
        },
        RawPrimalPiece {
            stop: rat(1, 1),
            path: [x2, y2],
            term_upper: vec![upper2_term1, upper2_term2],
        },
    ];

    certify_benchmark_pair(&model, 1, dual_pieces, primal_pieces, budget)
}

/// Benchmark 4: Irrational-optimum one-cell radial diagonal (`G = I / (1 + (x + y)/2)`,
/// `tau = 1/2`, `T = 1`, singleton guard `Z = {(1, 1)}`).
///
/// Exact optimum: `16 (sqrt(2) - 1)^2 = 48 - 32 sqrt(2) ~= 2.745166004060958`.
/// No rational polynomial dual can attain it with gap `0`; the untrusted Chebyshev
/// producer closes a verified rational bracket automatically.
pub fn one_cell_radial_model() -> SlabModel {
    SlabModel {
        terms: vec![RatTerm {
            s11: rat(1, 1),
            s12: rat(0, 1),
            s22: rat(1, 1),
            base: rat(1, 1),
            slope: Point2::new(rat(1, 2), rat(1, 2)),
        }],
        start: Point2::new(rat(0, 1), rat(0, 1)),
        finish: Point2::new(rat(1, 1), rat(1, 1)),
        contact: rat(1, 2),
        horizon: rat(1, 1),
        first: unit_square(),
        second: unit_square(),
        touch: vec![Point2::new(rat(1, 1), rat(1, 1))],
    }
}

/// Push-button producer for [`one_cell_radial_model`]: synthesizes degree-`degree`
/// rational Chebyshev dual and primal witnesses and verifies both through `unit_sign`.
pub fn run_one_cell_radial(
    degree: usize,
    quant_den: i128,
    budget: WorkBudget,
) -> Result<(CertifiedBracket, WorkUsage, WorkUsage), ProducerError> {
    let model = one_cell_radial_model();
    let tau = 0.5f64;
    let kappa = 2.0f64.sqrt() - 1.0;

    // Exact moving-phase costate on t in [0, 1/2]: P^*(t) = (4*kappa / (tau + kappa*t)) (1, 1),
    // and z^*(t) = P^*(t) / 2. In local time u = t / tau in [0, 1]:
    // z^*(u) = (2*kappa / (tau * (1 + kappa * u))) (1, 1).
    let z_fit = chebyshev_fit_unit(
        |u| 2.0 * kappa / (tau * (1.0 + kappa * u)),
        degree,
        quant_den,
    )?;
    // Set P = 2 * z_fit identically so rate tests vanish identically (0 gap on E_2)!
    let two = rat(2, 1);
    let p_fit = z_fit.scale(&two);
    let p1 = [p_fit.clone(), p_fit];
    let z1 = vec![[z_fit.clone(), z_fit]];
    let q1 = lift_piece_envelope(
        &model,
        true,
        &rat(1, 2),
        &p1,
        &z1,
        (2 * degree).min(24),
        quant_den,
    )?;

    // Second slab [1/2, 1]: path rests at (1, 1), exact costate P_2 = (0, 0), z_2 = 0, Q_2 = 0.
    let dual_pieces = vec![
        RawDualPiece {
            stop: rat(1, 2),
            costate: p1,
            tests: z1,
            envelope: q1,
        },
        RawDualPiece {
            stop: rat(1, 1),
            costate: [RatPoly::zero(), RatPoly::zero()],
            tests: vec![[RatPoly::zero(), RatPoly::zero()]],
            envelope: RatPoly::zero(),
        },
    ];

    // Exact primal on [0, 1/2]: x_1(u) = x_2(u) = (1 + kappa*u)^2 - 1 = 2*kappa*u + kappa^2*u^2.
    // Quantize kappa rationally to `k_q` and choose exact quadratic x(u) = (1 - a) u + a u^2
    // so x(0) = 0 and x(1) = 1 EXACTLY! Here a = kappa^2 / (1 + 2*kappa - 1) = kappa^2 / 1 = kappa^2.
    // Indeed 2*kappa + kappa^2 = (1 + kappa)^2 - 1 = 2 - 1 = 1 identically!
    let a_q = quantize_f64(kappa * kappa, quant_den)?;
    let b_q = rat(1, 1) - &a_q;
    let x1 = RatPoly::from_coeffs(vec![rat(0, 1), b_q, a_q]);
    let path1 = [x1.clone(), x1];
    let dr1 = [path1[0].derivative(), path1[1].derivative()];
    let mass1 = model.terms[0].mass_along(&path1);
    let dr1_quad = model.terms[0].quad(&dr1);
    // Fit upper envelope U_1(u) >= dr1_quad(u) / mass1(u) on [0, 1].
    let mut u1 = chebyshev_fit_unit(
        |u| {
            let num: f64 = dr1_quad.coeffs().iter().rev().fold(0.0, |acc, c| {
                acc * u + num_traits::ToPrimitive::to_f64(c).unwrap()
            });
            let den: f64 = mass1.coeffs().iter().rev().fold(0.0, |acc, c| {
                acc * u + num_traits::ToPrimitive::to_f64(c).unwrap()
            });
            num / den
        },
        degree,
        quant_den,
    )?;
    // Lift u1 slightly so u1 * mass1 - dr1_quad >= 0 strictly everywhere on [0, 1].
    let gap_poly = u1.mul(&mass1).sub(&dr1_quad);
    let mut worst = 0.0f64;
    for s in 0..=256 {
        let u = (s as f64) / 256.0;
        let g: f64 = gap_poly.coeffs().iter().rev().fold(0.0, |acc, c| {
            acc * u + num_traits::ToPrimitive::to_f64(c).unwrap()
        });
        if g < 0.0 {
            worst = worst.max(-g);
        }
    }
    let lift_f = worst * 1.5 + (8.0 / (quant_den as f64));
    let lift_n = ((lift_f * (quant_den as f64)).ceil() as i128).max(1);
    u1 = u1.add(&RatPoly::constant(rat128(lift_n, quant_den)));

    let primal_pieces = vec![
        RawPrimalPiece {
            stop: rat(1, 2),
            path: path1,
            term_upper: vec![u1],
        },
        RawPrimalPiece {
            stop: rat(1, 1),
            path: [RatPoly::constant(rat(1, 1)), RatPoly::constant(rat(1, 1))],
            term_upper: vec![RatPoly::zero()],
        },
    ];

    certify_benchmark_pair(&model, 1, dual_pieces, primal_pieces, budget)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::checker::{DualArcCertificate, verify_dual_arc};
    use navier_core::{Owner, PrepareError, Verdict};

    #[test]
    fn exact_benchmarks_close_zero_gap_brackets() {
        let budget = WorkBudget::new(500_000_000, 500, 10);

        let (b1, _, _) = run_forced_jump(budget).unwrap();
        assert!(b1.is_exact());
        assert_eq!(b1.lower().price(), &rat(8, 3));

        let (b2, _, _) = run_anisotropic_corner(budget).unwrap();
        assert!(b2.is_exact());
        assert_eq!(b2.lower().price(), &rat(20, 3));

        let (b3, _, _) = run_two_cell_stopping(budget).unwrap();
        assert!(b3.is_exact());
        assert_eq!(b3.lower().price(), &rat(591_361, 599_040));
    }

    #[test]
    fn irrational_radial_benchmark_closes_tight_verified_bracket() {
        let budget = WorkBudget::new(500_000_000, 500, 10);
        let (bracket, _, _) = run_one_cell_radial(8, 1_000_000_000, budget).unwrap();
        let (lo, hi, rel) = bracket.display_f64();
        let rel = rel.expect("positive upper bound has defined relative gap");
        let exact = 48.0 - 32.0 * 2.0f64.sqrt();
        assert!(
            lo < exact && exact < hi,
            "exact {exact} not in [{lo}, {hi}]"
        );
        assert!(rel < 1e-6, "relative gap {rel} exceeded 1e-6");
    }

    #[test]
    fn owner_protocol_commits_certified_bracket_and_rejects_mismatch() {
        use crate::checker::verify_primal_path;
        use crate::producer::{synthesize_dual_certificate, synthesize_primal_witness};

        let model = forced_jump_model();
        let dual_cert = synthesize_dual_certificate(
            &model,
            1,
            vec![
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
            ],
        )
        .unwrap();
        let primal_witness = synthesize_primal_witness(
            &model,
            1,
            vec![
                RawPrimalPiece {
                    stop: rat(1, 4),
                    path: [
                        RatPoly::from_coeffs(vec![rat(0, 1), rat(1, 2)]),
                        RatPoly::from_coeffs(vec![rat(0, 1), rat(1, 2)]),
                    ],
                    term_upper: vec![RatPoly::constant(rat(1, 2))],
                },
                RawPrimalPiece {
                    stop: rat(1, 1),
                    path: [
                        RatPoly::from_coeffs(vec![rat(1, 2), rat(1, 2)]),
                        RatPoly::from_coeffs(vec![rat(1, 2), rat(1, 2)]),
                    ],
                    term_upper: vec![RatPoly::constant(rat(1, 2))],
                },
            ],
        )
        .unwrap();

        let replay_into_owner =
            |owner: &mut Owner<Option<CertifiedBracket>>| -> Result<(), PrepareError<ProducerError>> {
                let prep = owner.prepare::<&'static str, ProducerError>(|_, meter| {
                    // Run dual replay against remaining allowance and debit its
                    // actual usage immediately, even on refusal.
                    let dual_checked = verify_dual_arc(&model, &dual_cert, meter.remaining_budget());
                    meter
                        .charge(dual_checked.usage)
                        .map_err(PrepareError::Budget)?;
                    let lower = match dual_checked.verdict {
                        Verdict::Certified(b) => b,
                        Verdict::Refused(refusal) => {
                            return Err(PrepareError::Rejected(ProducerError::DualRejected {
                                refusal,
                                usage: dual_checked.usage,
                            }));
                        }
                        Verdict::Refuted(x) | Verdict::Inconclusive(x) => match x {},
                    };
                    // Run primal replay strictly against the remaining allowance
                    // after dual replay and debit its actual usage even on refusal.
                    let primal_checked =
                        verify_primal_path(&model, &primal_witness, meter.remaining_budget());
                    meter
                        .charge(primal_checked.usage)
                        .map_err(PrepareError::Budget)?;
                    let upper = match primal_checked.verdict {
                        Verdict::Certified(b) => b,
                        Verdict::Refused(refusal) => {
                            return Err(PrepareError::Rejected(ProducerError::PrimalRejected {
                                refusal,
                                usage: sum_usage(dual_checked.usage, primal_checked.usage),
                            }));
                        }
                        Verdict::Refuted(x) | Verdict::Inconclusive(x) => match x {},
                    };
                    let paired =
                        CertifiedBracket::new_metered(lower, upper, meter.remaining_budget());
                    meter.charge(paired.usage).map_err(PrepareError::Budget)?;
                    let bracket = match paired.verdict {
                        Verdict::Certified(b) => b,
                        Verdict::Refused(error) => {
                            return Err(PrepareError::Rejected(ProducerError::Bracket {
                                error,
                                usage: sum_usage(
                                    sum_usage(dual_checked.usage, primal_checked.usage),
                                    paired.usage,
                                ),
                            }));
                        }
                        Verdict::Refuted(x) | Verdict::Inconclusive(x) => match x {},
                    };
                    Ok((Some(bracket), "forced_jump"))
                })?;
                let receipt = prep.commit();
                assert_eq!(receipt.revision, 1);
                Ok(())
            };

        // 1. Generous shared budget commits the exact bracket and debits combined usage.
        let mut owner = Owner::new(
            None::<CertifiedBracket>,
            WorkBudget::new(500_000_000, 500, 10),
        );
        replay_into_owner(&mut owner).unwrap();
        assert!(owner.state().as_ref().unwrap().is_exact());
        let full_usage = owner.meter().used();

        // 2. Budget covering either replay individually, but NOT their combined
        // usage, must refuse the second replay AND retain the first replay's spent
        // work on the owner's meter so a retry cannot reuse that allowance.
        let solo_lo =
            verify_dual_arc(&model, &dual_cert, WorkBudget::new(500_000_000, 500, 10)).usage;
        let solo_hi = verify_primal_path(
            &model,
            &primal_witness,
            WorkBudget::new(500_000_000, 500, 10),
        )
        .usage;
        let split_words = solo_lo.read_words.max(solo_hi.read_words) + 1;
        assert!(split_words < full_usage.read_words);
        let mut tight_owner = Owner::new(
            None::<CertifiedBracket>,
            WorkBudget::new(split_words, 500, 10),
        );
        let err = replay_into_owner(&mut tight_owner).unwrap_err();
        assert!(matches!(
            err,
            PrepareError::Rejected(ProducerError::PrimalRejected {
                refusal: crate::checker::PrimalRefusal::Budget(_),
                ..
            })
        ));
        assert!(tight_owner.state().is_none());
        let after_first_refusal = tight_owner.meter().used();
        assert!(
            after_first_refusal.read_words >= solo_lo.read_words,
            "owner must retain dual replay usage after primal budget refusal"
        );
        // Retry sees only the remaining allowance and cannot reuse spent words.
        let retry_err = replay_into_owner(&mut tight_owner).unwrap_err();
        assert!(matches!(
            retry_err,
            PrepareError::Rejected(ProducerError::DualRejected {
                refusal: crate::checker::DualArcRefusal::Budget(_),
                ..
            })
        ));
        assert!(tight_owner.meter().used().read_words >= after_first_refusal.read_words);

        // 3. Same guarantee through the high-level `run_forced_jump` wrapper:
        // on primal refusal, `err.replay_usage()` carries cumulative usage so
        // an Owner debits it and a retry sees the reduced allowance.
        let mut wrapper_owner = Owner::new(
            None::<CertifiedBracket>,
            WorkBudget::new(split_words, 500, 10),
        );
        let run_once =
            |o: &mut Owner<Option<CertifiedBracket>>| -> Result<(), PrepareError<ProducerError>> {
                let prep = o.prepare::<(), ProducerError>(|_, meter| {
                    match run_forced_jump(meter.remaining_budget()) {
                        Ok((bracket, u_lo, u_hi)) => {
                            meter.charge(u_lo).map_err(PrepareError::Budget)?;
                            meter.charge(u_hi).map_err(PrepareError::Budget)?;
                            Ok((Some(bracket), ()))
                        }
                        Err(err) => {
                            let _ = meter.charge(err.replay_usage());
                            Err(PrepareError::Rejected(err))
                        }
                    }
                })?;
                let _ = prep.commit();
                Ok(())
            };
        let first_err = run_once(&mut wrapper_owner).unwrap_err();
        assert!(matches!(
            first_err,
            PrepareError::Rejected(ProducerError::PrimalRejected {
                refusal: crate::checker::PrimalRefusal::Budget(_),
                ..
            })
        ));
        assert!(wrapper_owner.meter().used().read_words >= solo_lo.read_words);
        let second_err = run_once(&mut wrapper_owner).unwrap_err();
        assert!(matches!(
            second_err,
            PrepareError::Rejected(ProducerError::DualRejected {
                refusal: crate::checker::DualArcRefusal::Budget(_),
                ..
            })
        ));

        // Tight budget causes refusal rather than false certification.
        let empty = DualArcCertificate {
            cut: 1,
            pieces: vec![],
        };
        let checked = verify_dual_arc(&model, &empty, WorkBudget::ZERO);
        assert!(matches!(checked.verdict, Verdict::Refused(_)));
    }

    #[test]
    fn bracket_refuses_mismatched_models() {
        let budget = WorkBudget::new(500_000_000, 500, 10);
        let (b1, _, _) = run_forced_jump(budget).unwrap();
        let (b2, _, _) = run_anisotropic_corner(budget).unwrap();
        let err = CertifiedBracket::new(b1.lower().clone(), b2.upper().clone()).unwrap_err();
        assert_eq!(err, crate::checker::ActionError::ModelMismatch);
    }
}
