use super::super::super::reference::tests::frozen;
use super::super::super::tests::{big, complex_problem, from_big, problem, r};
use super::super::KernelBinding;
use super::*;
use crate::cartesian::ExactRational3;
use crate::cartesian::stokes3::certificate::{
    ReferenceCurve, SupplierEvidence, SupportLattice, check_reference_residual,
};
use num_bigint::BigInt;
use num_rational::BigRational;

/// Stationary enclosure of `V`, `D` and `eps` for `v = U`.
fn residual(cells: u32) -> ReferenceResidualCertificate {
    let problem = problem();
    let support = SupportLattice::new(&problem, 1).unwrap();
    let curve = ReferenceCurve::new(&problem, &support, &frozen(cells)).unwrap();
    let supplied = vec![(r(173, 200), r(3991, 1000)); cells as usize];
    check_reference_residual(&curve, &supplied, &vec![r(463, 1000); cells as usize]).unwrap()
}

fn restart() -> ContinuationRestart {
    ContinuationRestart {
        ceiling: r(253, 200),
        forcing: r(481, 500),
        ball: r(2, 1),
        step: r(1, 500),
        heat_integral: r(43, 250),
        euler_lower: super::super::pinned_euler_lower(),
    }
}

fn split(s: u32) -> NonZeroU32 {
    NonZeroU32::new(s).unwrap()
}

fn plan(s: u32, barriers: Vec<CertificateRational>) -> SynthesisPlan {
    SynthesisPlan::new(split(s), 16, 64, barriers).unwrap()
}

fn synthesise(cells: u32, plan: &SynthesisPlan) -> Result<ReferencedChain, SynthesisRefusal> {
    let factor = ConvectionFactor::unit();
    synthesise_chain(&problem(), &residual(cells), &factor, plan, restart())
}

fn up(x: &BigRational, k: u32) -> BigRational {
    let grid = BigRational::from_integer(BigInt::from(1) << k);
    (x * &grid).ceil() / grid
}

fn taylor(order: u32, x: &BigRational) -> BigRational {
    let (mut sum, mut term) = (
        BigRational::from_integer(0.into()),
        BigRational::from_integer(1.into()),
    );
    for m in 0..order {
        sum += &term;
        term = term * x / BigInt::from(m + 1);
    }
    sum + term * BigInt::from(order + 1) / BigInt::from(order)
}

/// Three cells of `1/15`, one substep each: the synthesised operands are the
/// big-rational formulas, and the polynomial rate `up(95937/8000)` lands
/// below the stationary test's `alpha = 12` radius `3566932119924883697/2^63`.
#[test]
fn the_stationary_chain_is_the_formula_chain() {
    let residual = residual(3);
    let bound = synthesise_chain(
        &problem(),
        &residual,
        &ConvectionFactor::unit(),
        &plan(1, vec![r(2, 5); 3]),
        restart(),
    )
    .unwrap();
    assert_eq!(bound.residual(), &residual);
    assert_eq!(bound.evidence(), SupplierEvidence::Conditional);
    let chain = bound.chain();
    assert_eq!(chain.reference_order(), 1);
    assert_eq!(chain.times(), &[r(0, 1), r(1, 15), r(2, 15), r(1, 5)]);
    let alpha = up(&"95937/8000".parse().unwrap(), 64);
    let h: BigRational = "1/15".parse().unwrap();
    let e = up(&taylor(16, &(&h * &alpha)), 64);
    let eps: BigRational = "463/1000".parse().unwrap();
    let mut radius = BigRational::from_integer(0.into());
    for record in chain.records() {
        let operands = record.operands();
        assert_eq!(big(&operands.rate), alpha);
        assert_eq!(big(&operands.exponential), e);
        assert_eq!(big(&operands.incoming), radius);
        radius = up(&(&e * &radius + &eps * (&e - BigInt::from(1)) / &alpha), 64);
        assert_eq!(big(&operands.outgoing), radius);
    }
    let alpha_12 = r(3566932119924883697, 1 << 63);
    assert!(chain.terminal_meets(&alpha_12).unwrap());
    assert!(!chain.terminal_meets(&r(3, 8)).unwrap());
    println!(
        "r_3 = {} at alpha = {}",
        chain.terminal_radius(),
        from_big(&alpha)
    );
}

#[test]
fn plans_refuse_illegal_schedules() {
    use CertificateRefusal as E;
    use SynthesisPlanRefusal as P;
    let new = |n, k, barriers| SynthesisPlan::new(split(1), n, k, barriers);
    assert_eq!(new(0, 64, vec![r(1, 1)]), Err(P::TaylorOrder));
    assert_eq!(new(65, 64, vec![r(1, 1)]), Err(P::TaylorOrder));
    assert_eq!(new(16, 0, vec![r(1, 1)]), Err(P::Grid));
    assert_eq!(new(16, 256, vec![r(1, 1)]), Err(P::Grid));
    assert_eq!(new(16, 64, vec![]), Err(P::EmptySchedule));
    assert_eq!(
        new(16, 64, vec![r(1, 1), r(-1, 1)]),
        Err(P::Barrier {
            substep: 1,
            refusal: E::NegativeOperand,
        })
    );
    let wide = r(-1, u128::MAX)
        .multiply(&r(1, u128::MAX))
        .unwrap()
        .multiply(&r(1, 3))
        .unwrap();
    assert_eq!(
        new(16, 64, vec![wide]),
        Err(P::Barrier {
            substep: 0,
            refusal: E::OperandWidth,
        })
    );
    let plan = new(16, SYNTHESIS_GRID_BITS, vec![r(1, 1)]).unwrap();
    assert_eq!(plan.grid_bits(), 255);
    assert_eq!(plan.barriers(), &[r(1, 1)]);
}

#[test]
fn the_checker_refusals_propagate() {
    use CertificateRefusal as E;
    use SynthesisRefusal::{Chain, ScheduleShape, Substep};
    let tenth = vec![r(2, 5); 3];
    assert_eq!(
        synthesise(3, &plan(1, tenth[..2].to_vec())).unwrap_err(),
        ScheduleShape
    );
    // `r_3 ~ 0.37 > 1/5`.
    let mut low = tenth.clone();
    low[2] = r(1, 5);
    let refusal = E::BarrierExceeded;
    assert_eq!(
        synthesise(3, &plan(1, low)).unwrap_err(),
        Substep {
            substep: 2,
            refusal
        }
    );
    // One substep of `1/5`: `h alpha ~ 2.4`.
    let refusal = E::ExponentOutOfRange;
    assert_eq!(
        synthesise(1, &plan(1, vec![r(2, 5)])).unwrap_err(),
        Substep {
            substep: 0,
            refusal
        }
    );
    // `V + b > K0`.
    assert_eq!(
        synthesise(3, &plan(1, vec![r(1, 2); 3])).unwrap_err(),
        Chain(E::CeilingExceeded { substep: 0 })
    );
    // Two substeps per cell close too.
    let halves = synthesise(3, &plan(2, vec![r(2, 5); 6])).unwrap();
    assert_eq!(halves.chain().records().len(), 6);
}

#[test]
fn the_problem_identity_is_checked_before_substep_arithmetic() {
    let original = problem();
    // With this viscosity and the supplied reference, the first h alpha
    // would exceed 2.93 and the substep checker would refuse the exponent.
    let low_viscosity = TerminalProblem3::new(
        original.lengths(),
        ExactRational3::new(1, 100).unwrap(),
        original.time(),
        *original.modes(),
        *original.axis_pressure(),
        original.gauge(),
        original.forcing(),
        original.field_class(),
    )
    .unwrap();
    let residual = residual(3);
    let factor = ConvectionFactor::unit();
    let barriers = vec![r(2, 5); 3];
    let matching = plan(1, barriers.clone());
    for other in [low_viscosity.clone(), complex_problem()] {
        assert_eq!(
            synthesise_chain(&other, &residual, &factor, &matching, restart()).unwrap_err(),
            SynthesisRefusal::Chain(CertificateRefusal::ReferenceMismatch)
        );
    }
    assert_eq!(
        synthesise_chain(
            &low_viscosity,
            &residual,
            &factor,
            &plan(2, barriers),
            restart(),
        )
        .unwrap_err(),
        SynthesisRefusal::ScheduleShape
    );
}

#[test]
fn the_chain_prerequisites_are_checked_before_substep_arithmetic() {
    use CertificateRefusal as E;
    let problem = problem();
    let residual = residual(1);
    let plan = plan(1, vec![r(2, 5)]);
    let unit = ConvectionFactor::unit();
    // The one-cell schedule would otherwise refuse h alpha > 1.
    let wrong_support = ConvectionFactor {
        binding: Some(KernelBinding {
            support: SupportLattice::new(&problem, 2).unwrap().id().clone(),
            analytic_radius: residual.reference().analytic_radius().clone(),
            field_class: problem.field_class(),
            evidence: SupplierEvidence::Conditional,
        }),
        ..unit.clone()
    };
    let low_forcing = ContinuationRestart {
        forcing: r(0, 1),
        ..restart()
    };
    let zero_ball = ContinuationRestart {
        ball: r(0, 1),
        ..low_forcing.clone()
    };
    for (factor, restart, expected) in [
        (&wrong_support, zero_ball.clone(), E::SupportMismatch),
        (&unit, zero_ball, E::NonPositiveRestart),
        (&unit, low_forcing, E::ForcingExceeded),
    ] {
        assert_eq!(
            synthesise_chain(&problem, &residual, factor, &plan, restart).unwrap_err(),
            SynthesisRefusal::Chain(expected)
        );
    }
}

#[test]
fn a_later_ceiling_violation_is_reported_before_the_first_exponent() {
    use CertificateRefusal as E;
    // At h = 1/10, the first barrier meets V + b = K0 and gives h alpha > 1.
    // The second barrier exceeds K0 and must be found before drafting either step.
    assert_eq!(
        synthesise(1, &plan(2, vec![r(2, 5), r(1, 2)])).unwrap_err(),
        SynthesisRefusal::Chain(E::CeilingExceeded { substep: 1 })
    );
}

#[test]
fn partition_storage_respects_the_checked_limit() {
    let mut items = Vec::new();
    for item in [0, 1, 2] {
        push_bounded(&mut items, item, 3).unwrap();
    }
    assert_eq!(
        push_bounded(&mut items, 3, 3),
        Err(SynthesisRefusal::Allocation)
    );
    assert_eq!(items, [0, 1, 2]);
}

#[test]
fn refused_exponents_skip_taylor_evaluation() {
    let plan = SynthesisPlan::new(split(1), 3, 250, vec![r(2, 1)]).unwrap();
    // The larger barrier still satisfies the restart ceiling.
    let wide_restart = ContinuationRestart {
        ceiling: r(3, 1),
        ball: r(6, 1),
        step: r(1, 10_000),
        heat_integral: r(1, 20),
        ..restart()
    };
    assert_eq!(
        synthesise_chain(
            &problem(),
            &residual(1),
            &ConvectionFactor::unit(),
            &plan,
            wide_restart,
        )
        .unwrap_err(),
        SynthesisRefusal::Substep {
            substep: 0,
            refusal: CertificateRefusal::ExponentOutOfRange,
        }
    );
    let plan = SynthesisPlan::new(split(1), 64, 250, vec![r(2, 5); 3]).unwrap();
    assert_eq!(
        synthesise(3, &plan).unwrap_err(),
        SynthesisRefusal::Substep {
            substep: 0,
            refusal: CertificateRefusal::TaylorWidth,
        }
    );
}

/// `taylor_ceiling` is the least grid point `taylor_within` admits.
#[test]
fn the_taylor_ceiling_is_the_least_admitted_grid_point() {
    for (x, n, k) in [
        ((4, 5), 16, 64),
        ((1, 800), 23, 200),
        ((1, 1), 1, 8),
        ((0, 1), 3, 4),
    ] {
        let x = r(x.0, x.1);
        let e = x.taylor_ceiling(n, k).unwrap();
        assert_eq!(big(&e), up(&taylor(n, &big(&x)), k));
        assert!(x.taylor_within(n, &e).unwrap());
        let unit = from_big(&(BigRational::from_integer(1.into()) / (BigInt::from(1) << k)));
        assert!(!x.taylor_within(n, &e.subtract(&unit).unwrap()).unwrap());
    }
    assert_eq!(
        r(-1, 2).taylor_ceiling(3, 4),
        Err(CertificateRefusal::NegativeOperand)
    );
    assert_eq!(
        r(1, 2).taylor_ceiling(0, 4),
        Err(CertificateRefusal::TaylorOrder)
    );
}
