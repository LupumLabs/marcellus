use super::super::tests::{big, complex_problem, from_big, other_problem, problem, r, surface};
use super::*;
use crate::cartesian::Axis3;
use crate::cartesian::stokes3::certificate::OPERAND_BITS;
use crate::cartesian::stokes3::certificate::{
    BridgeMultipliers, ObservationBridge, SupplierEvidence, SupportLattice, check_angular_pressure,
};
use crate::cartesian::stokes3::certificate::{TractionTolerance, TruthEnclosure};
use num_bigint::BigInt;
use num_rational::BigRational;
use proptest::prelude::*;

fn nu() -> CertificateRational {
    r(1, 20)
}

fn taylor_reference(order: u32, x: &BigRational) -> BigRational {
    let mut sum = BigRational::from_integer(0.into());
    let mut term = BigRational::from_integer(1.into());
    for m in 0..order {
        sum += &term;
        term = term * x / BigInt::from(m + 1);
    }
    // `term` is now `x^n/n!`.
    sum + term * BigInt::from(order + 1) / BigInt::from(order)
}

/// `h = 1/10`, `V = D = b = 1/10`, so `alpha = 1/10 + (1/5)^2/(1/5) = 3/10`.
fn operands(incoming: CertificateRational, outgoing: CertificateRational) -> ContinuationSubstep {
    ContinuationSubstep {
        width: r(1, 10),
        velocity: r(1, 10),
        derivative: r(1, 10),
        residual: r(1, 1000),
        incoming,
        barrier: r(1, 10),
        outgoing,
        rate: r(3, 10),
        exponential: r(10305, 10000),
        taylor_order: 8,
        convection: ConvectionFactor::unit(),
    }
}

fn first() -> ContinuationSubstep {
    operands(r(0, 1), r(1, 5000))
}

fn second() -> ContinuationSubstep {
    operands(r(1, 5000), r(1, 2000))
}

fn restart() -> ContinuationRestart {
    ContinuationRestart {
        ceiling: r(1, 1),
        forcing: r(453, 250),
        ball: r(2, 1),
        step: r(1, 500),
        heat_integral: r(1, 5),
        euler_lower: r(2, 1),
    }
}

fn chain_with(
    times: Vec<CertificateRational>,
    records: Vec<ContinuationRecord>,
    restart: ContinuationRestart,
) -> Result<ContinuationChain, CertificateRefusal> {
    ContinuationChain::new(&problem(), r(1, 50), 4, times, records, restart)
}

fn records() -> Vec<ContinuationRecord> {
    vec![
        check_continuation_substep(&nu(), &first()).unwrap(),
        check_continuation_substep(&nu(), &second()).unwrap(),
    ]
}

fn times() -> Vec<CertificateRational> {
    vec![r(0, 1), r(1, 10), r(1, 5)]
}

fn refusal(edit: impl FnOnce(&mut ContinuationSubstep)) -> CertificateRefusal {
    let mut operands = first();
    edit(&mut operands);
    check_continuation_substep(&nu(), &operands).unwrap_err()
}

#[test]
fn substep_retains_its_excursion() {
    let record = check_continuation_substep(&nu(), &first()).unwrap();
    // alpha E r0 + eps (E - 1) with r0 = 0.
    assert_eq!(record.scaled_excursion(), &r(305, 10_000_000));
    assert_eq!(record.excursion_scale(), &r(3, 10));
    assert_eq!(record.growth_integral(), &r(305, 10_000));
    assert_eq!(record.taylor_order(), 8);
    assert_eq!(record.operands(), &first());
    assert_eq!(record.viscosity(), &nu());
}

#[test]
fn each_inequality_refuses() {
    use CertificateRefusal::*;
    assert_eq!(
        check_continuation_substep(&r(0, 1), &first()).unwrap_err(),
        NonPositiveViscosity
    );
    assert_eq!(refusal(|o| o.width = r(0, 1)), NonPositiveWidth);
    assert_eq!(refusal(|o| o.width = r(-1, 10)), NonPositiveWidth);
    assert_eq!(refusal(|o| o.residual = r(-1, 10)), NegativeOperand);
    assert_eq!(refusal(|o| o.incoming = r(-1, 10)), NegativeOperand);
    assert_eq!(refusal(|o| o.taylor_order = 0), TaylorOrder);
    assert_eq!(refusal(|o| o.taylor_order = 65), TaylorOrder);
    assert_eq!(TaylorOrder.to_string(), "Taylor order is outside 1..=64");
    assert_eq!(
        TaylorWidth.to_string(),
        "Taylor order times the bit size of h alpha exceeds 9216"
    );
    // One part in 10^9 below the polynomial rate.
    assert_eq!(
        refusal(|o| o.rate = r(2_999_999_999, 10_000_000_000)),
        RateBelowPolynomial
    );
    assert_eq!(refusal(|o| o.width = r(4, 1)), ExponentOutOfRange);
    assert_eq!(refusal(|o| o.taylor_order = 2), ExponentialBelowTaylor);
    assert_eq!(
        refusal(|o| o.exponential = r(10304, 10000)),
        ExponentialBelowTaylor
    );
    assert_eq!(refusal(|o| o.outgoing = r(1, 10_000)), HandoffExceeded);
    assert_eq!(
        refusal(|o| {
            o.incoming = r(1, 10);
            o.outgoing = r(1, 5);
        }),
        BarrierExceeded
    );
    let wide = from_big(&BigRational::new(BigInt::from(1), BigInt::from(2).pow(256)));
    assert_eq!(refusal(|o| o.residual = wide), OperandWidth);
}

#[test]
fn equality_is_admitted() {
    // The exact polynomial rate, and `r_next` equal to the excursion.
    let mut tight = first();
    tight.outgoing = r(305, 3_000_000);
    let record = check_continuation_substep(&nu(), &tight).unwrap();
    assert_eq!(record.operands().rate, r(3, 10));
}

#[test]
fn zero_rate_uses_the_linear_excursion() {
    // The rate check forces V = b = D = 0 when alpha = 0, so r0 = eps = 0.
    let zero = || r(0, 1);
    let flat = ContinuationSubstep {
        width: r(1, 10),
        velocity: zero(),
        derivative: zero(),
        residual: zero(),
        incoming: zero(),
        barrier: zero(),
        outgoing: r(1, 100),
        rate: zero(),
        exponential: r(1, 1),
        taylor_order: 1,
        convection: ConvectionFactor::unit(),
    };
    let record = check_continuation_substep(&nu(), &flat).unwrap();
    assert_eq!(record.scaled_excursion(), &zero());
    assert_eq!(record.excursion_scale(), &r(1, 1));
    assert_eq!(record.growth_integral(), &r(1, 10));
    let forced = ContinuationSubstep {
        residual: r(1, 100),
        ..flat.clone()
    };
    assert_eq!(
        check_continuation_substep(&nu(), &forced).unwrap_err(),
        CertificateRefusal::BarrierExceeded
    );
    let reached = ContinuationSubstep {
        barrier: r(1, 100),
        ..flat.clone()
    };
    assert_eq!(
        check_continuation_substep(&nu(), &reached).unwrap_err(),
        CertificateRefusal::RateBelowPolynomial
    );
    let below = ContinuationSubstep {
        exponential: r(999, 1000),
        ..flat
    };
    assert_eq!(
        check_continuation_substep(&nu(), &below).unwrap_err(),
        CertificateRefusal::ExponentialBelowTaylor
    );
}

#[test]
fn exponent_above_one_is_refused() {
    // alpha = 3/10, so h alpha = 10002/10000 for h = 3334/1000.
    let mut operands = first();
    operands.width = r(3334, 1000);
    operands.exponential = r(3, 1);
    assert_eq!(
        check_continuation_substep(&nu(), &operands).unwrap_err(),
        CertificateRefusal::ExponentOutOfRange
    );
    // h alpha = 1 exactly, T_8(1) < 3, and 3 Z = 2/1000 <= 3/10 r_next.
    operands.width = r(10, 3);
    operands.outgoing = r(1, 100);
    check_continuation_substep(&nu(), &operands).unwrap();
}

/// Admitted operands cannot reach `Capacity`: the width budget refuses
/// first. The arithmetic itself still refuses an exponent past the budget.
#[test]
fn capacity_is_defended() {
    let two = BigInt::from(2);
    let wide = |bits: u32| {
        from_big(&BigRational::new(
            two.pow(bits - 1) + BigInt::from(1),
            two.pow(bits) - BigInt::from(1),
        ))
    };
    // h alpha with 512-bit parts at order 64 is refused, at order 18 checked.
    let mut operands = first();
    operands.width = wide(256);
    operands.rate = wide(256);
    operands.velocity = r(0, 1);
    operands.derivative = r(0, 1);
    operands.outgoing = r(1, 10);
    operands.taylor_order = 64;
    operands.exponential = r(2, 1);
    assert_eq!(
        check_continuation_substep(&nu(), &operands).unwrap_err(),
        CertificateRefusal::TaylorWidth
    );
    operands.taylor_order = 18;
    check_continuation_substep(&nu(), &operands).unwrap();
    // Past the budget, the arithmetic refuses rather than wrapping.
    assert_eq!(
        wide(5000).taylor_within(3, &r(2, 1)),
        Err(CertificateRefusal::Capacity)
    );
    assert!(wide(1000).taylor_within(9, &r(2, 1)).unwrap());
}

/// Order 64 at exactly `64 * 144 = 9216` bits, with `E = T_64(x)` rounded up
/// to `2^-250`, is accepted; one grid unit lower is not.
#[test]
fn order_64_at_the_full_width_budget_is_accepted() {
    let two = BigInt::from(2);
    // gcd(2^143 + 1, 2^144 - 5) divides 7 and 7 does not divide 2^143 + 1.
    let x = BigRational::new(two.pow(143) + 1, two.pow(144) - 5);
    let grid = BigRational::from_integer(two.pow(250));
    let upper = (taylor_reference(64, &x) * &grid).ceil() / &grid;
    let zero = || r(0, 1);
    let mut operands = ContinuationSubstep {
        width: from_big(&x),
        velocity: zero(),
        derivative: zero(),
        residual: zero(),
        incoming: zero(),
        barrier: zero(),
        outgoing: zero(),
        rate: r(1, 1),
        exponential: from_big(&upper),
        taylor_order: 64,
        convection: ConvectionFactor::unit(),
    };
    assert!(operands.width.fits(144) && !operands.width.fits(143));
    check_continuation_substep(&nu(), &operands).unwrap();
    operands.exponential = from_big(&(upper - grid.recip()));
    assert_eq!(
        check_continuation_substep(&nu(), &operands).unwrap_err(),
        CertificateRefusal::ExponentialBelowTaylor
    );
}

#[test]
fn taylor_within_refuses_negative_operands() {
    use CertificateRefusal::*;
    assert_eq!(r(-1, 2).taylor_within(4, &r(2, 1)), Err(NegativeOperand));
    assert_eq!(r(1, 2).taylor_within(4, &r(-2, 1)), Err(NegativeOperand));
    assert_eq!(r(1, 2).taylor_within(0, &r(2, 1)), Err(TaylorOrder));
    assert_eq!(NegativeOperand.to_string(), "operand is negative");
}

#[test]
fn taylor_upper_bounds_the_float_exponential() {
    // Diagnostic: f64 exp is accurate to about one ulp.
    for x in [0.0, 1.0 / 1024.0, 1.0 / 64.0, 0.125, 0.5, 1.0] {
        let exponent = CertificateRational::from_binary64(f64::to_bits(x)).unwrap();
        let above = CertificateRational::from_binary64((x.exp() * (1.0 + 1e-12)).to_bits());
        let below = CertificateRational::from_binary64((x.exp() * (1.0 - 1e-12)).to_bits());
        let (above, below) = (above.unwrap(), below.unwrap());
        for order in [1, 2, 4, 8, 16] {
            assert!(
                !exponent.taylor_within(order, &below).unwrap(),
                "{x} {order}"
            );
        }
        assert!(exponent.taylor_within(16, &above).unwrap(), "{x}");
        let upper = taylor_reference(16, &BigRational::from_float(x).unwrap());
        println!("x = {x}: T_16 = {upper}, exp = {:e}", x.exp());
    }
}

/// `(C (V + b))^2 <= 4 nu (alpha - C D)` with `C = 1`, decided in big
/// rationals as the pre-convection rate check.
fn unit_rate_holds(operands: &ContinuationSubstep) -> bool {
    let (v, b, d) = (
        big(&operands.velocity),
        big(&operands.barrier),
        big(&operands.derivative),
    );
    let reach = &v + &b;
    reach.clone() * reach <= big(&nu()) * BigInt::from(4) * (big(&operands.rate) - d)
}

#[test]
fn unit_convection_is_the_unweighted_rate() {
    let unit = ConvectionFactor::unit();
    assert_eq!(unit.value(), &r(1, 1));
    assert_eq!(first().convection, unit);
    // The boundary of the unit rate is the old boundary `alpha = 3/10`.
    for (rate, holds) in [(r(3, 10), true), (r(2_999_999_999, 10_000_000_000), false)] {
        let operands = ContinuationSubstep { rate, ..first() };
        assert_eq!(unit_rate_holds(&operands), holds);
        let refused = check_continuation_substep(&nu(), &operands).err();
        assert_eq!(
            refused == Some(CertificateRefusal::RateBelowPolynomial),
            !holds
        );
    }
}

proptest! {
    #[test]
    fn unit_convection_agrees_with_the_unweighted_rate(
        v in 0_i128..=64,
        b in 0_i128..=64,
        d in 0_i128..=64,
        alpha in 0_i128..=4096,
    ) {
        let operands = ContinuationSubstep {
            velocity: r(v, 64),
            barrier: r(b, 64),
            derivative: r(d, 64),
            rate: r(alpha, 64),
            ..first()
        };
        let refused = check_continuation_substep(&nu(), &operands).err();
        prop_assert_eq!(
            refused == Some(CertificateRefusal::RateBelowPolynomial),
            !unit_rate_holds(&operands)
        );
    }

    #[test]
    fn taylor_upper_agrees_with_big_rationals(
        num in 0_u64..=1 << 20,
        den in 1_u64..=1 << 20,
        order in 1_u32..=40,
    ) {
        prop_assume!(num <= den);
        let x = r(i128::from(num), u128::from(den));
        let exact = taylor_reference(order, &big(&x));
        let upper = from_big(&exact);
        let slack = from_big(&BigRational::new(BigInt::from(1), BigInt::from(10).pow(60)));
        prop_assert!(x.taylor_within(order, &upper).unwrap());
        prop_assert!(!x.taylor_within(order, &upper.subtract(&slack).unwrap()).unwrap());
    }
}

#[test]
fn chain_binds_partition_handoffs_and_restart() {
    use CertificateRefusal::*;
    let chain = chain_with(times(), records(), restart()).unwrap();
    assert_eq!(chain.terminal_radius(), &r(1, 2000));
    assert!(chain.terminal_meets(&r(1, 2000)).unwrap());
    assert!(!chain.terminal_meets(&r(1, 2001)).unwrap());
    assert_eq!(chain.problem(), problem().id());
    assert_eq!(chain.records().len(), 2);

    assert_eq!(
        chain_with(times(), vec![], restart()).unwrap_err(),
        PartitionLength
    );
    assert_eq!(
        chain_with(times()[..2].to_vec(), records(), restart()).unwrap_err(),
        PartitionLength
    );
    let shifted = vec![r(1, 100), r(11, 100), r(21, 100)];
    assert_eq!(
        chain_with(shifted, records(), restart()).unwrap_err(),
        PartitionStart
    );
    let gap = vec![r(0, 1), r(11, 100), r(1, 5)];
    assert_eq!(
        chain_with(gap, records(), restart()).unwrap_err(),
        PartitionGap { substep: 0 }
    );
    let overlap = vec![r(0, 1), r(1, 10), r(19, 100)];
    assert_eq!(
        chain_with(overlap, records(), restart()).unwrap_err(),
        PartitionOverlap { substep: 1 }
    );
    let mut short = records();
    short.pop();
    assert_eq!(
        chain_with(times()[..2].to_vec(), short, restart()).unwrap_err(),
        PartitionEnd
    );

    let mut foreign = records();
    foreign[1] = check_continuation_substep(&r(1, 19), &second()).unwrap();
    assert_eq!(
        chain_with(times(), foreign, restart()).unwrap_err(),
        ViscosityMismatch
    );
    let mut dropped = records();
    dropped[1] = check_continuation_substep(&nu(), &operands(r(1, 6000), r(1, 2000))).unwrap();
    assert_eq!(
        chain_with(times(), dropped, restart()).unwrap_err(),
        HandoffMismatch { substep: 0 }
    );

    let ceiling = ContinuationRestart {
        ceiling: r(1, 6),
        ..restart()
    };
    assert_eq!(
        chain_with(times(), records(), ceiling).unwrap_err(),
        CeilingExceeded { substep: 0 }
    );
    let ball = ContinuationRestart {
        ball: r(0, 1),
        ..restart()
    };
    assert_eq!(
        chain_with(times(), records(), ball).unwrap_err(),
        NonPositiveRestart
    );
    let forcing = ContinuationRestart {
        forcing: r(-1, 1),
        ..restart()
    };
    assert_eq!(
        chain_with(times(), records(), forcing).unwrap_err(),
        NegativeOperand
    );
    let image = ContinuationRestart {
        ceiling: r(6, 5),
        ..restart()
    };
    assert_eq!(
        chain_with(times(), records(), image).unwrap_err(),
        SelfMapExceeded
    );
    // M = 5/2, J = 1/5: self-map 1 + 453/125000 + 5/4 <= 5/2 but 2 M J = 1.
    let lipschitz = ContinuationRestart {
        ball: r(5, 2),
        ..restart()
    };
    assert_eq!(
        chain_with(times(), records(), lipschitz).unwrap_err(),
        ContractionFailed
    );
    // J^2 nu = 1/500 = delta exactly; one more part in 10^6 of delta fails.
    let heat = ContinuationRestart {
        step: r(1_000_001, 500_000_000),
        ..restart()
    };
    assert_eq!(
        chain_with(times(), records(), heat).unwrap_err(),
        HeatIntegral
    );
    // `e_lo` must lie in `(0, 27182818283/10^10]`.
    for euler_lower in [r(0, 1), r(-1, 1), r(27_182_818_284, 10_000_000_000)] {
        let refused = ContinuationRestart {
            euler_lower,
            ..restart()
        };
        assert_eq!(
            chain_with(times(), records(), refused).unwrap_err(),
            EulerBound
        );
    }
    // J = 7/40: J^2 nu = 49/32000 against 2 delta = 128/32000, so the least
    // admitted e_lo is 128/49.
    let seven = |euler_lower| ContinuationRestart {
        heat_integral: r(7, 40),
        euler_lower,
        ..restart()
    };
    assert_eq!(
        chain_with(times(), records(), seven(r(5, 2))).unwrap_err(),
        HeatIntegral
    );
    assert_eq!(
        chain_with(times(), records(), seven(r(12_799, 4900))).unwrap_err(),
        HeatIntegral
    );
    for euler_lower in [r(128, 49), pinned_euler_lower()] {
        chain_with(times(), records(), seven(euler_lower)).unwrap();
    }
    for rho in [r(0, 1), r(-1, 50)] {
        assert_eq!(
            ContinuationChain::new(&problem(), rho, 4, times(), records(), restart()).unwrap_err(),
            NonPositiveAnalyticRadius
        );
    }
    assert_eq!(
        ContinuationChain::new(&problem(), r(1, 50), 0, times(), records(), restart()).unwrap_err(),
        ReferenceOrder
    );
    let chain = ContinuationChain::new(&problem(), r(1, 50), 4, times(), records(), restart());
    let chain = chain.unwrap();
    assert_eq!(chain.reference_order(), 4);
    assert_eq!(chain.evidence(), SupplierEvidence::Conditional);
}

fn chain_at(rho: CertificateRational, last: ContinuationSubstep) -> ContinuationChain {
    let records = vec![
        check_continuation_substep(&nu(), &first()).unwrap(),
        check_continuation_substep(&nu(), &last).unwrap(),
    ];
    ContinuationChain::new(&problem(), rho, 4, times(), records, restart()).unwrap()
}

#[test]
fn bridge_checks_its_constant_and_computes_the_ball() {
    use CertificateRefusal::*;
    let p = problem();
    let s = surface(&p, Axis3::X);
    let e = ObservationBridge::pinned_euler_lower();
    let at = |rho: CertificateRational, c: CertificateRational, e: CertificateRational| {
        let chain = chain_at(rho, second());
        ObservationBridge::new(&p, &s, &chain, BridgeMultipliers::generic(), r(1, 2), c, e)
    };
    let bridge = |c, e| at(r(1, 50), c, e);
    // nu/(e_lo rho) = 0.919698602928...
    let ok = bridge(r(91_969_861, 100_000_000), e.clone()).unwrap();
    assert_eq!(ok.analytic_radius(), &r(1, 50));
    assert_eq!(ok.viscous_constant(), &r(91_969_861, 100_000_000));
    // B = 24/25 (c + 1 + 1/2000) / 2000.
    let reach = r(91_969_861, 100_000_000).add(&r(2001, 2000)).unwrap();
    let expected = r(24, 25)
        .multiply(&reach)
        .unwrap()
        .multiply(&r(1, 2000))
        .unwrap();
    assert_eq!(ok.radius(), &expected);
    assert_eq!(ok.admitted_radius(), &expected);
    assert_eq!(ok.evidence(), SupplierEvidence::Conditional);
    assert!(ok.meets(&TractionTolerance::new(r(1, 500)).unwrap()));
    assert!(!ok.meets(&TractionTolerance::new(r(1, 2000)).unwrap()));
    assert_eq!(
        bridge(r(91_969_860, 100_000_000), e.clone()).unwrap_err(),
        ObservationConstant
    );
    for euler_lower in [r(27_182_818_284, 10_000_000_000), r(0, 1), r(-1, 1)] {
        assert_eq!(bridge(r(1, 1), euler_lower).unwrap_err(), EulerBound);
    }
    assert_eq!(bridge(r(-1, 1), e.clone()).unwrap_err(), NegativeOperand);
    // A weaker Euler bound needs a larger constant: 1/(2 rho) * nu = 5/4.
    assert_eq!(
        bridge(r(124, 100), r(2, 1)).unwrap_err(),
        ObservationConstant
    );
    bridge(r(125, 100), r(2, 1)).unwrap();
    assert!(
        ObservationConstant
            .to_string()
            .contains("Euler lower bound")
    );

    // rho is the chain's: doubling it halves the admissible c_nu.
    let c = r(46, 100);
    assert_eq!(
        bridge(c.clone(), e.clone()).unwrap_err(),
        ObservationConstant
    );
    let wider = at(r(1, 25), c, e.clone()).unwrap();
    let narrow = bridge(r(92, 100), e).unwrap();
    assert_eq!(wider.analytic_radius(), &r(1, 25));
    assert_ne!(wider, narrow);
}

/// A terminal radius with a `2^200` denominator gives a ball too wide for
/// `TruthEnclosure::new`; `from_bridge` rounds it up to an admitted dyadic.
#[test]
fn bridge_ball_is_always_consumable() {
    let p = problem();
    let s = surface(&p, Axis3::X);
    let two = BigInt::from(2);
    let last = ContinuationSubstep {
        outgoing: from_big(&BigRational::new(two.pow(189) + 1, two.pow(200))),
        ..second()
    };
    let chain = chain_at(r(1, 50), last);
    let c = r(91_969_861, 100_000_000);
    let e = ObservationBridge::pinned_euler_lower();
    let bridge =
        ObservationBridge::new(&p, &s, &chain, BridgeMultipliers::generic(), r(1, 2), c, e)
            .unwrap();
    let (exact, admitted) = (big(bridge.radius()), big(bridge.admitted_radius()));
    assert!(!bridge.radius().fits(OPERAND_BITS));
    assert!(bridge.admitted_radius().fits(OPERAND_BITS));
    assert!(
        admitted.denom().bits() <= 256
            && *admitted.denom() == two.pow(admitted.denom().bits() as u32 - 1)
    );
    // Outward and one grid unit tight.
    let unit = BigRational::new(BigInt::from(1), admitted.denom().clone());
    assert!(exact < admitted && admitted < exact + &unit);
    let bounds = || [[r(0, 1), r(1, 1)], [r(0, 1), r(0, 1)], [r(-1, 1), r(0, 1)]];
    assert_eq!(
        TruthEnclosure::new(
            &p,
            &s,
            bounds(),
            bridge.radius().clone(),
            SupplierEvidence::Conditional
        )
        .unwrap_err(),
        CertificateRefusal::OperandWidth
    );
    let enclosure = TruthEnclosure::from_bridge(&bridge, bounds()).unwrap();
    assert_eq!(enclosure.radius(), bridge.admitted_radius());
    assert_eq!(enclosure.evidence(), SupplierEvidence::Conditional);
    assert_eq!(enclosure.surface(), &s);
    let reversed = [[r(1, 1), r(0, 1)], [r(0, 1), r(0, 1)], [r(0, 1), r(0, 1)]];
    assert_eq!(
        TruthEnclosure::from_bridge(&bridge, reversed).unwrap_err(),
        CertificateRefusal::ReversedInterval {
            component: Axis3::X
        }
    );
}

/// `B = area (c + P V + gamma_q r_m) r_m` with the angular and gap rows of a
/// small certificate, bound to its `rho`.
#[test]
fn bridge_applies_bound_multipliers() {
    let p = problem();
    let s = surface(&p, Axis3::X);
    let lattice = SupportLattice::new(&p, 4).unwrap();
    let certificate =
        check_angular_pressure(&p, &lattice, r(1, 5), [1, 1, 3], 8, r(333, 106)).unwrap();
    let beta = certificate.lattice_gap().gap_factor().clone();
    let e = ObservationBridge::pinned_euler_lower();
    let at = |rho, m| {
        ObservationBridge::new(
            &p,
            &s,
            &chain_at(rho, second()),
            m,
            r(1, 2),
            r(1, 1),
            e.clone(),
        )
    };
    let generic = BridgeMultipliers::generic();
    assert_eq!(
        (generic.pressure(), generic.quadratic()),
        (&r(2, 1), &r(1, 1))
    );
    assert!(generic.support().is_none() && generic.analytic_radius().is_none());
    let square = beta.square().unwrap();
    let rows = [
        (
            BridgeMultipliers::from_angular(&certificate).unwrap(),
            r(8, 5),
            square.clone(),
        ),
        (
            BridgeMultipliers::gap(certificate.lattice_gap()).unwrap(),
            beta.add(&beta).unwrap(),
            square.clone(),
        ),
        (
            BridgeMultipliers::real_gap(certificate.lattice_gap(), &p).unwrap(),
            beta.clone(),
            square.multiply(&r(1, 2)).unwrap(),
        ),
    ];
    for (multipliers, pressure, quadratic) in rows {
        assert_eq!(multipliers.pressure(), &pressure);
        assert_eq!(multipliers.quadratic(), &quadratic);
        assert_eq!(multipliers.support(), Some(lattice.id()));
        assert_eq!(multipliers.evidence(), SupplierEvidence::Conditional);
        let bridge = at(r(1, 5), multipliers.clone()).unwrap();
        let rm = bridge.terminal_radius();
        let reach = r(1, 1)
            .add(&pressure.multiply(&r(1, 2)).unwrap())
            .unwrap()
            .add(&quadratic.multiply(rm).unwrap())
            .unwrap();
        let expected = r(24, 25).multiply(&reach).unwrap().multiply(rm).unwrap();
        assert_eq!(bridge.radius(), &expected);
        assert_eq!(bridge.evidence(), SupplierEvidence::Conditional);
        assert_eq!(bridge.multipliers(), &multipliers);
        assert_eq!(
            at(r(1, 50), multipliers).unwrap_err(),
            CertificateRefusal::AnalyticRadiusMismatch
        );
    }
}

/// The real rows need `FieldClass::Real` and bind the problem that declares it.
#[test]
fn real_multipliers_bind_the_field_class() {
    use CertificateRefusal::*;
    let p = problem();
    let s = surface(&p, Axis3::X);
    let lattice = SupportLattice::new(&p, 4).unwrap();
    let gap = check_angular_pressure(&p, &lattice, r(1, 5), [1, 1, 3], 8, r(333, 106)).unwrap();
    let gap = gap.lattice_gap();
    let unweighted = BridgeMultipliers::real_unweighted(&p).unwrap();
    assert_eq!(
        (unweighted.pressure(), unweighted.quadratic()),
        (&r(1, 1), &r(1, 2))
    );
    assert!(unweighted.support().is_none() && unweighted.analytic_radius().is_none());
    assert_eq!(unweighted.real_premise(), Some(p.id()));
    assert_eq!(unweighted.evidence(), SupplierEvidence::Conditional);
    let real_gap = BridgeMultipliers::real_gap(gap, &p).unwrap();
    assert_eq!(real_gap.real_premise(), Some(p.id()));
    assert_eq!(real_gap.analytic_radius(), Some(&r(1, 5)));
    for m in [
        BridgeMultipliers::generic(),
        BridgeMultipliers::gap(gap).unwrap(),
    ] {
        assert!(m.real_premise().is_none());
    }

    let complex = complex_problem();
    assert_eq!(
        BridgeMultipliers::real_unweighted(&complex).unwrap_err(),
        FieldClassMismatch
    );
    assert_eq!(
        BridgeMultipliers::real_gap(gap, &complex).unwrap_err(),
        FieldClassMismatch
    );
    // A gap of another problem, or real multipliers of another problem.
    let other = other_problem();
    assert_eq!(
        BridgeMultipliers::real_gap(gap, &other).unwrap_err(),
        SupportMismatch
    );
    let e = ObservationBridge::pinned_euler_lower();
    let chain = chain_at(r(1, 50), second());
    let foreign = BridgeMultipliers::real_unweighted(&other).unwrap();
    assert_eq!(
        ObservationBridge::new(&p, &s, &chain, foreign, r(1, 2), r(1, 1), e.clone()).unwrap_err(),
        ProblemMismatch
    );
    let bridge = ObservationBridge::new(&p, &s, &chain, unweighted, r(1, 2), r(1, 1), e);
    let bridge = bridge.unwrap();
    // B = 24/25 (1 + 1/2 + r_m/2) r_m.
    let rm = bridge.terminal_radius().clone();
    let reach = r(3, 2).add(&rm.multiply(&r(1, 2)).unwrap()).unwrap();
    let expected = r(24, 25).multiply(&reach).unwrap().multiply(&rm).unwrap();
    assert_eq!(bridge.radius(), &expected);
    assert_eq!(
        FieldClassMismatch.to_string(),
        "multiplier needs the real field class"
    );
}

fn kernel(
    problem: &TerminalProblem3,
    order: u32,
    rho: CertificateRational,
    target: CertificateRational,
) -> ConvectionFactor {
    use crate::cartesian::stokes3::certificate::{
        ConvectionKernelOperands, check_convection_kernel,
    };
    let lattice = SupportLattice::new(problem, order).unwrap();
    let operands = ConvectionKernelOperands {
        window: [1, 2, 4],
        taylor_order: 12,
        pi_lower: r(333, 106),
        pi_upper: r(355, 113),
        tail_intervals: 128,
        radius_lower: rho.multiply(&r(1999, 2000)).unwrap(),
    };
    let certificate = check_convection_kernel(problem, &lattice, rho, target, operands).unwrap();
    ConvectionFactor::from_certificate(&certificate)
}

fn bound_chain(
    problem: &TerminalProblem3,
    factor: &ConvectionFactor,
) -> Result<ContinuationChain, CertificateRefusal> {
    let records = [first(), second()]
        .into_iter()
        .map(|o| {
            let operands = ContinuationSubstep {
                convection: factor.clone(),
                ..o
            };
            check_continuation_substep(&nu(), &operands).unwrap()
        })
        .collect();
    ContinuationChain::new(problem, r(1, 50), 4, times(), records, restart())
}

/// A certified factor carries its binding; the chain refuses another
/// support, `rho` or a real kernel on a complex problem.
#[test]
fn convection_factor_binds_support_radius_and_class() {
    use CertificateRefusal::*;
    let (p, complex) = (problem(), complex_problem());
    let unit = ConvectionFactor::unit();
    assert!(unit.support().is_none() && unit.analytic_radius().is_none());
    assert_eq!(unit.field_class(), None);
    assert_eq!(unit.evidence(), SupplierEvidence::Admitted);

    let real = kernel(&p, 4, r(1, 50), r(237, 250));
    assert_eq!(real.value(), &r(237, 250));
    assert_eq!(real.field_class(), Some(FieldClass::Real));
    assert_eq!(real.analytic_radius(), Some(&r(1, 50)));
    assert_eq!(
        real.support(),
        Some(SupportLattice::new(&p, 4).unwrap().id())
    );
    assert_eq!(real.evidence(), SupplierEvidence::Conditional);
    let chain = bound_chain(&p, &real).unwrap();
    assert_eq!(chain.evidence(), SupplierEvidence::Conditional);
    assert_eq!(chain.records()[0].operands().convection, real);

    // The complex kernel on the complex problem.
    let signed = kernel(&complex, 4, r(1, 50), r(19, 20));
    bound_chain(&complex, &signed).unwrap();
    // A real kernel on a complex problem; a complex kernel names another
    // problem's support.
    assert_eq!(
        bound_chain(&complex, &real).unwrap_err(),
        FieldClassMismatch
    );
    assert_eq!(bound_chain(&p, &signed).unwrap_err(), SupportMismatch);
    // Another order, another problem, another radius.
    let fifth = kernel(&p, 5, r(1, 50), r(237, 250));
    assert_eq!(bound_chain(&p, &fifth).unwrap_err(), SupportMismatch);
    let other = other_problem();
    let foreign = kernel(&other, 4, r(1, 50), r(237, 250));
    assert_eq!(bound_chain(&p, &foreign).unwrap_err(), SupportMismatch);
    let wider = kernel(&p, 4, r(1, 40), r(237, 250));
    assert_eq!(bound_chain(&p, &wider).unwrap_err(), AnalyticRadiusMismatch);
    // A chain whose reference order has no descriptor.
    let records = bound_chain(&p, &real).unwrap().records().to_vec();
    let at = ContinuationChain::new(&p, r(1, 50), 17, times(), records, restart());
    assert_eq!(at.unwrap_err(), SupportMismatch);
}
