use super::super::super::tests::{big, problem, r};
use super::super::tests::frozen;
use super::super::{REFERENCE_SCHEMA, ReferenceData};
use super::*;
use crate::cartesian::stokes3::certificate::{
    AxisPressure3, ContinuationChain, ContinuationRestart, ContinuationSubstep, ConvectionFactor,
    FieldClass, ForcingConvention, GaugeRule, SupportLattice, TerminalMode3, TerminalProblem3,
    check_continuation_substep,
};
use crate::cartesian::{ExactRational3, InitialSineMode3, RationalTurn3};
use num_bigint::BigInt;
use num_rational::BigRational;

fn to_f64(x: &BigRational) -> f64 {
    x.numer().to_string().parse::<f64>().unwrap() / x.denom().to_string().parse::<f64>().unwrap()
}

fn zero() -> BigRational {
    BigRational::from_integer(0.into())
}

fn admit(problem: &TerminalProblem3, data: &ReferenceData) -> ReferenceCurve {
    let support = SupportLattice::new(problem, data.order).unwrap();
    ReferenceCurve::new(problem, &support, data).unwrap()
}

fn float(x: &CertificateRational) -> f64 {
    to_f64(&big(x))
}

/// `||B(U, U)||_rho = 2 sum_m e^(rho |kappa_m|) |Pi_m sum (kappa_q · b_p) b_q|`
/// over the signed unit modes, by exact rationals up to the `2 pi` of
/// `kappa` and the weight, then binary64.
fn convection_norm(problem: &TerminalProblem3, rho: f64) -> f64 {
    let lengths = problem
        .lengths()
        .map(|l| big(&CertificateRational::exact(l)));
    let exact = |x: ExactRational3| big(&CertificateRational::exact(x));
    let mut signed: Vec<([i64; 3], [BigRational; 3])> = Vec::new();
    for (j, mode) in problem.modes().iter().enumerate() {
        let m: [i64; 3] = std::array::from_fn(|i| i64::from(i == j));
        let half = mode
            .sine()
            .velocity()
            .map(|x| exact(x) / BigRational::from_integer(2.into()));
        signed.push((m, half.clone()));
        signed.push((m.map(|x| -x), half.map(|x| -x)));
    }
    let k = problem.modes().map(|mode| mode.sine().frequency());
    // `kappa_m/(2 pi) = (l_a/L_a)` for `l = K m`.
    let scaled = |m: &[i64; 3]| -> [BigRational; 3] {
        std::array::from_fn(|a| {
            let l: i64 = (0..3).map(|j| i64::from(k[j][a]) * m[j]).sum();
            BigRational::from_integer(l.into()) / &lengths[a]
        })
    };
    let dot = |x: &[BigRational; 3], y: &[BigRational; 3]| -> BigRational {
        x.iter().zip(y).fold(zero(), |sum, (a, b)| sum + a * b)
    };
    let mut outputs: Vec<[i64; 3]> = Vec::new();
    for (p, _) in &signed {
        for (q, _) in &signed {
            let m: [i64; 3] = std::array::from_fn(|a| p[a] + q[a]);
            let positive = m.iter().find(|x| **x != 0).is_some_and(|x| *x > 0);
            if positive && !outputs.contains(&m) {
                outputs.push(m);
            }
        }
    }
    let mut norm = 0.0;
    for m in outputs {
        let mut c: [BigRational; 3] = std::array::from_fn(|_| zero());
        for (p, bp) in &signed {
            for (q, bq) in &signed {
                if (0..3).all(|a| p[a] + q[a] == m[a]) {
                    let factor = dot(&scaled(q), bp);
                    for a in 0..3 {
                        c[a] += &factor * &bq[a];
                    }
                }
            }
        }
        let w = scaled(&m);
        let along = dot(&w, &c) / dot(&w, &w);
        let projected: Vec<f64> = (0..3).map(|a| to_f64(&(&c[a] - &along * &w[a]))).collect();
        let size = 2.0 * std::f64::consts::PI * projected.iter().map(|x| x * x).sum::<f64>().sqrt();
        let radius = 2.0 * std::f64::consts::PI * to_f64(&dot(&w, &w)).sqrt();
        norm += 2.0 * (rho * radius).exp() * size;
    }
    norm
}

#[test]
fn a_frozen_curve_leaves_the_projected_convection_of_u() {
    let problem = problem();
    let curve = admit(&problem, &frozen(2));
    let first = curve.residual_bounds(0).unwrap();
    assert_eq!(first, curve.residual_bounds(1).unwrap());
    // `d_t v = 0` and `v = U`: only rounding remains on the input modes.
    assert!(
        float(first.retained()) < 1e-30,
        "{}",
        float(first.retained())
    );
    let expected = convection_norm(&problem, 1.0 / 50.0);
    let total = float(first.total());
    println!("||B(U, U)||_rho = {expected:.17}, eps_up = {total:.17}");
    assert!(total >= expected * (1.0 - 1e-15) && total <= expected * (1.0 + 1e-13));
    // An independent numerical estimate gives `A_rho(B(U, U)) = 0.462527805253510`.
    // The test checks the upper bound `47/100`.
    assert!((expected - 0.462_527_805_253_510).abs() < 1e-14);
    assert!(at_most(first.total(), &r(47, 100)).unwrap());
}

/// Unit lengths, `K = I`, `U = a sin(2 pi x) e_2` on the first mode only.
fn single_mode(a: i128, cells: u32, end: i128) -> (TerminalProblem3, ReferenceData) {
    let q = |n, d| ExactRational3::new(n, d).unwrap();
    let phase = RationalTurn3::new(0, 1).unwrap();
    let mode = |k, v| TerminalMode3::new(InitialSineMode3::new(k, v, phase), q(0, 1));
    let zero = [q(0, 1); 3];
    let problem = TerminalProblem3::new(
        [q(1, 1); 3],
        q(1, 20),
        q(1, 5),
        [
            mode([1, 0, 0], [q(0, 1), q(a, 1000), q(0, 1)]),
            mode([0, 1, 0], zero),
            mode([0, 0, 1], zero),
        ],
        [AxisPressure3::new(q(0, 1), phase); 3],
        GaugeRule::MeanZero,
        ForcingConvention::StationaryLinearReference,
        FieldClass::Real,
    )
    .unwrap();
    let modes = reference_modes(1).unwrap();
    let unit = modes.iter().position(|m| *m == [1, 0, 0]).unwrap();
    let zeros = vec![std::array::from_fn(|_| CertificateRational::zero()); modes.len()];
    let mut nodes = vec![zeros.clone(); cells as usize + 1];
    for (n, row) in nodes.iter_mut().enumerate() {
        let scale = if n == cells as usize { end } else { 1 };
        row[unit] = [r(0, 1), r(a * scale, 2000), r(0, 1)];
    }
    let data = ReferenceData {
        schema: REFERENCE_SCHEMA.into(),
        order: 1,
        cells,
        time_degree: 3,
        time: r(1, 5),
        viscosity: r(1, 20),
        analytic_radius: r(1, 50),
        modes,
        nodes,
        slopes: vec![zeros; cells as usize + 1],
        digest: [3; 32],
    };
    (problem, data)
}

#[test]
fn a_single_mode_residual_matches_the_hand_bound() {
    // One cell, `b(0) = y`, `b(T) = 2 y`, zero slopes: `c = (3y/2, 3y/4, 0, -y/4)`,
    // `r = (2/h)(3y/4)(1 - s^2) + nu kappa^2 (y/2 + 3y s/4 - y s^3/4)`, so the
    // triangle bound is `2 e^(rho kappa) |y| (3/h + 3 nu kappa^2/2)`, `kappa = 2 pi`.
    let (problem, data) = single_mode(1, 1, 2);
    let bounds = admit(&problem, &data).residual_bounds(0).unwrap();
    assert!(bounds.omitted().is_zero());
    assert_eq!(bounds.retained(), bounds.total());
    let kappa = 2.0 * std::f64::consts::PI;
    let y = 1.0 / 2000.0;
    let expected = 2.0 * (kappa / 50.0).exp() * y * (15.0 + 1.5 * kappa * kappa / 20.0);
    let total = float(bounds.total());
    assert!(total >= expected * (1.0 - 1e-15) && total <= expected * (1.0 + 1e-14));
}

#[test]
fn fixture_degree_two_recurrence_uses_the_same_residual_kernel() {
    let base = problem();
    let problem = TerminalProblem3::new(
        base.lengths(),
        base.viscosity(),
        ExactRational3::new(1, 16).unwrap(),
        *base.modes(),
        *base.axis_pressure(),
        base.gauge(),
        base.forcing(),
        base.field_class(),
    )
    .unwrap();
    let start = std::time::Instant::now();
    let proposal = DegreeTwo::new(&problem).unwrap();
    let recurrence_time = start.elapsed();
    let positive = &proposal.positive;
    let outputs = &proposal.frame.outputs;
    let modes = &outputs[..positive.len()];
    assert_eq!(modes, reference_modes(3).unwrap());
    assert_eq!(outputs, &reference_modes(6).unwrap());
    let physical_frequency = |raw: [i32; 3]| -> [i64; 3] {
        std::array::from_fn(|axis| {
            problem
                .modes()
                .iter()
                .zip(raw)
                .map(|(seed, m)| i64::from(seed.sine().frequency()[axis]) * i64::from(m))
                .sum()
        })
    };

    // Positive report rows use the native -i phase convention. All unlisted
    // coefficients are zero. Oracle rows are read only after generation.
    let mut oracle: Vec<[[[BigRational; 2]; 3]; 2]> = (0..positive.len())
        .map(|_| std::array::from_fn(|_| std::array::from_fn(|_| [zero(), zero()])))
        .collect();
    let mut seen = vec![[false; 2]; positive.len()];
    let pi = [big(&pinned_pi_lower()), big(&pinned_pi_upper())];
    let mut count = 0;
    for line in include_str!("degree-two-positive.txt").lines() {
        let mut fields = line.split_whitespace();
        let int = |word: &str| word.parse::<i32>().unwrap();
        let degree = int(fields.next().unwrap()) as usize;
        let pi_power = int(fields.next().unwrap());
        let raw: [i32; 3] = std::array::from_fn(|_| int(fields.next().unwrap()));
        let index = modes.iter().position(|m| *m == raw).unwrap();
        let exact: [BigRational; 3] =
            std::array::from_fn(|_| fields.next().unwrap().parse().unwrap());
        assert!(!seen[index][degree - 1]);
        seen[index][degree - 1] = true;
        let physical = physical_frequency(raw);
        let dot = exact
            .iter()
            .zip(physical)
            .zip([15, 10, 6])
            .fold(zero(), |sum, ((coefficient, m), weight)| {
                sum + coefficient * BigInt::from(m * weight)
            });
        assert_eq!(dot, zero());
        for (slot, x) in oracle[index][degree - 1].iter_mut().zip(exact) {
            let a = &x * pi[0].pow(pi_power);
            let b = &x * pi[1].pow(pi_power);
            *slot = if a <= b { [a, b] } else { [b, a] };
        }
        assert!(fields.next().is_none());
        count += 1;
    }
    assert_eq!(count, 31);
    let mut max_width = [zero(), zero()];
    for (index, (generated, expected)) in positive.iter().zip(oracle).enumerate() {
        for (power, (generated, expected)) in generated[1..3].iter().zip(expected).enumerate() {
            for (component, (value, [a, b])) in generated.iter().zip(expected).enumerate() {
                // Each oracle coordinate is one rational monomial in positive π.
                let lo = big(&value.lower().to_rational().unwrap());
                let hi = big(&value.upper().to_rational().unwrap());
                assert!(
                    lo <= a && b <= hi,
                    "mode {index}, power {}, component {component}",
                    power + 1
                );
                max_width[power] = max_width[power].clone().max(hi - lo);
            }
        }
    }
    let start_defect = std::time::Instant::now();
    let mut bounds = [Dyadic::ZERO; POWERS];
    let mut active = [0; POWERS];
    assert_eq!(outputs.len(), 188);
    for index in 0..outputs.len() {
        let residual = proposal.residual(index).unwrap();
        for (p, vector) in residual.iter().enumerate() {
            let norm = norm_upper(vector).unwrap();
            active[p] += usize::from(!norm.is_zero());
            bounds[p] = plus(bounds[p], norm).unwrap();
        }
    }
    assert!(active[0] > 0 && active[1] > 0);
    let caps = [
        r(152, 1 << 32),
        r(2824, 1 << 32),
        r(4704, 1000),
        r(548, 1000),
        r(494, 1000),
        r(0, 1),
        r(0, 1),
    ];
    let bounds = bounds.map(|x| {
        Enclosure::point(x)
            .shifted(1)
            .unwrap()
            .upper()
            .to_rational()
            .unwrap()
    });
    for (power, (actual, cap)) in bounds.iter().zip(caps).enumerate() {
        assert!(at_most(actual, &cap).unwrap(), "power {power}: {actual}");
    }
    let defect_time = start_defect.elapsed();
    let v = BigRational::new(818.into(), 1000.into());
    let d = BigRational::new(3822.into(), 1000.into());
    let b = BigRational::new(1.into(), 1000.into());
    let h = big(&CertificateRational::exact(problem.time()));
    let nu = big(&CertificateRational::exact(problem.viscosity()));
    let frequencies: Vec<_> = modes.iter().map(|m| physical_frequency(*m)).collect();
    let (radii, _) = radii_and_weights(&problem.lengths(), &frequencies, &r(0, 1)).unwrap();
    let mut mass = [Dyadic::ZERO; 3];
    let mut first = [Dyadic::ZERO; 3];
    for (c, frequency) in positive.iter().zip(radii) {
        for q in 0..3 {
            let upper = norm_upper(&c[q]).unwrap();
            mass[q] = plus(mass[q], upper).unwrap();
            first[q] = plus(first[q], up(frequency, upper).unwrap()).unwrap();
        }
    }
    let horizon = |by_power: [Dyadic; 3]| {
        by_power
            .into_iter()
            .enumerate()
            .fold(zero(), |sum, (q, m)| {
                sum + big(&m.to_rational().unwrap()) * h.pow(q as i32) * BigInt::from(2)
            })
    };
    let v0 = horizon(mass);
    let v1 = horizon(first);
    assert!(v0 <= v && v1 <= d);
    let alpha = &d + (&v + &b).pow(2) / (&nu * BigInt::from(4));
    let mut envelope = zero();
    for (q, dq) in bounds.iter().enumerate() {
        let denominator = BigRational::from_integer(1.into()) - &alpha * &h / BigInt::from(q + 2);
        assert!(denominator > zero());
        envelope += big(dq) * h.pow(q as i32 + 1) / (denominator * BigInt::from(q + 1));
    }
    assert!(envelope < BigRational::new(434.into(), 1_000_000.into()));
    let edge = BigRational::new(289.into(), 1000.into());
    let area = BigRational::new(24.into(), 25.into());
    let radius = (&edge + &area * &v * BigInt::from(2)) * &envelope + &area * envelope.pow(2);
    assert!(radius < BigRational::new(808.into(), 1_000_000.into()));
    println!("recurrence={recurrence_time:?}, defect={defect_time:?}, active modes={active:?}");
    println!(
        "max coordinate widths c1/c2: {:?}",
        max_width.each_ref().map(to_f64)
    );
    println!("reference caps V0/V1: {:?}", [&v0, &v1].map(to_f64));
    println!("defect bounds: {:?}", bounds.each_ref().map(float));
    println!(
        "terminal error radius {:?}; normal traction budget {:?}",
        to_f64(&envelope),
        to_f64(&radius)
    );
}

#[test]
fn supplied_residuals_are_compared_exactly() {
    let problem = problem();
    let curve = admit(&problem, &frozen(2));
    let exact: Vec<_> = (0..2)
        .map(|c| curve.residual_bounds(c).unwrap().total().clone())
        .collect();
    let cells: Vec<_> = curve
        .cell_bounds()
        .unwrap()
        .iter()
        .map(|b| (b.velocity().clone(), b.derivative().clone()))
        .collect();
    let check = |eps: &[CertificateRational]| check_reference_residual(&curve, &cells, eps);
    let certificate = check(&exact).unwrap();
    assert_eq!(certificate.evidence(), SupplierEvidence::Conditional);
    assert_eq!(certificate.cells()[1].residual(), &exact[1]);
    assert_eq!(certificate.reference().digest(), &[7; 32]);
    // The cell check runs first.
    assert_eq!(
        check_reference_residual(&curve, &cells[..1], &exact),
        Err(CertificateRefusal::ReferenceShape)
    );
    let mut low = exact.clone();
    low[1] = low[1].subtract(&r(1, 1 << 100)).unwrap();
    let which = ReferenceBound::Residual;
    assert_eq!(
        check(&low),
        Err(CertificateRefusal::ReferenceBoundExceeded { cell: 1, which })
    );
    assert_eq!(check(&exact[..1]), Err(CertificateRefusal::ReferenceShape));
    let negative = vec![r(-1, 1), r(1, 1)];
    assert_eq!(check(&negative), Err(CertificateRefusal::NegativeOperand));
    let wide = r(1, u128::MAX)
        .multiply(&r(1, u128::MAX))
        .unwrap()
        .multiply(&r(1, 3))
        .unwrap();
    assert_eq!(
        check(&[wide, r(1, 1)]),
        Err(CertificateRefusal::OperandWidth)
    );
    assert_eq!(
        curve.residual_bounds(2),
        Err(CertificateRefusal::ReferenceShape)
    );
}

#[test]
fn mode_defects_preserve_the_scalar_check_and_share_the_ledger() {
    let problem = problem();
    let curve = admit(&problem, &frozen(2));
    let supplied: Vec<_> = curve
        .cell_bounds()
        .unwrap()
        .iter()
        .map(|b| (b.velocity().clone(), b.derivative().clone()))
        .collect();
    let eps = [r(47, 100), r(47, 100)];
    let plain = check_reference_residual(&curve, &supplied, &eps).unwrap();
    let with =
        ReferenceResidualCertificate::check_with_mode_defects(&curve, &supplied, &eps).unwrap();
    assert_eq!(with.reference(), plain.reference());
    assert_eq!(with.cells(), plain.cells());
    assert_eq!(with.evidence(), plain.evidence());
    assert!(plain.mode_defects().is_none());
    assert_ne!(with, plain);
    let cloned = with.clone();
    let fallible_clone = with.try_clone().unwrap();
    let ledger = with.mode_defects().unwrap();
    assert_eq!(
        format!("{ledger:?}"),
        "ModeDefectLedger { modes: 12, cells: 2, entries: 24 }"
    );
    assert!(std::ptr::eq(ledger, cloned.mode_defects().unwrap()));
    assert!(std::ptr::eq(ledger, fallible_clone.mode_defects().unwrap()));
    assert!(ledger.cell(0).unwrap().eq(ledger.cell(1).unwrap()));
    assert!(ledger.cell(2).is_none() && ledger.cell(usize::MAX).is_none());
    let too_small = [r(47, 100), r(0, 1)];
    assert_eq!(
        ReferenceResidualCertificate::check_with_mode_defects(&curve, &supplied, &too_small),
        check_reference_residual(&curve, &supplied, &too_small)
    );
}

#[test]
fn zero_defect_keeps_zero_magnitudes_and_excludes_the_origin() {
    let (problem, data) = single_mode(0, 1, 1);
    let curve = admit(&problem, &data);
    let zero = [r(0, 1)];
    let checked =
        ReferenceResidualCertificate::check_with_mode_defects(&curve, &[(r(1, 1), r(1, 1))], &zero)
            .unwrap();
    assert!(checked.cells()[0].bounds().total().is_zero());
    let modes = checked.mode_defects().unwrap().cell(0).unwrap();
    assert_eq!(modes.len(), reference_modes(2).unwrap().len());
    for (mode, upper) in modes {
        assert_ne!(mode.frequency, [0; 3]);
        assert!(mode.radius[0] > Dyadic::ZERO && mode.radius[0] <= mode.radius[1]);
        assert!(upper.is_zero());
    }
}

#[test]
fn mode_defects_keep_a_low_frequency_omitted_output_after_projection() {
    let q = |n, d| ExactRational3::new(n, d).unwrap();
    let phase = RationalTurn3::new(0, 1).unwrap();
    let mode = |frequency, velocity| {
        TerminalMode3::new(InitialSineMode3::new(frequency, velocity, phase), q(0, 1))
    };
    let problem = TerminalProblem3::new(
        [q(1, 1); 3],
        q(1, 20),
        q(1, 5),
        [
            mode([4, 1, 0], [q(1, 8), q(-1, 2), q(0, 1)]),
            mode([5, 0, 0], [q(0, 1), q(1, 8), q(1, 8)]),
            mode([0, 0, 1], [q(0, 1); 3]),
        ],
        [AxisPressure3::new(q(0, 1), phase); 3],
        GaugeRule::MeanZero,
        ForcingConvention::StationaryLinearReference,
        FieldClass::Real,
    )
    .unwrap();
    let mut data = frozen(1);
    data.nodes[0] = data
        .modes
        .iter()
        .map(|m| match m {
            [1, 0, 0] => [r(1, 16), r(-1, 4), r(0, 1)],
            [0, 1, 0] => [r(0, 1), r(1, 16), r(1, 16)],
            _ => [r(0, 1), r(0, 1), r(0, 1)],
        })
        .collect();
    data.nodes[1] = data.nodes[0].clone();
    let curve = admit(&problem, &data);
    let checked = ReferenceResidualCertificate::check_with_mode_defects(
        &curve,
        &[(r(2, 1), r(40, 1))],
        &[r(10, 1)],
    )
    .unwrap();
    let entries: Vec<_> = checked.mode_defects().unwrap().cell(0).unwrap().collect();
    let omitted = reference_modes(2)
        .unwrap()
        .iter()
        .position(|m| *m == [1, -1, 0])
        .unwrap();
    assert!(omitted >= reference_modes(1).unwrap().len());
    let (entry, upper) = entries[omitted];
    assert_eq!(entry.frequency, [-1, 1, 0]);

    let pi_lo = big(&pinned_pi_lower());
    let pi_hi = big(&pinned_pi_upper());
    let [q_lo, q_hi] = entry.radius.map(|x| big(&x.to_rational().unwrap()));
    // q^2 = 8 pi^2. The omitted mode has lower physical radius than the
    // first input (whose q^2 is 4 * 17 pi^2).
    assert!(q_lo > zero());
    assert!(q_lo.pow(2) <= pi_lo.pow(2) * BigInt::from(8));
    assert!(q_hi.pow(2) >= pi_hi.pow(2) * BigInt::from(8));
    assert!(q_hi.pow(2) < pi_lo.pow(2) * BigInt::from(68));

    // The two signed interactions sum to (2 pi)/256 * [-1, 9, 5].
    // Projection onto the orthogonal complement of (-1,1,0) gives
    // (2 pi)/256 * [4, 4, 5], of squared norm 57 pi^2 / 16384.
    let squared = big(&upper.to_rational().unwrap()).pow(2);
    let norm_factor = BigRational::new(57.into(), 16384.into());
    let expected_lo = &norm_factor * pi_lo.pow(2);
    let expected_hi = norm_factor * pi_hi.pow(2);
    assert!(squared >= expected_lo);
    assert!(squared < expected_hi * BigRational::new(1001.into(), 1000.into()));
    assert!(checked.cells()[0].bounds().retained().is_zero());
    assert!(!checked.cells()[0].bounds().omitted().is_zero());
}

#[test]
fn mode_defect_allocation_checks_the_full_cell_mode_count() {
    use CertificateRefusal as E;
    assert!(reserve_mode_defects(20, 416).unwrap().capacity() >= 8320);
    assert!(reserve_mode_defects(87, 3008).is_ok());
    assert_eq!(reserve_mode_defects(88, 3008), Err(E::Capacity));
    assert_eq!(reserve_mode_defects(usize::MAX, 2), Err(E::Capacity));

    // This is the first order-one cell count beyond the ledger budget.
    let width = reference_modes(2).unwrap().len();
    assert_eq!(
        reserve_mode_defects(MODE_DEFECT_WORK / width + 1, width),
        Err(E::Capacity)
    );
    let mut oversized = admit(&problem(), &frozen(1));
    let cells = MODE_DEFECT_WORK / width + 1;
    oversized
        .nodes
        .resize(cells + 1, Arc::clone(&oversized.nodes[0]));
    assert_eq!(
        ReferenceResidualCertificate::check_with_mode_defects(&oversized, &[], &[]),
        Err(E::Capacity)
    );
    assert_eq!(
        check_reference_residual(&oversized, &[], &[]),
        Err(E::ReferenceShape)
    );
}

/// `h`, `V = D = b = 1/10`, `eps <= 1/1000`: `alpha = 3/10`, `E = 10305/10000`.
fn substep(
    width: CertificateRational,
    residual: CertificateRational,
    incoming: (i128, u128),
    outgoing: (i128, u128),
) -> ContinuationSubstep {
    ContinuationSubstep {
        width,
        velocity: r(1, 10),
        derivative: r(1, 10),
        residual,
        incoming: r(incoming.0, incoming.1),
        barrier: r(1, 10),
        outgoing: r(outgoing.0, outgoing.1),
        rate: r(3, 10),
        exponential: r(10305, 10000),
        taylor_order: 8,
        convection: ConvectionFactor::unit(),
    }
}

fn restart(forcing: CertificateRational) -> ContinuationRestart {
    ContinuationRestart {
        ceiling: r(1, 1),
        forcing,
        ball: r(2, 1),
        step: r(1, 500),
        heat_integral: r(1, 5),
        euler_lower: r(2, 1),
    }
}

/// A chain of substeps of the given widths over `[0, 1/5]`.
fn chain(
    problem: &TerminalProblem3,
    widths: &[CertificateRational],
    rho: CertificateRational,
    order: u32,
    forcing: CertificateRational,
    eps: &CertificateRational,
) -> ContinuationChain {
    let radii = [(0, 1), (1, 5000), (1, 2000), (1, 1000)];
    let mut times = vec![CertificateRational::zero()];
    let mut records = Vec::new();
    for (i, width) in widths.iter().enumerate() {
        let operands = substep(width.clone(), eps.clone(), radii[i], radii[i + 1]);
        records.push(check_continuation_substep(&r(1, 20), &operands).unwrap());
        let last = times[times.len() - 1].clone();
        times.push(last.add(width).unwrap());
    }
    ContinuationChain::new(problem, rho, order, times, records, restart(forcing)).unwrap()
}

#[test]
fn the_chain_binds_only_the_checked_residuals() {
    use CertificateRefusal as E;
    let (problem, data) = single_mode(1, 2, 1);
    let curve = admit(&problem, &data);
    let cells = [(r(1, 10), r(1, 10)), (r(1, 10), r(1, 10))];
    let residual = check_reference_residual(&curve, &cells, &[r(1, 1000), r(1, 1000)]).unwrap();
    let tenth = [r(1, 10), r(1, 10)];
    let bind = |chain: ContinuationChain, residual: &ReferenceResidualCertificate| {
        chain.bind_reference(residual.clone())
    };
    let base = || chain(&problem, &tenth, r(1, 50), 1, r(453, 250), &r(1, 1000));
    let bound = bind(base(), &residual).unwrap();
    assert_eq!(bound.evidence(), SupplierEvidence::Conditional);
    assert_eq!(bound.residual().cells().len(), 2);
    // `1/20 + 1/10 + 1/20`: the middle substep crosses `t = 1/10`.
    let straddling = [r(1, 20), r(1, 10), r(1, 20)];
    let straddle = chain(&problem, &straddling, r(1, 50), 1, r(453, 250), &r(1, 1000));
    assert_eq!(
        bind(straddle, &residual).map(|_| ()),
        Err(E::ReferenceMismatch)
    );
    let other = chain(
        &super::super::super::tests::problem(),
        &tenth,
        r(1, 50),
        1,
        r(453, 250),
        &r(1, 1000),
    );
    assert_eq!(
        bind(other, &residual).map(|_| ()),
        Err(E::ReferenceMismatch)
    );
    let radius = chain(&problem, &tenth, r(1, 49), 1, r(453, 250), &r(1, 1000));
    assert_eq!(
        bind(radius, &residual).map(|_| ()),
        Err(E::ReferenceMismatch)
    );
    let order = chain(&problem, &tenth, r(1, 50), 2, r(453, 250), &r(1, 1000));
    assert_eq!(
        bind(order, &residual).map(|_| ()),
        Err(E::ReferenceMismatch)
    );
    // `G_up = e^(2 pi rho) nu (2 pi)^2 a/1000 > 0`.
    let starved = chain(
        &problem,
        &tenth,
        r(1, 50),
        1,
        CertificateRational::zero(),
        &r(1, 1000),
    );
    assert_eq!(
        bind(starved, &residual).map(|_| ()),
        Err(E::ForcingExceeded)
    );
    // Accepted `eps_1 = 1/999` differs from the records' `1/1000`.
    let wider = check_reference_residual(&curve, &cells, &[r(1, 1000), r(1, 999)]).unwrap();
    assert_eq!(bind(base(), &wider).map(|_| ()), Err(E::ReferenceMismatch));
    // Accepted `V_1 = 1/9`.
    let (mut cells, eps) = (cells.clone(), [r(1, 1000), r(1, 1000)]);
    cells[1].0 = r(1, 9);
    let velocity = check_reference_residual(&curve, &cells, &eps).unwrap();
    assert_eq!(
        bind(base(), &velocity).map(|_| ()),
        Err(E::ReferenceMismatch)
    );
}

/// Unit lengths, `K = I`, `U` on `e_1` (`(0, a, a)/1000`) and `e_2`
/// (`(a, 0, 0)/1000`), order 2 with two cells: the non-unit mode
/// `o = (1, 1, 0)` moves as `-sign (0, 0, g) t`, `g = slope/10^6`, against its
/// convection `2 pi (a/2000)^2 (0, 0, 1)`, so `d_t` and the convection share
/// `o`: they nearly cancel for `sign = 1` and add for `sign = -1`.
fn two_mode(a: i128, slope: i128, sign: i128) -> (TerminalProblem3, ReferenceData) {
    let q = |n, d| ExactRational3::new(n, d).unwrap();
    let phase = RationalTurn3::new(0, 1).unwrap();
    let mode = |k, v| TerminalMode3::new(InitialSineMode3::new(k, v, phase), q(0, 1));
    let problem = TerminalProblem3::new(
        [q(1, 1); 3],
        q(1, 20),
        q(1, 5),
        [
            mode([1, 0, 0], [q(0, 1), q(a, 1000), q(a, 1000)]),
            mode([0, 1, 0], [q(a, 1000), q(0, 1), q(0, 1)]),
            mode([0, 0, 1], [q(0, 1); 3]),
        ],
        [AxisPressure3::new(q(0, 1), phase); 3],
        GaugeRule::MeanZero,
        ForcingConvention::StationaryLinearReference,
        FieldClass::Real,
    )
    .unwrap();
    let modes = reference_modes(2).unwrap();
    let at = |m: [i32; 3]| modes.iter().position(|x| *x == m).unwrap();
    let zeros = vec![std::array::from_fn(|_| CertificateRational::zero()); modes.len()];
    let mut nodes = vec![zeros.clone(); 3];
    let mut slopes = vec![zeros; 3];
    for n in 0..3 {
        nodes[n][at([1, 0, 0])] = [r(0, 1), r(a, 2000), r(a, 2000)];
        nodes[n][at([0, 1, 0])] = [r(a, 2000), r(0, 1), r(0, 1)];
        // `b_o(t_n) = -sign g t_n` with `t_n = n/10`.
        let n128 = n as i128;
        nodes[n][at([1, 1, 0])] = [r(0, 1), r(0, 1), r(-sign * slope * n128, 10_000_000)];
        slopes[n][at([1, 1, 0])] = [r(0, 1), r(0, 1), r(-sign * slope, 1_000_000)];
    }
    let data = ReferenceData {
        schema: REFERENCE_SCHEMA.into(),
        order: 2,
        cells: 2,
        time_degree: 3,
        time: r(1, 5),
        viscosity: r(1, 20),
        analytic_radius: r(1, 50),
        modes,
        nodes,
        slopes,
        digest: [5; 32],
    };
    (problem, data)
}

/// `(retained, total)` of cell `c` by exact rationals in powers of `2 pi`,
/// evaluated in binary64 only for the norms: every pair, parallel ones
/// included, and the Hermite formulas written out.
fn exact_residual(problem: &TerminalProblem3, data: &ReferenceData, c: usize) -> (f64, f64) {
    let q = |x: &CertificateRational| big(x);
    let int = |n: i64| BigRational::from_integer(n.into());
    let h = q(&data.time) / int(i64::from(data.cells));
    let nu = q(&data.viscosity);
    let lengths = problem
        .lengths()
        .map(|l| big(&CertificateRational::exact(l)));
    let k = problem.modes().map(|mode| mode.sine().frequency());
    let scaled = |m: &[i32; 3]| -> [BigRational; 3] {
        std::array::from_fn(|a| {
            let l: i64 = (0..3).map(|j| i64::from(k[j][a]) * i64::from(m[j])).sum();
            int(l) / &lengths[a]
        })
    };
    let dot = |x: &[BigRational; 3], y: &[BigRational; 3]| {
        x.iter().zip(y).fold(zero(), |sum, (a, b)| sum + a * b)
    };
    // `c_(m,p)` from the Hermite formulas.
    let cubic = |i: usize| -> [[BigRational; 3]; 4] {
        let (y, z) = (&data.nodes[c][i], &data.nodes[c + 1][i]);
        let (dy, dz) = (&data.slopes[c][i], &data.slopes[c + 1][i]);
        std::array::from_fn(|p| {
            std::array::from_fn(|a| {
                let (y, z, dy, dz) = (q(&y[a]), q(&z[a]), &h * q(&dy[a]), &h * q(&dz[a]));
                match p {
                    0 => (&y + &z) / int(2) + (&dy - &dz) / int(8),
                    1 => int(3) * (&z - &y) / int(4) - (&dy + &dz) / int(8),
                    2 => (&dz - &dy) / int(8),
                    _ => (&y - &z) / int(4) + (&dy + &dz) / int(8),
                }
            })
        })
    };
    let mut signed: Vec<([i32; 3], [[BigRational; 3]; 4])> = Vec::new();
    for (i, m) in data.modes.iter().enumerate() {
        let c = cubic(i);
        signed.push((m.map(|x| -x), c.clone().map(|v| v.map(|x| -x))));
        signed.push((*m, c));
    }
    let tau = 2.0 * std::f64::consts::PI;
    let (mut retained, mut total) = (0.0, 0.0);
    for o in reference_modes(2 * data.order).unwrap() {
        // `[power][component][j]`, the coefficient of `(2 pi)^j`.
        let mut r: Vec<[[BigRational; 3]; 3]> = (0..7)
            .map(|_| std::array::from_fn(|_| std::array::from_fn(|_| zero())))
            .collect();
        let mut convection: Vec<[BigRational; 3]> =
            (0..7).map(|_| std::array::from_fn(|_| zero())).collect();
        for (p, bp) in &signed {
            for (m, bq) in &signed {
                if (0..3).any(|a| p[a] + m[a] != o[a]) {
                    continue;
                }
                let kq = scaled(m);
                for (i, vp) in bp.iter().enumerate() {
                    let d = dot(&kq, vp);
                    for (j, vq) in bq.iter().enumerate() {
                        for a in 0..3 {
                            convection[i + j][a] += &d * &vq[a];
                        }
                    }
                }
            }
        }
        let u = scaled(&o);
        for (power, z) in convection.iter().enumerate() {
            let along = dot(&u, z) / dot(&u, &u);
            for a in 0..3 {
                r[power][a][1] = &z[a] - &along * &u[a];
            }
        }
        if let Some(i) = data.modes.iter().position(|m| *m == o) {
            let cs = cubic(i);
            for p in 0..4 {
                for a in 0..3 {
                    let mut x = cs[p][a].clone();
                    if p == 0 {
                        x -= q(&data.nodes[0][i][a]);
                    }
                    r[p][a][2] += &nu * dot(&u, &u) * x;
                    if p < 3 {
                        r[p][a][0] += int(2) * int(p as i64 + 1) / &h * &cs[p + 1][a];
                    }
                }
            }
        }
        let mut sum = 0.0;
        for vector in &r {
            let values: Vec<f64> = vector
                .iter()
                .map(|x| to_f64(&x[0]) + to_f64(&x[1]) * tau + to_f64(&x[2]) * tau * tau)
                .collect();
            sum += values.iter().map(|x| x * x).sum::<f64>().sqrt();
        }
        let weighted = 2.0
            * (to_f64(&q(&data.analytic_radius)) * tau * to_f64(&dot(&u, &u)).sqrt()).exp()
            * sum;
        total += weighted;
        if o.iter().map(|x| x.unsigned_abs()).sum::<u32>() <= data.order {
            retained += weighted;
        }
    }
    (retained, total)
}

#[test]
fn time_derivative_and_convection_add_with_their_signs() {
    for sign in [1, -1] {
        let (problem, data) = two_mode(5, 39, sign);
        let curve = admit(&problem, &data);
        for c in 0..2 {
            let bounds = curve.residual_bounds(c).unwrap();
            let (retained, total) = exact_residual(&problem, &data, c);
            let (up, kept) = (float(bounds.total()), float(bounds.retained()));
            println!("sign {sign} cell {c}: eps_up = {up:.17e}, exact = {total:.17e}");
            assert!(up >= total * (1.0 - 1e-14) && up <= total * (1.0 + 1e-13));
            assert!(kept >= retained * (1.0 - 1e-14) && kept <= retained * (1.0 + 1e-13));
        }
    }
}

#[test]
fn a_sign_flipped_curve_keeps_its_norms_but_not_its_residual() {
    use CertificateRefusal as E;
    let (problem, cancelling) = two_mode(5, 39, 1);
    let (_, flipped) = two_mode(5, 39, -1);
    let (a, b) = (admit(&problem, &cancelling), admit(&problem, &flipped));
    assert_eq!(a.cell_bounds().unwrap(), b.cell_bounds().unwrap());
    let cells = [(r(1, 10), r(1, 10)), (r(1, 10), r(1, 10))];
    let eps = [r(1, 4000), r(1, 4000)];
    let accepted = check_reference_residual(&a, &cells, &eps).unwrap();
    let tenth = [r(1, 10), r(1, 10)];
    let base = || chain(&problem, &tenth, r(1, 50), 2, r(453, 250), &eps[0]);
    assert!(base().bind_reference(accepted).is_ok());
    // The flipped curve exceeds the records' `eps` and cannot borrow `a`'s cells.
    let which = ReferenceBound::Residual;
    assert_eq!(
        check_reference_residual(&b, &cells, &eps),
        Err(E::ReferenceBoundExceeded { cell: 0, which })
    );
    let larger = check_reference_residual(&b, &cells, &[r(1, 2000), r(1, 2000)]).unwrap();
    assert_eq!(
        base().bind_reference(larger).map(|_| ()),
        Err(E::ReferenceMismatch)
    );
}
