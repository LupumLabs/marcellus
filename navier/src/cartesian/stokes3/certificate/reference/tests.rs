use super::super::tests::{big, other_problem, problem, r};
use super::*;

fn half(x: crate::cartesian::ExactRational3) -> CertificateRational {
    CertificateRational::exact(x).half().unwrap()
}

#[test]
fn exact_terminal_debug_reports_the_row_count() {
    let terminal = ExactTerminalNode::new(&[[r(1, 7), r(-5, 6), r(13, 4)]]);
    assert_eq!(format!("{terminal:?}"), "ExactTerminalNode { rows: 1 }");
}

/// Order one, `cells` cells, frozen at `v(0) = U`, zero slopes.
pub(in crate::cartesian::stokes3::certificate) fn frozen(cells: u32) -> ReferenceData {
    let problem = problem();
    let modes = reference_modes(1).unwrap();
    let row: Vec<[CertificateRational; 3]> = modes
        .iter()
        .map(|m| {
            let j = m.iter().position(|x| *x == 1).unwrap();
            problem.modes()[j].sine().velocity().map(half)
        })
        .collect();
    let zero = vec![std::array::from_fn(|_| CertificateRational::zero()); modes.len()];
    ReferenceData {
        schema: REFERENCE_SCHEMA.into(),
        order: 1,
        cells,
        time_degree: 3,
        time: r(1, 5),
        viscosity: r(1, 20),
        analytic_radius: r(1, 50),
        modes,
        nodes: vec![row; cells as usize + 1],
        slopes: vec![zero; cells as usize + 1],
        digest: [7; 32],
    }
}

fn admit(data: &ReferenceData) -> Result<ReferenceCurve, CertificateRefusal> {
    let problem = problem();
    ReferenceCurve::new(
        &problem,
        &SupportLattice::new(&problem, data.order).unwrap(),
        data,
    )
}

fn float(x: &CertificateRational) -> f64 {
    let value = big(x);
    value.numer().to_string().parse::<f64>().unwrap()
        / value.denom().to_string().parse::<f64>().unwrap()
}

#[test]
fn hermite_table_interpolates_values_and_slopes() {
    let entry = |p: usize, j: usize| {
        let (n, shift) = HERMITE[p][j];
        r(n, 1 << shift)
    };
    // At `s = -1, 1`: values `y`, `z`; `d/ds = (h/2) d/dt`, so slopes `b_2/2`, `b_3/2`.
    let expected = [
        [r(1, 1), r(0, 1), r(0, 1), r(0, 1)],
        [r(0, 1), r(1, 1), r(0, 1), r(0, 1)],
    ];
    let slopes = [
        [r(0, 1), r(0, 1), r(1, 2), r(0, 1)],
        [r(0, 1), r(0, 1), r(0, 1), r(1, 2)],
    ];
    for (end, s) in [r(-1, 1), r(1, 1)].into_iter().enumerate() {
        for j in 0..4 {
            let mut value = CertificateRational::zero();
            let mut slope = CertificateRational::zero();
            let mut power = CertificateRational::integer(1);
            for p in 0..4 {
                value = value.add(&entry(p, j).multiply(&power).unwrap()).unwrap();
                if p < 3 {
                    let derivative = entry(p + 1, j).multiply(&r(p as i128 + 1, 1)).unwrap();
                    slope = slope.add(&derivative.multiply(&power).unwrap()).unwrap();
                }
                power = power.multiply(&s).unwrap();
            }
            assert_eq!(value, expected[end][j], "value s={end} basis {j}");
            assert_eq!(slope, slopes[end][j], "slope s={end} basis {j}");
        }
    }
}

#[test]
fn modes_follow_the_bundle_order_and_match_the_support() {
    assert_eq!(
        reference_modes(1).unwrap(),
        vec![[0, 0, 1], [0, 1, 0], [1, 0, 0]]
    );
    assert_eq!(reference_modes(0), Err(CertificateRefusal::SupportOrder));
    assert_eq!(reference_modes(17), Err(CertificateRefusal::SupportOrder));
    let four = reference_modes(4).unwrap();
    assert_eq!(four.len(), 64);
    assert_eq!(&four[3..7], &[[0, 0, 2], [0, 1, -1], [0, 1, 1], [0, 2, 0]]);
    let lattice = SupportLattice::new(&problem(), 4).unwrap();
    assert_eq!(lattice.representatives().count(), four.len());
}

#[test]
fn a_frozen_curve_is_admitted_with_exact_initial_data() {
    let curve = admit(&frozen(2)).unwrap();
    assert_eq!(curve.cells(), 2);
    assert_eq!(curve.width(), &r(1, 10));
    assert!(curve.initial_error().is_zero());
    let g = float(curve.forcing_bound());
    assert!((0.961_498_921_326_149_9..0.961_498_921_326_15 * (1.0 + 1e-12)).contains(&g));
    let bounds = curve.cell_bounds().unwrap();
    assert_eq!(bounds[0], bounds[1]);
    // Constant in time: `V = sum_j e^(rho |kappa_j|) |v_j|`.
    let (mut v, mut d) = (0.0, 0.0);
    for mode in problem().modes() {
        let k = mode.sine().frequency();
        let s: f64 = [2.0, 3.0, 5.0]
            .iter()
            .zip(k)
            .map(|(l, k)| (f64::from(k) / l).powi(2))
            .sum();
        let radius = 2.0 * std::f64::consts::PI * s.sqrt();
        let norm = mode
            .sine()
            .velocity()
            .map(|x| x.numerator() as f64 / x.denominator() as f64);
        let norm = norm.iter().map(|x| x * x).sum::<f64>().sqrt();
        v += (radius / 50.0).exp() * norm;
        d += (radius / 50.0).exp() * radius * norm;
    }
    let (vu, du) = (float(bounds[0].velocity()), float(bounds[0].derivative()));
    assert!(
        vu >= v * (1.0 - 1e-15) && vu <= v * (1.0 + 1e-14),
        "{vu} {v}"
    );
    assert!(
        du >= d * (1.0 - 1e-15) && du <= d * (1.0 + 1e-14),
        "{du} {d}"
    );
}

#[test]
fn supplied_bounds_are_compared_exactly() {
    let curve = admit(&frozen(2)).unwrap();
    let bounds = curve.cell_bounds().unwrap();
    let exact: Vec<_> = bounds
        .iter()
        .map(|b| (b.velocity().clone(), b.derivative().clone()))
        .collect();
    let certificate = check_reference_cells(&curve, &exact).unwrap();
    assert_eq!(certificate.evidence(), SupplierEvidence::Conditional);
    assert_eq!(certificate.digest(), &[7; 32]);
    assert_eq!(certificate.cells()[1].bounds(), &bounds[1]);
    assert!(certificate.forcing_within(&r(453, 250)).unwrap());
    assert!(!certificate.forcing_within(&r(961, 1000)).unwrap());
    let less = |x: &CertificateRational| x.subtract(&r(1, 1 << 100)).unwrap();
    let mut low = exact.clone();
    low[1].0 = less(&low[1].0);
    let which = ReferenceBound::Velocity;
    let refused = Err(CertificateRefusal::ReferenceBoundExceeded { cell: 1, which });
    assert_eq!(check_reference_cells(&curve, &low), refused);
    let mut low = exact.clone();
    low[0].1 = less(&low[0].1);
    let which = ReferenceBound::Derivative;
    let refused = Err(CertificateRefusal::ReferenceBoundExceeded { cell: 0, which });
    assert_eq!(check_reference_cells(&curve, &low), refused);
    assert_eq!(
        check_reference_cells(&curve, &exact[..1]),
        Err(CertificateRefusal::ReferenceShape)
    );
}

#[test]
fn every_admission_refusal() {
    use CertificateRefusal as E;
    let base = frozen(2);
    let refuse = |edit: &dyn Fn(&mut ReferenceData), refusal: CertificateRefusal| {
        let mut data = base.clone();
        edit(&mut data);
        assert_eq!(admit(&data), Err(refusal));
    };
    refuse(
        &|d| d.schema = "navier.sine_hermite.v0".into(),
        E::ReferenceSchema,
    );
    refuse(&|d| d.time_degree = 5, E::ReferenceSchema);
    refuse(&|d| d.viscosity = r(1, 10), E::ReferenceMismatch);
    refuse(&|d| d.time = r(1, 4), E::ReferenceMismatch);
    refuse(
        &|d| d.analytic_radius = CertificateRational::zero(),
        E::NonPositiveAnalyticRadius,
    );
    refuse(
        &|d| {
            d.analytic_radius = r(1, u128::MAX)
                .multiply(&r(1, u128::MAX))
                .unwrap()
                .multiply(&r(1, 3))
                .unwrap()
        },
        E::ReferenceWidth,
    );
    refuse(&|d| d.modes.swap(0, 1), E::ReferenceShape);
    refuse(&|d| d.cells = 3, E::ReferenceShape);
    refuse(
        &|d| {
            d.cells = 0;
            d.nodes.truncate(1);
            d.slopes.truncate(1);
        },
        E::ReferenceShape,
    );
    refuse(
        &|d| {
            d.slopes[1].pop();
        },
        E::ReferenceShape,
    );
    let wide = r(1, u128::MAX)
        .multiply(&r(1, u128::MAX))
        .unwrap()
        .multiply(&r(1, 3))
        .unwrap();
    refuse(&|d| d.slopes[2][1][0] = wide.clone(), E::ReferenceWidth);
    // Mode 0 is `e_3`, frequency `k_3 = (2, 1, -1)`: `(1, 0, 0)` has `kappa · z = pi`.
    refuse(
        &|d| d.slopes[1][0] = [r(1, 1), r(0, 1), r(0, 1)],
        E::NotSolenoidal { node: 1, mode: 0 },
    );
    refuse(
        &|d| d.nodes[2][2][1] = r(1, 3),
        E::NotSolenoidal { node: 2, mode: 2 },
    );
    // Exactly solenoidal but not `U`: the unit mode `e_2` doubled.
    refuse(
        &|d| d.nodes[0][1] = d.nodes[0][1].clone().map(|x| x.add(&x).unwrap()),
        E::InitialMismatch,
    );
    let problem = problem();
    let other = SupportLattice::new(&other_problem(), 1).unwrap();
    assert_eq!(
        ReferenceCurve::new(&problem, &other, &base),
        Err(E::ReferenceMismatch)
    );
    let second = SupportLattice::new(&problem, 2).unwrap();
    assert_eq!(
        ReferenceCurve::new(&problem, &second, &base),
        Err(E::ReferenceMismatch)
    );
}

/// Unit lengths and `K = I`, so the weights of `m` are `m` itself; order 4
/// frozen at `v(0) = U`.
fn unit_lattice() -> (TerminalProblem3, ReferenceData) {
    use super::super::{AxisPressure3, FieldClass, ForcingConvention, GaugeRule, TerminalMode3};
    use crate::cartesian::{ExactRational3, InitialSineMode3, RationalTurn3};
    let q = |n| ExactRational3::new(n, 1).unwrap();
    let phase = RationalTurn3::new(0, 1).unwrap();
    let mode = |k, v| TerminalMode3::new(InitialSineMode3::new(k, v, phase), q(0));
    let axis = AxisPressure3::new(q(0), phase);
    let problem = TerminalProblem3::new(
        [q(1), q(1), q(1)],
        ExactRational3::new(1, 20).unwrap(),
        ExactRational3::new(1, 5).unwrap(),
        [
            mode([1, 0, 0], [q(0), q(1), q(0)]),
            mode([0, 1, 0], [q(0), q(0), q(1)]),
            mode([0, 0, 1], [q(1), q(0), q(0)]),
        ],
        [axis; 3],
        GaugeRule::MeanZero,
        ForcingConvention::StationaryLinearReference,
        FieldClass::Real,
    )
    .unwrap();
    let modes = reference_modes(4).unwrap();
    let row: Vec<[CertificateRational; 3]> = modes
        .iter()
        .map(|m| match m.iter().position(|x| *x == 1) {
            Some(j) if m.iter().map(|x| x.abs()).sum::<i32>() == 1 => {
                problem.modes()[j].sine().velocity().map(half)
            }
            _ => std::array::from_fn(|_| CertificateRational::zero()),
        })
        .collect();
    let zero = vec![std::array::from_fn(|_| CertificateRational::zero()); modes.len()];
    let data = ReferenceData {
        schema: REFERENCE_SCHEMA.into(),
        order: 4,
        cells: 1,
        time_degree: 3,
        time: r(1, 5),
        viscosity: r(1, 20),
        analytic_radius: r(1, 50),
        modes,
        nodes: vec![row; 2],
        slopes: vec![zero; 2],
        digest: [0; 32],
    };
    (problem, data)
}

/// The former iterator calculation, including the original limb narrowing.
fn narrow_dot_via_iterators(w: &[i128], z: &[CertificateRational; 3]) -> Option<i128> {
    let narrow = |limbs: &[u64]| {
        let mut n = limbs.len();
        while n != 0 && limbs[n - 1] == 0 {
            n -= 1;
        }
        (n <= 2).then(|| u128::from(limbs[0]) | u128::from(limbs[1]) << 64)
    };
    let parts: Vec<_> = z
        .iter()
        .map(|x| {
            Some((
                x.is_negative(),
                narrow(x.numerator().limbs())?,
                narrow(x.denominator().register().limbs())?,
            ))
        })
        .collect::<Option<_>>()?;
    let mut common = 1_u128;
    for (_, _, d) in &parts {
        common = common.checked_mul(d / gcd(common, *d))?;
    }
    let mut sum = 0_i128;
    for (w, (negative, n, d)) in w.iter().zip(parts) {
        let n = i128::try_from(n).ok()?;
        let scale = i128::try_from(common / d).ok()?;
        let term = w.checked_mul(n)?.checked_mul(scale)?;
        let term = if negative { term.checked_neg()? } else { term };
        sum = sum.checked_add(term)?;
    }
    Some(sum)
}

#[test]
fn narrow_dot_matches_iterator_on_slice_prefixes() {
    let values = [r(1, 6), r(-1, 10), r(1, 15)];
    let weights = [1, 1, -1, i128::MIN];
    for (len, expected) in [0, 5, 2, 0, 0].into_iter().enumerate() {
        let prefix = &weights[..len];
        assert_eq!(narrow_dot_via_iterators(prefix, &values), Some(expected));
        assert_eq!(narrow_dot(prefix, &values), Some(expected));
    }
}

#[test]
fn narrow_dot_matches_iterator_on_checked_arithmetic() {
    let unit = [r(1, 1), r(1, 1), r(1, 1)];
    let check = |name, weights: &[i128], values: &[CertificateRational; 3], expected| {
        assert_eq!(
            narrow_dot_via_iterators(weights, values),
            expected,
            "{name}"
        );
        assert_eq!(narrow_dot(weights, values), expected, "{name}");
    };
    let two_to_127 = 1_u128 << 127;
    for (name, values) in [
        ("second lcm update", [r(1, two_to_127), r(1, 3), r(1, 1)]),
        ("third lcm update", [r(1, two_to_127), r(1, 2), r(1, 3)]),
        (
            "wide numerator outside the visited prefix",
            [r(1, 1), r(1, 1), r(1 << 126, 1).multiply(&r(4, 1)).unwrap()],
        ),
        (
            "wide denominator outside the visited prefix",
            [
                r(1, 1),
                r(1, 1),
                r(1, two_to_127).multiply(&r(1, 2)).unwrap(),
            ],
        ),
    ] {
        for len in 0..=4 {
            check(name, &[0; 4][..len], &values, None);
        }
    }
    check(
        "numerator cast",
        &[0],
        &[r(i128::MIN, 1), r(1, 1), r(1, 1)],
        None,
    );
    let wide_common = [r(1, 1), r(1, two_to_127), r(1, 1)];
    check("unvisited scale cast", &[], &wide_common, Some(0));
    check("scale cast", &[0], &wide_common, None);
    check(
        "first multiply",
        &[i128::MAX],
        &[r(2, 1), r(1, 1), r(1, 1)],
        None,
    );
    check(
        "second multiply",
        &[i128::MAX],
        &[r(1, 1), r(1, 2), r(1, 1)],
        None,
    );
    check("signed minimum fits", &[i128::MIN], &unit, Some(i128::MIN));
    check(
        "checked negation",
        &[i128::MIN],
        &[r(-1, 1), r(1, 1), r(1, 1)],
        None,
    );
    check("prefix sum", &[i128::MAX, 1, -1], &unit, None);
    check(
        "exact cancellation",
        &[i128::MAX, -1, 1],
        &unit,
        Some(i128::MAX),
    );
}

/// Sets the slope of `m = (1, -2, 1)` at node 1 to `z 2^126` componentwise.
fn wide_slope(signs: [i128; 3]) -> Result<ReferenceCurve, CertificateRefusal> {
    let (problem, mut data) = unit_lattice();
    let mode = data.modes.iter().position(|m| *m == [1, -2, 1]).unwrap();
    data.slopes[1][mode] = signs.map(|s| r(s << 126, 1));
    let support = SupportLattice::new(&problem, 4).unwrap();
    ReferenceCurve::new(&problem, &support, &data)
}

#[test]
fn the_narrow_dot_never_wraps() {
    // `w = (1, -2, 1)`, `z = (1, -1, 1) 2^126`: the middle term is `i128::MIN`
    // before its negation, and the exact dot product is `2^128`.
    let mode = reference_modes(4)
        .unwrap()
        .iter()
        .position(|m| *m == [1, -2, 1])
        .unwrap();
    assert_eq!(
        wide_slope([1, -1, 1]).map(|_| ()),
        Err(CertificateRefusal::NotSolenoidal { node: 1, mode })
    );
    assert_eq!(
        narrow_dot(&[1, -2, 1], &[1, -1, 1].map(|s| r(s << 126, 1))),
        None
    );
    // `z = -(1, 1, 1) 2^126` overflows the same way and is exactly solenoidal:
    // the `CertificateRational` fallback admits it.
    assert!(wide_slope([-1, -1, -1]).is_ok());
}
