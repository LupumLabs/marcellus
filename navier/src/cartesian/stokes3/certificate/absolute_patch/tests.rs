use super::super::reference::{reference_modes, tests::frozen};
use super::super::tests::{big, other_problem, problem, r, surface};
use super::*;
use crate::cartesian::{Axis3, PatchOrientation3, PeriodicPatch3, SupportLattice, TurnSpan3};

fn t(numerator: u32, denominator: u32) -> RationalTurn3 {
    RationalTurn3::new(numerator, denominator).unwrap()
}

#[test]
fn preparation_refuses_130_nonzero_signed_modes() {
    let problem = problem();
    let mut data = frozen(1);
    data.order = 5;
    data.modes = reference_modes(data.order).unwrap();
    let support = SupportLattice::new(&problem, data.order).unwrap();
    let zero = std::array::from_fn(|_| Rational::zero());
    for row in data.nodes.iter_mut().chain(&mut data.slopes) {
        row.resize(data.modes.len(), zero.clone());
    }

    let [lx, ly, _] = problem.lengths().map(Rational::exact);
    for (mode, amplitude) in data.modes.iter().zip(&mut data.nodes[1]).take(65) {
        let [kx, ky, _] = support.matrix().map(|row| {
            row.into_iter()
                .zip(mode)
                .map(|(entry, &index)| entry * i64::from(index))
                .sum::<i64>()
        });
        // The physical wavevector is proportional to (kx/Lx, ky/Ly, kz/Lz).
        *amplitude = if kx == 0 && ky == 0 {
            [Rational::integer(1), Rational::zero(), Rational::zero()]
        } else {
            [
                lx.multiply(&Rational::integer(ky)).unwrap(),
                ly.multiply(&Rational::integer(-kx)).unwrap(),
                Rational::zero(),
            ]
        };
    }
    assert_eq!(
        data.nodes[1]
            .iter()
            .filter(|row| row.iter().any(|entry| !entry.is_zero()))
            .count(),
        65
    );

    let curve = ReferenceCurve::new(&problem, &support, &data).unwrap();
    assert_eq!(
        AbsolutePatchReference::new(&problem, &curve).err(),
        Some(CertificateRefusal::AbsolutePatchWork)
    );
}

#[test]
fn pressure_keeps_signed_output_modes_outside_velocity_support() {
    let frame = Frame {
        matrix: [[514, 0, 0], [0, 1, 0], [0, 0, 1]],
        phases: [turn(t(1, 7)), turn(t(1, 3)), turn(t(0, 1))],
        inverse_lengths: [r(1, 2), r(1, 1), r(1, 1)],
    };
    let velocity = [
        VelocityMode {
            index: [1, 0, 0],
            amplitude: [r(0, 1), r(-1, 1), r(0, 1)],
        },
        VelocityMode {
            index: [-1, 0, 0],
            amplitude: [r(0, 1), r(1, 1), r(0, 1)],
        },
        VelocityMode {
            index: [0, 1, 0],
            amplitude: [r(-1, 1), r(0, 1), r(0, 1)],
        },
        VelocityMode {
            index: [0, -1, 0],
            amplitude: [r(1, 1), r(0, 1), r(0, 1)],
        },
    ];
    let pressure = pressure::convective(&frame, &velocity).unwrap();
    assert_eq!(pressure.len(), 4);
    let plus = pressure
        .iter()
        .find(|m| m.frequency == [514, 1, 0])
        .unwrap();
    let minus = pressure
        .iter()
        .find(|m| m.frequency == [-514, -1, 0])
        .unwrap();
    assert_eq!(plus.amplitude, r(257, 33025));
    assert_eq!(minus.amplitude, plus.amplitude);
    assert_eq!(plus.phase, turn(t(10, 21)));
    assert_eq!(minus.phase, turn(t(11, 21)));
}

#[test]
fn exact_group_cancellation_survives_multiple_integer_limbs() {
    let large = Rational::from_dyadic(false, 1, 255).unwrap();
    let a = large.negate();
    let b = large.multiply(&r(1, 3)).unwrap();
    let c = b.clone();
    let last = b.clone();
    let coefficients = [a, b, c, last]
        .each_ref()
        .map(|x| radix::Coefficient::new(x).unwrap());
    let sum = radix::merge(&coefficients).unwrap();
    assert!(sum.is_zero());
    assert_eq!(sum.product([-10, 13]).unwrap(), [0, 0]);
}

#[test]
fn mixed_sign_group_products_round_outward_after_multi_limb_replay() {
    let values = [r(1, 3 << 80), r(-1, 2)];
    let coefficients = values
        .each_ref()
        .map(|value| radix::Coefficient::new(value).unwrap());
    let exact = values.iter().map(big).sum::<BigRational>();
    let sum = radix::merge(&coefficients).unwrap();
    let lower = (&exact * BigInt::from(13)).floor().to_integer();
    let upper = (&exact * BigInt::from(-10)).ceil().to_integer();
    let [lo, hi] = sum.product([-10, 13]).unwrap();
    assert_eq!([BigInt::from(lo), BigInt::from(hi)], [lower, upper]);
    assert_eq!([lo, hi], [-7, 5]);
}

#[test]
fn a_bound_wider_than_requested_still_encloses_the_same_signed_patch() {
    let problem = problem();
    let curve = ReferenceCurve::new(
        &problem,
        &SupportLattice::new(&problem, 1).unwrap(),
        &frozen(1),
    )
    .unwrap();
    let reference = AbsolutePatchReference::new(&problem, &curve).unwrap();
    let patch = surface(&problem, Axis3::Z);
    let wide = reference.enclose(&patch, &r(1, 10_u128.pow(20))).unwrap();
    let tight = reference.enclose(&patch, &r(1, 10_u128.pow(9))).unwrap();
    assert!(!wide.within_requested_width());
    assert!(tight.within_requested_width());
    assert_eq!(wide.bounds(), tight.bounds());
    let reverse = reference
        .enclose(&patch.reversed(), &r(1, 10_u128.pow(9)))
        .unwrap();
    assert_eq!(
        reverse.bounds(),
        &tight
            .bounds()
            .each_ref()
            .map(|[lo, hi]| [hi.negate(), lo.negate()])
    );
    assert_eq!(
        reverse.half_diagonal_squared(),
        tight.half_diagonal_squared()
    );
    let foreign = surface(&other_problem(), Axis3::Z);
    assert_eq!(
        reference.enclose(&foreign, &r(1, 1)).err(),
        Some(CertificateRefusal::ProblemMismatch)
    );
    assert_eq!(
        reference.enclose(&patch, &r(0, 1)).err(),
        Some(CertificateRefusal::NonPositivePatchWidth)
    );
}

#[test]
fn full_turns_cancel_every_nonconstant_tangential_harmonic() {
    let problem = problem();
    let curve = ReferenceCurve::new(
        &problem,
        &SupportLattice::new(&problem, 1).unwrap(),
        &frozen(1),
    )
    .unwrap();
    let reference = AbsolutePatchReference::new(&problem, &curve).unwrap();
    let patch = PeriodicPatch3::new(
        Axis3::X,
        PatchOrientation3::Positive,
        t(3, 7),
        [t(6, 7), t(8, 9)],
        [TurnSpan3::new(1, 1).unwrap(); 2],
    );
    let patch = SharpSurface3::new(&problem, patch).unwrap();
    let result = reference.enclose(&patch, &r(1, 1_000_000)).unwrap();
    // Viscous terms and tangential pressure harmonics integrate to zero.
    // The prescribed axial wave survives on the normal.
    assert_eq!(
        result.bounds()[1..],
        [[r(0, 1), r(0, 1)], [r(0, 1), r(0, 1)]]
    );
    assert!(result.bounds()[0][0].compare(&r(1, 1)).unwrap().is_gt());
    assert!(result.bounds()[0][1].compare(&r(6, 5)).unwrap().is_lt());
}
