use navier::cartesian::{
    Axis, Boundary, GradientDefectClaim, GradientDefectError, GradientDefectWitness,
    GradientWalkStep::{Forward, Reverse},
    Grid2, GridLimits, Projection2,
};
use num_bigint::BigInt;
use num_rational::BigRational;
use proptest::prelude::*;

const LARGE: i64 = 1 << 53;

fn ratio(numerator: i64, denominator: i64) -> BigRational {
    BigRational::new(numerator.into(), denominator.into())
}

fn projection(shape: [usize; 2], lengths: [f64; 2], boundaries: [Boundary; 2]) -> Projection2 {
    let grid = Grid2::new(
        shape,
        lengths,
        boundaries,
        GridLimits {
            cells: 32,
            faces: 64,
        },
    )
    .unwrap();
    Projection2::new(grid).unwrap()
}

#[test]
fn square_rounding_defect_has_sharp_quarter_tolerance() {
    let op = projection([2, 2], [2.0, 2.0], [Boundary::Insulated; 2]);
    let gradient = op
        .potential(vec![0.0, LARGE as f64, 0.0, -1.0])
        .unwrap()
        .gradient()
        .unwrap();
    assert_eq!(
        gradient.as_slice(),
        [LARGE as f64, 0.0, -(LARGE as f64), -1.0]
    );
    let clockwise = [Forward(0), Forward(2), Reverse(3), Reverse(1)];
    let counterclockwise = [Forward(1), Forward(3), Reverse(2), Reverse(0)];
    let weights = [1.0; 4];
    let quarter = ratio(1, 4);
    let pressure = [
        ratio(0, 1),
        ratio(4 * LARGE - 1, 4),
        quarter.clone(),
        ratio(-1, 2),
    ];
    let receipt = gradient
        .certify_defect(
            &quarter,
            &weights,
            GradientDefectWitness::Potential(&pressure),
        )
        .unwrap();
    assert_eq!(receipt.claim(), GradientDefectClaim::Within);
    assert!(std::ptr::eq(receipt.gradient(), &gradient));
    assert!(std::ptr::eq(receipt.tolerance(), &quarter));
    assert!(std::ptr::eq(receipt.weights(), weights.as_slice()));
    assert_eq!(
        gradient
            .certify_defect(
                &quarter,
                &weights,
                GradientDefectWitness::Circulation(&clockwise)
            )
            .unwrap_err(),
        GradientDefectError::InsufficientCirculation
    );
    for walk in [&clockwise, &counterclockwise] {
        let eighth = ratio(1, 8);
        assert_eq!(
            gradient
                .certify_defect(&eighth, &weights, GradientDefectWitness::Circulation(walk))
                .unwrap()
                .claim(),
            GradientDefectClaim::Outside
        );
    }
    let tightened_face = [1.0, 1.0, 1.0, 0.5];
    assert_eq!(
        gradient
            .certify_defect(
                &quarter,
                &tightened_face,
                GradientDefectWitness::Potential(&pressure),
            )
            .unwrap_err(),
        GradientDefectError::PressureResidual { face: 3 }
    );
    assert_eq!(
        gradient
            .certify_defect(
                &quarter,
                &tightened_face,
                GradientDefectWitness::Circulation(&clockwise),
            )
            .unwrap()
            .claim(),
        GradientDefectClaim::Outside
    );
}

#[test]
fn joined_native_squares_exceed_each_plaquette_bound() {
    let op = projection([3, 2], [3.0, 2.0], [Boundary::Insulated; 2]);
    let gradient = op
        .potential(vec![0.0, 0.0, 1.0, -1.0, LARGE as f64, -(LARGE as f64)])
        .unwrap()
        .gradient()
        .unwrap();
    let left = [Forward(0), Forward(3), Reverse(5), Reverse(1)];
    let right = [Forward(2), Forward(4), Reverse(6), Reverse(3)];
    let outside = [
        Forward(0),
        Forward(2),
        Forward(4),
        Reverse(6),
        Reverse(5),
        Reverse(1),
    ];
    let weights = [1.0; 7];
    let quarter = ratio(1, 4);
    for walk in [&left, &right] {
        assert_eq!(
            gradient
                .certify_defect(&quarter, &weights, GradientDefectWitness::Circulation(walk))
                .unwrap_err(),
            GradientDefectError::InsufficientCirculation
        );
    }
    assert_eq!(
        gradient
            .certify_defect(
                &quarter,
                &weights,
                GradientDefectWitness::Circulation(&outside)
            )
            .unwrap()
            .claim(),
        GradientDefectClaim::Outside
    );
    let pressure = [
        ratio(0, 1),
        ratio(-1, 3),
        ratio(1, 3),
        ratio(-2, 3),
        ratio(3 * LARGE - 1, 3),
        ratio(-LARGE, 1),
    ];
    assert_eq!(
        gradient
            .certify_defect(
                &ratio(1, 3),
                &weights,
                GradientDefectWitness::Potential(&pressure)
            )
            .unwrap()
            .claim(),
        GradientDefectClaim::Within
    );
}

#[test]
fn periodic_cycle_can_prove_a_defect_without_any_plaquettes() {
    let op = projection(
        [3, 1],
        [6.0, 1.0],
        [Boundary::Periodic, Boundary::Insulated],
    );
    assert_eq!(op.inverse_spacing(Axis::X), Some(0.5));
    let gradient = op
        .potential(vec![0.0, LARGE as f64, -1.0])
        .unwrap()
        .gradient()
        .unwrap();
    let walk = [Forward(0), Forward(1), Forward(2)];
    assert_eq!(
        gradient
            .certify_defect(
                &ratio(1, 4),
                &[1.0; 3],
                GradientDefectWitness::Circulation(&walk)
            )
            .unwrap()
            .claim(),
        GradientDefectClaim::Outside
    );
}

#[test]
fn anisotropic_grid_circulation_is_checked_in_pressure_coordinates() {
    let op = projection([2, 2], [2.0, 4.0], [Boundary::Insulated; 2]);
    let gradient = op
        .potential(vec![0.0, 1.0, 2.0, 4.0])
        .unwrap()
        .gradient()
        .unwrap();
    assert_eq!(gradient.as_slice(), [1.0, 1.0, 1.5, 2.0]);
    let square = [Forward(0), Forward(2), Reverse(3), Reverse(1)];
    let pressure = [ratio(0, 1), ratio(1, 1), ratio(2, 1), ratio(4, 1)];
    let zero = ratio(0, 1);
    let weights = [1.0; 4];
    assert_eq!(
        gradient
            .certify_defect(&zero, &weights, GradientDefectWitness::Circulation(&square))
            .unwrap_err(),
        GradientDefectError::InsufficientCirculation
    );
    assert_eq!(
        gradient
            .certify_defect(&zero, &weights, GradientDefectWitness::Potential(&pressure))
            .unwrap()
            .claim(),
        GradientDefectClaim::Within
    );
}

#[test]
fn spacing_is_decoded_before_division() {
    let op = projection([2, 1], [6.0, 1.0], [Boundary::Insulated; 2]);
    let gradient = op.potential(vec![0.0, 3.0]).unwrap().gradient().unwrap();
    let inverse = op.inverse_spacing(Axis::X).unwrap();
    assert_eq!(gradient.as_slice()[0] / inverse, 3.0);
    let rounded_pressure = [ratio(0, 1), ratio(3, 1)];
    let exact_pressure = [
        ratio(0, 1),
        BigRational::from_float(gradient.as_slice()[0]).unwrap()
            / BigRational::from_float(inverse).unwrap(),
    ];
    assert_eq!(
        gradient
            .certify_defect(
                &ratio(0, 1),
                &[1.0],
                GradientDefectWitness::Potential(&rounded_pressure)
            )
            .unwrap_err(),
        GradientDefectError::PressureResidual { face: 0 }
    );
    assert_eq!(
        gradient
            .certify_defect(
                &ratio(0, 1),
                &[1.0],
                GradientDefectWitness::Potential(&exact_pressure)
            )
            .unwrap()
            .claim(),
        GradientDefectClaim::Within
    );
}

#[test]
fn nearby_fibonacci_ratios_compare_on_a_bounded_stack() {
    let mut previous = BigInt::from(0);
    let mut current = BigInt::from(1);
    for _ in 0..5800 {
        let next = &previous + &current;
        previous = current;
        current = next;
    }
    let next = &previous + &current;
    assert!(next.bits() <= 4096);
    assert_eq!(&current * &current - &previous * &next, BigInt::from(1));
    let residual = BigRational::new(current.clone(), previous);
    let tolerance = BigRational::new(next, current);

    std::thread::Builder::new()
        .stack_size(512 * 1024)
        .spawn(move || {
            let op = projection([2, 1], [2.0, 1.0], [Boundary::Insulated; 2]);
            let gradient = op.potential(vec![0.0; 2]).unwrap().gradient().unwrap();
            let pressure = [ratio(0, 1), residual.clone()];
            let witness = GradientDefectWitness::Potential(&pressure);
            assert_eq!(
                gradient
                    .certify_defect(&tolerance, &[1.0], witness)
                    .unwrap_err(),
                GradientDefectError::PressureResidual { face: 0 }
            );
            assert_eq!(
                gradient
                    .certify_defect(&residual, &[1.0], witness)
                    .unwrap()
                    .claim(),
                GradientDefectClaim::Within
            );
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn rejects_malformed_inputs_before_certifying() {
    let op = projection([2, 2], [2.0, 2.0], [Boundary::Insulated; 2]);
    let gradient = op.potential(vec![0.0; 4]).unwrap().gradient().unwrap();
    let zero = ratio(0, 1);
    let weights = [1.0; 4];
    for (walk, expected) in [
        (
            &[][..],
            GradientDefectError::WalkLength {
                maximum: 4,
                actual: 0,
            },
        ),
        (
            &[Forward(7)][..],
            GradientDefectError::WalkFace { step: 0, face: 7 },
        ),
        (
            &[Forward(0), Forward(3)][..],
            GradientDefectError::WalkDiscontinuity { step: 1 },
        ),
        (&[Forward(0)][..], GradientDefectError::OpenWalk),
        (
            &[Forward(0), Reverse(0)][..],
            GradientDefectError::InsufficientCirculation,
        ),
    ] {
        assert_eq!(
            gradient
                .certify_defect(&zero, &weights, GradientDefectWitness::Circulation(walk))
                .unwrap_err(),
            expected
        );
    }
    let invalid = BigRational::new_raw(1.into(), 0.into());
    let mut pressure = std::array::from_fn::<_, 4, _>(|_| zero.clone());
    let witness = GradientDefectWitness::Potential(&pressure);
    assert_eq!(
        gradient
            .certify_defect(&invalid, &weights, witness)
            .unwrap_err(),
        GradientDefectError::Tolerance
    );
    let oversized = BigRational::new_raw(BigInt::from(1) << 4096, 1.into());
    assert_eq!(
        gradient
            .certify_defect(&oversized, &weights, witness)
            .unwrap_err(),
        GradientDefectError::Tolerance
    );
    assert_eq!(
        gradient
            .certify_defect(&zero, &[1.0, 1.0, f64::NAN, 1.0], witness)
            .unwrap_err(),
        GradientDefectError::Weight { face: 2 }
    );
    pressure[2] = invalid;
    assert_eq!(
        gradient
            .certify_defect(&zero, &weights, GradientDefectWitness::Potential(&pressure))
            .unwrap_err(),
        GradientDefectError::Pressure { cell: 2 }
    );
}

proptest! {
    #[test]
    fn integer_differences_on_unit_grid_certify_exactly(words in prop::array::uniform8(any::<i16>())) {
        let op = projection([3, 3], [3.0, 3.0], [Boundary::Periodic; 2]);
        let input = std::iter::once(0).chain(words);
        let gradient = op
            .potential(input.clone().map(f64::from).collect())
            .unwrap()
            .gradient()
            .unwrap();
        let pressure: Vec<_> = input.map(|value| ratio(i64::from(value), 1)).collect();
        prop_assert_eq!(
            gradient
                .certify_defect(&ratio(0, 1), &[1.0; 18], GradientDefectWitness::Potential(&pressure))
                .unwrap()
                .claim(),
            GradientDefectClaim::Within
        );
    }
}
