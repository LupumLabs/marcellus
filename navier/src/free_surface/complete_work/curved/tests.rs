use super::field::RationalField as R;
use super::polynomial::{Polynomial, checked, natural128};
use super::*;

fn input() -> TestInput {
    let mut coefficients = [Signed128 {
        negative: false,
        magnitude: 0,
    }; 9];
    coefficients[0].magnitude = 1;
    TestInput {
        denominator: 1,
        coefficients,
    }
}

fn mono(powers: [u8; 6], negative: bool, scale: CoefficientScale) -> R {
    R::polynomial(
        Polynomial::monomial(powers, Signed::from_parts(negative, natural128(1)), scale).unwrap(),
    )
}

#[test]
fn flux_constant_tamper_passes_derivative_but_fails_top_identity() {
    let mut built = action::build(&input(), WorkLimit::DEFAULT).unwrap();
    let changed = built.kernel.add(&built.flux[0], &R::one()).unwrap();
    let derivative = built.kernel.partial(&changed, 2).unwrap();
    built
        .kernel
        .require_equal(
            &derivative,
            &built.reference_force[0].negate(),
            Identity::FluxDerivative(0),
        )
        .unwrap();
    assert_eq!(
        built.kernel.require_equal(
            &changed.at_depth(true).unwrap(),
            &built.reference_top[0].negate(),
            Identity::FluxTop(0)
        ),
        Err(Refusal::Identity(Identity::FluxTop(0)))
    );
}

#[test]
fn omitting_auxiliary_top_traction_is_detected() {
    let mut built = action::build(&input(), WorkLimit::DEFAULT).unwrap();
    let without_top = built.reference_force[2].primitive_to_top().unwrap();
    let derivative = built.kernel.partial(&without_top, 2).unwrap();
    built
        .kernel
        .require_equal(
            &derivative,
            &built.reference_force[2].negate(),
            Identity::FluxDerivative(2),
        )
        .unwrap();
    assert_eq!(
        built.kernel.require_equal(
            &without_top.at_depth(true).unwrap(),
            &built.reference_top[2].negate(),
            Identity::FluxTop(2)
        ),
        Err(Refusal::Identity(Identity::FluxTop(2)))
    );
}

#[test]
fn acceleration_matches_independent_ale_chain_rule_and_mesh_omission_is_nonzero() {
    let mut built = action::build(&input(), WorkLimit::DEFAULT).unwrap();
    let k = &mut built.kernel;
    let scale = CoefficientScale {
        powers: [0, 1, 0, 0],
    };
    // r*eta_x/J, r*eta_y/J; D_z=J^-1*d_r.
    let mut x = mono([0, 1, 1, 0, 1, 1], true, scale);
    x.power = 1;
    let mut y = mono([1, 0, 0, 1, 1, 1], true, scale);
    y.power = 1;
    let factors = [x, y, k.inverse_jacobian()];
    let mesh = mono([1, 1, 0, 0, 1, 0], false, scale);
    let relative = [
        built.candidate[0].clone(),
        built.candidate[1].clone(),
        k.subtract(&built.candidate[2], &mesh).unwrap(),
    ];
    for component in 0..3 {
        let u = &built.candidate[component];
        let gradient = [
            k.physical_partial(u, 0, &factors).unwrap(),
            k.physical_partial(u, 1, &factors).unwrap(),
            k.physical_partial(u, 2, &factors).unwrap(),
        ];
        let reference_time_derivative = k.partial(u, 3).unwrap();
        let transport = k.dot(&gradient, &relative).unwrap();
        let direct = k.add(&reference_time_derivative, &transport).unwrap();
        assert!(
            k.subtract(&direct, &built.acceleration[component])
                .unwrap()
                .numerator
                .terms
                .is_empty()
        );
        let wrong_transport = k.dot(&gradient, &built.candidate).unwrap();
        let without_mesh = k.add(&reference_time_derivative, &wrong_transport).unwrap();
        assert!(
            !k.subtract(&without_mesh, &built.acceleration[component])
                .unwrap()
                .numerator
                .terms
                .is_empty()
        );
    }
}

#[test]
fn energy_counts_each_off_diagonal_twice() {
    let mut built = action::build(&input(), WorkLimit::DEFAULT).unwrap();
    let k = &mut built.kernel;
    let e = &built.strain;
    let diagonal = [e[0][0].clone(), e[1][1].clone(), e[2][2].clone()];
    let off_diagonal = [e[0][1].clone(), e[0][2].clone(), e[1][2].clone()];
    let diagonal_square = k.dot(&diagonal, &diagonal).unwrap();
    let off_square = k.dot(&off_diagonal, &off_diagonal).unwrap();
    let full = k
        .add(&diagonal_square, &off_square.scale_word(2).unwrap())
        .unwrap();
    let eta = mono(
        [1, 1, 0, 0, 0, 1],
        false,
        CoefficientScale {
            powers: [0, 1, 0, 0],
        },
    );
    let jac = k.add(&R::one(), &eta).unwrap();
    let energy = k.multiply(&jac, &full).unwrap().scale_word(2).unwrap();
    assert!(
        k.subtract(&energy, &built.energy)
            .unwrap()
            .numerator
            .terms
            .is_empty()
    );
    let missing_copy = k.add(&diagonal_square, &off_square).unwrap();
    let wrong = k
        .multiply(&jac, &missing_copy)
        .unwrap()
        .scale_word(2)
        .unwrap();
    assert!(
        !k.subtract(&wrong, &built.energy)
            .unwrap()
            .numerator
            .terms
            .is_empty()
    );
}

#[test]
fn sine_reductions_and_derivatives_are_exact() {
    let sx = Polynomial::variable(2);
    let sy = Polynomial::variable(3);
    let cx = Polynomial::variable(0);
    let cy = Polynomial::variable(1);
    let one = Polynomial::word(1);
    let d = natural128(1);
    let identity_x = sx
        .times(&sx)
        .unwrap()
        .add(&cx.times(&cx).unwrap(), &d)
        .unwrap();
    let difference = identity_x.add(&one.negate(), &d).unwrap();
    assert!(difference.terms.is_empty());
    let both = sx.times(&sy).unwrap();
    let actual = both.times(&both).unwrap();
    let x = one.add(&cx.times(&cx).unwrap().negate(), &d).unwrap();
    let y = one.add(&cy.times(&cy).unwrap().negate(), &d).unwrap();
    assert!(
        actual
            .add(&x.times(&y).unwrap().negate(), &d)
            .unwrap()
            .terms
            .is_empty()
    );
    assert!(
        sx.partial(0)
            .unwrap()
            .add(&cx.negate(), &d)
            .unwrap()
            .terms
            .is_empty()
    );
}

#[test]
fn internal_capacity_and_bandwidth_refusals_are_typed() {
    let largest = Natural::from_limbs([u64::MAX; 64]);
    let p = Polynomial::monomial([0; 6], Signed::positive(largest), CoefficientScale::ONE).unwrap();
    assert!(matches!(
        p.times(&Polynomial::word(2)),
        Err(Refusal::ArithmeticCapacity(Stage::Polynomial))
    ));
    assert!(matches!(
        Polynomial::monomial(
            [13, 0, 0, 0, 0, 0],
            Signed::positive(natural128(1)),
            CoefficientScale::ONE
        ),
        Err(Refusal::PolynomialBandwidth)
    ));
    assert!(matches!(
        checked(Err::<Natural, _>(arithmetic::Capacity)),
        Err(Refusal::ArithmeticCapacity(Stage::Polynomial))
    ));
}
