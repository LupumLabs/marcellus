use super::*;
use num_bigint::BigUint;
use num_rational::BigRational;
use proptest::prelude::*;

fn ratio(numerator: u64, denominator: u64) -> RawRatio {
    RawRatio {
        numerator,
        denominator,
    }
}

fn unit() -> StationaryWitness {
    StationaryWitness {
        parameters: Parameters {
            depth: ratio(1, 1),
            density: ratio(1, 1),
            viscosity: ratio(1, 1),
            gravity: ratio(1, 1),
            surface_tension: ratio(1, 1),
        },
        initial_radius: ratio(1, 1),
        initial_power: ratio(1, 1),
        korn: ratio(1, 1),
        defect_cap: ratio(1, 1),
        cap_forcing: ratio(1, 1),
        horizon: ratio(0, 1),
        radius_upper: ratio(1, 1),
        observation_norm_squared: ratio(1, 1),
        height_upper: ratio(1, 1),
        tolerance: ratio(2, 1),
    }
}

fn value(r: RawRatio) -> BigRational {
    BigRational::new(r.numerator.into(), r.denominator.into())
}

fn oracle(w: &StationaryWitness) -> Result<Accuracy, Stage> {
    let y0 = value(w.initial_radius);
    let q = value(w.initial_power);
    let c = value(w.cap_forcing);
    let density = value(w.parameters.density);
    let viscosity = value(w.parameters.viscosity);
    let gravity = value(w.parameters.gravity);
    let k = value(w.korn);
    let g = value(w.defect_cap);
    let t = value(w.horizon);
    let y = value(w.radius_upper);
    let h = value(w.height_upper);
    let n = value(w.observation_norm_squared);
    if q.pow(3) < y0.pow(4) {
        return Err(Stage::InitialPower);
    }
    if c.pow(3) * &density * &viscosity < k.pow(2) * g.pow(4) {
        return Err(Stage::CapForcing);
    }
    if y.pow(4) < (q + t * c).pow(3) {
        return Err(Stage::Radius);
    }
    if h.pow(2) * density * gravity < n * y.pow(2) {
        return Err(Stage::Height);
    }
    if h < value(w.tolerance) {
        Ok(Accuracy::BelowTolerance)
    } else {
        Ok(Accuracy::Inconclusive)
    }
}

#[test]
fn accepted_result_borrows_exact_complete_input() {
    let witness = unit();
    let checked = check_stationary(&witness).unwrap();
    assert!(std::ptr::eq(checked.witness(), &witness));
    assert_eq!(checked.height_upper(), witness.height_upper);
    assert_eq!(checked.radius_upper(), witness.radius_upper);
    assert_eq!(checked.accuracy(), Accuracy::BelowTolerance);
}

#[test]
fn strict_tolerance_and_over_tolerance_retain_valid_evidence() {
    let mut witness = unit();
    for tolerance in [ratio(1, 1), ratio(1, 2), ratio(0, 1)] {
        witness.tolerance = tolerance;
        let checked = check_stationary(&witness).unwrap();
        assert_eq!(checked.accuracy(), Accuracy::Inconclusive);
        assert_eq!(checked.height_upper(), ratio(1, 1));
    }
    witness.tolerance = ratio(3, 2);
    assert_eq!(
        check_stationary(&witness).unwrap().accuracy(),
        Accuracy::BelowTolerance
    );
}

#[test]
fn each_polynomial_witness_is_checked_in_order() {
    let mut witness = unit();
    witness.initial_power = ratio(0, 1);
    assert_eq!(
        check_stationary(&witness).unwrap_err(),
        Refusal::InvalidWitness(Stage::InitialPower)
    );
    witness.initial_power = ratio(1, 1);
    witness.cap_forcing = ratio(0, 1);
    assert_eq!(
        check_stationary(&witness).unwrap_err(),
        Refusal::InvalidWitness(Stage::CapForcing)
    );
    witness.cap_forcing = ratio(1, 1);
    witness.horizon = ratio(1, 1);
    assert_eq!(
        check_stationary(&witness).unwrap_err(),
        Refusal::InvalidWitness(Stage::Radius)
    );
    witness.radius_upper = ratio(2, 1);
    assert_eq!(
        check_stationary(&witness).unwrap_err(),
        Refusal::InvalidWitness(Stage::Height)
    );
    witness.height_upper = ratio(2, 1);
    assert_eq!(
        check_stationary(&witness).unwrap().accuracy(),
        Accuracy::Inconclusive
    );
}

#[test]
fn denominators_are_validated_before_polynomial_witnesses() {
    let mut witness = unit();
    witness.initial_power = ratio(0, 1);
    witness.tolerance.denominator = 0;
    assert_eq!(
        check_stationary(&witness).unwrap_err(),
        Refusal::ZeroDenominator(Field::Tolerance)
    );
    witness.parameters.depth = ratio(0, 0);
    assert_eq!(
        check_stationary(&witness).unwrap_err(),
        Refusal::ZeroDenominator(Field::Depth)
    );
}

#[test]
fn every_physical_parameter_must_be_positive() {
    for field in [
        Field::Depth,
        Field::Density,
        Field::Viscosity,
        Field::Gravity,
        Field::SurfaceTension,
    ] {
        let mut witness = unit();
        let target = match field {
            Field::Depth => &mut witness.parameters.depth,
            Field::Density => &mut witness.parameters.density,
            Field::Viscosity => &mut witness.parameters.viscosity,
            Field::Gravity => &mut witness.parameters.gravity,
            Field::SurfaceTension => &mut witness.parameters.surface_tension,
            _ => unreachable!(),
        };
        target.numerator = 0;
        assert_eq!(
            check_stationary(&witness).unwrap_err(),
            Refusal::NonPositiveParameter(field)
        );
    }
}

#[test]
fn zero_radius_and_zero_cap_are_valid_numeric_witnesses() {
    let mut witness = unit();
    witness.initial_radius = ratio(0, 1);
    witness.initial_power = ratio(0, 1);
    witness.defect_cap = ratio(0, 1);
    witness.cap_forcing = ratio(0, 1);
    witness.radius_upper = ratio(0, 1);
    witness.height_upper = ratio(0, 1);
    witness.horizon = ratio(u64::MAX, 1);
    assert_eq!(
        check_stationary(&witness).unwrap().accuracy(),
        Accuracy::BelowTolerance
    );
}

#[test]
fn nonzero_time_uses_all_terms_of_the_cubic() {
    let mut witness = unit();
    witness.initial_radius = ratio(0, 1);
    witness.initial_power = ratio(8, 1);
    witness.cap_forcing = ratio(19, 1);
    witness.horizon = ratio(1, 1);
    witness.radius_upper = ratio(11, 1);
    witness.height_upper = ratio(11, 1);
    // (8 + 19)^3 = 19683 > 11^4 = 14641, although 8^3 + 19^3 is smaller.
    assert_eq!(
        check_stationary(&witness).unwrap_err(),
        Refusal::InvalidWitness(Stage::Radius)
    );
    witness.radius_upper = ratio(12, 1);
    witness.height_upper = ratio(12, 1);
    assert!(check_stationary(&witness).is_ok());
}

#[test]
fn rational_radius_equality_keeps_every_denominator_and_cross_term() {
    let mut witness = unit();
    witness.initial_radius = ratio(0, 1);
    witness.initial_power = ratio(1, 27);
    witness.korn = ratio(1, 3);
    witness.defect_cap = ratio(1, 3);
    witness.cap_forcing = ratio(1, 9);
    witness.horizon = ratio(13, 9);
    witness.radius_upper = ratio(8, 27);
    witness.height_upper = ratio(8, 27);
    // q + T*c = 16/81 = (2/3)^4, while y = (2/3)^3.
    assert_eq!(
        check_stationary(&witness).unwrap().accuracy(),
        Accuracy::BelowTolerance
    );
    witness.radius_upper = ratio(8, 28);
    assert_eq!(
        check_stationary(&witness).unwrap_err(),
        Refusal::InvalidWitness(Stage::Radius)
    );
}

#[test]
fn unreduced_ratios_and_full_width_words_remain_exact() {
    let mut witness = unit();
    let maximum = ratio(u64::MAX, u64::MAX);
    witness.parameters = Parameters {
        depth: maximum,
        density: maximum,
        viscosity: maximum,
        gravity: maximum,
        surface_tension: maximum,
    };
    witness.initial_radius = maximum;
    witness.initial_power = maximum;
    witness.korn = maximum;
    witness.defect_cap = maximum;
    witness.cap_forcing = maximum;
    witness.horizon = ratio(0, u64::MAX);
    witness.radius_upper = maximum;
    witness.observation_norm_squared = maximum;
    witness.height_upper = maximum;
    witness.tolerance = maximum;
    assert_eq!(
        check_stationary(&witness).unwrap().accuracy(),
        Accuracy::Inconclusive
    );
}

fn register_value(r: &Natural) -> BigUint {
    let mut result = BigUint::from(0_u8);
    for limb in r.limbs().iter().rev() {
        result = (result << 64) + BigUint::from(*limb);
    }
    result
}

#[test]
fn maximum_product_and_overflowing_addition_keep_all_limbs() {
    let actual = product([u64::MAX; 14], Stage::Radius).unwrap();
    assert_eq!(register_value(&actual), BigUint::from(u64::MAX).pow(14));
    let maximum = Natural::from_limbs([u64::MAX; 16]);
    let mut words = [0; 16];
    words[0] = 1;
    let one = Natural::from_limbs(words);
    assert_eq!(
        add(&maximum, &one, Stage::Radius),
        Err(Refusal::ArithmeticCapacity(Stage::Radius))
    );
    assert_eq!(maximum.limbs(), &[u64::MAX; 16]);
}

proptest! {
    #[test]
    fn bounded_word_products_match_independent_big_integers(factors in any::<[u64; 14]>()) {
        let wanted: BigUint = factors.iter().map(|word| BigUint::from(*word)).product();
        let actual = product(factors, Stage::Radius).unwrap();
        prop_assert_eq!(register_value(&actual), wanted);
    }

    #[test]
    fn checker_matches_independent_rational_inequalities(words in any::<[(u64, u64); 13]>()) {
        let mut witness = unit();
        let r = words.map(|(n, d)| ratio(n, d.max(1)));
        witness.parameters.density = ratio(r[0].numerator.max(1), r[0].denominator);
        witness.parameters.viscosity = ratio(r[1].numerator.max(1), r[1].denominator);
        witness.parameters.gravity = ratio(r[2].numerator.max(1), r[2].denominator);
        witness.initial_radius = r[3];
        witness.initial_power = r[4];
        witness.korn = r[5];
        witness.defect_cap = r[6];
        witness.cap_forcing = r[7];
        witness.horizon = r[8];
        witness.radius_upper = r[9];
        witness.observation_norm_squared = r[10];
        witness.height_upper = r[11];
        witness.tolerance = r[12];
        match oracle(&witness) {
            Ok(accuracy) => prop_assert_eq!(check_stationary(&witness).unwrap().accuracy(), accuracy),
            Err(stage) => prop_assert_eq!(check_stationary(&witness).unwrap_err(), Refusal::InvalidWitness(stage)),
        }
    }
}
