#![cfg(feature = "simulation")]

use navier::free_surface::complete_work::curved::{
    ExactField, Refusal, Signed128, TestInput, WorkLimit, check_action,
};
use num_bigint::BigInt;
use num_rational::BigRational;

fn fixture() -> TestInput {
    let signed = |negative, magnitude| Signed128 {
        negative,
        magnitude,
    };
    TestInput {
        denominator: 11695680632858486397344388048556286087,
        coefficients: [
            signed(false, 1476460318847011837480061828686346368),
            signed(true, 6327416483935705111741063443356389200),
            signed(false, 4390701137137464033200426847222365880),
            signed(true, 1265411994908386957932425825212793280),
            signed(false, 438832724491880168051682412879086540),
            signed(true, 89896532700971925641987094036696480),
            signed(false, 20254451891542225772326944572980440),
            signed(true, 2803336503219405276971074168930560),
            signed(false, 306821487736340756528113770895890),
        ],
    }
}

fn integer(words: &[u64; 64]) -> BigInt {
    words
        .iter()
        .rev()
        .fold(BigInt::from(0), |value, word| (value << 64) + word)
}

struct Expected {
    power: u8,
    terms: Vec<([u8; 6], BigRational)>,
}

// A test-only reader for the fixed reference-data schema. No producer script is
// loaded or executed, and these comparisons are regression evidence only.
fn reference(mut text: &str) -> (Expected, &str) {
    text = text.strip_prefix("{\"denominator_power\":").unwrap();
    let (power, rest) = text.split_once(',').unwrap();
    let power = power.parse().unwrap();
    text = rest.strip_prefix("\"numerator\":[").unwrap();
    let mut terms = Vec::new();
    loop {
        if let Some(rest) = text.strip_prefix("]}") {
            return (Expected { power, terms }, rest);
        }
        text = text.strip_prefix("[[").unwrap();
        let (powers, rest) = text.split_once("],\"").unwrap();
        let mut key = [0; 6];
        for (i, value) in powers.split(',').enumerate() {
            key[i] = value.parse().unwrap();
        }
        let (coefficient, rest) = rest.split_once("\"]").unwrap();
        let (n, d) = coefficient.split_once('/').unwrap_or((coefficient, "1"));
        terms.push((
            key,
            BigRational::new(n.parse().unwrap(), d.parse().unwrap()),
        ));
        text = rest.strip_prefix(',').unwrap_or(rest);
    }
}

fn equal_reference(actual: &ExactField, expected: &Expected) {
    assert_eq!(actual.jacobian_power(), expected.power);
    assert_eq!(actual.term_count(), expected.terms.len());
    let denominator = integer(actual.coefficient_denominator());
    for (term, (powers, coefficient)) in actual.terms().iter().zip(&expected.terms) {
        assert_eq!(term.powers(), *powers);
        let magnitude = integer(term.magnitude());
        let numerator = if term.negative() {
            -magnitude
        } else {
            magnitude
        };
        assert_eq!(
            BigRational::new(numerator, denominator.clone()),
            *coefficient,
            "powers={powers:?}"
        );
    }
}

fn normalized(field: &ExactField) -> Expected {
    let denominator = integer(field.coefficient_denominator());
    Expected {
        power: field.jacobian_power(),
        terms: field
            .terms()
            .iter()
            .map(|term| {
                let magnitude = integer(term.magnitude());
                let numerator = if term.negative() {
                    -magnitude
                } else {
                    magnitude
                };
                (
                    term.powers(),
                    BigRational::new(numerator, denominator.clone()),
                )
            })
            .collect(),
    }
}

#[test]
fn exact_fixed_fixture_reconstructs_full_flux_and_action() {
    let input = fixture();
    let result = check_action(&input, WorkLimit::DEFAULT).unwrap();
    assert!(std::ptr::eq(result.input(), &input));
    let source = include_str!("fixtures/curved-work/reference-integrands.json");
    let mut flux = source.strip_prefix("{\"H\":[").unwrap();
    for component in result.flux() {
        let (expected, rest) = reference(flux);
        equal_reference(component, &expected);
        flux = rest.strip_prefix(',').unwrap_or(rest);
    }
    for (name, field) in [
        ("M", result.minorant_integrand()),
        ("D", result.energy_integrand()),
        ("L", result.action_integrand()),
    ] {
        let marker = format!("\"{name}\":");
        let (_, data) = source.split_once(&marker).unwrap();
        equal_reference(field, &reference(data).0);
    }
    println!("fixture coefficient pairs: {}", result.coefficient_pairs());
    println!(
        "flux terms: {:?}",
        result.flux().each_ref().map(|f| f.term_count())
    );
    let mut fields = Vec::new();
    fields.extend(result.candidate());
    fields.extend(result.initial_state());
    fields.extend(result.test());
    for row in result.strain() {
        fields.extend(row);
    }
    fields.extend(result.acceleration());
    fields.extend(result.force());
    fields.extend(result.cartesian_load_density());
    fields.push(result.auxiliary_pressure());
    fields.extend(result.bulk_residual());
    fields.extend(result.reference_force());
    fields.extend(result.reference_top());
    fields.extend(result.flux());
    fields.extend([
        result.energy_integrand(),
        result.action_integrand(),
        result.minorant_integrand(),
    ]);
    let terms: usize = fields.iter().map(|f| f.term_count()).sum();
    let numerator_bits = fields
        .iter()
        .flat_map(|f| f.terms())
        .map(|t| integer(t.magnitude()).bits())
        .max()
        .unwrap();
    let denominator_bits = fields
        .iter()
        .map(|f| integer(f.coefficient_denominator()).bits())
        .max()
        .unwrap();
    println!(
        "published fields={} total_terms={} max_numerator_bits={} max_denominator_bits={} term_bytes={}",
        fields.len(),
        terms,
        numerator_bits,
        denominator_bits,
        std::mem::size_of::<navier::free_surface::complete_work::curved::ExactTerm>()
    );
}

#[test]
fn zero_and_negative_zero_are_conforming_without_a_budget_claim() {
    let mut input = TestInput {
        denominator: 1,
        coefficients: [Signed128 {
            negative: true,
            magnitude: 0,
        }; 9],
    };
    let result = check_action(&input, WorkLimit::DEFAULT).unwrap();
    assert!(result.test().iter().all(|f| f.term_count() == 0));
    assert_eq!(result.action_integrand().term_count(), 0);
    assert_eq!(result.energy_integrand().term_count(), 0);
    assert_eq!(result.minorant_integrand().term_count(), 0);
    assert!(result.flux().iter().any(|f| f.term_count() != 0));
    let used = result.coefficient_pairs();
    drop(result);
    input.coefficients = [Signed128 {
        negative: false,
        magnitude: 0,
    }; 9];
    assert_eq!(
        check_action(
            &input,
            WorkLimit {
                coefficient_pairs: used - 1
            }
        )
        .unwrap_err(),
        Refusal::WorkExhausted
    );
    assert_eq!(
        check_action(
            &input,
            WorkLimit {
                coefficient_pairs: used
            }
        )
        .unwrap()
        .coefficient_pairs(),
        used
    );
}

#[test]
fn poor_coefficients_preserve_the_fixed_candidate_initial_state_and_load() {
    let input = TestInput {
        denominator: 1,
        coefficients: [Signed128 {
            negative: false,
            magnitude: 1,
        }; 9],
    };
    let result = check_action(&input, WorkLimit::DEFAULT).unwrap();
    assert!(result.test().iter().all(|f| f.term_count() != 0));
    // Fixed case data have no test-denominator factor, even for a poor B.
    for field in result
        .candidate()
        .iter()
        .chain(result.initial_state())
        .chain(result.cartesian_load_density())
    {
        assert_eq!(field.scale().powers()[2], 0);
    }
}

#[test]
fn invalid_input_and_work_exhaustion_return_no_receipt() {
    let mut input = fixture();
    input.denominator = 0;
    assert_eq!(
        check_action(&input, WorkLimit::DEFAULT).unwrap_err(),
        Refusal::ZeroDenominator
    );
    input.denominator = 1;
    assert_eq!(
        check_action(
            &input,
            WorkLimit {
                coefficient_pairs: 0
            }
        )
        .unwrap_err(),
        Refusal::WorkExhausted
    );
}

#[test]
fn full_u128_unreduced_coefficients_have_the_same_exact_meaning() {
    let low = TestInput {
        denominator: 1,
        coefficients: [Signed128 {
            negative: false,
            magnitude: 1,
        }; 9],
    };
    let high = TestInput {
        denominator: u128::MAX,
        coefficients: [Signed128 {
            negative: false,
            magnitude: u128::MAX,
        }; 9],
    };
    let small = check_action(&low, WorkLimit::DEFAULT).unwrap();
    let large = check_action(&high, WorkLimit::DEFAULT).unwrap();
    for (a, b) in large.flux().iter().zip(small.flux()) {
        equal_reference(a, &normalized(b));
    }
    equal_reference(
        large.minorant_integrand(),
        &normalized(small.minorant_integrand()),
    );
}
