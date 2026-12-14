use std::f64::consts::TAU;

use navier::{
    hybrid::{
        DelayBudget, DelayContact, DelayContinuation, DelayPlan, Horizon, HybridError,
        InventoryAcceptance, MassTolerance, Particle, Simulation,
    },
    inventory::{InventoryBudget, InventoryPolicy},
    periodic::PeriodicTransport,
};
use proptest::prelude::*;
use vav::{assignment, boolean, record};

fn boolean(source: &str) -> boolean::Program {
    boolean::Program::parse(source.parse().unwrap()).unwrap()
}

fn quotation(source: &str) -> boolean::Quotation {
    let term = boolean(source).lower();
    let bytes = term.agda().unwrap().as_str().as_bytes().to_vec();
    boolean::Quotation::new(term, bytes).unwrap()
}

struct Fixture {
    original: record::Program,
    specialized: record::Program,
    consumer: record::continuation::Continuation,
    choices: [bool; 2],
}

impl Fixture {
    fn new(expression: &str, choices: [bool; 2]) -> Self {
        let condition = quotation(
            "fn condition(w: ::core::primitive::bool, enabled: ::core::primitive::bool) \
                 -> ::core::primitive::bool { w && enabled }",
        );
        let assignment = assignment::Quotation::new(
            condition,
            assignment::Lengths {
                when_false: 2,
                when_true: 2,
            },
        )
        .unwrap();
        let body = record::Body::value(boolean(
            "fn entry(label: ::core::primitive::bool, enabled: ::core::primitive::bool) \
                 -> ::core::primitive::bool { label }",
        ))
        .unwrap();
        let original = record::Program::new(assignment, body).unwrap();
        let replacement = boolean("fn enabled() -> ::core::primitive::bool { true }").lower();
        let specialized = original.substitute(0, &[replacement]).unwrap();
        let consumer = record::continuation::Continuation::new(
            false,
            quotation(&format!(
                "fn select(first: ::core::primitive::bool, last: ::core::primitive::bool) \
                 -> ::core::primitive::bool {{ {expression} }}"
            )),
        )
        .unwrap();
        Self {
            original,
            specialized,
            consumer,
            choices,
        }
    }
}

fn normalize(
    result: Result<navier::hybrid::selection::Contact, HybridError>,
    choices: [bool; 2],
) -> Result<DelayContact, HybridError> {
    result.map(|contact| {
        let continuation = match contact.continuation {
            navier::hybrid::selection::Continuation::Stopped => None,
            navier::hybrid::selection::Continuation::SelectionRefused(error) => {
                panic!("admitted captures refused: {error:?}")
            }
            navier::hybrid::selection::Continuation::Called {
                readout,
                selected,
                result,
            } => {
                assert_eq!(selected, choices[usize::from(readout)]);
                Some(DelayContinuation {
                    exact_inventory: readout,
                    result,
                })
            }
        };
        DelayContact {
            first: contact.first,
            continuation,
        }
    })
}

fn simulation(smooth: bool, velocity: f64, attempts: u64, accepted: u64) -> Simulation {
    let field = (0..16)
        .map(|cell| {
            if smooth {
                1.0 + 0.5 * (TAU * cell as f64 / 16.0).cos()
            } else {
                1.0
            }
        })
        .collect();
    Simulation::new(
        PeriodicTransport::new(16, 1.0, 0.01, velocity).unwrap(),
        field,
        Particle {
            position: 0.25,
            salt_amount: 2.0,
        },
        1,
        DelayBudget { attempts, accepted },
        MassTolerance {
            absolute: 1e-12,
            relative: 1e-12,
        },
    )
    .unwrap()
}

fn same_receipt(actual: &InventoryAcceptance, expected: &InventoryAcceptance) {
    assert_eq!(actual.inventory, expected.inventory);
    assert_eq!(actual.measured.occurrence, expected.measured.occurrence);
    assert_eq!(
        actual.measured.total_salt.to_bits(),
        expected.measured.total_salt.to_bits()
    );
    assert_eq!(
        actual.measured.mass_error.to_bits(),
        expected.measured.mass_error.to_bits()
    );
    assert_eq!(
        actual.measured.minimum_dissolved.to_bits(),
        expected.measured.minimum_dissolved.to_bits()
    );
}

fn same_error(actual: &HybridError, expected: &HybridError) {
    match (actual, expected) {
        (HybridError::Time, HybridError::Time)
        | (HybridError::Attempts, HybridError::Attempts)
        | (HybridError::Delays, HybridError::Delays) => {}
        (HybridError::InventoryCheck(actual), HybridError::InventoryCheck(expected)) => {
            assert_eq!(actual, expected)
        }
        (HybridError::Numerical(actual), HybridError::Numerical(expected)) => {
            assert_eq!(actual, expected)
        }
        (
            HybridError::Inventory {
                error: a,
                allowed: b,
            },
            HybridError::Inventory {
                error: c,
                allowed: d,
            },
        ) => {
            assert_eq!(a.to_bits(), c.to_bits());
            assert_eq!(b.to_bits(), d.to_bits());
        }
        _ => panic!("unexpected checked-delay outcomes: {actual:?}, {expected:?}"),
    }
}

fn same_contact(
    actual: &Result<DelayContact, HybridError>,
    expected: &Result<DelayContact, HybridError>,
) {
    match (actual, expected) {
        (Err(actual), Err(expected)) => same_error(actual, expected),
        (Ok(actual), Ok(expected)) => {
            same_receipt(&actual.first, &expected.first);
            match (&actual.continuation, &expected.continuation) {
                (None, None) => {}
                (Some(actual), Some(expected)) => {
                    assert_eq!(actual.exact_inventory, expected.exact_inventory);
                    match (&actual.result, &expected.result) {
                        (Ok(actual), Ok(expected)) => same_receipt(actual, expected),
                        (Err(actual), Err(expected)) => same_error(actual, expected),
                        pair => panic!("different second-call outcomes: {pair:?}"),
                    }
                }
                pair => panic!("different continuation outcomes: {pair:?}"),
            }
        }
        pair => panic!("different first-call outcomes: {pair:?}"),
    }
}

fn compare(
    fixture: &Fixture,
    specialized: bool,
    smooth: bool,
    velocity: f64,
    credits: (u64, u64, u64),
    horizons: (f64, f64, f64),
) -> Option<bool> {
    let (attempts, accepted, checks) = credits;
    let mut direct = simulation(smooth, velocity, attempts, accepted);
    let mut bound = simulation(smooth, velocity, attempts, accepted);
    let mut direct_checks = InventoryBudget::new(checks);
    let mut bound_checks = InventoryBudget::new(checks);
    let policy = InventoryPolicy::new(16, 1, 1_000_000_000).unwrap();
    let plan = DelayPlan {
        first: Horizon::new(horizons.0).unwrap(),
        exact: Horizon::new(horizons.1).unwrap(),
        inexact: Horizon::new(horizons.2).unwrap(),
    };
    let routed = DelayPlan {
        first: plan.first,
        exact: if fixture.choices[1] {
            plan.exact
        } else {
            plan.inexact
        },
        inexact: if fixture.choices[0] {
            plan.exact
        } else {
            plan.inexact
        },
    };
    let expected = routed.execute(&mut direct, policy, &mut direct_checks);
    let (program, captures): (_, &[bool]) = if specialized {
        (&fixture.specialized, &[])
    } else {
        (&fixture.original, &[true])
    };
    let selector =
        navier::hybrid::selection::Selector::new(program, &fixture.consumer, captures).unwrap();
    let actual = normalize(
        selector.execute(plan, &mut bound, policy, &mut bound_checks),
        fixture.choices,
    );
    same_contact(&actual, &expected);
    assert_eq!(bound.state(), direct.state());
    assert_eq!(bound.delay_budget(), direct.delay_budget());
    assert_eq!(bound_checks.remaining(), direct_checks.remaining());
    assert_eq!(bound.marking(), direct.marking());
    assert_eq!(bound.remaining_actions(), direct.remaining_actions());
    actual
        .ok()
        .and_then(|contact| contact.continuation.map(|next| next.exact_inventory))
}

#[test]
fn checked_selectors_and_substitution_preserve_routed_caller_results() {
    let mut total = 0;
    for (expression, choices) in [
        ("if last { true } else { false }", [false, true]),
        ("if last { false } else { true }", [true, false]),
        ("if last { true } else { true }", [true, true]),
        ("if last { false } else { false }", [false, false]),
    ] {
        let fixture = Fixture::new(expression, choices);
        for specialized in [false, true] {
            let mut readouts = [0; 2];
            for smooth in [false, true] {
                for attempts in 0..=3 {
                    for accepted in 0..=3 {
                        for checks in 0..=3 {
                            for horizons in
                                [(0.25, 0.5, 0.75), (0.25, 0.25, 0.25), (-1.0, 0.5, 0.75)]
                            {
                                if let Some(readout) = compare(
                                    &fixture,
                                    specialized,
                                    smooth,
                                    0.0,
                                    (attempts, accepted, checks),
                                    horizons,
                                ) {
                                    readouts[usize::from(readout)] += 1;
                                }
                                total += 1;
                            }
                        }
                    }
                }
            }
            assert!(readouts[0] > 0 && readouts[1] > 0);
            compare(
                &fixture,
                specialized,
                false,
                1e100,
                (2, 2, 2),
                (0.25, f64::MAX, f64::MAX),
            );
            total += 1;
        }
    }
    assert_eq!(total, 3080);
}

#[test]
fn capture_refusal_preserves_the_checked_source() {
    let selector = Fixture::new("last", [false, true]);
    let witness = ();
    assert!(matches!(
        navier::hybrid::selection::Selector::new(&selector.original, &selector.consumer, &[]),
        Err(record::Error::Captures)
    ));
    let captures = [true];
    let valid = selector.original.bind(&witness, true, &captures).unwrap();
    assert!(selector.consumer.apply(&valid));
    assert!(std::ptr::eq(valid.witness(), &witness));
}

#[test]
fn continuation_output_selects_the_horizon_independently_of_the_readout() {
    let fixture = Fixture::new("!last", [true, false]);
    let captures = [true];
    let selector =
        navier::hybrid::selection::Selector::new(&fixture.original, &fixture.consumer, &captures)
            .unwrap();
    let mut simulation = simulation(false, 0.0, 2, 2);
    let mut checks = InventoryBudget::new(2);
    let plan = DelayPlan {
        first: Horizon::new(0.25).unwrap(),
        exact: Horizon::new(0.5).unwrap(),
        inexact: Horizon::new(0.75).unwrap(),
    };
    let policy = InventoryPolicy::new(16, 1, 1_000_000_000).unwrap();
    let contact = selector
        .execute(plan, &mut simulation, policy, &mut checks)
        .unwrap();
    assert!(matches!(
        contact.continuation,
        navier::hybrid::selection::Continuation::Called {
            readout: true,
            selected: false,
            result: Ok(_)
        }
    ));
    assert_eq!(simulation.state().time(), 0.75);
    assert_eq!(checks.remaining(), 0);
    assert_eq!(simulation.delay_budget().attempts, 0);
    assert_eq!(simulation.delay_budget().accepted, 0);
}

proptest! {
    #[test]
    fn finite_words_and_credits_preserve_routed_returns(
        words in any::<[u64; 3]>(), choices in any::<[bool; 2]>(),
        attempts in 0_u64..5, accepted in 0_u64..5, checks in 0_u64..5,
        specialized in any::<bool>(), smooth in any::<bool>(),
    ) {
        let targets = words.map(f64::from_bits);
        prop_assume!(targets.into_iter().all(f64::is_finite));
        let expression = format!("if last {{ {} }} else {{ {} }}", choices[1], choices[0]);
        let fixture = Fixture::new(&expression, choices);
        compare(&fixture, specialized, smooth, 0.0, (attempts, accepted, checks),
            (targets[0], targets[1], targets[2]));
    }
}
