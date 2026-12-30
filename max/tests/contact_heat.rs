//! Exact reset and named-contact heat admissions.

use std::num::{NonZeroU16, NonZeroU32, NonZeroU64};

use max::cert::circuit::{
    CapacitorContactEvent, Contact, ContactCapacitor, ContactClosingLaw, ContactEventError,
    ContactHeatWitness,
};

const PATH: [Contact; 2] = [Contact { tail: 0, head: 1 }, Contact { tail: 1, head: 2 }];

fn capacitor(capacitance: u16, voltage: i32) -> ContactCapacitor {
    ContactCapacitor {
        capacitance: NonZeroU16::new(capacitance).unwrap(),
        voltage,
    }
}

fn rates(left: u16, right: u16) -> [NonZeroU16; 2] {
    [
        NonZeroU16::new(left).unwrap(),
        NonZeroU16::new(right).unwrap(),
    ]
}

fn witness(coefficients: &[i64], denominator: u64) -> ContactHeatWitness<'_> {
    ContactHeatWitness {
        coefficients,
        denominator: NonZeroU64::new(denominator).unwrap(),
    }
}

fn path_form(left_rate: i64, right_rate: i64) -> [i64; 9] {
    let left_drop = [1, -1, 0];
    let shared_drop = [2, -1, -1];
    std::array::from_fn(|index| {
        let (i, j) = (index / 3, index % 3);
        3 * left_rate * left_drop[i] * left_drop[j] + right_rate * shared_drop[i] * shared_drop[j]
    })
}

#[test]
fn positive_rates_can_change_attribution_without_changing_the_reset() {
    let capacitors = [capacitor(1, 1), capacitor(1, 0), capacitor(1, -1)];
    let reset =
        CapacitorContactEvent::new(&capacitors, &PATH, NonZeroU32::MIN, NonZeroU32::MIN).unwrap();
    assert_eq!(reset.final_voltage(), (0, 1));
    assert_eq!(reset.total_heat().fraction(), (1, 1));

    let left_rates = rates(3, 1);
    let right_rates = rates(1, 3);
    let first_form = path_form(3, 1);
    let second_form = path_form(1, 3);
    let first = reset
        .prepare_heat(ContactClosingLaw::SimultaneousConstant(&left_rates))
        .unwrap();
    let second = reset
        .prepare_heat(ContactClosingLaw::SimultaneousConstant(&right_rates))
        .unwrap();
    assert_eq!(
        first
            .contact_heat(0, witness(&first_form, 48))
            .unwrap()
            .fraction(),
        (3, 8)
    );
    assert_eq!(
        second
            .contact_heat(0, witness(&second_form, 48))
            .unwrap()
            .fraction(),
        (5, 8)
    );
    assert!(matches!(
        second.contact_heat(0, witness(&first_form, 48)),
        Err(ContactEventError::Equation { .. })
    ));
    assert!(matches!(
        first.contact_heat(1, witness(&first_form, 48)),
        Err(ContactEventError::Equation { .. })
    ));

    let rescaled_rates = rates(6, 2);
    let rescaled = reset
        .prepare_heat(ContactClosingLaw::SimultaneousConstant(&rescaled_rates))
        .unwrap();
    assert_eq!(
        rescaled
            .contact_heat(0, witness(&first_form, 48))
            .unwrap()
            .fraction(),
        (3, 8)
    );
}

#[test]
fn a_coalesced_closing_time_supplies_only_the_reset() {
    let capacitors = [capacitor(1, 1), capacitor(1, 0), capacitor(1, -1)];
    let reset =
        CapacitorContactEvent::new(&capacitors, &PATH, NonZeroU32::MIN, NonZeroU32::MIN).unwrap();
    let opened_together = rates(1, 1);
    let simultaneous = reset
        .prepare_heat(ContactClosingLaw::SimultaneousConstant(&opened_together))
        .unwrap();
    assert_eq!(
        simultaneous
            .contact_heat(0, witness(&path_form(1, 1), 24))
            .unwrap()
            .fraction(),
        (1, 2)
    );
    assert_eq!(
        reset
            .prepare_heat(ContactClosingLaw::UnresolvedTiming)
            .unwrap_err(),
        ContactEventError::UnresolvedTiming
    );
    assert_eq!(reset.total_heat().fraction(), (1, 1));
}

#[test]
fn parallel_contacts_keep_separate_heat_and_nonunit_scales() {
    let capacitors = [capacitor(3, 1), capacitor(1, -1)];
    let contacts = [Contact { tail: 0, head: 1 }, Contact { tail: 1, head: 0 }];
    let capacitance_scale = NonZeroU32::new(2).unwrap();
    let voltage_scale = NonZeroU32::new(3).unwrap();
    let reset =
        CapacitorContactEvent::new(&capacitors, &contacts, capacitance_scale, voltage_scale)
            .unwrap();
    assert_eq!(reset.final_voltage(), (1, 6));
    assert_eq!(reset.total_heat().fraction(), (1, 12));

    let rates = rates(3, 1);
    let simultaneous = reset
        .prepare_heat(ContactClosingLaw::SimultaneousConstant(&rates))
        .unwrap();
    assert_eq!(
        simultaneous
            .contact_heat(0, witness(&[1, 0, 0, 3], 4))
            .unwrap()
            .fraction(),
        (1, 16)
    );
    assert_eq!(
        simultaneous
            .contact_heat(1, witness(&[1, 0, 0, 3], 12))
            .unwrap()
            .fraction(),
        (1, 48)
    );

    let shifted = [capacitor(3, 19), capacitor(1, 17)];
    let shifted =
        CapacitorContactEvent::new(&shifted, &contacts, capacitance_scale, voltage_scale).unwrap();
    let shifted_heat = shifted
        .prepare_heat(ContactClosingLaw::SimultaneousConstant(&rates))
        .unwrap();
    assert_eq!(shifted.final_voltage(), (37, 6));
    assert_eq!(shifted.total_heat(), reset.total_heat());
    assert_eq!(
        shifted_heat
            .contact_heat(0, witness(&[1, 0, 0, 3], 4))
            .unwrap()
            .fraction(),
        (1, 16)
    );
}

#[test]
fn cyclic_contact_heat_can_exceed_both_rate_endpoint_values() {
    let capacitors = [capacitor(1, 1), capacitor(1, 1), capacitor(1, -2)];
    let contacts = [PATH[0], PATH[1], Contact { tail: 0, head: 2 }];
    let reset =
        CapacitorContactEvent::new(&capacitors, &contacts, NonZeroU32::MIN, NonZeroU32::MIN)
            .unwrap();
    assert_eq!(reset.total_heat().fraction(), (3, 1));

    for (rate_words, coefficients, denominator, expected) in [
        (
            [1, 2, 4],
            [53, -61, 8, -61, 71, -10, 8, -10, 2],
            588,
            (3, 98),
        ),
        ([1, 1, 2], [31, -35, 4, -35, 40, -5, 4, -5, 1], 240, (3, 80)),
        ([4, 1, 2], [58, -62, 4, -62, 67, -5, 4, -5, 1], 294, (3, 98)),
    ] {
        let rates = rate_words.map(|rate| NonZeroU16::new(rate).unwrap());
        let law = reset
            .prepare_heat(ContactClosingLaw::SimultaneousConstant(&rates))
            .unwrap();
        assert_eq!(
            law.contact_heat(0, witness(&coefficients, denominator))
                .unwrap()
                .fraction(),
            expected
        );
    }
}

#[test]
fn admission_checks_topology_rates_and_witness_shape() {
    let capacitors = [capacitor(1, 1), capacitor(1, 0), capacitor(1, -1)];
    let admit = |contacts| {
        CapacitorContactEvent::new(&capacitors, contacts, NonZeroU32::MIN, NonZeroU32::MIN)
    };
    assert_eq!(admit(&[]).unwrap_err(), ContactEventError::Size);
    assert_eq!(
        admit(&[Contact { tail: 0, head: 0 }]).unwrap_err(),
        ContactEventError::Endpoints { contact: 0 }
    );
    assert_eq!(
        admit(&[Contact { tail: 0, head: 3 }]).unwrap_err(),
        ContactEventError::Endpoints { contact: 0 }
    );
    assert_eq!(
        admit(&PATH[..1]).unwrap_err(),
        ContactEventError::Disconnected
    );
    let reset = admit(&PATH).unwrap();
    assert_eq!(
        reset
            .prepare_heat(ContactClosingLaw::SimultaneousConstant(&[]))
            .unwrap_err(),
        ContactEventError::RateShape
    );
    let rates = rates(1, 1);
    let law = reset
        .prepare_heat(ContactClosingLaw::SimultaneousConstant(&rates))
        .unwrap();
    assert_eq!(
        law.contact_heat(2, witness(&[], 1)).unwrap_err(),
        ContactEventError::ContactIndex
    );
    assert_eq!(
        law.contact_heat(0, witness(&[], 1)).unwrap_err(),
        ContactEventError::WitnessShape
    );
    let mut form = path_form(1, 1);
    form[1] += 1;
    assert_eq!(
        law.contact_heat(0, witness(&form, 24)).unwrap_err(),
        ContactEventError::Asymmetry { row: 1, column: 0 }
    );
    form[3] += 1;
    assert_eq!(
        law.contact_heat(0, witness(&form, 24)).unwrap_err(),
        ContactEventError::Equation { row: 0, column: 0 }
    );
}

#[test]
fn reaches_the_last_node_and_rejects_oversized_events() {
    let capacitors = [capacitor(1, 0); 17];
    let chain: [Contact; 15] = std::array::from_fn(|i| Contact {
        tail: 15 - i,
        head: 14 - i,
    });
    let unit = NonZeroU32::MIN;
    let reset = CapacitorContactEvent::new(&capacitors[..16], &chain, unit, unit).unwrap();
    assert_eq!(reset.final_voltage(), (0, 1));
    assert_eq!(reset.total_heat().fraction(), (0, 1));
    assert_eq!(
        CapacitorContactEvent::new(&capacitors, &chain, unit, unit).unwrap_err(),
        ContactEventError::Size
    );
    assert_eq!(
        CapacitorContactEvent::new(&capacitors[..2], &[PATH[0]; 65], unit, unit).unwrap_err(),
        ContactEventError::Size
    );
}

#[test]
fn reduces_the_heat_denominator_before_multiplying() {
    let capacitors = [capacitor(1, 1), capacitor(1, -1)];
    let scale = NonZeroU32::MAX;
    let reset = CapacitorContactEvent::new(&capacitors, &PATH[..1], scale, scale).unwrap();
    let rate = [NonZeroU16::MIN];
    let law = reset
        .prepare_heat(ContactClosingLaw::SimultaneousConstant(&rate))
        .unwrap();
    let diagonal = i64::from(scale.get());
    let named = law
        .contact_heat(0, witness(&[diagonal, 0, 0, diagonal], 2))
        .unwrap();
    assert_eq!(named.fraction(), (1, u128::from(scale.get()).pow(3)));
    assert_eq!(named, reset.total_heat());
}

#[test]
fn refuses_when_the_reduced_heat_denominator_exceeds_u128() {
    let capacity = u16::MAX;
    let capacitors = [capacitor(capacity, 1), capacitor(1, 0)];
    let contacts = [PATH[0]; 64];
    let scale = NonZeroU32::new(u32::MAX - 4).unwrap();
    let reset = CapacitorContactEvent::new(&capacitors, &contacts, scale, scale).unwrap();
    let diagonal = i64::from(scale.get());
    let form = [diagonal, 0, 0, i64::from(capacity) * diagonal];
    let check = |rates: &[NonZeroU16; 64]| {
        let total_rate: u64 = rates.iter().map(|rate| u64::from(rate.get())).sum();
        reset
            .prepare_heat(ContactClosingLaw::SimultaneousConstant(rates))
            .unwrap()
            .contact_heat(0, witness(&form, 2 * total_rate))
    };

    // The quadratic numerator fits. Reducing the share at unequal rates
    // leaves a 135-bit denominator, compared with 119 bits at equal rates.
    let equal_rates = [NonZeroU16::MAX; 64];
    let mut unequal_rates = equal_rates;
    unequal_rates[1] = NonZeroU16::new(capacity - 1).unwrap();
    assert_eq!(check(&unequal_rates), Err(ContactEventError::Arithmetic));
    assert_eq!(
        check(&equal_rates).unwrap().fraction(),
        (
            u128::from(capacity),
            2 * (u128::from(capacity) + 1) * 64 * u128::from(scale.get()).pow(3),
        ),
    );
}

#[test]
fn supports_witness_scales_above_u32_for_nearby_capacities() {
    let first = u16::MAX;
    let second = first - 1;
    let capacitors = [capacitor(first, 1), capacitor(second, 0)];
    let unit = NonZeroU32::MIN;
    let reset = CapacitorContactEvent::new(&capacitors, &PATH[..1], unit, unit).unwrap();
    let rate = [NonZeroU16::MIN];
    let law = reset
        .prepare_heat(ContactClosingLaw::SimultaneousConstant(&rate))
        .unwrap();

    let form = [i64::from(second), 0, 0, i64::from(first)];
    let denominator = 2 * u64::from(first) * u64::from(second);
    assert!(denominator > u64::from(u32::MAX));
    let named = law.contact_heat(0, witness(&form, denominator)).unwrap();
    assert_eq!(named.fraction(), (2_147_385_345, 131_069));
    assert_eq!(named, reset.total_heat());
}

#[test]
fn exact_readout_can_refuse_a_valid_oversized_witness() {
    let capacity = u16::MAX / 2;
    let capacitors = [capacitor(capacity, i32::MIN), capacitor(capacity, i32::MAX)];
    let reset =
        CapacitorContactEvent::new(&capacitors, &PATH[..1], NonZeroU32::MIN, NonZeroU32::MIN)
            .unwrap();
    let rate = [NonZeroU16::MIN];
    let law = reset
        .prepare_heat(ContactClosingLaw::SimultaneousConstant(&rate))
        .unwrap();
    let redundant = i64::MAX - 1;
    let oversized = [redundant + 1, redundant, redundant, redundant + 1];
    let denominator = 2 * u64::from(capacity);
    assert_eq!(
        law.contact_heat(0, witness(&oversized, denominator))
            .unwrap_err(),
        ContactEventError::Arithmetic
    );
    assert_eq!(
        law.contact_heat(0, witness(&[1, 0, 0, 1], denominator))
            .unwrap(),
        reset.total_heat()
    );
}
