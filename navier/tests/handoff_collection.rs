use navier::reference::{
    Register,
    handoff::{
        CollectionError, EncodingLimit, EncodingLimitError, EncodingRefusal, ReconstructionBudget,
        UniformField, Words, admit_lift,
    },
};
use num_bigint::{BigInt, BigUint};
use num_rational::BigRational;
use proptest::prelude::*;

fn units(word: u64) -> BigUint {
    let exponent = (word >> 52) & 0x7ff;
    let fraction = word & ((1_u64 << 52) - 1);
    if exponent == 0 {
        BigUint::from(fraction)
    } else {
        BigUint::from((1_u64 << 52) + fraction) << (exponent - 1) as usize
    }
}

fn integer<const N: usize>(value: &Register<N>) -> BigUint {
    value
        .limbs()
        .iter()
        .rev()
        .fold(BigUint::from(0_u8), |n, digit| {
            (n << 64) + BigUint::from(*digit)
        })
}

fn nearest(numerator: &BigUint, denominator: &BigUint) -> u64 {
    let integral = numerator / denominator;
    let scale = integral.bits().saturating_sub(53) as usize;
    let divisor = denominator << scale;
    let mut quotient = numerator / &divisor;
    let remainder = numerator % &divisor;
    let twice = &remainder << 1;
    if twice > divisor || (twice == divisor && quotient.bit(0)) {
        quotient += 1_u8;
    }
    let digits = quotient.to_u64_digits();
    assert!(digits.len() <= 1);
    ((scale as u64) << 52) + digits.first().copied().unwrap_or(0)
}

fn check(words: Words<'_>, field: &UniformField<'_>) {
    assert!(std::ptr::eq(words.owners, field.words().owners));
    assert!(std::ptr::eq(words.capacities, field.words().capacities));
    assert!(std::ptr::eq(words.amounts, field.words().amounts));
    assert_eq!(field.amounts().len(), words.capacities.len());
    let mut exact_l1 = BigRational::from_integer(BigInt::from(0));
    let mut rounded_bound = BigUint::from(0_u8);
    for group in 0..words.amounts.len() {
        let denominator = words
            .capacities
            .iter()
            .enumerate()
            .filter(|(cell, _)| words.owners[*cell] == group)
            .map(|(_, word)| units(*word))
            .sum::<BigUint>();
        let mut numerator = BigUint::from(0_u8);
        for (cell, word) in field.amounts().iter().enumerate() {
            if words.owners[cell] != group {
                continue;
            }
            let target = units(words.amounts[group]) * units(words.capacities[cell]);
            assert_eq!(*word, nearest(&target, &denominator));
            assert!(*word <= words.capacities[cell]);
            let actual = units(*word) * &denominator;
            numerator += if actual < target {
                target - actual
            } else {
                actual - target
            };
        }
        exact_l1 += BigRational::new(
            BigInt::from(numerator.clone()),
            BigInt::from(denominator.clone()),
        );
        rounded_bound += (&numerator + &denominator - 1_u8) / &denominator;
    }
    assert_eq!(integer(field.encoding_bound().numerator()), rounded_bound);
    let upper = BigRational::from_integer(BigInt::from(rounded_bound));
    assert!(exact_l1 <= upper);
    assert!(upper < exact_l1 + BigInt::from(words.amounts.len()));
}

#[test]
fn complete_field_binds_noncontiguous_groups_and_their_distinct_denominators() {
    let words = Words {
        owners: &[1, 0, 1, 0],
        capacities: &[2, 1, 3, 2],
        amounts: &[1, 1],
    };
    let mut budget = ReconstructionBudget::new(1);
    let field = {
        admit_lift(words)
            .unwrap()
            .reconstruct_uniform(&mut budget)
            .unwrap()
    };
    check(words, &field);
    assert_eq!(field.amounts(), &[0, 0, 1, 1]);
    assert_eq!(
        integer(field.encoding_bound().numerator()),
        BigUint::from(2_u8)
    );
    assert_eq!(budget.remaining(), 0);
    let checked = field.check(EncodingLimit::from_bits(2).unwrap()).unwrap();
    assert_eq!(checked.limit().to_bits(), 2);
    assert_eq!(checked.field().amounts(), &[0, 0, 1, 1]);
}

#[test]
fn opposite_errors_do_not_cancel_the_encoding_allowance() {
    let words = Words {
        owners: &[0, 0],
        capacities: &[1, 3],
        amounts: &[2],
    };
    let admitted = admit_lift(words).unwrap();
    let mut budget = ReconstructionBudget::new(3);
    let field = admitted.reconstruct_uniform(&mut budget).unwrap();
    check(words, &field);
    assert_eq!(field.amounts(), &[0, 2]);
    assert_eq!(
        field
            .amounts()
            .iter()
            .map(|word| units(*word))
            .sum::<BigUint>(),
        units(2)
    );
    assert_eq!(
        field
            .check(EncodingLimit::from_bits(0).unwrap())
            .unwrap_err(),
        EncodingRefusal::Inconclusive
    );
    let checked = admitted
        .reconstruct_uniform(&mut budget)
        .unwrap()
        .check(EncodingLimit::from_bits(1).unwrap())
        .unwrap();
    assert_eq!(
        integer(checked.field().encoding_bound().numerator()),
        BigUint::from(1_u8)
    );
    assert_eq!(budget.remaining(), 1);
}

#[test]
fn conservative_rounding_is_inconclusive_rather_than_actual_error_exceeded() {
    // Each group has actual L1 error 1/5, but its integer upper bound is one.
    let words = Words {
        owners: &[0, 0, 1, 1],
        capacities: &[1, 9, 1, 9],
        amounts: &[1, 1],
    };
    let mut budget = ReconstructionBudget::new(1);
    let field = admit_lift(words)
        .unwrap()
        .reconstruct_uniform(&mut budget)
        .unwrap();
    check(words, &field);
    assert_eq!(
        integer(field.encoding_bound().numerator()),
        BigUint::from(2_u8)
    );
    assert_eq!(
        field
            .check(EncodingLimit::from_bits(1).unwrap())
            .unwrap_err(),
        EncodingRefusal::Inconclusive
    );
}

#[test]
fn exact_and_signed_zero_fields_accept_zero_allowance() {
    for amount in [0, (-0.0_f64).to_bits(), 3.0_f64.to_bits()] {
        let capacities = [1.0_f64.to_bits(), 2.0_f64.to_bits()];
        let amounts = [amount];
        let words = Words {
            owners: &[0, 0],
            capacities: &capacities,
            amounts: &amounts,
        };
        let mut budget = ReconstructionBudget::new(1);
        let field = admit_lift(words)
            .unwrap()
            .reconstruct_uniform(&mut budget)
            .unwrap();
        check(words, &field);
        let limit = EncodingLimit::from_bits((-0.0_f64).to_bits()).unwrap();
        let checked = field.check(limit).unwrap();
        assert_eq!(checked.limit(), limit);
        assert!(checked.field().encoding_bound().numerator().is_zero());
        if amount != 3.0_f64.to_bits() {
            assert_eq!(checked.field().amounts(), &[0, 0]);
        }
    }
}

#[test]
fn exhaustion_and_inconclusive_checks_preserve_inputs_and_spent_work() {
    let owners = [0, 0];
    let capacities = [3.0_f64.to_bits(), 7.0_f64.to_bits()];
    let amounts = [1.0_f64.to_bits()];
    let original = (owners, capacities, amounts);
    let admitted = admit_lift(Words {
        owners: &owners,
        capacities: &capacities,
        amounts: &amounts,
    })
    .unwrap();
    let mut budget = ReconstructionBudget::new(1);
    let field = admitted.reconstruct_uniform(&mut budget).unwrap();
    assert_eq!(
        field
            .check(EncodingLimit::from_bits(0).unwrap())
            .unwrap_err(),
        EncodingRefusal::Inconclusive
    );
    assert_eq!(
        admitted.reconstruct_uniform(&mut budget).unwrap_err(),
        CollectionError::Exhausted
    );
    assert_eq!(budget.remaining(), 0);
    assert_eq!((owners, capacities, amounts), original);
}

#[test]
fn limit_domain_preserves_bits_and_classifies_invalid_words() {
    for word in [
        0,
        (-0.0_f64).to_bits(),
        1,
        1.0_f64.to_bits(),
        f64::MAX.to_bits(),
    ] {
        assert_eq!(EncodingLimit::from_bits(word).unwrap().to_bits(), word);
    }
    for value in [f64::INFINITY, f64::NEG_INFINITY, f64::NAN, -f64::NAN] {
        assert_eq!(
            EncodingLimit::from_bits(value.to_bits()),
            Err(EncodingLimitError::Nonfinite)
        );
    }
    assert_eq!(
        EncodingLimit::from_bits((-1.0_f64).to_bits()),
        Err(EncodingLimitError::Negative)
    );
    assert_eq!(
        EncodingLimit::from_bits(0x8000_0000_0000_0001),
        Err(EncodingLimitError::Negative)
    );
}

#[test]
fn maximum_dimensions_have_bounded_storage_and_complete_exact_output() {
    let owners = std::array::from_fn::<_, 4096, _>(|cell| cell % 64);
    let capacities = [f64::MAX.to_bits(); 4096];
    let amounts = [f64::MAX.to_bits(); 64];
    let words = Words {
        owners: &owners,
        capacities: &capacities,
        amounts: &amounts,
    };
    let mut budget = ReconstructionBudget::new(1);
    let field = admit_lift(words)
        .unwrap()
        .reconstruct_uniform(&mut budget)
        .unwrap();
    assert_eq!(field.amounts().len(), 4096);
    assert!(
        field
            .amounts()
            .iter()
            .all(|word| *word == (f64::MAX / 64.0).to_bits())
    );
    assert!(field.encoding_bound().numerator().is_zero());
    assert_eq!(budget.remaining(), 0);
    assert!(std::mem::size_of::<UniformField<'_>>() < 34_000);
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]
    #[test]
    fn every_output_and_group_ceiling_matches_independent_rational_arithmetic(
        raw in prop::collection::vec((1_u64..=0x7fef_ffff_ffff_ffff, any::<usize>(), any::<u64>()), 1..=32),
        selected in 1_usize..=8,
    ) {
        let groups = selected.min(raw.len());
        let capacities: Vec<_> = raw.iter().map(|x| x.0).collect();
        let owners: Vec<_> = raw.iter().enumerate().map(|(i,x)| if i < groups {i} else {x.1 % groups}).collect();
        let amounts: Vec<_> = (0..groups).map(|group| {
            let ceiling = capacities.iter().enumerate().filter(|(i,_)| owners[*i] == group).map(|(_,word)| *word).max().unwrap();
            raw[group].2.min(ceiling)
        }).collect();
        let words = Words { owners: &owners, capacities: &capacities, amounts: &amounts };
        let mut budget = ReconstructionBudget::new(1);
        let field = admit_lift(words).unwrap().reconstruct_uniform(&mut budget).unwrap();
        check(words, &field);
        prop_assert_eq!(budget.remaining(), 0);
    }
}
