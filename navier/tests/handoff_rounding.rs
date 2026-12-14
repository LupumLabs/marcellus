use navier::reference::{
    Register,
    handoff::{ReconstructionError, RoundedCell, Roundoff, Words, admit_lift},
};
use num_bigint::{BigInt, BigUint};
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

fn signed(receipt: &Roundoff) -> BigInt {
    match receipt {
        Roundoff::Exact => BigInt::from(0),
        Roundoff::Increase(value) => {
            assert!(!value.register().is_zero());
            BigInt::from(integer(value.register()))
        }
        Roundoff::Decrease(value) => {
            assert!(!value.register().is_zero());
            -BigInt::from(integer(value.register()))
        }
    }
}

// Select the rational's binade, then use quotient/remainder rounding independently
// of the native bisection over encoded words.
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

fn check(words: Words<'_>, cell: &RoundedCell<'_>) -> BigInt {
    let group = words.owners[cell.cell()];
    assert_eq!(cell.group(), group);
    assert!(std::ptr::eq(cell.words().owners, words.owners));
    assert!(std::ptr::eq(cell.words().capacities, words.capacities));
    assert!(std::ptr::eq(cell.words().amounts, words.amounts));
    let capacity = words
        .capacities
        .iter()
        .enumerate()
        .filter(|(i, _)| words.owners[*i] == group)
        .map(|(_, word)| units(*word))
        .sum::<BigUint>();
    assert_eq!(integer(cell.denominator().register()), capacity);
    let numerator = units(words.amounts[group]) * units(words.capacities[cell.cell()]);
    let actual = units(cell.to_bits()) * &capacity;
    assert_eq!(cell.to_bits(), nearest(&numerator, &capacity));
    assert!(cell.to_bits() <= words.capacities[cell.cell()]);
    let error = BigInt::from(actual) - BigInt::from(numerator);
    assert_eq!(signed(cell.roundoff()), error);
    error
}

#[test]
fn uniform_targets_are_rounded_once() {
    let capacities = [3.0_f64.to_bits(), 7.0_f64.to_bits()];
    let amounts = [1.0_f64.to_bits()];
    let words = Words {
        owners: &[0, 0],
        capacities: &capacities,
        amounts: &amounts,
    };
    let admitted = admit_lift(words).unwrap();
    let group = admitted.uniform_group(0).unwrap();
    for (i, expected) in [0.3_f64, 0.7].into_iter().enumerate() {
        let cell = group.round_cell(i).unwrap();
        assert_eq!(cell.to_bits(), expected.to_bits());
        assert_ne!(
            cell.to_bits(),
            ((1.0 / 10.0) * f64::from_bits(capacities[i])).to_bits()
        );
        check(words, &cell);
    }
}

#[test]
fn halfway_rounds_to_even_including_the_normal_boundary() {
    for (capacity, amount, expected) in [
        (1, 1, 0),
        (3, 3, 2),
        (
            0x001f_ffff_ffff_ffff,
            0x001f_ffff_ffff_ffff,
            0x0010_0000_0000_0000,
        ),
    ] {
        let capacities = [capacity; 2];
        let amounts = [amount];
        let words = Words {
            owners: &[0, 0],
            capacities: &capacities,
            amounts: &amounts,
        };
        let admitted = admit_lift(words).unwrap();
        let group = admitted.uniform_group(0).unwrap();
        for i in 0..2 {
            let cell = group.round_cell(i).unwrap();
            assert_eq!(cell.to_bits(), expected);
            check(words, &cell);
        }
    }
}

#[test]
fn zero_saturation_and_extreme_ratios_stay_bounded() {
    for (capacities, amount) in [
        (
            vec![1.0_f64.to_bits(), 2.0_f64.to_bits()],
            (-0.0_f64).to_bits(),
        ),
        (
            vec![1.0_f64.to_bits(), 2.0_f64.to_bits()],
            3.0_f64.to_bits(),
        ),
        (vec![1, f64::MAX.to_bits()], 1),
        (vec![f64::MAX.to_bits()], f64::MAX.to_bits()),
    ] {
        let owners = vec![0; capacities.len()];
        let amounts = [amount];
        let words = Words {
            owners: &owners,
            capacities: &capacities,
            amounts: &amounts,
        };
        let admitted = admit_lift(words).unwrap();
        let group = admitted.uniform_group(0).unwrap();
        for i in 0..capacities.len() {
            let cell = group.round_cell(i).unwrap();
            check(words, &cell);
            if amount == (-0.0_f64).to_bits() {
                assert_eq!(cell.to_bits(), 0);
                assert_eq!(cell.roundoff(), &Roundoff::Exact);
            }
        }
    }
}

#[test]
fn prepared_group_and_receipt_keep_the_input_borrows() {
    let capacities = [1.0_f64.to_bits(), 2.0_f64.to_bits(), 3.0_f64.to_bits()];
    let amounts = [1.0_f64.to_bits(), 0];
    let words = Words {
        owners: &[0, 1, 0],
        capacities: &capacities,
        amounts: &amounts,
    };
    let group = {
        let admitted = admit_lift(words).unwrap();
        assert_eq!(
            admitted.uniform_group(usize::MAX).unwrap_err(),
            ReconstructionError::Group { group: usize::MAX }
        );
        admitted.uniform_group(0).unwrap()
    };
    assert_eq!(group.group(), 0);
    assert!(std::ptr::eq(group.words().amounts, &amounts[..]));
    assert_eq!(
        integer(group.denominator().register()),
        units(4.0_f64.to_bits())
    );
    assert_eq!(
        group.round_cell(usize::MAX).unwrap_err(),
        ReconstructionError::Cell { cell: usize::MAX }
    );
    assert_eq!(
        group.round_cell(1).unwrap_err(),
        ReconstructionError::Owner { cell: 1, group: 0 }
    );
    let first = group.round_cell(0).unwrap();
    let repeated = group.round_cell(0).unwrap();
    assert_eq!(first.to_bits(), repeated.to_bits());
    assert_eq!(first.roundoff(), repeated.roundoff());
    let last = {
        let temporary = admit_lift(words).unwrap().uniform_group(0).unwrap();
        temporary.round_cell(2).unwrap()
    };
    check(words, &last);
}

#[test]
fn maximum_group_capacity_does_not_overflow_a_floating_sum() {
    let owners = [0; 4096];
    let capacities = [f64::MAX.to_bits(); 4096];
    let amounts = [f64::MAX.to_bits()];
    let words = Words {
        owners: &owners,
        capacities: &capacities,
        amounts: &amounts,
    };
    let group = admit_lift(words).unwrap().uniform_group(0).unwrap();
    for i in [0, 4095] {
        let cell = group.round_cell(i).unwrap();
        assert_eq!(cell.to_bits(), f64::MAX.to_bits() - (12_u64 << 52));
        check(words, &cell);
    }
}

proptest! {
    #[test]
    fn complete_partition_matches_rational_rounding_and_signed_ledger(
        cells in prop::collection::vec((1_u64..0x7ff0_0000_0000_0000, any::<usize>()), 1..25),
        requested in 1_usize..9,
        targets in prop::collection::vec(0_u64..0x7ff0_0000_0000_0000, 8),
    ) {
        let coarse = requested.min(cells.len());
        let owners: Vec<_> = cells.iter().enumerate().map(|(i, cell)| if i < coarse { i } else { cell.1 % coarse }).collect();
        let capacities: Vec<_> = cells.iter().map(|cell| cell.0).collect();
        let amounts: Vec<_> = (0..coarse).map(|group| {
            let maximum = (0..cells.len()).filter(|&i| owners[i] == group).map(|i| capacities[i]).max().unwrap();
            targets[group].min(maximum)
        }).collect();
        let words = Words { owners: &owners, capacities: &capacities, amounts: &amounts };
        let admitted = admit_lift(words).unwrap();
        let mut output = vec![0; cells.len()];
        let mut receipt_sum = BigInt::from(0);
        for g in 0..coarse {
            let group = admitted.uniform_group(g).unwrap();
            let mut numerator = BigInt::from(0);
            for (i, out) in output.iter_mut().enumerate() {
                if owners[i] == g {
                    let cell = group.round_cell(i).unwrap();
                    numerator += check(words, &cell);
                    *out = cell.to_bits();
                }
            }
            let denominator = BigInt::from(integer(group.denominator().register()));
            prop_assert_eq!(&numerator % &denominator, BigInt::from(0));
            receipt_sum += numerator / denominator;
        }
        let before: BigUint = amounts.iter().map(|word| units(*word)).sum();
        let after: BigUint = output.iter().map(|word| units(*word)).sum();
        prop_assert_eq!(receipt_sum, BigInt::from(after) - BigInt::from(before));
    }
}
