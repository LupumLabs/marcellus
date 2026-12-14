use navier::reference::handoff::{AdmissionError, Component, Words, admit_lift};
use num_bigint::BigUint;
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

#[test]
fn equality_and_signed_zero_amounts_are_admitted() {
    let owners = [0, 1, 1];
    let capacities = [1.0_f64.to_bits(), 2.0_f64.to_bits(), 3.0_f64.to_bits()];
    for amounts in [
        [1.0_f64.to_bits(), 5.0_f64.to_bits()],
        [0, (-0.0_f64).to_bits()],
    ] {
        let words = Words {
            owners: &owners,
            capacities: &capacities,
            amounts: &amounts,
        };
        let admitted = admit_lift(words).unwrap();
        assert!(std::ptr::eq(admitted.words().owners, &owners[..]));
        assert!(std::ptr::eq(admitted.words().capacities, &capacities[..]));
        assert!(std::ptr::eq(admitted.words().amounts, &amounts[..]));
    }
}

#[test]
fn exact_tiny_excess_is_refused() {
    let capacities = [0.0625_f64.to_bits(), 2.0_f64.powi(-57).to_bits()];
    let amounts = [0.0625_f64.to_bits() + 1];
    assert_eq!(
        units(amounts[0]) - units(capacities[0]) - units(capacities[1]),
        BigUint::from(1_u8) << (1074 - 57)
    );
    let words = Words {
        owners: &[0, 0],
        capacities: &capacities,
        amounts: &amounts,
    };
    assert_eq!(
        admit_lift(words).unwrap_err(),
        AdmissionError::OverCapacity { group: 0 }
    );
}

#[test]
fn maximum_extent_and_values_fit_without_floating_sums() {
    let owners: Vec<_> = (0..4096).map(|i| i % 64).collect();
    let capacities = [f64::MAX.to_bits(); 4096];
    let amounts = [f64::MAX.to_bits(); 64];
    assert!(
        admit_lift(Words {
            owners: &owners,
            capacities: &capacities,
            amounts: &amounts
        })
        .is_ok()
    );
    assert!(
        admit_lift(Words {
            owners: &[0; 4096],
            capacities: &capacities,
            amounts: &amounts[..1]
        })
        .is_ok()
    );
}

#[test]
fn shape_and_owner_refusals_precede_indexing() {
    let one = [1.0_f64.to_bits()];
    for words in [
        Words {
            owners: &[],
            capacities: &[],
            amounts: &one,
        },
        Words {
            owners: &[0],
            capacities: &one,
            amounts: &[],
        },
        Words {
            owners: &[0],
            capacities: &one,
            amounts: &[0; 2],
        },
        Words {
            owners: &[0; 4097],
            capacities: &[0; 4097],
            amounts: &one,
        },
        Words {
            owners: &[0; 65],
            capacities: &[0; 65],
            amounts: &[0; 65],
        },
    ] {
        assert_eq!(admit_lift(words).unwrap_err(), AdmissionError::Dimension);
    }
    assert_eq!(
        admit_lift(Words {
            owners: &[],
            capacities: &one,
            amounts: &one
        })
        .unwrap_err(),
        AdmissionError::Shape
    );
    assert_eq!(
        admit_lift(Words {
            owners: &[usize::MAX],
            capacities: &one,
            amounts: &one
        })
        .unwrap_err(),
        AdmissionError::Owner { cell: 0 }
    );
    assert_eq!(
        admit_lift(Words {
            owners: &[0, 0],
            capacities: &[one[0]; 2],
            amounts: &[0; 2]
        })
        .unwrap_err(),
        AdmissionError::EmptyGroup { group: 1 }
    );
}

#[test]
fn invalid_words_and_zero_capacity_have_specific_refusals() {
    for (word, error) in [
        (
            f64::NAN.to_bits(),
            AdmissionError::Nonfinite {
                component: Component::Capacity { cell: 0 },
            },
        ),
        (
            f64::NEG_INFINITY.to_bits(),
            AdmissionError::Nonfinite {
                component: Component::Capacity { cell: 0 },
            },
        ),
        (
            (-1.0_f64).to_bits(),
            AdmissionError::Negative {
                component: Component::Capacity { cell: 0 },
            },
        ),
        (
            (-0.0_f64).to_bits(),
            AdmissionError::ZeroCapacity { cell: 0 },
        ),
        (0, AdmissionError::ZeroCapacity { cell: 0 }),
    ] {
        assert_eq!(
            admit_lift(Words {
                owners: &[0],
                capacities: &[word],
                amounts: &[0]
            })
            .unwrap_err(),
            error
        );
    }
    for (word, error) in [
        (
            f64::NEG_INFINITY.to_bits(),
            AdmissionError::Nonfinite {
                component: Component::Amount { group: 0 },
            },
        ),
        (
            (-f64::from_bits(1)).to_bits(),
            AdmissionError::Negative {
                component: Component::Amount { group: 0 },
            },
        ),
    ] {
        assert_eq!(
            admit_lift(Words {
                owners: &[0],
                capacities: &[1],
                amounts: &[word]
            })
            .unwrap_err(),
            error
        );
    }
    assert!(
        admit_lift(Words {
            owners: &[0],
            capacities: &[1],
            amounts: &[1]
        })
        .is_ok()
    );
}

proptest! {
    #[test]
    fn acceptance_matches_exact_group_capacity(
        cells in prop::collection::vec((1_u64..0x7ff0_0000_0000_0000, any::<usize>()), 1..130),
        requested in 1_usize..65,
        target in prop::collection::vec(0_u64..0x7ff0_0000_0000_0000, 64),
    ) {
        let coarse = requested.min(cells.len());
        let owners: Vec<_> = cells.iter().enumerate().map(|(i, cell)| if i < coarse { i } else { cell.1 % coarse }).collect();
        let capacities: Vec<_> = cells.iter().map(|cell| cell.0).collect();
        let mut exact = vec![BigUint::from(0_u8); coarse];
        for (cell, owner) in owners.iter().enumerate() {
            exact[*owner] += units(capacities[cell]);
        }
        let first_excess = (0..coarse).find(|&group| units(target[group]) > exact[group]);
        let actual = admit_lift(Words { owners: &owners, capacities: &capacities, amounts: &target[..coarse] });
        match first_excess {
            None => prop_assert!(actual.is_ok()),
            Some(group) => prop_assert_eq!(actual.unwrap_err(), AdmissionError::OverCapacity { group }),
        }
    }
}
