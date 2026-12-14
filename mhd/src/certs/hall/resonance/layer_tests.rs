use super::*;
use Orientation::{Forward, Reflected};
use proptest::prelude::*;

#[test]
fn rejects_constant_and_aliased_carriers() {
    assert_eq!(orientation(0, 0, 0), Err(CarrierError::ZeroMode));
    for (n, m) in [(0, 1), (4, 1), (32, 8), (31, 8), (u32::MAX, u32::MAX)] {
        assert_eq!(orientation(n, m, 0), Err(CarrierError::Undersampled));
    }
}

#[test]
fn reflect_after_resolving_both_zero_phases() {
    for (n, i) in [(5, 2), (6, 1), (6, 4)] {
        let tie = orientation(n, 1, i).unwrap();
        assert_eq!(tie, Forward);
        assert_eq!(opposite(tie), Reflected);
    }
    // The quarter-wave boundary is strict. Just above it the word is asymmetric.
    let word = [0, 1, 2, 3, 4].map(|i| orientation(5, 1, i).unwrap());
    assert_eq!(word, [Forward, Reflected, Forward, Forward, Reflected]);
}

#[test]
fn prime_and_tie_rich_grids_have_the_same_jump_law() {
    for (n, m, ties) in [
        (1009, 31, 1),
        (4524, 78, 156),
        (9103, 471, 1),
        (14322, 651, 1302),
    ] {
        let sign = |i| orientation(n, m, i).unwrap();
        let mut changes = 0;
        let mut zeros = 0;
        for i in 0..n {
            changes += u32::from(sign(i) != sign(i + 1));
            // Reflection sends each nonzero sine to its negative.
            zeros += u32::from(sign(i) == sign(n - 1 - i));
        }
        assert_eq!(zeros, ties);
        assert_eq!(changes, 4 * m);
    }
}

#[test]
fn last_midpoint_near_the_largest_valid_mode() {
    let n = u32::MAX;
    let m = n / 4;
    assert_eq!(orientation(n, m, n - 1), Ok(Reflected));
    assert_eq!(orientation(n, m, n), Ok(Forward));
    assert_eq!(orientation(n, m + 1, n), Err(CarrierError::Undersampled));
}

proptest! {
    #[test]
    fn signs_match_half_turn_parity(n in 5..=u32::MAX, seed in any::<u32>(), i in any::<u32>()) {
        let m = 1 + seed % ((n - 1) / 4);
        let phase = 2 * u128::from(m) * (2 * u128::from(i) + 1);
        let cells = u128::from(n);
        let expected = if phase.is_multiple_of(cells) || (phase / cells).is_multiple_of(2) {
            Forward
        } else {
            Reflected
        };
        let actual = orientation(n, m, i).unwrap();
        prop_assert_eq!(actual, expected);
        prop_assert_eq!(actual, orientation(n, m, i % n).unwrap());
        prop_assert_eq!(opposite(opposite(actual)), actual);
    }
}
