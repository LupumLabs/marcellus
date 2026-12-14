//! Normal ordering for the periodic Hall guide operator.

/// Scalar half-bandwidth before elimination in a three-component slab mode.
pub const HALF_BANDWIDTH: usize = 14;

/// Map a physical layer and zero-based component to a scalar slot.
///
/// Fold the normal cycle into `0, n-1, 1, n-2, ...`, keeping each triple
/// together. A cyclic step moves at most two blocks, even across the seam.
/// Return `None` for invalid coordinates or an unrepresentable scalar count.
pub fn folded_slot(layers: usize, layer: usize, component: usize) -> Option<usize> {
    if layer >= layers || component >= 3 || layers > usize::MAX / 3 {
        return None;
    }
    let back = layers - 1 - layer;
    let block = if layer <= back {
        2 * layer
    } else {
        2 * back + 1
    };
    Some(3 * block + component)
}

#[cfg(test)]
mod tests {
    use super::*;
    use proptest::prelude::*;

    #[test]
    fn both_arms_cover_the_cycle_once() {
        for n in 1_usize..=65 {
            let layers = (0..n.div_ceil(2)).flat_map(|i| [i, n - 1 - i]).take(n);
            for (position, layer) in layers.enumerate() {
                for axis in 0..3 {
                    assert_eq!(folded_slot(n, layer, axis), Some(3 * position + axis));
                }
            }
        }
    }

    #[test]
    fn reject_bad_coordinates_and_unrepresentable_triples() {
        assert_eq!(folded_slot(0, 0, 0), None);
        assert_eq!(folded_slot(4, 4, 0), None);
        assert_eq!(folded_slot(4, 0, 3), None);
        let n = usize::MAX / 3;
        assert_eq!(folded_slot(n + 1, 0, 0), None);
        assert_eq!(folded_slot(n, n / 2, 2), Some(3 * n - 1));
    }

    proptest! {
        #[test]
        fn two_steps_fit_even_across_the_seam(
            n in 1..=usize::MAX / 3,
            seed in any::<usize>(),
            step in 0..=2_usize,
            a in 0..3_usize,
            b in 0..3_usize,
        ) {
            let i = seed % n;
            let row = folded_slot(n, i, a).unwrap();
            let col = folded_slot(n, (i + step) % n, b).unwrap();
            prop_assert!(row < 3 * n && col < 3 * n);
            prop_assert!(row.abs_diff(col) <= HALF_BANDWIDTH);
        }
    }
}
