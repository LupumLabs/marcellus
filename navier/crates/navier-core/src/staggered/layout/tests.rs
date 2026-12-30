use num_bigint::BigUint;
use proptest::prelude::*;
use proptest::test_runner::TestCaseResult;

use super::{Ends, Layout, LayoutError, geometry};

const LIMIT: usize = isize::MAX as usize / size_of::<f64>();

#[test]
fn last_allocatable_shape_and_first_refused_shape() {
    let n = LIMIT / 5 - 2;
    let grid = |n| Layout::new([n, 3], [1.0; 2], [Ends::Periodic; 2]);
    let layout = grid(n).unwrap();
    assert_eq!(layout.padded_len(), (n + 2) * 5);
    let last = [n - 1, 2];
    assert_eq!(layout.index(layout.padded(last)), last);
    for large in [n + 1, usize::MAX / 2, usize::MAX - 1, usize::MAX] {
        assert_eq!(grid(large), Err(LayoutError::Size));
    }
}

fn checked<const D: usize>(cells: [usize; D]) -> TestCaseResult {
    let entries: BigUint = cells.iter().map(|&n| BigUint::from(n) + 2u8).product();
    let fits = entries <= BigUint::from(LIMIT);
    prop_assert_eq!(geometry::fits(&cells, LIMIT), fits);
    let result = Layout::new(cells, [1.0; D], [Ends::Periodic; D]);
    prop_assert_eq!(result.is_ok(), fits);
    Ok(())
}

fn positions<const D: usize>(cells: [usize; D]) -> TestCaseResult {
    let grid = Layout::new(cells, [1.0; D], [Ends::Periodic; D]).unwrap();
    let strides = grid.strides();
    let margin = strides.iter().sum::<usize>();
    let mut dense = 0;
    for row in grid.rows([0; D]) {
        for last in 0..cells[D - 1] {
            let mut index = row;
            index[D - 1] = last;
            let at = grid.padded(index);
            prop_assert!(grid.contains(index));
            prop_assert_eq!(grid.index(at), index);
            prop_assert_eq!(grid.dense(index), dense);
            prop_assert!(margin <= at && at + margin < grid.padded_len());
            for axis in 0..D {
                let mut next = index;
                next[axis] += 1;
                if next[axis] == cells[axis] {
                    prop_assert!(!grid.contains(next));
                } else {
                    prop_assert_eq!(grid.padded(next), at + strides[axis]);
                }
            }
            dense += 1;
        }
    }
    prop_assert_eq!(dense, cells.iter().product::<usize>());
    Ok(())
}

proptest! {
    #[test]
    fn admission_matches_unbounded_arithmetic(
        cells in proptest::array::uniform3(prop_oneof![3usize..=128, 3..=usize::MAX]),
    ) {
        checked([cells[0], cells[1]])?;
        checked(cells)?;
    }

    #[test]
    fn dense_cells_and_padded_faces_share_indices_and_leave_a_ghost_shell(
        cells in proptest::array::uniform3(3usize..=10),
    ) {
        positions([cells[0], cells[1]])?;
        positions(cells)?;
    }
}
