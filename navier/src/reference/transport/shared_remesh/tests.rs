use super::{CellAmounts, Refusal, check_shared_remesh};
use num_bigint::BigInt;
use num_rational::BigRational;
use proptest::prelude::*;
use std::cmp::Reverse;

const fn cell(actual: u64, reference: u64) -> CellAmounts {
    CellAmounts { actual, reference }
}

#[test]
fn signed_differences_do_not_suffice() {
    let before = [cell(6, 2), cell(2, 6)];
    let after = [cell(7, 3), cell(1, 5)];
    assert_eq!(
        check_shared_remesh(&before, &after).unwrap_err(),
        Refusal::HingeViolation { source_cell: 1 }
    );
}

#[test]
fn fractional_remesh_borrows_rectangular_inputs() {
    let before = [cell(6, 2), cell(0, 0), cell(2, 6)];
    let after = [cell(1, 3), cell(4, 4), cell(3, 1), cell(0, 0)];
    // The nonzero old cells each send one half to row 1 and one half
    // to their respective rows 2 and 0. The zero cell maps to row 3.
    let checked = check_shared_remesh(&before, &after).unwrap();
    assert!(std::ptr::eq(checked.before(), before.as_slice()));
    assert!(std::ptr::eq(checked.after(), after.as_slice()));
}

#[test]
fn empty_meshes_are_refused_even_at_zero_mass() {
    let zeros = [cell(0, 0)];
    assert_eq!(
        check_shared_remesh(&[], &zeros).unwrap_err(),
        Refusal::EmptyBefore
    );
    assert_eq!(
        check_shared_remesh(&zeros, &[]).unwrap_err(),
        Refusal::EmptyAfter
    );
}

#[test]
fn each_mass_is_checked_above_u64_range() {
    let max = u64::MAX;
    let before = [cell(max, 1), cell(1, max)];
    assert_eq!(
        check_shared_remesh(&before, &[cell(0, max), cell(0, 1)]).unwrap_err(),
        Refusal::ActualMassMismatch {
            before: 1 << 64,
            after: 0,
        }
    );
    assert_eq!(
        check_shared_remesh(&before, &[cell(max, 0), cell(1, 0)]).unwrap_err(),
        Refusal::ReferenceMassMismatch {
            before: 1 << 64,
            after: 0,
        }
    );
}

#[test]
fn axes_and_zero_cells_allow_arbitrary_balanced_splits() {
    let max = u64::MAX;
    let zero = cell(0, 0);
    assert!(
        check_shared_remesh(
            &[zero, cell(max, 0), zero],
            &[cell(max - 1, 0), zero, cell(1, 0)]
        )
        .is_ok()
    );
    assert!(
        check_shared_remesh(
            &[zero, cell(0, max), zero],
            &[cell(0, max - 1), zero, cell(0, 1)]
        )
        .is_ok()
    );
    assert!(
        check_shared_remesh(&[zero, cell(0, max), zero, cell(max, 0)], &[cell(max, max)]).is_ok()
    );
    assert!(check_shared_remesh(&[zero, zero], &[zero]).is_ok());
}

#[test]
fn zeros_and_axes_participate_correctly_around_interior_knots() {
    let max = u64::MAX;
    let zero = cell(0, 0);
    let before = [zero, cell(0, max), zero, cell(max, 0), cell(max, max), zero];
    let after = [
        cell(max, max),
        zero,
        cell(max - 1, 0),
        cell(1, 0),
        cell(0, max),
    ];
    assert!(check_shared_remesh(&before, &after).is_ok());
}

#[test]
fn tied_knots_report_the_lowest_source_index() {
    let before = [cell(0, 0), cell(1, 3), cell(3, 1), cell(2, 6)];
    let after = [cell(5, 4), cell(1, 6)];
    assert_eq!(
        check_shared_remesh(&before, &after).unwrap_err(),
        Refusal::HingeViolation { source_cell: 1 }
    );
}

#[test]
fn highest_violating_knot_precedes_the_lower_source_index() {
    let before = [cell(1, 3), cell(3, 1)];
    let after = [cell(0, 4), cell(4, 0)];
    assert_eq!(
        check_shared_remesh(&before, &after).unwrap_err(),
        Refusal::HingeViolation { source_cell: 1 }
    );
}

#[test]
fn scaled_hinge_can_cross_u128_range() {
    let max = u64::MAX;
    let before = [cell(max, 0), cell(2, 0), cell(max, max)];
    let after = [cell(max, 0), cell(3, 0), cell(max - 1, max)];
    // At the source knot t = 1/2, the scaled hinge grows from u128::MAX
    // to u128::MAX + u64::MAX.
    assert_eq!(
        check_shared_remesh(&before, &after).unwrap_err(),
        Refusal::HingeViolation { source_cell: 2 }
    );
    assert!(check_shared_remesh(&after, &before).is_ok());
}

#[test]
fn near_collinear_extremes_resolve_a_unit_hinge_gap() {
    let max = u64::MAX;
    let before = [cell(max - 1, max - 2); 2];
    let after = [cell(max, max - 1), cell(max - 2, max - 3)];
    assert_eq!(
        check_shared_remesh(&before, &after).unwrap_err(),
        Refusal::HingeViolation { source_cell: 0 }
    );
    assert!(check_shared_remesh(&after, &before).is_ok());
}

fn direct_hinge(cells: &[CellAmounts], knot: CellAmounts) -> BigInt {
    cells
        .iter()
        .map(|cell| {
            let actual = BigInt::from(cell.actual) * knot.reference;
            let reference = BigInt::from(cell.reference) * knot.actual;
            (actual - reference).max(BigInt::ZERO)
        })
        .sum()
}

proptest! {
    #[test]
    fn sweep_matches_direct_hinges(
        before_len in 1_usize..9,
        after_len in 1_usize..9,
        atoms in prop::collection::vec((any::<u64>(), any::<u64>(), any::<[u8; 4]>()), 1..25),
    ) {
        let mut before = vec![cell(0, 0); before_len];
        let mut after = vec![cell(0, 0); after_len];
        let divisor = atoms.len() as u64;
        for (actual, reference, [old_actual, old_reference, new_actual, new_reference]) in atoms {
            let actual = actual / divisor;
            let reference = reference / divisor;
            before[usize::from(old_actual) % before_len].actual += actual;
            before[usize::from(old_reference) % before_len].reference += reference;
            after[usize::from(new_actual) % after_len].actual += actual;
            after[usize::from(new_reference) % after_len].reference += reference;
        }

        let first_violation = before
            .iter()
            .copied()
            .enumerate()
            .filter(|&(_, knot)| direct_hinge(&after, knot) > direct_hinge(&before, knot))
            .max_by_key(|&(source_cell, knot)| {
                let actual = BigInt::from(knot.actual);
                let carrier = &actual + knot.reference;
                (BigRational::new(actual, carrier), Reverse(source_cell))
            });
        let expected = match first_violation {
            Some((source_cell, _)) => Err(Refusal::HingeViolation { source_cell }),
            None => Ok(()),
        };
        prop_assert_eq!(check_shared_remesh(&before, &after).map(|_| ()), expected);
    }
}
