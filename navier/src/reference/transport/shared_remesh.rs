//! Exact shared-remesh reachability with unrestricted cell support.
//!
//! Geometry and installation are responsibilities of the calling simulation.

use crate::reference::Register;
use std::{cmp::Ordering, fmt};

#[cfg(test)]
mod tests;

/// Nonnegative amounts in exact units, fixed per column across both meshes.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CellAmounts {
    pub actual: u64,
    pub reference: u64,
}

/// A refusal to certify shared-remesh reachability.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Refusal {
    EmptyBefore,
    EmptyAfter,
    ActualMassMismatch {
        before: u128,
        after: u128,
    },
    ReferenceMassMismatch {
        before: u128,
        after: u128,
    },
    /// The target hinge exceeds the source hinge at this source cell's
    /// ratio `a / (a + r)`. The first violation is chosen by descending
    /// ratio, then ascending index in `before`.
    HingeViolation {
        source_cell: usize,
    },
    /// The scratch index vectors could not be reserved.
    WorkspaceAllocation,
}

/// Evidence of a shared remesh for these exact borrowed amount slices.
pub struct Checked<'a> {
    before: &'a [CellAmounts],
    after: &'a [CellAmounts],
}

impl fmt::Debug for Checked<'_> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_struct("Checked")
            .field("before_cells", &self.before.len())
            .field("after_cells", &self.after.len())
            .finish_non_exhaustive()
    }
}

impl<'a> Checked<'a> {
    pub fn before(&self) -> &'a [CellAmounts] {
        self.before
    }

    pub fn after(&self) -> &'a [CellAmounts] {
        self.after
    }
}

/// Checks that one nonnegative real matrix maps both amount columns exactly.
///
/// Each old cell is a matrix column summing to one. Each new cell is a row.
/// Both meshes must be nonempty. For lengths `n` and `m`, the check uses
/// O((n + m) log(n + m)) time and O(n + m) scratch space.
pub fn check_shared_remesh<'a>(
    before: &'a [CellAmounts],
    after: &'a [CellAmounts],
) -> Result<Checked<'a>, Refusal> {
    if before.is_empty() {
        return Err(Refusal::EmptyBefore);
    }
    if after.is_empty() {
        return Err(Refusal::EmptyAfter);
    }
    let before_mass = Totals::of(before);
    let after_mass = Totals::of(after);
    if before_mass.actual != after_mass.actual {
        return Err(Refusal::ActualMassMismatch {
            before: before_mass.actual,
            after: after_mass.actual,
        });
    }
    if before_mass.reference != after_mass.reference {
        return Err(Refusal::ReferenceMassMismatch {
            before: before_mass.reference,
            after: after_mass.reference,
        });
    }

    // Mass conservation settles the endpoint hinges. Between source knots
    // the source hinge is affine and the target hinge is convex.
    if before
        .iter()
        .any(|cell| cell.actual != 0 && cell.reference != 0)
    {
        check_interior_hinges(before, after)?;
    }
    Ok(Checked { before, after })
}

fn check_interior_hinges(before: &[CellAmounts], after: &[CellAmounts]) -> Result<(), Refusal> {
    let before_order = sorted_nonzero(before)?;
    let after_order = sorted_nonzero(after)?;
    let mut after_in_order = after_order.into_iter().map(|index| after[index]).peekable();
    let mut before_active = Totals::default();
    let mut after_active = Totals::default();

    for source_cell in before_order {
        let knot = before[source_cell];
        if knot.actual != 0 && knot.reference != 0 {
            while let Some(cell) =
                after_in_order.next_if(|&cell| compare_ratios(cell, knot).is_gt())
            {
                after_active.add(cell);
            }
            // Earlier source cells at the same ratio contribute zero here.
            let source_hinge = before_active.scaled_hinge(knot);
            let target_hinge = after_active.scaled_hinge(knot);
            if target_hinge.compare(&source_hinge).is_gt() {
                return Err(Refusal::HingeViolation { source_cell });
            }
        }
        before_active.add(knot);
    }
    Ok(())
}

fn sorted_nonzero(cells: &[CellAmounts]) -> Result<Vec<usize>, Refusal> {
    let indices = cells
        .iter()
        .enumerate()
        .filter_map(|(index, cell)| (cell.actual != 0 || cell.reference != 0).then_some(index));
    let mut order = Vec::new();
    order
        .try_reserve_exact(indices.clone().count())
        .map_err(|_| Refusal::WorkspaceAllocation)?;
    order.extend(indices);
    order.sort_unstable_by(|&left, &right| {
        compare_ratios(cells[right], cells[left]).then_with(|| left.cmp(&right))
    });
    Ok(order)
}

// Compare a / (a + r) by cross multiplication on nonzero pairs.
fn compare_ratios(left: CellAmounts, right: CellAmounts) -> Ordering {
    let left_product = u128::from(left.actual) * u128::from(right.reference);
    let right_product = u128::from(right.actual) * u128::from(left.reference);
    left_product.cmp(&right_product)
}

#[derive(Default)]
struct Totals {
    actual: u128,
    reference: u128,
}

impl Totals {
    fn of(cells: &[CellAmounts]) -> Self {
        let mut totals = Self::default();
        for &cell in cells {
            totals.add(cell);
        }
        totals
    }

    fn add(&mut self, cell: CellAmounts) {
        // Slice length fits u64 on supported targets, so each sum fits u128.
        self.actual += u128::from(cell.actual);
        self.reference += u128::from(cell.reference);
    }

    // At t = a / (a + r), the hinge scaled by a + r is r*A - a*R
    // for the accumulated cells, whose ratios are at least t.
    fn scaled_hinge(&self, knot: CellAmounts) -> Register<3> {
        let mut hinge = scale_total(self.actual, knot.reference);
        hinge.subtract(&scale_total(self.reference, knot.actual));
        hinge
    }
}

fn scale_total(total: u128, factor: u64) -> Register<3> {
    let total = Register::from_limbs([total as u64, (total >> 64) as u64]);
    let (product, high) = total.mul_word(factor);
    let [low, middle] = *product.limbs();
    Register::from_limbs([low, middle, high])
}
