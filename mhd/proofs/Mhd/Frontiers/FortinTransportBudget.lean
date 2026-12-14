import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Finite assembly of the local mean-jump energy estimates. -/

namespace Mhd.FortinTransportBudget

open scoped BigOperators

/-- Sum the local majorants using a single gradient energy per source cell.
For the octree, `scale` is the output side length, `majorant` comes from the
mass or stiffness matrix, and `charge` is the face-jump or boundary-anchor estimate.
The column hypothesis must hold on the whole assembly. -/
theorem weighted_column_sum_bound
    {Output Edge Cell : Type*} [Fintype Output] [Fintype Edge] [Fintype Cell]
    (scale localEnergy : Output → ℝ) (majorant : Output → Edge → ℝ)
    (jumpEnergy : Edge → ℝ) (charge : Edge → Cell → ℝ) (energy : Cell → ℝ) (budget : ℝ)
    (hscale : ∀ k, 0 ≤ scale k) (hmajorant : ∀ k e, 0 ≤ majorant k e)
    (henergy : ∀ j, 0 ≤ energy j)
    (hlocal : ∀ k, localEnergy k ≤ ∑ e, (scale k * majorant k e) * jumpEnergy e)
    (hjump : ∀ e, jumpEnergy e ≤ ∑ j, charge e j * energy j)
    (hcolumn : ∀ j, (∑ k, ∑ e, (scale k * majorant k e) * charge e j) ≤ budget) :
    ∑ k, localEnergy k ≤ budget * ∑ j, energy j := by
  calc
    ∑ k, localEnergy k ≤ ∑ k, ∑ e, (scale k * majorant k e) * jumpEnergy e :=
      Finset.sum_le_sum fun k _ => hlocal k
    _ ≤ ∑ k, ∑ e, (scale k * majorant k e) * ∑ j, charge e j * energy j :=
      Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun e _ =>
        mul_le_mul_of_nonneg_left (hjump e) (mul_nonneg (hscale k) (hmajorant k e))
    _ = ∑ k, ∑ e, ∑ j, ((scale k * majorant k e) * charge e j) * energy j := by
      simp only [Finset.mul_sum, mul_assoc]
    _ = ∑ k, ∑ j, ∑ e, ((scale k * majorant k e) * charge e j) * energy j :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ j, (∑ k, ∑ e, (scale k * majorant k e) * charge e j) * energy j := by
      simp only [Finset.sum_mul]
      exact Finset.sum_comm
    _ ≤ ∑ j, budget * energy j :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hcolumn j) (henergy j)
    _ = budget * ∑ j, energy j := (Finset.mul_sum ..).symm

/-- One unit-energy source can contribute to every output. Each output charges
exactly one source with row sum one, while their combined charge has no uniform cap. -/
theorem unit_row_sums_do_not_bound_total (budget : ℝ) :
    ∃ n : ℕ, ∃ weight : Fin n → Unit → ℝ,
      (∀ k j, 0 ≤ weight k j) ∧ (∀ k, ∑ j, weight k j = 1) ∧
      budget * (∑ _ : Unit, (1 : ℝ)) < ∑ k, ∑ j, weight k j * 1 := by
  obtain ⟨n, hn⟩ := exists_nat_gt budget
  exact ⟨n, fun _ _ => 1, fun _ _ => zero_le_one, fun _ => by simp, by simpa using hn⟩

end Mhd.FortinTransportBudget
