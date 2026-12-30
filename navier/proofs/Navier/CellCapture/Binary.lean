import Navier.CellCapture.Energy
import Navier.ProbeCapture.Weights

/-! Final rounding can increase a cell plot's energy. Bound its effect
using the larger face magnitude and the binary64 midpoint error. -/

namespace Navier.CellCapture

open Aeneas Aeneas.Std Result Finset NavierCellCapture
open Navier.ExactSumCapture (realValue)
open Navier.ExactRoundCapture (Correct errorBound)
open Navier.ProbeCapture (Finite interval)

set_option autoImplicit false
noncomputable section

private theorem local_error {x y l h : ℝ} (lo : l ≤ x) (hi : x ≤ h) (yl : l ≤ y)
    (yh : y ≤ h) (close : |y - x| ≤ errorBound x) :
    |y ^ 2 / 2 - x ^ 2 / 2| ≤ errorBound x * max |l| |h| := by
  have bounded {z : ℝ} (left : l ≤ z) (right : z ≤ h) : |z| ≤ max |l| |h| :=
    abs_le.mpr ⟨(neg_le_neg (le_max_left |l| |h|)).trans ((neg_abs_le l).trans left),
      right.trans ((le_abs_self h).trans (le_max_right _ _))⟩
  rw [show y ^ 2 / 2 - x ^ 2 / 2 = (y - x) * ((y + x) / 2) by ring, abs_mul]
  apply mul_le_mul close _ (abs_nonneg _) ((abs_nonneg _).trans close)
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2), div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  exact (abs_add_le _ _).trans (by linarith [bounded yl yh, bounded lo hi])

theorem midpoint {l h w : U64} {neg : Bool} (a : Finite l) (b : Finite h)
    (round : Correct ((realValue l + realValue h) / 2) neg w) :
    Finite w ∧
    min (realValue l) (realValue h) ≤ realValue w ∧
    realValue w ≤ max (realValue l) (realValue h) ∧
    |realValue w ^ 2 / 2 - ((realValue l + realValue h) / 2) ^ 2 / 2| ≤
      errorBound ((realValue l + realValue h) / 2) * max |realValue l| |realValue h| := by
  rcases le_total (realValue l) (realValue h) with order | order
  · obtain ⟨finite, left, right⟩ := interval a b (by linarith) (by linarith) round
    rw [min_eq_left order, max_eq_right order]
    exact ⟨finite, left, right, local_error (by linarith) (by linarith) left right (round.error finite)⟩
  · obtain ⟨finite, left, right⟩ := interval b a (by linarith) (by linarith) round
    rw [min_eq_right order, max_eq_left order, max_comm |realValue l|]
    exact ⟨finite, left, right, local_error (by linarith) (by linarith) left right (round.error finite)⟩

/-- One row, with an externally supplied nearest-even midpoint. The squared
norms themselves are real sums over the returned and stored words. -/
theorem rounded_energy {R : Type} (reader : core.ops.function.Fn R Usize ℝ)
    (r : R) (n : Usize) (periodic : Bool) (u : ℕ → ℝ) (l h w : ℕ → U64)
    (positive : 0 < n.val) (wall : periodic = false → u 0 = 0)
    (read : ∀ j : Usize, j.val < n.val → reader.call r j = ok (u j.val))
    (observed : ∀ i : Usize, i.val < n.val →
      pair.faces reader i n periodic 0 r =
        ok (Std.Array.make 2#usize [realValue (l i.val), realValue (h i.val)]))
    (finite : ∀ i < n.val, Finite (l i) ∧ Finite (h i))
    (round : ∀ i < n.val, ∃ neg, Correct ((realValue (l i) + realValue (h i)) / 2) neg (w i)) :
    |energy n.val (realValue ∘ w) + loss n.val (realValue ∘ l) (realValue ∘ h) - energy n.val u| ≤
      ∑ i ∈ range n.val, errorBound ((realValue (l i) + realValue (h i)) / 2) *
        max |realValue (l i)| |realValue (h i)| := by
  have balance := (captured_energy reader r n periodic u (realValue ∘ l) (realValue ∘ h)
    positive wall read observed).1
  rw [← balance, add_sub_add_right_eq_sub, energy, energy, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  obtain ⟨low, high⟩ := finite i (mem_range.mp hi)
  obtain ⟨_, rounded⟩ := round i (mem_range.mp hi)
  exact (midpoint low high rounded).2.2.2

end

/-- info: 'Navier.CellCapture.rounded_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rounded_energy

end Navier.CellCapture
