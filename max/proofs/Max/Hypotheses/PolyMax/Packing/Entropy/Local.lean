import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card

/-! # A local count after deleting a largest cluster

The logarithmic cost is summed over sites in twice the original radius.
This buffer accounts for sites near the boundary of the group.
-/

namespace Max.Hypotheses.PolyMax.Packing.Entropy

open Finset

set_option autoImplicit false
noncomputable section

variable {X : Type*} [MetricSpace X]

/-- The sites strictly inside the indicated ball. -/
def region (P : Finset X) (x : X) (R : ℝ) : Finset X := P.filter fun y => dist x y < R

/-- Site count in a closed ball. -/
def count (P : Finset X) (x : X) (R : ℝ) : ℕ := #(P.filter fun y => dist x y ≤ R)

/-- Number left after removing a largest closed ball of radius r
centered at a member of A. This is zero when A is empty. -/
def retained (A : Finset X) (r : ℝ) : ℕ := A.card - A.sup fun x => count A x r

theorem count_pos {P : Finset X} {x : X} (hx : x ∈ P) {R : ℝ} (h : 0 ≤ R) :
    0 < (count P x R : ℝ) := by
  exact Nat.cast_pos.mpr (card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, by simpa⟩⟩)

theorem count_mono (P : Finset X) (x : X) : Monotone (count P x) := by
  intro a b h
  exact card_le_card fun _ hy => mem_filter.mpr ⟨(mem_filter.mp hy).1,
    (mem_filter.mp hy).2.trans h⟩

/-- Every ball of half the cluster radius misses at least the retained count. -/
theorem missed (A : Finset X) (r : ℝ) (u : X) :
    retained A r ≤ #(A.filter fun y => ¬ dist u y ≤ r/2) := by
  have small : count A u (r/2) ≤ A.sup (fun x => count A x r) := by
    by_cases hit : (A.filter fun y => dist u y ≤ r/2).Nonempty
    · obtain ⟨x, hx⟩ := hit
      obtain ⟨mem, near⟩ := mem_filter.mp hx
      refine le_trans (card_le_card ?_) (le_sup (f := fun y => count A y r) mem)
      intro y hy
      obtain ⟨my, dy⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨my, by linarith [dist_triangle_left x y u]⟩
    simp [count, not_nonempty_iff_eq_empty.mp hit]
  have split := card_filter_add_card_filter_not (s := A) (fun y => dist u y ≤ r/2)
  unfold retained
  unfold count at small ⊢
  omega

private theorem log_bound {a b m N : ℕ} (pos : 0 < (a:ℝ)) (large : a+m ≤ b)
    (bound : a+m ≤ 3*N) :
    (m:ℝ) ≤ 3 * N * (Real.log b - Real.log a) := by
  have le : (a:ℝ) + m ≤ b := by exact_mod_cast large
  have upper : (a:ℝ) + m ≤ 3*N := by exact_mod_cast bound
  have add : 0 < (a:ℝ) + m := by positivity
  have h := Real.one_sub_inv_le_log_of_pos (div_pos add pos)
  rw [Real.log_div add.ne' pos.ne', inv_div] at h
  have step : (m:ℝ) ≤ (a+m : ℝ) * (Real.log (a+m : ℝ) - Real.log a) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h add.le)
    rw [mul_sub, mul_one, mul_div_cancel₀ _ add.ne']
    linarith
  exact step.trans (mul_le_mul upper (sub_le_sub (Real.log_le_log add le) (le_refl _))
    (sub_nonneg.mpr (Real.log_le_log pos (by simp))) (add.le.trans upper))

/-- Local estimate including the boundary buffer. -/
theorem local_count (P : Finset X) (p : X) {r R : ℝ} (hr : 0 < r) (le : r ≤ R) :
    (retained (region P p R) r : ℝ) ≤ 3 *
      ∑ u ∈ region P p (2*R), (Real.log (count P u (4*R)) - Real.log (count P u (r/2))) := by
  classical
  let A := region P p R
  let Q := region P p (2*R)
  let V := region P p (3*R)
  let m := retained A r
  let f (u : X) := Real.log (count P u (4*R)) - Real.log (count P u (r/2))
  have sub : A ⊆ Q := by
    intro u hu
    obtain ⟨h, d⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨h, by linarith⟩
  have pos (u) (hu : u ∈ Q) : 0 < (count P u (r/2):ℝ) :=
    count_pos (mem_filter.mp hu).1 (by positivity)
  have nn (u) (hu : u ∈ Q) : 0 ≤ f u :=
    sub_nonneg.mpr (Real.log_le_log (pos u hu)
      (Nat.cast_le.mpr (count_mono P u (by linarith))))
  have mc : m ≤ A.card := Nat.sub_le _ _
  have mq := mc.trans (card_le_card sub)
  change (m:ℝ) ≤ 3 * ∑ u ∈ Q, f u
  by_cases big : 2*Q.card < V.card
  · have per (u) (hu : u ∈ A) : (1:ℝ) ≤ 3 * f u := by
      have d := (mem_filter.mp hu).2
      have small : count P u (r/2) ≤ Q.card := by
        refine card_le_card fun y hy => ?_
        obtain ⟨my, dy⟩ := mem_filter.mp hy
        exact mem_filter.mpr ⟨my, by linarith [dist_triangle p u y]⟩
      have large : V.card ≤ count P u (4*R) := by
        refine card_le_card fun y hy => ?_
        obtain ⟨my, dy⟩ := mem_filter.mp hy
        exact mem_filter.mpr ⟨my, by linarith [dist_triangle_left u y p]⟩
      have h := log_bound (m := count P u (r/2)) (N := count P u (r/2)) (b := count P u (4*R))
        (pos u (sub hu)) (by omega) (by omega)
      apply le_of_mul_le_mul_left _ (pos u (sub hu))
      rw [mul_one]
      exact h.trans_eq (by unfold f; ring)
    refine le_trans (Nat.cast_le.mpr mc) ?_
    rw [show (A.card : ℝ) = ∑ _u ∈ A, (1:ℝ) by simp]
    refine (sum_le_sum per).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg sub
      (fun u hu _ => nn u hu)) (by norm_num)
  have per (u) (hu : u ∈ Q) : (m:ℝ) ≤ 3 * Q.card * f u := by
    have d := (mem_filter.mp hu).2
    have small : count P u (r/2) ≤ V.card := by
      refine card_le_card fun y hy => ?_
      obtain ⟨my, dy⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨my, by linarith [dist_triangle p u y]⟩
    refine log_bound (pos u hu) ?_ (by omega)
    let D := P.filter (fun y => dist u y ≤ r/2)
    let E := A.filter (fun y => ¬ dist u y ≤ r/2)
    have dis : Disjoint D E := disjoint_left.mpr fun y hy hy' =>
      (mem_filter.mp hy').2 (mem_filter.mp hy).2
    refine (Nat.add_le_add_left (missed A r u) D.card).trans ?_
    rw [← card_union_of_disjoint dis]
    refine card_le_card fun y hy => ?_
    rcases mem_union.mp hy with hd|he
    · exact mem_filter.mpr ⟨(mem_filter.mp hd).1, by linarith [(mem_filter.mp hd).2]⟩
    obtain ⟨my, dy⟩ := mem_filter.mp (mem_filter.mp he).1
    exact mem_filter.mpr ⟨my, by linarith [dist_triangle_left u y p]⟩
  by_cases empty : Q.card = 0
  · have zero : m = 0 := by omega
    simp [zero, card_eq_zero.mp empty]
  have h := sum_le_sum per
  rw [sum_const, nsmul_eq_mul, ← mul_sum] at h
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero empty) : 0 < (Q.card:ℝ))
  exact h.trans_eq (by ring)

end
end Max.Hypotheses.PolyMax.Packing.Entropy
