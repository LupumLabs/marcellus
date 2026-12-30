import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneProjectionWidth

/-! # The exact common transverse balance and the three exceptional sites

No net-charge test is required. The total of the negative projected
products equals the total of the positive ones. After removing at
most three labels, the price for label i retains its own squared
radius rather than the largest distance on the array.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneProjectionFlow

open Electrostatics Resolution.BranchEigen RayPruneProjectionAtom RayPruneProjectionPlane
open RayPruneProjectionWidth
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n k : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {x e v : Space} {j : Fin n} {d a : ℝ} {T : Finset (Fin n)}

def back (p : Fin n → Space) (q : Fin n → ℝ) (x e v : Space) (j : Fin n) :=
  ∑ i, max (-force p q x e v j i) 0

theorem both (off : ∀ i, x ≠ p i) (ax : Axis p q x e) (norm : Normal p q x e v)
    (j : Fin n) : (∑ i, |force p q x e v j i|) = 2 * back p q x e v j := by
  have id (t : ℝ) : |t| = t + 2 * max (-t) 0 := by
    rcases le_total 0 t with h|h
    · rw [abs_of_nonneg h,max_eq_right (neg_nonpos.mpr h)]; ring
    rw [abs_of_nonpos h,max_eq_left (neg_nonneg.mpr h)]
    ring
  simp only [id,Finset.sum_add_distrib,← Finset.mul_sum,cancel off ax norm,zero_add,back]

theorem symmetry (off : ∀ i, x ≠ p i) (ax : Axis p q x e) (norm : Normal p q x e v)
    (j : Fin n) :
    (∑ i, max (force p q x e v j i) 0) = back p q x e v j := by
  have id (t : ℝ) : max t 0 = t + max (-t) 0 := by
    rcases le_total 0 t with h|h
    · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),add_zero]
    rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),add_neg_cancel]
  simp_rw [id (force _ _ _ _ _ _ _)]
  rw [Finset.sum_add_distrib,cancel off ax norm,zero_add,back]

theorem bill (off : ∀ i, x ≠ p i) (ax : Axis p q x e) (norm : Normal p q x e v)
    (unit : ‖v‖ = 1) (width : Width p d) (ap : 0 < a)
    (price : ∀ i ∈ T, a * dist x (p i)^2 ≤ |delta p q x e j i|) :
    ↑(T.card - 3 : ℕ) * (a*d) ≤ 2 * back p q x e v j := by
  let B := T.filter fun i => |⟪x-p i,v⟫| ≤ d
  have few := width.2 x v unit B (fun _ h => (Finset.mem_filter.mp h).2)
  have len : T.card - 3 ≤ (T \ B).card := by
    have split := Finset.card_le_card_sdiff_add_card (s := T) (t := B)
    omega
  have per (i) (hi : i ∈ T \ B) : a*d ≤ |force p q x e v j i| := by
    obtain ⟨mem,away⟩ := Finset.mem_sdiff.mp hi
    have wide : d < |⟪x-p i,v⟫| :=
      lt_of_not_ge fun h => away (Finset.mem_filter.mpr ⟨mem,h⟩)
    have pos := dist_pos.mpr (off i)
    rw [force,abs_mul,linear,abs_div,abs_of_nonneg (sq_nonneg (dist x (p i))),← mul_div_assoc,
      le_div_iff₀ (by positivity),mul_right_comm a]
    exact mul_le_mul (price _ mem) wide.le width.1.le (abs_nonneg _)
  rw [← both off ax norm]
  apply (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr len)
    (mul_pos ap width.1).le).trans
  have low := Finset.sum_le_sum per
  rw [Finset.sum_const,nsmul_eq_mul] at low
  exact low.trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ _) fun _ _ _ => abs_nonneg _)

theorem few (off : ∀ i, x ≠ p i) (ax : Axis p q x e) (norm : Normal p q x e v)
    (unit : ‖v‖ = 1) (width : Width p d) (ap : 0 < a)
    (cost : 2 * back p q x e v j ≤ (k : ℝ) * (a*d))
    (price : ∀ i ∈ T, a * dist x (p i)^2 ≤ |delta p q x e j i|) : T.card ≤ k+3 := by
  have h := (bill off ax norm unit width ap price).trans cost
  have sub : T.card - 3 ≤ k := Nat.cast_le (α := ℝ) |>.mp
    (le_of_mul_le_mul_right h (mul_pos ap width.1))
  omega

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneProjectionFlow
