import Max.Hypotheses.PolyMax.Balance.Variation.Descartes

/-! # Ordered sign changes for the power kernel

For strictly increasing slopes and nonzero coefficients, place one
pivot in each gap where the sign changes. The signs left after those
pivots all agree.
-/

namespace Max.Hypotheses.PolyMax.PowerKernel

open Finset

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {a c : Fin (n + 1) → ℝ}

/-- Number of opposite-sign consecutive pairs. -/
def changes (c : Fin (n + 1) → ℝ) : ℕ :=
  (univ.filter fun i : Fin n => c i.castSucc * c i.succ < 0).card

private theorem propagate {d : Fin (n + 1) → ℝ}
    (h : ∀ i : Fin n, 0 < d i.castSucc * d i.succ) (i j : Fin (n + 1)) :
    0 ≤ d i * d j := by
  have step (k : Fin n) (b : ℝ) (hb : 0 ≤ b * d k.castSucc) : 0 ≤ b * d k.succ := by
    have nz : d k.castSucc ≠ 0 := left_ne_zero_of_mul (h k).ne'
    have p := mul_nonneg hb (h k).le
    rw [show b * d k.castSucc * (d k.castSucc * d k.succ) =
      b * d k.succ * (d k.castSucc * d k.castSucc) by ring] at p
    exact nonneg_of_mul_nonneg_left p (mul_self_pos.mpr nz)
  have first (k : Fin (n+1)) : 0 ≤ d 0 * d k :=
    Fin.induction (mul_self_nonneg _) (fun m => step m _) k
  exact Fin.induction (by rw [mul_comm]; exact first i) (fun k => step k _) j

/-- One factor for each consecutive sign change aligns all coefficients. -/
theorem aligned_of_strictMono (ha : StrictMono a) (nz : ∀ i, c i ≠ 0) :
    ∃ B, B.length = changes c ∧ Aligned a c B := by
  let I := univ.filter fun i : Fin n => c i.castSucc * c i.succ < 0
  let b (i : Fin n) := (a i.castSucc + a i.succ) / 2
  have gap (i : Fin n) : a i.castSucc < b i ∧ b i < a i.succ := by
    have e := ha (Fin.castSucc_lt_succ (i := i))
    unfold b
    constructor <;> linarith
  let B := I.toList.map b
  refine ⟨B, by simp [B, changes, I], propagate ?_⟩
  intro i
  let f (j : Fin n) := (b j - a i.castSucc) * (b j - a i.succ)
  have own : f i < 0 :=
    mul_neg_of_pos_of_neg (sub_pos.mpr (gap i).1) (sub_neg.mpr (gap i).2)
  have other (j : Fin n) (ne : j ≠ i) : 0 < f j := by
    rcases lt_or_gt_of_ne ne with lt | gt
    · have h := (gap j).2.trans_le (ha.monotone (Fin.succ_le_castSucc_iff.mpr lt))
      exact mul_pos_of_neg_of_neg (sub_neg.mpr h)
        (sub_neg.mpr (h.trans (ha Fin.castSucc_lt_succ)))
    have h := (ha.monotone (Fin.succ_le_castSucc_iff.mpr gt)).trans_lt (gap j).1
    exact mul_pos (sub_pos.mpr ((ha Fin.castSucc_lt_succ).trans h)) (sub_pos.mpr h)
  have prod (x : ℝ) : multiplier B x = ∏ j ∈ I, (b j - x) := by
    simp [B, multiplier, List.map_map, prod_map_toList, Function.comp_def]
  change 0 < c i.castSucc * multiplier B (a i.castSucc) * (c i.succ * multiplier B (a i.succ))
  rw [mul_mul_mul_comm, prod, prod, ← prod_mul_distrib]
  change 0 < c i.castSucc * c i.succ * ∏ j ∈ I, f j
  rcases lt_or_gt_of_ne (mul_ne_zero (nz i.castSucc) (nz i.succ)) with h | h
  · have mem : i ∈ I := mem_filter.mpr ⟨mem_univ _, h⟩
    rw [← mul_prod_erase I f mem]
    exact mul_pos_of_neg_of_neg h
      (mul_neg_of_neg_of_pos own (prod_pos fun j hj => other j (mem_erase.mp hj).1))
  exact mul_pos h (prod_pos fun j hj => other j
    (by rintro rfl; exact h.not_ge (mem_filter.mp hj).2.le))

/-- Ordered Descartes rule, with a second count at any marked zero. -/
theorem count_changes {β : ℝ} (hb : 0 < β) (ha : StrictMono a) (nz : ∀ i, c i ≠ 0)
    (T U : Finset ℝ) (sub : U ⊆ T)
    (pos : ∀ x ∈ T, ∀ i, 0 < 1 + a i * x)
    (roots : ∀ x ∈ T, ∑ i, c i * value β (a i) x = 0)
    (marks : ∀ x ∈ U, ∑ i, c i * tangent β (a i) x = 0) :
    T.card + U.card ≤ changes c := by
  obtain ⟨B, size, h⟩ := aligned_of_strictMono ha nz
  have active : Detects a c := by
    refine ⟨fun u => if u = a 0 then 1 else 0, ?_⟩
    simpa [ha.injective.eq_iff] using nz 0
  exact (count_of_aligned hb active h T U sub pos roots marks).trans size.le

end
end Max.Hypotheses.PolyMax.PowerKernel
