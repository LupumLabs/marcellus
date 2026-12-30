import Max.Hypotheses.PolyMax.Packing.Net

/-! # Counting distance gaps by their relative size

The net bound also controls the numbers of marks with the ratio of
nearest eligible distance to scale in a given dyadic interval.
This yields a sharper estimate when each mark has a small uniform cap.
-/

namespace Max.Hypotheses.PolyMax.Packing

open Finset

set_option autoImplicit false
noncomputable section

variable {X : Type*} [MetricSpace X] {P : Finset X} {S : ℤ → Finset X}

/-- In any fixed dyadic bin for the distance ratio there are at most
ten marks per disappearing site. -/
theorem Net.bin_card (h : Net P S) (ne : P.Nonempty) (A : Finset (ℤ × X)) (j : ℤ)
    (center : ∀ a ∈ A, a.2 ∈ S a.1)
    (bin : ∀ a ∈ A, scale (a.1+j) ≤ nearest P a.1 a.2 ∧ nearest P a.1 a.2 < scale (a.1+j+1)) :
    (A.card : ℝ) ≤ 10 * ((P.card : ℝ) - 1) := by
  have spec (a) (ha : a ∈ A) : ∃ y ∈ P, scale a.1 < dist a.2 y := by
    by_contra hn
    exact (nearest_eq_zero hn).not_gt ((scale_pos _).trans_le (bin a ha).1)
  let g (a : ℤ × X) := a.1+j
  let I := A.image g
  refine le_trans ?_ (h.sum_paired_le ne I)
  rw [show (A.card : ℝ) = ∑ _a ∈ A, (1:ℝ) by simp,
    ← sum_fiberwise_of_maps_to (g := g) (t := I) (fun _ ha => mem_image_of_mem _ ha)]
  refine sum_le_sum fun l _ => ?_
  let B := A.filter (fun a => g a = l)
  have sub : B ⊆ A := filter_subset _ _
  have first (a) (ha : a ∈ B) : a.1 = l-j := eq_sub_iff_add_eq.mpr (mem_filter.mp ha).2
  have bounds (a) (ha : a ∈ B) :
      scale l ≤ nearest P a.1 a.2 ∧ nearest P a.1 a.2 < 2 * scale l := by
    have e : a.1+j = l := (mem_filter.mp ha).2
    rw [← scale_succ, ← e]
    exact bin a (sub ha)
  simp only [sum_const, nsmul_eq_mul, mul_one]
  refine Nat.cast_le.mpr (fiber_card h B (l-j) l first
    (fun a ha => first a ha ▸ center a (sub ha)) ?_ ?_)
  · intro a ha
    obtain ⟨y, hy, _, e⟩ := (nearest_spec (spec a (sub ha))).1
    exact ⟨y, hy, by rw [e]; exact bounds a ha⟩
  · intro a ha y hy
    rw [← first a ha]
    exact or_iff_not_imp_left.mpr fun gt => (bounds a ha).1.trans
      ((nearest_spec (spec a (sub ha))).2 y hy (lt_of_not_ge gt))

private theorem tail (I : Finset ℤ) (m : ℤ) (lo : ∀ j ∈ I, m ≤ j) :
    (∑ j ∈ I, 2 / scale j) ≤ 4 / scale m := by
  induction I using Finset.induction_on_min generalizing m with
  | empty =>
    rw [sum_empty]
    exact div_nonneg (by norm_num) (scale_pos _).le
  | insert j I low ih =>
    rw [sum_insert (fun e => (low j e).false)]
    have a := ih (j+1) (fun k hk => by have := low k hk; omega)
    rw [scale_succ, show 4 / (2 * scale j) = 2 / scale j by ring] at a
    have b := scale_mono.monotone (lo j (mem_insert_self _ _))
    refine le_trans ?_ (div_le_div_of_nonneg_left (by norm_num) (scale_pos _) b)
    exact (add_le_add (le_refl _) a).trans_eq (by ring)

private theorem capped (I : Finset ℤ) (lo : ∀ j ∈ I, 0 ≤ j)
    {u : ℝ} (hu : 0 ≤ u) (J : ℕ) :
    (∑ j ∈ I, min u (2 / scale j)) ≤ J * u + 4 / scale J := by
  rw [← sum_filter_add_sum_filter_not I (fun j : ℤ => j < J)]
  refine add_le_add ?_ ?_
  · let B := I.filter (fun j : ℤ => j < J)
    have card : B.card ≤ J := by
      rw [← card_range J]
      apply card_le_card_of_injOn Int.toNat
      · intro j hj
        have lt : j < J := (mem_filter.mp hj).2
        have := lo j (mem_filter.mp hj).1
        exact mem_range.mpr (by omega)
      · intro i hi j hj e
        have := lo i (mem_filter.mp hi).1
        have := lo j (mem_filter.mp hj).1
        omega
    refine le_trans (sum_le_card_nsmul B _ u (fun _ _ => min_le_left _ _)) ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card) hu
  · exact le_trans (sum_le_sum fun _ _ => min_le_right _ _)
      (tail _ _ (fun _ hj => le_of_not_gt (mem_filter.mp hj).2))

/-- The sum of capped weights, split after J dyadic bins. -/
theorem Net.sum_capped_le (h : Net P S) (ne : P.Nonempty) (A : Finset (ℤ × X))
    (center : ∀ a ∈ A, a.2 ∈ S a.1)
    (far : ∀ a ∈ A, scale a.1 < nearest P a.1 a.2) {u : ℝ} (hu : 0 ≤ u) (J : ℕ) :
    (∑ a ∈ A, min u (2 * scale a.1 / nearest P a.1 a.2)) ≤
      10 * ((P.card : ℝ) - 1) * (J * u + 4 / scale J) := by
  classical
  have dyadic (a) (ha : a ∈ A) :
      ∃ l : ℤ, scale l ≤ nearest P a.1 a.2 ∧ nearest P a.1 a.2 < scale (l+1) :=
    exists_mem_Ico_zpow ((scale_pos _).trans (far a ha)) (by norm_num : (1:ℝ) < 2)
  let f (a : ℤ × X) := if e : a ∈ A then (dyadic a e).choose - a.1 else 0
  let I := A.image f
  have bin (a) (ha : a ∈ A) :
      scale (a.1+f a) ≤ nearest P a.1 a.2 ∧ nearest P a.1 a.2 < scale (a.1+f a+1) := by
    simp only [f, dif_pos ha, add_sub_cancel]
    exact (dyadic a ha).choose_spec
  have lo (j) (hj : j ∈ I) : 0 ≤ j := by
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hj
    have := scale_mono.lt_iff_lt.mp ((far a ha).trans (bin a ha).2)
    omega
  have hP : 1 ≤ (P.card : ℝ) := by exact_mod_cast card_pos.mpr ne
  rw [← sum_fiberwise_of_maps_to (g := f) (t := I) (fun _ ha => mem_image_of_mem _ ha)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (capped I lo hu J) (by linarith))
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  let B := A.filter (fun a => f a = j)
  have sub : B ⊆ A := filter_subset _ _
  have bounds (a) (ha : a ∈ B) :
      scale (a.1+j) ≤ nearest P a.1 a.2 ∧ nearest P a.1 a.2 < scale (a.1+j+1) :=
    (mem_filter.mp ha).2 ▸ bin a (sub ha)
  have card := h.bin_card ne B j (fun a ha => center a (sub ha)) bounds
  refine le_trans (sum_le_card_nsmul B _ (min u (2 / scale j)) ?_) ?_
  · intro a ha
    refine min_le_min (le_refl _) ?_
    have hs := scale_pos a.1
    refine le_trans (div_le_div_of_nonneg_left (by positivity)
      (scale_pos _) (bounds a ha).1) ?_
    rw [show scale (a.1+j) = scale a.1 * scale j from zpow_add₀ (by norm_num : (2:ℝ) ≠ 0) _ _]
    exact le_of_eq (by have := scale_pos j; field_simp)
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right card (le_min hu (div_nonneg (by norm_num) (scale_pos _).le))

end
end Max.Hypotheses.PolyMax.Packing
