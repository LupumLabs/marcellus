import Max.Hypotheses.PolyMax.Conditioned.Basic

/-! # The amplitude of a unit-spaced row of unit charges

In a gap, each side contributes its endpoint term plus a tail bounded by
two. The two endpoint terms alone in the inverse-cube sum then control the
full amplitude, with a factor of twice the nearest-site distance.
-/

namespace Max.Hypotheses.PolyMax.Conditioned.Line

open Finset

set_option autoImplicit false
noncomputable section

private theorem tail {a : ℝ} (ha : 0 < a) (k : ℕ) :
    ∑ j ∈ range (k+1), 1 / (a + j)^2 ≤ 1/a^2 + 2 - 2/((k : ℝ)+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, Nat.cast_succ]
    have le : 1 / (a + (k+1 : ℝ))^2 ≤ 2/((k : ℝ)+1) - 2/((k : ℝ)+1+1) := by
      field_simp
      nlinarith [show 0 ≤ a * k by positivity]
    linarith

private theorem side {ι : Type*} (s : Finset ι) (d : ι → ℝ)
    (f : ι → ℕ) {a : ℝ} (ha : 0 < a)
    (inj : Set.InjOn f s) (eq : ∀ j ∈ s, d j = a + f j) :
    ∑ j ∈ s, 1/(d j)^2 ≤ 1/a^2 + 2 := by
  obtain ⟨k,sub⟩ := (s.image f).exists_nat_subset_range
  calc
    _ = ∑ j ∈ s.image f, 1/(a + j)^2 := by
      rw [sum_image inj]
      exact sum_congr rfl fun j hj => by rw [eq j hj]
    _ ≤ ∑ j ∈ range (k+1), 1/(a + j)^2 :=
      sum_le_sum_of_subset_of_nonneg (sub.trans (range_mono (by omega))) (by intros; positivity)
    _ ≤ _ := (tail ha k).trans (sub_le_self _ (by positivity))

private theorem endpoints {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (unit : a+b = 1) (ab : a ≤ b) :
    1/a^2 + 1/b^2 + 4 ≤ 2*a * (1/a^3 + 1/b^3) := by
  have eq : 2*a * (1/a^3) = 2 * (1/a^2) := by field_simp
  rw [mul_add, eq]
  by_cases near : b ≤ 2*a
  · have h : 1/b^2 ≤ 2*a * (1/b^3) := by field_simp; exact near
    have le : 4 ≤ 1/a^2 := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [pow_le_pow_left₀ ha.le (by linarith : a ≤ 1/2) 2]
    linarith
  · have le : 9 ≤ 1/a^2 := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [pow_le_pow_left₀ ha.le (by linarith : a ≤ 1/3) 2]
    have hi : 1/b^2 ≤ 4 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1/2) (by linarith : 1/2 ≤ b) 2]
    linarith [show 0 ≤ 2*a * (1/b^3) by positivity]

variable {n : ℕ} {i : Fin n} {t : ℝ}

theorem gap_distance (j : Fin (n+1)) :
    min (t - i.val) ((i.val + 1 : ℝ) - t) ≤ |t - j.val| := by
  rcases le_or_gt j.val i.val with le | gt
  · have h : (j.val : ℝ) ≤ i.val := by exact_mod_cast le
    exact (min_le_left _ _).trans ((sub_le_sub_left h _).trans (le_abs_self _))
  · have h : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast gt
    rw [abs_sub_comm]
    exact (min_le_right _ _).trans ((sub_le_sub_right h t).trans (le_abs_self _))

theorem one_bit (ht : t ∈ Set.Ioo (i.val : ℝ) (i.val + 1 : ℝ))
    {d : Fin (n+1) → ℝ} (hd : ∀ j, d j = |t - j.val|) (j : Fin (n+1)) :
    ∑ k, 1/(d k)^2 ≤ 2*d j * ∑ k, 1/(d k)^3 := by
  let a := t - i.val
  let b := (i.val + 1 : ℝ) - t
  have ha : 0 < a := sub_pos.mpr ht.1
  have hb : 0 < b := sub_pos.mpr ht.2
  have unit : a+b = 1 := by unfold a b; ring
  have low (k : Fin (n+1)) : min a b ≤ d k := (gap_distance (i := i) (t := t) k).trans_eq (hd k).symm
  have pos (k : Fin (n+1)) : 0 < d k := (lt_min ha hb).trans_le (low k)
  let L (k : Fin (n+1)) := k.val ≤ i.val
  have left := side (univ.filter L) d (fun k => i.val - k.val) ha
    (by
      intro k hk l hl eq
      have hk' : k.val ≤ i.val := (mem_filter.mp hk).2
      have hl' : l.val ≤ i.val := (mem_filter.mp hl).2
      dsimp at eq
      exact Fin.ext (by omega))
    (by
      intro k hk
      have hk' : k.val ≤ i.val := (mem_filter.mp hk).2
      have le : (k.val : ℝ) ≤ i.val := by exact_mod_cast hk'
      rw [hd, abs_of_pos (by linarith [ht.1]), Nat.cast_sub hk']
      unfold a
      ring)
  have right := side (univ.filter fun k => ¬L k) d (fun k => k.val - (i.val+1)) hb
    (by
      intro k hk l hl eq
      have hk' : ¬k.val ≤ i.val := (mem_filter.mp hk).2
      have hl' : ¬l.val ≤ i.val := (mem_filter.mp hl).2
      dsimp at eq
      exact Fin.ext (by omega))
    (by
      intro k hk
      have hk' : i.val + 1 ≤ k.val := Nat.succ_le_of_lt (lt_of_not_ge (mem_filter.mp hk).2)
      have le : (i.val : ℝ) + 1 ≤ k.val := by exact_mod_cast hk'
      rw [hd, abs_of_neg (by linarith [ht.2]), Nat.cast_sub hk', Nat.cast_add, Nat.cast_one]
      unfold b
      ring)
  have S : 1/a^3 + 1/b^3 ≤ ∑ k, 1/(d k)^3 := by
    have h₁ : d i.castSucc = a := by rw [hd, Fin.val_castSucc, abs_of_pos ha]
    have h₂ : d i.succ = b := by
      rw [hd, Fin.val_succ, Nat.cast_succ, abs_sub_comm, abs_of_pos hb]
    have s := sum_le_sum_of_subset_of_nonneg (f := fun k => 1/(d k)^3)
      (subset_univ ({i.castSucc,i.succ} : Finset (Fin (n+1)))) (by
        intro k _ _
        exact (one_div_pos.mpr (pow_pos (pos k) 3)).le)
    rw [sum_pair Fin.castSucc_lt_succ.ne,h₁,h₂] at s
    exact s
  calc
    _ ≤ 1/a^2 + 1/b^2 + 4 := by
      rw [← sum_filter_add_sum_filter_not _ L]
      linarith
    _ ≤ 2 * min a b * (1/a^3 + 1/b^3) := by
      rcases le_total a b with le | le
      · rw [min_eq_left le]
        exact endpoints ha hb unit le
      · rw [min_eq_right le, add_comm (1/a^2), add_comm (1/a^3)]
        exact endpoints hb ha ((add_comm _ _).trans unit) le
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left (low j) (by norm_num)) S
      (by positivity) (mul_nonneg (by norm_num) (pos j).le)

end
end Max.Hypotheses.PolyMax.Conditioned.Line
