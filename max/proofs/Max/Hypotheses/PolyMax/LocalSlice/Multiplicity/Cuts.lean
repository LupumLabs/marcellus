import Max.Hypotheses.PolyMax.LocalSlice.Multiplicity.Grid

/-! # Multiplying weights by products of affine functions -/

namespace Max.Hypotheses.PolyMax.LocalSlice.Multiple

open Finset

set_option autoImplicit false
noncomputable section

variable {ι σ : Type*} [Fintype ι] {z : ι → ℝ × ℝ} {c : ι → ℂ} {M : ℝ}

/-- A uniform bound on the mixed moments of weighted points. -/
def Bound (z : ι → ℝ × ℝ) (c : ι → ℂ) (M : ℝ) : Prop :=
  ∀ a b, ‖∑ i, c i * mon a b (z i)‖ ≤ M

theorem first_mul (a b : ℕ) (z : ℝ × ℝ) : ↑z.1 * mon a b z = mon (a + 1) b z := by
  simp only [mon, pow_succ]
  ring

theorem second_mul (a b : ℕ) (z : ℝ × ℝ) : ↑z.2 * mon a b z = mon a (b + 1) z := by
  simp only [mon, pow_succ]
  ring

theorem Bound.nonneg (h : Bound z c M) : 0 ≤ M := (norm_nonneg _).trans (h 0 0)

theorem Bound.mul_axis (h : Bound z c M) (j : Fin 3) :
    Bound z (fun i => c i * axis j (z i)) (2 * M) := by
  intro a b
  have u := h (a + 1) b
  have v := h a (b + 1)
  have le : M ≤ 2 * M := by linarith [h.nonneg]
  fin_cases j
  · simpa [axis, mul_assoc, first_mul] using u.trans le
  · simpa [axis, mul_assoc, second_mul] using v.trans le
  · change ‖∑ i, c i * ↑(-(z i).1 - (z i).2) * mon a b (z i)‖ ≤ 2 * M
    simp only [Complex.ofReal_sub, Complex.ofReal_neg, mul_assoc, sub_mul,
      neg_mul, first_mul, second_mul, mul_sub, mul_neg, sum_sub_distrib, sum_neg_distrib]
    have l := norm_sub_le_of_le (show ‖-(∑ i, c i * mon (a + 1) b (z i))‖ ≤ M by
      rwa [norm_neg]) v
    simpa only [two_mul] using l

theorem Bound.cut (h : Bound z c M) (j : Fin 3) (r : ℝ) :
    Bound z (fun i => c i * ↑(axis j (z i) - r)) ((2 + |r|) * M) := by
  intro a b
  simp only [Complex.ofReal_sub, mul_sub, sub_mul, sum_sub_distrib]
  rw [add_mul]
  refine norm_sub_le_of_le (h.mul_axis j a b) ?_
  have eq : (∑ i, c i * (r : ℂ) * mon a b (z i)) = (r : ℂ) * ∑ i, c i * mon a b (z i) := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rw [eq, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (h a b) (abs_nonneg _)

/-- Each new affine factor costs no more than its coefficient norm. -/
theorem Bound.cuts (h : Bound z c M) (s : Finset σ) (j : σ → Fin 3) (r : σ → ℝ) :
    Bound z (fun i => c i * ∏ a ∈ s, ↑(axis (j a) (z i) - r a))
      ((∏ a ∈ s, (2 + |r a|)) * M) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa
  | @insert a s ha ih =>
    simp_rw [prod_insert ha]
    convert ih.cut (j a) (r a) using 1
    · ext1; ring
    · ring

/-- Isolate a single coefficient by an affine product vanishing everywhere else. -/
theorem Bound.isolate [Fintype σ] (h : Bound z c M) (target : ι)
    (j : σ → Fin 3) (r : σ → ℝ)
    (kill : ∀ i, i ≠ target → ∃ a, axis (j a) (z i) = r a) :
    ‖c target‖ * ∏ a, |axis (j a) (z target) - r a| ≤ (∏ a, (2 + |r a|)) * M := by
  have e := h.cuts univ j r 0 0
  rw [sum_eq_single_of_mem target (mem_univ _)] at e
  · simpa [mon, norm_mul, norm_prod, -Complex.ofReal_sub] using e
  · intro i _ hi
    obtain ⟨a, ha⟩ := kill i hi
    have kill : (∏ b, (↑(axis (j b) (z i) - r b) : ℂ)) = 0 :=
      prod_eq_zero (mem_univ a) (by rw [ha, sub_self, Complex.ofReal_zero])
    dsimp only
    rw [kill, mul_zero, zero_mul]

end
end Max.Hypotheses.PolyMax.LocalSlice.Multiple
