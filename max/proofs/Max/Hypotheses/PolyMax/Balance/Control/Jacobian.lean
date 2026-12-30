import Max.Hypotheses.PolyMax.Balance.Control.Vertical

/-! # The derivative at the five-site equilibria

At an equilibrium two coordinates vanish. Reflection symmetry makes
the derivative diagonal, and the signs of two entries suffice in the
plane because the trace vanishes. The vertical axis uses the separate
fifth-power test.
-/

namespace Max.Hypotheses.PolyMax.Balance.Control

open Electrostatics
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

private def coeff (x : Space) (k : Fin 5) := 3 * charges k / radius x k ^ 5

private def moment (x : Space) (i : Fin 3) := ∑ k, coeff x k * sites k i

private def tensor (x : Space) (i j : Fin 3) :=
  ∑ k, coeff x k * (x i - sites k i) * (x j - sites k j)

private def entry (x : Space) (i : Fin 3) := total x - tensor x i i

private theorem apply_coord (x v : Space) (i : Fin 3) :
    jacobian sites charges x v i = total x * v i -
      (tensor x i 0 * v 0 + tensor x i 1 * v 1 + tensor x i 2 * v 2) := by
  let f (k : Fin 5) := (charges k / radius x k ^ 3) • v -
    (coeff x k * ⟪x - sites k, v⟫) • (x - sites k)
  have eq : jacobian sites charges x v i = ∑ k, (f k) i := by
    rw [jacobian_apply]
    change (∑ k, f k) i = _
    simp only [Fin.sum_univ_five, PiLp.add_apply]
  rw [eq]
  simp only [total, tensor, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [f, weight, radius, PiLp.inner_apply, Fin.sum_univ_three]
  ring

variable {x : Space}

private theorem trace (hx : Equilibrium sites charges x) :
    entry x 0 + entry x 1 + entry x 2 = 0 := by
  have h : tensor x 0 0 + tensor x 1 1 + tensor x 2 2 = 3 * total x := by
    simp only [tensor, total, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h₂ : sites k 2 = 0 := by fin_cases k <;> rfl
    rw [h₂, sub_zero]
    calc
      _ = coeff x k * radius x k ^ 2 := by rw [radius_sq]; ring
      _ = _ := by
        change 3 * charges k / radius x k ^ 5 * radius x k ^ 2 =
          3 * (charges k / radius x k ^ 3)
        have := radius_pos hx k
        field_simp
  unfold entry
  linarith

private theorem zero_moment (i : Fin 3) (h : x i = 0) : moment x i = 0 := by
  have same (j k : Fin 5) (e : radius x j ^ 2 - radius x k ^ 2 = 0) :
      radius x j = radius x k :=
    (sq_eq_sq₀ (radius_nonneg x j) (radius_nonneg x k)).mp (sub_eq_zero.mp e)
  rw [moment, Fin.sum_univ_five]
  simp only [coeff, charge₄, site₄]
  fin_cases i
  · have h₀ : x 0 = 0 := h
    have e := same 1 0 (by rw [(radii x).1, h₀, mul_zero])
    norm_num [sites, charges, Matrix.cons_val_two, Matrix.cons_val_three, e]
  · have h₁ : x 1 = 0 := h
    have e := same 3 2 (by rw [(radii x).2, h₁, mul_zero])
    norm_num [sites, charges, Matrix.cons_val_two, Matrix.cons_val_three, e]
  norm_num [sites, Matrix.cons_val_two, Matrix.cons_val_three]

private theorem tensor_at_zero (i j : Fin 3) (h : x i = 0) :
    tensor x i j = ∑ k, coeff x k * sites k i * sites k j := by
  have eq : tensor x i j = (∑ k, coeff x k * sites k i * sites k j) - moment x i * x j := by
    rw [tensor, moment, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [h]
    ring
  rw [eq, zero_moment i h, zero_mul, sub_zero]

private theorem mixed_left (i j : Fin 3) (ne : i ≠ j) (h : x i = 0) : tensor x i j = 0 := by
  rw [tensor_at_zero i j h]
  refine Finset.sum_eq_zero fun k _ => ?_
  have hg : sites k i = 0 ∨ sites k j = 0 := by
    by_cases hi : i = 2
    · left; subst i; fin_cases k <;> rfl
    by_cases hj : j = 2
    · right; subst j; fin_cases k <;> rfl
    have h₀ : sites k 0 = 0 ∨ sites k 1 = 0 := by fin_cases k <;> first | left; rfl | right; rfl
    have pair : i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 := by omega
    rcases pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h₀
    exact h₀.symm
  rcases hg with h | h <;> simp [h]

private theorem mixed (hx : Equilibrium sites charges x)
    (i j : Fin 3) (ne : i ≠ j) : tensor x i j = 0 := by
  by_cases hi : x i = 0
  · exact mixed_left i j ne hi
  have hj : x j = 0 := by
    by_contra hn
    have hn₀ : x 0 ≠ 0 → x 1 ≠ 0 → False :=
      fun l r => (total_neg hx l).not_ge (total_pos hx r).le
    have hn₁ : x 0 ≠ 0 → x 2 ≠ 0 → False :=
      fun l r => (total_neg hx l).ne (total_zero hx r)
    have hn₂ : x 1 ≠ 0 → x 2 ≠ 0 → False :=
      fun l r => (total_pos hx l).ne' (total_zero hx r)
    fin_cases i <;> fin_cases j <;> simp_all
  rw [← mixed_left j i ne.symm hj]
  exact Finset.sum_congr rfl fun k _ => by ring

private theorem diagonal (hx : Equilibrium sites charges x) (v : Space) (i : Fin 3) :
    jacobian sites charges x v i = entry x i * v i := by
  have h₀₁ := mixed hx 0 1 (by decide)
  have h₀₂ := mixed hx 0 2 (by decide)
  have h₁₀ := mixed hx 1 0 (by decide)
  have h₁₂ := mixed hx 1 2 (by decide)
  have h₂₀ := mixed hx 2 0 (by decide)
  have h₂₁ := mixed hx 2 1 (by decide)
  rw [apply_coord, entry]
  fin_cases i <;> simp [h₀₁, h₀₂, h₁₀, h₁₂, h₂₀, h₂₁, sub_mul]

private theorem first (hx : Equilibrium sites charges x) (h : x 0 = 0) :
    total x < entry x 0 := by
  rw [entry, tensor_at_zero _ _ h, Fin.sum_univ_five]
  have h₀ := radius_pos hx 0
  have h₁ := radius_pos hx 1
  simp only [coeff, site₄]
  norm_num [sites, charges, Matrix.cons_val_two, Matrix.cons_val_three, div_eq_mul_inv]
  linarith [show 0 < (radius x 0 ^ 5)⁻¹ by positivity,
    show 0 < (radius x 1 ^ 5)⁻¹ by positivity]

private theorem second (hx : Equilibrium sites charges x) (h : x 1 = 0) :
    entry x 1 < total x := by
  rw [entry, tensor_at_zero _ _ h, Fin.sum_univ_five]
  have h₂ := radius_pos hx 2
  have h₃ := radius_pos hx 3
  simp only [coeff, site₄, charge₄]
  norm_num [sites, charges, Matrix.cons_val_two, Matrix.cons_val_three, div_eq_mul_inv]
  linarith [show 0 < (radius x 2 ^ 5)⁻¹ by positivity,
    show 0 < (radius x 3 ^ 5)⁻¹ by positivity]

private theorem third (x : Space) : entry x 2 = total x - 3 * fifth x * x 2 ^ 2 := by
  unfold entry tensor fifth
  rw [Finset.mul_sum, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : sites i 2 = 0 := by fin_cases i <;> rfl
  rw [coeff, h, sub_zero, mul_div_assoc]
  ring

theorem axis_eq_of_total_zero (hx : Equilibrium sites charges x) (h : total x = 0) :
    x = axis (x 2) := by
  have h₀ : x 0 = 0 := by_contra fun ne => (total_neg hx ne).ne h
  have h₁ : x 1 = 0 := by_contra fun ne => (total_pos hx ne).ne' h
  ext i
  fin_cases i
  · exact h₀
  · exact h₁
  · rfl

private theorem third_ne (hx : Equilibrium sites charges x) (h : total x = 0) :
    entry x 2 ≠ 0 := by
  have eq := axis_eq_of_total_zero hx h
  have hz : total (axis (x 2)) = 0 := by rw [← eq, h]
  have nz : x 2 ≠ 0 := by
    intro bad
    rw [bad] at eq
    exact hx.1 4 (eq.trans (by rw [site₄]; ext i; fin_cases i <;> rfl))
  have f : fifth x ≠ 0 := eq.symm ▸ fifth_ne nz hz
  rw [third, h]
  exact sub_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by norm_num) f) (pow_ne_zero 2 nz)).symm

/-- All equilibria of the fixed rational configuration are regular,
including any equilibria in the plane. -/
theorem regular (x : Space) (hx : Equilibrium sites charges x) :
    Nondegenerate sites charges x := by
  refine ⟨hx, ?_⟩
  rw [fderiv_field hx.1, bijective_iff_diagonal (diagonal hx)]
  rcases lt_trichotomy (total x) 0 with h | h | h
  · have h₁ : x 1 = 0 := by_contra fun ne => h.not_ge (total_pos hx ne).le
    have h₂ : x 2 = 0 := by_contra fun ne => h.ne (total_zero hx ne)
    have e₁ := (second hx h₁).trans h
    have e₂ : entry x 2 < 0 := by simpa [third, h₂] using h
    have e₀ : 0 < entry x 0 := by linarith [trace hx]
    intro i
    fin_cases i
    · exact e₀.ne'
    · exact e₁.ne
    · exact e₂.ne
  · have h₀ : x 0 = 0 := by_contra fun ne => (total_neg hx ne).ne h
    have h₁ : x 1 = 0 := by_contra fun ne => (total_pos hx ne).ne' h
    intro i
    fin_cases i
    · exact (h.ge.trans_lt (first hx h₀)).ne'
    · exact ((second hx h₁).trans_le h.le).ne
    · exact third_ne hx h
  · have h₀ : x 0 = 0 := by_contra fun ne => h.not_ge (total_neg hx ne).le
    have h₂ : x 2 = 0 := by_contra fun ne => h.ne' (total_zero hx ne)
    have e₀ := h.trans (first hx h₀)
    have e₂ : 0 < entry x 2 := by simpa [third, h₂] using h
    have e₁ : entry x 1 < 0 := by linarith [trace hx]
    intro i
    fin_cases i
    · exact e₀.ne'
    · exact e₁.ne
    · exact e₂.ne'

end
end Max.Hypotheses.PolyMax.Balance.Control
