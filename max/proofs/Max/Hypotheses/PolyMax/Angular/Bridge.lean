import Max.Hypotheses.PolyMax.Angular.Tail

/-! # Reverse estimate from field values to contracted jets

Take the Taylor polynomial through order 3m − 1 on a short real interval.
Radial interpolation loses 256^(3m), angular continuation loses 256^(2m)
and clearing the rotation denominator costs 2^m. The interval length
2^(-21) leaves enough room to absorb the tail at the optimal joint bound.
-/

namespace Max.Hypotheses.PolyMax.Angular

open Complex Electrostatics Polynomial Finset
open scoped RealInnerProductSpace
set_option autoImplicit false
noncomputable section

private theorem radial_coeff {m : ℕ} (hm : 0 < m) {A : ℕ → ℂ} {H L : ℝ}
    (hL : 1 ≤ L) (hH : 0 ≤ H)
    (small : ∀ a ∈ Set.Icc (0:ℝ) 1,
      ‖∑ j ∈ range (3*m), ((L⁻¹ * a : ℝ) : ℂ)^j * A j‖ ≤ H)
    {k : ℕ} (hk : k < m) :
    ‖A k‖ ≤ L^m * (256^(3*m) * H) := by
  let P : ℂ[X] := ∑ j ∈ range (3*m), C (((L⁻¹:ℝ) : ℂ)^j * A j) * X^j
  have deg : P.natDegree ≤ 3*m := by
    apply natDegree_sum_le_of_forall_le
    intro j hj
    exact (natDegree_C_mul_le ..).trans (by simpa using (mem_range.mp hj).le)
  have e (a : ℝ) (ha : a ∈ Set.Icc (0:ℝ) 1) : ‖P.eval (a:ℂ)‖ ≤ H := by
    apply le_trans _ (small a ha)
    apply le_of_eq
    congr 1
    rw [show P = _ from rfl, eval_finsetSum]
    refine sum_congr rfl fun j _ => ?_
    rw [eval_mul,eval_C,eval_pow,eval_X, ofReal_mul,mul_pow]
    ring
  have h := coeff_bound (by positivity) deg hH e k
  have eq : P.coeff k = ((L⁻¹ : ℝ) : ℂ)^k * A k := by
    simp only [P, finsetSum_coeff, coeff_C_mul_X_pow]
    simp [show k < 3*m from by omega]
  have hp : 0 < L := by linarith
  rw [eq,norm_mul,norm_pow,Complex.norm_of_nonneg (by positivity : 0 ≤ L⁻¹),inv_pow] at h
  rw [inv_mul_le_iff₀ (by positivity : 0 < L^k)] at h
  exact h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL hk.le) (by positivity))

private theorem absorb {m : ℕ} (hm : 0 < m) {W B : ℝ} (hB : 0 ≤ B)
    (h : B ≤ 256^(2*m) * (2^m * ((2^21)^m * (256^(3*m) *
      (W + 2 * 16^m * B * ((2^21)⁻¹ / 4)^(3*m)))))) :
    B ≤ 2 * (2^62)^m * W := by
  have step : B ≤ (2^62)^m * W + 2 * ((1/8)^m) * B := by
    apply h.trans_eq
    rw [pow_mul,pow_mul,pow_mul]
    have main : (256:ℝ)^2 * 2 * 2^21 * 256^3 = 2^62 := by norm_num
    have tail : (2:ℝ)^62 * 16 * ((2^21)⁻¹ / 4)^3 = 1/8 := by norm_num
    rw [← tail, ← main]
    simp only [mul_pow]
    ring
  have ratio : (1/8 : ℝ)^m ≤ 1/8 := pow_le_of_le_one (by norm_num) (by norm_num) hm.ne'
  rw [mul_assoc 2]
  generalize (2^62 : ℝ)^m * W = V at step ⊢
  generalize (1 / 8 : ℝ)^m = R at ratio step
  nlinarith [mul_le_mul_of_nonneg_right ratio hB]

variable {ι : Type*} [Fintype ι] {p : ι → Space} {q : ι → ℝ} {x b : Space}
  {t W : ℝ} {m : ℕ}

/-- The physical ball norm controls the first 2N contracted jets in every
unit null direction. This estimate permits arbitrary real charges. -/
theorem control (ht : 0 < t) (far : ∀ i, 8*t ≤ dist x (p i))
    (hm : m = 2 * Fintype.card ι) (hW : 0 ≤ W)
    (small : ∀ y, dist y x ≤ t → |⟪b,field p q y⟫| ≤ W) :
    (data p q x b t).Bounds m (2 * (2^62)^m * W) := by
  by_cases h : m = 0
  · exact fun _ _ _ hk => by omega
  have pos := Nat.pos_of_ne_zero h
  let D := data p q x b t
  obtain ⟨B,hB,init,opt⟩ := D.optimal m
  suffices B ≤ 2 * (2^62)^m * W from
    fun z hz k hk => (init z hz k hk).trans this
  apply absorb pos hB
  apply opt _ (by positivity)
  apply D.extract pos (by positivity)
  intro F k hk
  refine radial_coeff pos (by norm_num) (by positivity) ?_ hk
  intro a ha
  let s := ((2:ℝ)^21)⁻¹ * a
  have hp : 0 ≤ s := mul_nonneg (by positivity) ha.1
  have hs : |s| ≤ ((2:ℝ)^21)⁻¹ := by
    rw [abs_of_nonneg hp]
    exact mul_le_of_le_one_right (by positivity) ha.2
  have near : dist (F.shift (s*t) x) x ≤ t := by
    rw [Frame.shift,dist_eq_norm,add_sub_cancel_left,norm_smul,F.nu,mul_one,
      Real.norm_eq_abs,abs_mul,abs_of_pos ht]
    exact mul_le_of_le_one_left ht.le (hs.trans (by norm_num))
  have ray := remainder ht far hm hB init hs (by norm_num) F (3*m)
  have value : ‖(⟪b,field p q (F.shift (s*t) x)⟫ : ℂ)‖ ≤ W := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact small _ near
  rw [norm_sub_rev] at ray
  exact (norm_le_norm_add_norm_sub' _ _).trans (add_le_add value ray)

end
end Max.Hypotheses.PolyMax.Angular
