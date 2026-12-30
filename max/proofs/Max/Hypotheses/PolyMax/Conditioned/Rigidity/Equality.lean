import Max.Hypotheses.PolyMax.Conditioned.Rigidity.Spectrum
import Max.Hypotheses.PolyMax.Conditioned.Barrier

/-! # Equality in the inverse-cube gain estimate

Each site's quadratic form, divided by its signed inverse-cube weight,
lies in the interval from −2 to 1 on unit vectors. Absolute value two
is possible only in the axial direction. Equality in the sum therefore
puts every active site on one line and gives every weight the same sign.
-/

namespace Max.Hypotheses.PolyMax.Conditioned.Rigidity

open Electrostatics Finset
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x e : Space}

private theorem equality {w c : Fin n → ℝ} (nz : ∀ i, w i ≠ 0)
    (lo : ∀ i, -2 ≤ c i) (hi : ∀ i, c i ≤ 1)
    (h : 2 * ∑ i, |w i| ≤ -(∑ i, w i * c i)) :
    (∀ i, 0 < w i) ∧ ∀ i, c i = -2 := by
  have le (i : Fin n) (_ : i ∈ univ) : -(w i * c i) ≤ 2 * |w i| :=
    (neg_le_abs _).trans (by
      rw [abs_mul, mul_comm 2]
      exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨lo i, (hi i).trans (by norm_num)⟩)
        (abs_nonneg _))
  rw [mul_sum, ← sum_neg_distrib] at h
  have eq (i : Fin n) := (sum_eq_sum_iff_of_le le).mp (le_antisymm (sum_le_sum le) h) i (mem_univ i)
  have pos (i : Fin n) : 0 < w i := by
    rcases (nz i).lt_or_gt with neg | pos
    · have a := eq i
      rw [abs_of_neg neg] at a
      nlinarith [mul_le_mul_of_nonpos_left (hi i) neg.le]
    exact pos
  refine ⟨pos,fun i => ?_⟩
  have a := eq i
  rw [abs_of_pos (pos i)] at a
  apply mul_left_cancel₀ (nz i)
  linarith

private theorem common_sign {w c : Fin n → ℝ} (nz : ∀ i, w i ≠ 0)
    (lo : ∀ i, -2 ≤ c i) (hi : ∀ i, c i ≤ 1)
    (h : 2 * ∑ i, |w i| ≤ |∑ i, w i * c i|) :
    ((∀ i, 0 < w i) ∨ (∀ i, w i < 0)) ∧ ∀ i, c i = -2 := by
  rcases le_total (∑ i, w i * c i) 0 with neg | pos
  · rw [abs_of_nonpos neg] at h
    exact (equality nz lo hi h).imp_left Or.inl
  · rw [abs_of_nonneg pos] at h
    have eq := equality (w := fun i => -w i) (fun i => neg_ne_zero.mpr (nz i)) lo hi
      (by simpa only [abs_neg, neg_mul, sum_neg_distrib, neg_neg] using h)
    exact ⟨Or.inr fun i => neg_pos.mp (eq.1 i),eq.2⟩

private def angular (x e a : Space) :=
  1 - 3 * (⟪e,x-a⟫ / dist x a)^2

private theorem angular_le (x e a : Space) : angular x e a ≤ 1 :=
  sub_le_self _ (by positivity)

private theorem angular_ge (unit : ‖e‖ = 1) (x a : Space) : -2 ≤ angular x e a := by
  have le : |⟪e,x-a⟫ / dist x a| ≤ 1 := by
    rw [abs_div, abs_of_nonneg dist_nonneg]
    have h := abs_real_inner_le_norm e (x-a)
    rw [unit, one_mul, ← dist_eq_norm] at h
    exact div_le_one_of_le₀ h dist_nonneg
  unfold angular
  nlinarith [sq_le_sq.mpr (le.trans (le_abs_self _))]

private theorem quadratic (off : ∀ i, x ≠ p i) (q : Fin n → ℝ) (unit : ‖e‖ = 1) :
    ⟪fderiv ℝ (field p q) x e,e⟫ = ∑ i, weight p q x i * angular x e (p i) := by
  rw [fderiv_field off, jacobian_apply, sum_inner]
  refine sum_congr rfl fun i _ => ?_
  rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    unit, real_inner_comm e (x - p i), weight, angular]
  have := dist_ne_zero.mpr (off i)
  field_simp

private theorem slope_eq (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) :
    slope p q x = ∑ i, |weight p q x i| := by
  simp only [slope, weight, abs_div, abs_of_nonneg (pow_nonneg dist_nonneg 3)]

/-- The smallest singular value never exceeds the slope. -/
theorem gain_le_slope {b : ℝ} (off : ∀ i, x ≠ p i)
    (gain : ∀ v, b * ‖v‖ ≤ ‖fderiv ℝ (field p q) x v‖) : b ≤ slope p q x := by
  obtain ⟨v,unit,h⟩ := field_extreme off gain
  rw [quadratic off q unit] at h
  apply le_of_mul_le_mul_left _ (by norm_num : (0 : ℝ) < 2)
  rw [slope_eq, mul_sum]
  refine (h.trans (abs_sum_le_sum_abs _ _)).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul, mul_comm 2]
  exact mul_le_mul_of_nonneg_left (abs_le.mpr
    ⟨angular_ge unit _ _, (angular_le _ _ _).trans (by norm_num)⟩) (abs_nonneg _)

theorem aligned (hq : ∀ i, q i ≠ 0) (h : SlopeResolved p q 0 x) :
    ((∀ i, 0 < q i) ∨ (∀ i, q i < 0)) ∧
      ∃ e : Space, ‖e‖ = 1 ∧ ∀ i, ∃ t : ℝ, x - p i = t • e := by
  have off := h.root.1
  have gain (v : Space) : slope p q x * ‖v‖ ≤ ‖fderiv ℝ (field p q) x v‖ := by
    simpa using h.gain v
  obtain ⟨v,unit,large⟩ := field_extreme off gain
  rw [quadratic off q unit, slope_eq] at large
  have pos (i : Fin n) := pow_pos (dist_pos.mpr (off i)) 3
  have nz (i : Fin n) : weight p q x i ≠ 0 := div_ne_zero (hq i) (pos i).ne'
  obtain ⟨sign,col⟩ := common_sign (c := fun i => angular x v (p i)) nz
    (fun i => angular_ge unit x (p i)) (fun i => angular_le x v (p i)) large
  refine ⟨sign.imp (fun s i => (div_pos_iff_of_pos_right (pos i)).mp (s i))
    (fun s i => by simpa using (div_lt_iff₀ (pos i)).mp (s i)),v,unit,fun i => ?_⟩
  have eq : |⟪v,x-p i⟫ / (‖v‖ * ‖x-p i‖)| = 1 := by
    rw [unit, one_mul, ← dist_eq_norm, abs_eq (by norm_num : (0 : ℝ) ≤ 1), ← sq_eq_one_iff]
    have a := col i
    unfold angular at a
    linarith
  obtain ⟨t,_,et⟩ := ((abs_real_inner_div_norm_mul_norm_eq_one_iff _ _).mp eq).2
  exact ⟨t,et⟩

end
end Max.Hypotheses.PolyMax.Conditioned.Rigidity
