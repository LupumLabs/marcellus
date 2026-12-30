import Max.Hypotheses.PolyMax.Conditioned.Rigidity.Equality

/-! # The two zero-bit conditions

The slope test at zero bits detects exactly the equilibria on lines
of charges of the same sign. The amplitude test adds equidistance.
-/

namespace Max.Hypotheses.PolyMax.Conditioned

open Electrostatics Finset Rigidity
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x e : Space}

private theorem sum_weights (off : ∀ i, x ≠ p i)
    (sign : (∀ i, 0 < q i) ∨ (∀ i, q i < 0)) :
    |∑ i, weight p q x i| = slope p q x := by
  have pos (i) : 0 < dist x (p i)^3 := pow_pos (dist_pos.mpr (off i)) _
  rcases sign with s | s
  · have good (i) : 0 < weight p q x i := div_pos (s i) (pos i)
    rw [abs_of_nonneg (sum_nonneg fun i _ => (good i).le)]
    simp only [slope, weight, abs_of_pos (s _)]
  · have neg (i) : weight p q x i < 0 := div_neg_of_neg_of_pos (s i) (pos i)
    rw [abs_of_nonpos (sum_nonpos fun i _ => (neg i).le), ← sum_neg_distrib]
    simp only [slope, weight, abs_of_neg (s _), neg_div]

private theorem axial_gain (off : ∀ i, x ≠ p i)
    (sign : (∀ i, 0 < q i) ∨ (∀ i, q i < 0))
    (unit : ‖e‖ = 1) (axial : ∀ i, ∃ t : ℝ, x - p i = t • e) (v : Space) :
    slope p q x * ‖v‖ ≤ ‖fderiv ℝ (field p q) x v‖ := by
  have jac : jacobian p q x v =
      (∑ i, weight p q x i) • (v - (3 * ⟪e,v⟫) • e) := by
    rw [jacobian_apply, sum_smul]
    refine sum_congr rfl fun i _ => ?_
    obtain ⟨t,eq⟩ := axial i
    have sq : dist x (p i)^2 = t^2 := by
      rw [dist_eq_norm, eq, norm_smul, unit, mul_one, Real.norm_eq_abs, sq_abs]
    rw [eq, real_inner_smul_left, smul_smul, smul_sub, smul_smul, weight]
    congr 2
    have := dist_ne_zero.mpr (off i)
    field_simp
    rw [sq]
  rw [fderiv_field off, jac, norm_smul, Real.norm_eq_abs, ← sum_weights off sign]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm e v, norm_smul, unit,
    mul_one, Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg ⟪e,v⟫]

theorem slope_zero_iff (hq : ∀ i, q i ≠ 0) :
    SlopeResolved p q 0 x ↔ Equilibrium p q x ∧
      ((∀ i, 0 < q i) ∨ (∀ i, q i < 0)) ∧
      ∃ e : Space, ‖e‖ = 1 ∧ ∀ i, ∃ t : ℝ, x - p i = t • e := by
  refine ⟨fun h => ⟨h.root,aligned hq h⟩,?_⟩
  rintro ⟨eq,sign,e,unit,col⟩
  exact ⟨eq,fun v => by simpa using axial_gain eq.1 sign unit col v⟩

private theorem amplitude_eq (off : ∀ i, x ≠ p i) (q : Fin n → ℝ) :
    amplitude p q x = ∑ i, dist x (p i) * (|q i| / dist x (p i)^3) := by
  unfold amplitude
  refine sum_congr rfl fun i _ => ?_
  have := dist_ne_zero.mpr (off i)
  field_simp

theorem Resolved.equidistant (h : Resolved p q 0 x) (hq : ∀ i, q i ≠ 0) (i j : Fin n) :
    dist x (p i) = dist x (p j) := by
  obtain ⟨k,_,low⟩ := univ.exists_min_image (fun l => dist x (p l)) ⟨i,mem_univ i⟩
  have pos (l) := dist_pos.mpr (h.root.1 l)
  have gain (v : Space) : amplitude p q x / dist x (p k) * ‖v‖ ≤ ‖fderiv ℝ (field p q) x v‖ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (pos k), mul_comm _ (dist x (p k))]
    simpa only [pow_zero, one_mul] using h.gain v k
  have up := (div_le_iff₀ (pos k)).mp (gain_le_slope h.root.1 gain)
  rw [mul_comm] at up
  have eq := le_antisymm (slope_le_amplitude (pos k) (fun l => low l (mem_univ l))) up
  rw [amplitude_eq h.root.1, slope, mul_sum] at eq
  have strict (l) := div_pos (abs_pos.mpr (hq l)) (pow_pos (pos l) 3)
  have same (l) : dist x (p k) = dist x (p l) :=
    mul_right_cancel₀ (strict l).ne' ((sum_eq_sum_iff_of_le
      (fun m hm => mul_le_mul_of_nonneg_right (low m hm) (strict m).le)).mp eq l (mem_univ l))
  exact (same i).symm.trans (same j)

theorem resolved_zero_iff (hq : ∀ i, q i ≠ 0) :
    Resolved p q 0 x ↔ SlopeResolved p q 0 x ∧ ∀ i j, dist x (p i) = dist x (p j) := by
  refine ⟨fun h => ⟨h.slopeResolved,h.equidistant hq⟩,?_⟩
  rintro ⟨h,same⟩
  refine ⟨h.root,fun v i => ?_⟩
  have eq : amplitude p q x = dist x (p i) * slope p q x := by
    rw [amplitude_eq h.root.1, slope, mul_sum]
    exact sum_congr rfl fun j _ => by rw [same j i]
  rw [eq,mul_assoc,mul_comm ((2 : ℝ)^0),mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.gain v) dist_nonneg

end
end Max.Hypotheses.PolyMax.Conditioned
