import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Analysis.Complex.Basic

/-! # Bounded interpolation on separated integer nodes -/

namespace Max.Hypotheses.PolyMax.Annulus.Probe

set_option autoImplicit false
noncomputable section

open Matrix Finset

variable {k : ℕ} {H X : ℝ} {t : Fin k → ℕ}

private theorem separation {i j : ℕ} (ne : i ≠ j) : 1 ≤ ‖(i:ℂ) - j‖ := by
  rw [← Complex.ofReal_natCast,← Complex.ofReal_natCast,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs]
  rcases ne.lt_or_gt with h|h
  · exact le_trans (by
      have le : (i:ℝ)+1 ≤ j := by exact_mod_cast h
      linarith : (1:ℝ) ≤ -((i:ℝ)-j)) (neg_le_abs _)
  · exact le_trans (by
      have le : (j:ℝ)+1 ≤ i := by exact_mod_cast h
      linarith : (1:ℝ) ≤ (i:ℝ)-j) (le_abs_self _)

private theorem lower (inj : Function.Injective t) :
    1 ≤ ‖(vandermonde (fun i => (t i : ℂ))).det‖ := by
  rw [det_vandermonde,norm_prod]
  apply Finset.one_le_prod
  intro i _
  rw [norm_prod]
  exact Finset.one_le_prod (fun j hj => separation (inj.ne (mem_Ioi.mp hj).ne'))

private theorem sign_norm (u : ℤˣ) : ‖((u : ℤ) : ℂ)‖ = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private theorem price (big : 8 ≤ H) (sz : k ≤ 10)
    {A : Matrix (Fin k) (Fin k) ℂ} (entries : ∀ i j, ‖A i j‖ ≤ H^10)
    {b : Fin k → ℂ} (bound : ∀ i, ‖b i‖ ≤ X) (j : Fin k) :
    ‖A.cramer b j‖ ≤ H^110 * X := by
  have unit : 1 ≤ H := by linarith
  have pos : 0 ≤ X := (norm_nonneg _).trans (bound j)
  rw [cramer_apply,det_apply']
  refine (norm_sum_le_of_le _ (n := fun _ => X * (H^10)^10) ?_).trans ?_
  · intro σ _
    rw [norm_mul, sign_norm, one_mul, norm_prod, ← mul_prod_erase _ _ (mem_univ j),
      updateCol_self]
    refine mul_le_mul (bound _) ?_ (by positivity) pos
    calc
      _ ≤ ∏ _i ∈ univ.erase j, H^10 := by
        refine prod_le_prod (fun _ _ => norm_nonneg _) (fun i hi => ?_)
        rw [updateCol_ne (mem_erase.mp hi).1]
        exact entries _ _
      _ ≤ _ := by
        rw [prod_const,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
        exact pow_le_pow_right₀ (one_le_pow₀ unit) (by omega)
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_perm,Fintype.card_fin]
  have slack : (k.factorial:ℝ) ≤ H^10 := by
    calc
      _ ≤ ((10:ℕ).factorial:ℝ) := by exact_mod_cast Nat.factorial_le sz
      _ ≤ (8:ℝ)^10 := by norm_num [Nat.factorial]
      _ ≤ _ := by gcongr
  exact (mul_le_mul_of_nonneg_right slack (by positivity : 0 ≤ X * (H^10)^10)).trans_eq
    (by ring)

/-- Prescribe moments up to degree nine on any ten distinct integer nodes.
No separation condition beyond integer distinctness is needed. -/
theorem interpolate (big : 8 ≤ H) (sz : k ≤ 10) (inj : Function.Injective t)
    (cap : ∀ i, (t i:ℝ) ≤ H) (b : Fin k → ℂ) (bound : ∀ j, ‖b j‖ ≤ X) :
    ∃ c : Fin k → ℂ, (∀ j : Fin k, ∑ i, c i * (t i : ℂ)^j.val = b j) ∧
      ∀ i, ‖c i‖ ≤ H^110 * X := by
  let A := (vandermonde (fun i => (t i:ℂ)))ᵀ
  have lo : 1 ≤ ‖A.det‖ := by unfold A; rw [det_transpose]; exact lower inj
  have nz := norm_pos_iff.mp (zero_lt_one.trans_le lo)
  have entry (i j) : ‖A i j‖ ≤ H^10 := by
    simp only [A,transpose_apply,vandermonde_apply,norm_pow,Complex.norm_natCast]
    exact (pow_le_pow_left₀ (by positivity) (cap j) _).trans
      (pow_le_pow_right₀ (by linarith) (by omega))
  refine ⟨A.det⁻¹ • A.cramer b,?_,?_⟩
  · have eq := mulVec_cramer A b
    intro j
    have row := congrFun eq j
    rw [mulVec,dotProduct,Pi.smul_apply,smul_eq_mul] at row
    simp only [A,transpose_apply,vandermonde_apply] at row
    simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,← mul_sum]
    rw [show ∑ i, A.cramer b i * (t i : ℂ)^j.val = A.det * b j by
      simp_rw [mul_comm (A.cramer b _)]
      exact row,inv_mul_cancel_left₀ nz]
  intro j
  rw [Pi.smul_apply,norm_smul,norm_inv]
  exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ lo)).trans
    (price big sz entry bound j)

/-- Dual interpolation weights recover one coefficient from ten evaluations. -/
theorem extractor {u : Fin 10 → ℕ} (big : 8 ≤ H) (inj : Function.Injective u)
    (cap : ∀ i, (u i:ℝ) ≤ H) (j : Fin 10) :
    ∃ w : Fin 10 → ℂ, (∀ d : ℕ, d < 10 →
      ∑ i, w i * (u i:ℂ)^d = if d = j.val then 1 else 0) ∧
      ∀ i, ‖w i‖ ≤ H^110 := by
  obtain ⟨w,eq,bd⟩ := interpolate (X := 1) big le_rfl inj cap
    (fun k => if k = j then 1 else 0) (fun k => by split <;> simp)
  refine ⟨w,fun d hd => ?_,by simpa using bd⟩
  simpa [Fin.ext_iff] using eq ⟨d,hd⟩

theorem coefficient (big : 8 ≤ H) {u : Fin 10 → ℕ} (inj : Function.Injective u)
    (cap : ∀ i, (u i:ℝ) ≤ H) (f : Fin 10 → ℂ)
    (small : ∀ i, ‖∑ j, f j * (u i:ℂ)^j.val‖ ≤ X) (j : Fin 10) :
    ‖f j‖ ≤ H^112 * X := by
  obtain ⟨w,eq,bd⟩ := extractor big inj cap j
  have pos := (norm_nonneg _).trans (small 0)
  have recover : (∑ i, w i * ∑ d, f d * (u i:ℂ)^d.val) = f j := by
    simp_rw [mul_sum, mul_left_comm (w _)]
    rw [sum_comm]
    simp_rw [← mul_sum, fun d : Fin 10 => eq d.val d.isLt, ← Fin.ext_iff]
    simp
  rw [← recover]
  refine (norm_sum_le_of_le _ (n := fun _ => H^110 * X) ?_).trans ?_
  · intro i _
    rw [norm_mul]
    exact mul_le_mul (bd i) (small i) (norm_nonneg _) (by positivity)
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
  have ten : ((10 : ℕ) : ℝ) ≤ H^2 := by norm_num; nlinarith
  exact (mul_le_mul_of_nonneg_right ten (by positivity : 0 ≤ H^110 * X)).trans_eq
    (by ring)

end
end Max.Hypotheses.PolyMax.Annulus.Probe
