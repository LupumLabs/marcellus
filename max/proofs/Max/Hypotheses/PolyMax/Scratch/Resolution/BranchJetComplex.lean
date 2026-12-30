import Mathlib.Analysis.Complex.Basic
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetResultant

/-! # Quantitative refusal of a transverse test by a complex direction

A price B controls every complex projective direction, including the point
at infinity. In particular a common nonreal root forbids a certificate no
matter how safely the two rows avoid zero over the reals.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetComplex

open Polynomial Finset BranchJetResultant

set_option autoImplicit false
noncomputable section

variable {k j : ℕ} {P Q : Polynomial ℝ} {B : ℝ}

def value (z : ℂ) := eval₂RingHom Complex.ofRealHom z

def response (P Q : Polynomial ℝ) (z : ℂ) := max ‖value z P‖ ‖value z Q‖

theorem upper (z : ℂ) (h : P.natDegree < k) :
    ‖value z P‖ ≤ cost k P * (max 1 ‖z‖)^(k-1) := by
  change ‖eval₂ Complex.ofRealHom z P‖ ≤ _
  rw [eval₂_eq_sum_range' _ h,cost,sum_mul]
  apply (norm_sum_le ..).trans
  apply sum_le_sum
  intro i hi
  rw [norm_mul,norm_pow,show Complex.ofRealHom (P.coeff i) = (P.coeff i:ℂ) from rfl,
    Complex.norm_real,Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact (pow_le_pow_left₀ (norm_nonneg _) (le_max_right 1 _) _).trans
    (pow_le_pow_right₀ (le_max_left ..) (Nat.le_sub_one_of_lt (mem_range.mp hi)))

theorem side (h : Solves k P Q B j) (z : ℂ) :
    ‖z‖^j ≤ response P Q z * (B * (max 1 ‖z‖)^(k-1)) := by
  obtain ⟨s,t,hs,ht,eq,bd⟩ := h
  have e := congrArg (value z) eq
  rw [map_add,map_mul,map_mul] at e
  change _ = eval₂ Complex.ofRealHom z (X^j) at e
  rw [eval₂_X_pow] at e
  have sp : 0 ≤ response P Q z := (norm_nonneg _).trans (le_max_left ..)
  have np : 0 ≤ max 1 ‖z‖ := zero_le_one.trans (le_max_left ..)
  rw [← norm_pow,← e]
  apply (norm_add_le ..).trans
  rw [norm_mul,norm_mul]
  apply le_trans (add_le_add
    (mul_le_mul (le_max_left _ _) (upper z hs) (norm_nonneg _) sp)
    (mul_le_mul (le_max_right _ _) (upper z ht) (norm_nonneg _) sp))
  rw [← mul_add,← add_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right bd (pow_nonneg np _)) sp

theorem projective (h : Resolves k P Q B) (z : ℂ) :
    (max 1 ‖z‖)^k ≤ B * response P Q z := by
  have one : 1 ≤ max 1 ‖z‖ := le_max_left ..
  apply le_of_mul_le_mul_right _ (pow_pos (zero_lt_one.trans_le one) (k-1))
  rw [← pow_add,mul_comm B,mul_assoc]
  rcases le_total ‖z‖ 1 with le | le
  · rw [max_eq_left le,one_pow]
    simpa only [max_eq_left le,pow_zero] using side h.start z
  rw [max_eq_right le]
  simpa only [max_eq_right le,width] using side h.stop z

theorem common {z : ℂ} (a : value z P = 0) (b : value z Q = 0) :
    ¬Resolves k P Q B := by
  intro h
  have le := projective h z
  rw [response,a,b,norm_zero,max_self,mul_zero] at le
  exact (pow_pos (zero_lt_one.trans_le (le_max_left ..)) _).not_ge le

private theorem top (a : P.natDegree ≤ k) (b : Q.natDegree < k) :
    (P * Q).coeff (width k) = P.coeff k * Q.coeff (k-1) := by
  rw [coeff_mul]
  apply sum_eq_single_of_mem (k,k-1) (mem_antidiagonal.mpr rfl)
  rintro ⟨i,j⟩ mem ne
  have eq : i+j = k+(k-1) := mem_antidiagonal.mp mem
  by_cases hi : k < i
  · rw [coeff_eq_zero_of_natDegree_lt (a.trans_lt hi),zero_mul]
  have hj : k ≤ j := by
    by_contra! no
    exact ne (Prod.ext (show i = k by omega) (show j = k-1 by omega))
  rw [coeff_eq_zero_of_natDegree_lt (b.trans_le hj),mul_zero]

theorem infinity (h : Resolves k P Q B) :
    1 ≤ B * max |P.coeff k| |Q.coeff k| := by
  obtain ⟨s,t,hs,ht,eq,bd⟩ := h.stop
  have e := congrArg (fun f : Polynomial ℝ => f.coeff (width k)) eq
  simp only [coeff_add,top h.first hs,top h.second ht,coeff_X_pow,if_true] at e
  have a (p : Polynomial ℝ) : |p.coeff (k-1)| ≤ cost k p :=
    single_le_sum (f := fun i => |p.coeff i|) (fun _ _ => abs_nonneg _)
      (mem_range.mpr (Nat.sub_lt h.pos (by decide)))
  rw [← abs_one,← e]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul]
  have nn : 0 ≤ max |P.coeff k| |Q.coeff k| := (abs_nonneg _).trans (le_max_left ..)
  apply le_trans (add_le_add
    (mul_le_mul (le_max_left _ _) (a s) (abs_nonneg _) nn)
    (mul_le_mul (le_max_right _ _) (a t) (abs_nonneg _) nn))
  rw [← mul_add,mul_comm B]
  exact mul_le_mul_of_nonneg_left bd nn

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetComplex
