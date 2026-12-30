import Max.Hypotheses.PolyMax.Annulus.WeakCore.Packing
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Analysis.SpecialFunctions.Exp

/-! # One threshold for a family of compressed fibers -/

namespace Max.Hypotheses.PolyMax.Annulus.WeakCore

set_option autoImplicit false
noncomputable section

open Finset
open scoped Classical

variable {D d : ℕ} {M δ : ℝ}

private theorem factorial_anti (pd : 0 < δ) (le : d ≤ D) (cap : D * δ ≤ 1) :
    (D.factorial : ℝ) * δ^D ≤ (d.factorial : ℝ) * δ^d := by
  induction D, le using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    have prev : (k:ℝ)*δ ≤ 1 := (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.le_succ k)) pd.le).trans cap
    refine le_trans ?_ (ih prev)
    rw [Nat.factorial_succ,pow_succ,Nat.cast_mul]
    calc
      _ = (k.factorial : ℝ) * δ^k * (((k+1:ℕ) : ℝ) * δ) := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) cap

private theorem factorial_floor (pD : 0 < D) (pm : 0 < M) :
    (1 / (3*M^20))^D ≤ (D.factorial : ℝ) * (1 / (M^20 * D))^D := by
  have h : (D:ℝ)^D ≤ 3^D * (D.factorial : ℝ) := by
    apply (div_le_iff₀ (by positivity : 0 < (D.factorial : ℝ))).mp
    refine (Real.pow_div_factorial_le_exp _ (Nat.cast_nonneg D) D).trans ?_
    rw [← mul_one (D:ℝ),Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
  calc
    _ = ((D:ℝ)^D / 3^D) * (1 / (M^20 * D))^D := by
      rw [← div_pow,← mul_pow]
      congr 1
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((div_le_iff₀' (by positivity)).mpr h) (by positivity)

private theorem gap (big : 8 ≤ M) (pD : 0 < D) (le : d ≤ D) :
    (2*M^100)^d * (1 / (M^128)^D) <
      (d.factorial : ℝ) * (1 / (M^20 * D))^d := by
  have pm : 0 < M := by linarith
  have unit : 1 ≤ M := by linarith
  have cap : (D:ℝ) * (1 / (M^20 * D)) ≤ 1 := by
    rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity), one_mul]
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ unit)
  refine lt_of_lt_of_le ?_ ((factorial_floor pD pm).trans
    (factorial_anti (by positivity) le cap))
  have base : 1 ≤ 2 * M^100 := one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ unit)
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ base le)
    (by positivity)) ?_
  rw [one_div,← inv_pow,← mul_pow,← one_div]
  apply pow_lt_pow_left₀ _ (by positivity) pD.ne'
  rw [← mul_div_assoc, mul_one, div_lt_div_iff₀ (by positivity) (by positivity), one_mul]
  have lt : 6 < M^8 := lt_of_lt_of_le (by linarith : 6 < M) (le_self_pow₀ unit (by decide))
  calc
    _ = M^120 * 6 := by ring
    _ < M^120 * M^8 := by gcongr
    _ = M^128 := by ring

/-- The number of compressed systems costs interval width, not extra degree
in the smallness condition. A repeated projection contributes once per root. -/
theorem common_threshold {ι : Type} [Fintype ι] {β : ι → Type}
    (big : 8 ≤ M) (pD : 0 < D) (size : (Fintype.card ι : ℝ) ≤ M^12)
    (A : ∀ j, Finset (β j)) (bound : ∀ j, (A j).card ≤ D) (x : ∀ j, β j → ℝ) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 / M^4 ∧ ∀ j,
      (2*M^100)^(A j).card * (1 / (M^128)^D) < ∏ w ∈ A j, |t - x j w| := by
  have pm : 0 < M := by linarith
  let δ := 1 / (M^20 * D)
  let B := univ.sigma A
  have total : (B.card : ℝ) ≤ M^12 * D := by
    have count : B.card ≤ Fintype.card ι * D := by
      unfold B
      rw [card_sigma]
      exact (sum_le_sum (fun j _ => bound j)).trans_eq (by simp)
    exact (Nat.cast_le.mpr count).trans (by rw [Nat.cast_mul]; gcongr)
  obtain ⟨t,pt,small,sep⟩ := threshold (δ := δ) (by unfold δ; positivity)
    B (fun a => x a.1 a.2)
  refine ⟨t,pt,small.trans ?_,fun j => ?_⟩
  · have unit : 1 ≤ M := by linarith
    have lo : 1 ≤ M^12 * D := one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ unit) (by exact_mod_cast pD)
    have room : 16 ≤ M^4 := by
      exact le_trans (by norm_num : (16:ℝ) ≤ 8^4) (by gcongr)
    calc
      _ ≤ 8 * (M^12 * D + M^12 * D) * δ := by unfold δ; gcongr
      _ = 16 / M^8 := by unfold δ; field_simp; ring
      _ ≤ _ := by
        rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
        exact (mul_le_mul_of_nonneg_right room (by positivity : 0 ≤ M^4)).trans_eq (by ring)
  · have inj : Function.Injective (Sigma.mk j : β j → Sigma β) := by
      intro a b h
      exact eq_of_heq (Sigma.mk.inj_iff.mp h).2
    have sub : (A j).image (Sigma.mk j) ⊆ B := by
      intro a ha
      obtain ⟨w,hw,rfl⟩ := mem_image.mp ha
      exact mem_sigma.mpr ⟨mem_univ _,hw⟩
    have hj := sep _ sub
    rw [card_image_of_injective _ inj, prod_image inj.injOn] at hj
    exact (gap big pD (bound j)).trans_le hj

end
end Max.Hypotheses.PolyMax.Annulus.WeakCore
