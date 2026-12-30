import Max.Hypotheses.PolyMax.Angular.Mean
import Max.Hypotheses.Electrostatics.PolarProducts
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.Polynomial.Fourier
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Exponential continuation from a real interval to the unit disk

The same interpolation formula works before and after averaging an
angular parameter. Only the samples on the real interval need bounds.
-/

namespace Max.Hypotheses.PolyMax.Angular

open Complex Finset Polynomial
open Electrostatics.SpherePolynomial.RepresentedKernel.PolarGap

set_option autoImplicit false
noncomputable section

theorem mean_mul (c : ℂ) (f : ℂ → ℂ) :
    mean (fun z => c * f z) = c * mean f := by
  simp only [mean, ← smul_eq_mul, Real.circleAverage_fun_smul]

private def node (d i : ℕ) : ℂ := ((i / (d : ℝ) : ℝ) : ℂ)

variable {d : ℕ}

private theorem samples (hd : 0 < d) {i : ℕ} (hi : i ∈ range (d+1)) :
    (i : ℝ) / d ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨by positivity, (div_le_one (by positivity : (0 : ℝ) < d)).mpr
    (by exact_mod_cast mem_range_succ_iff.mp hi)⟩

private theorem basis_bound (hd : 0 < d) {z : ℂ} (hz : ‖z‖ ≤ 1)
    (i : ℕ) (hi : i ∈ range (d+1)) :
    ‖(Lagrange.basis (range (d+1)) (node d) i).eval z‖ ≤ 128^d := by
  let s := (range (d+1)).erase i
  have hp : (0:ℝ) < d := by positivity
  have num : ∏ j ∈ s, ‖z - node d j‖ ≤ 2^d := by
    calc
      _ ≤ ∏ _j ∈ s, (2:ℝ) := by
        refine prod_le_prod (fun _ _ => norm_nonneg _) fun j hj => ?_
        have hx := samples hd (mem_erase.mp hj).2
        apply (norm_sub_le _ _).trans
        rw [node, Complex.norm_of_nonneg hx.1]
        linarith [hx.2]
      _ = _ := by rw [prod_const, card_erase_of_mem hi, card_range, Nat.add_sub_cancel]
  have den : (d.factorial : ℝ)^2 ≤ (d.choose i : ℝ)^2 * ((d:ℝ)^2)^d *
      ∏ j ∈ s, ‖node d i - node d j‖ := by
    simp only [node, ← ofReal_sub, norm_real, Real.norm_eq_abs]
    refine spaced_product (x := fun k => k / (d : ℝ)) (sq_nonneg _) ?_ i
      (mem_range_succ_iff.mp hi)
    intro a b hab hb
    rw [Nat.cast_sub hab.le, ← sub_div, sq (d:ℝ), mul_assoc, mul_div_cancel₀ _
      (ne_of_gt hp)]
    have h₁ : (a:ℝ) ≤ b := by exact_mod_cast hab.le
    have h₂ : (b:ℝ) ≤ d := by exact_mod_cast hb
    rw [sq, mul_comm (d:ℝ)]
    exact mul_le_mul_of_nonneg_left (by linarith [(Nat.cast_nonneg (α := ℝ) a)]) (by linarith)
  have hf : (0:ℝ) < d.factorial := by exact_mod_cast Nat.factorial_pos d
  have hden : 0 < ∏ j ∈ s, ‖node d i - node d j‖ :=
    pos_of_mul_pos_right ((sq_pos_of_pos hf).trans_le den) (by positivity)
  have fact : (d:ℝ)^d ≤ 3^d * d.factorial := by
    apply (div_le_iff₀ hf).mp
    apply (Real.pow_div_factorial_le_exp _ hp.le d).trans
    simpa only [← Real.exp_nat_mul, mul_one] using
      pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le d
  have choose : (d.choose i : ℝ) ≤ 2^d := by exact_mod_cast Nat.choose_le_two_pow d i
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hf)).mp
  simp only [Lagrange.basis, eval_prod, Lagrange.basisDivisor, eval_mul, eval_C, eval_sub,
    eval_X, norm_prod, norm_mul, norm_inv, prod_mul_distrib, prod_inv_distrib]
  rw [← mul_assoc, ← div_eq_mul_inv]
  have le := (div_le_iff₀ hden).mpr den
  apply (mul_le_mul le num (prod_nonneg fun _ _ => norm_nonneg _) (by positivity)).trans
  rw [pow_right_comm (d:ℝ)]
  calc
    _ ≤ (2^d)^2 * (3^d * (d.factorial:ℝ))^2 * 2^d := by gcongr
    _ = (d.factorial : ℝ)^2 * (2^2 * 3^2 * 2)^d := by
      rw [mul_pow, mul_pow, mul_pow, pow_right_comm (2:ℝ) 2, pow_right_comm (3:ℝ) 2]
      ring
    _ ≤ _ := by gcongr; norm_num

theorem continue_mean (hd : 0 < d) {f : ℂ → ℂ → ℂ} {H : ℝ}
    (poly : ∀ ζ, ∃ P : ℂ[X], P.natDegree ≤ d ∧ ∀ s, f s ζ = P.eval s)
    (cont : ∀ a : ℝ, Continuous (f a)) (hH : 0 ≤ H)
    (small : ∀ a ∈ Set.Icc (0:ℝ) 1, ‖mean (f a)‖ ≤ H)
    {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖mean (f z)‖ ≤ 256^d * H := by
  let S := range (d+1)
  let β (i : ℕ) := (Lagrange.basis S (node d) i).eval z
  have inj : Set.InjOn (node d) ↑S := by
    intro i _ j _ eq
    have h := ofReal_injective eq
    exact_mod_cast (div_left_inj' (by positivity : (d:ℝ) ≠ 0)).mp h
  have identity : f z = fun ζ => ∑ i ∈ S, β i * f (node d i) ζ := by
    funext ζ
    obtain ⟨P,hP,e⟩ := poly ζ
    have deg : P.degree < ↑S.card := by
      rw [show S = range (d+1) from rfl, card_range]
      exact degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le hP)
    rw [e, Lagrange.eq_interpolate inj deg, Lagrange.interpolate_apply, eval_finsetSum]
    exact sum_congr rfl fun i _ => by rw [eval_mul,eval_C,e,mul_comm]
  have ci (i : ℕ) (_ : i ∈ S) : CircleIntegrable
      (fun ζ => β i * f (node d i) ζ) 0 1 :=
    (continuous_const.mul (cont _)).continuousOn.circleIntegrable zero_le_one
  rw [identity, mean, Real.circleAverage_fun_sum ci]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ S.card • (128^d * H) := by
      apply sum_le_card_nsmul
      intro i hi
      change ‖mean (fun ζ => β i * f (node d i) ζ)‖ ≤ _
      rw [mean_mul, norm_mul]
      exact mul_le_mul (basis_bound hd hz i hi) (small _ (samples hd hi))
        (norm_nonneg _) (by positivity)
    _ ≤ (2:ℝ)^d * (128^d * H) := by
      rw [nsmul_eq_mul, show S = range (d+1) from rfl, card_range]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.lt_two_pow_self (n := d))
        (by positivity)
    _ = _ := by rw [← mul_assoc, ← mul_pow]; norm_num

theorem coeff_bound (hd : 0 < d) {P : ℂ[X]} (deg : P.natDegree ≤ d) {H : ℝ}
    (hH : 0 ≤ H) (small : ∀ a ∈ Set.Icc (0:ℝ) 1, ‖P.eval (a : ℂ)‖ ≤ H) (k : ℕ) :
    ‖P.coeff k‖ ≤ 256^d * H := by
  by_cases hk : k ∈ P.support
  · apply (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ 256^d * H)).mp
    apply (single_le_sum (f := fun j => ‖P.coeff j‖ ^ 2) (fun _ _ => sq_nonneg _) hk).trans
    rw [sum_sq_norm_coeff_eq_circleAverage]
    apply Real.circleAverage_mono_on_of_le_circle
      ((P.continuous.norm.pow 2).continuousOn.circleIntegrable zero_le_one)
    intro z hz
    have h := continue_mean hd (f := fun s _ => P.eval s)
      (fun _ => ⟨P,deg,fun _ => rfl⟩) (fun _ => continuous_const) hH
      (fun a ha => by simpa only [mean,Real.circleAverage_const] using small a ha)
      (sphere_norm hz).le
    simp only [mean,Real.circleAverage_const] at h
    exact pow_le_pow_left₀ (norm_nonneg _) h _
  · rw [notMem_support_iff.mp hk, norm_zero]
    positivity

end
end Max.Hypotheses.PolyMax.Angular
