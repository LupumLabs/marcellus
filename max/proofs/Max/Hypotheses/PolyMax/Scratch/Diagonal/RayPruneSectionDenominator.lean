import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionPolynomial
import Mathlib.Algebra.Polynomial.BigOperators

/-! # Uniform denominator distortion with all near and far poles

Every pole lies below half the inner comparison radius or beyond
twice the outer comparison radius. Repeated factors are permitted.
All radii may vary jointly and no absolute clearance is charged.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionDenominator

open Polynomial Set RayPruneSectionHoles

set_option autoImplicit false
noncomputable section

variable {ι : Type*} {s : Finset ι} {a : ι → ℂ} {r R : ℝ} {z y : ℂ}

def den (s : Finset ι) (a : ι → ℂ) := ∏ i ∈ s, (X - C (a i))^2

structure Separate (s : Finset ι) (a : ι → ℂ) (r R : ℝ) : Prop where
  pos : 0 < r
  le : r ≤ R
  gap : ∀ i ∈ s, 32*‖a i‖ ≤ r ∨ 32*R ≤ ‖a i‖

theorem evaluation (s : Finset ι) (a : ι → ℂ) (z : ℂ) :
    (den s a).eval z = ∏ i ∈ s, (z-a i)^2 := by
  simp [den,eval_prod]

theorem separation (h : Separate s a r R) (hz : z ∈ ringSet r R) {i : ι} (hi : i ∈ s) :
    ‖z‖ ≤ 2 * ‖z-a i‖ := by
  rcases h.gap i hi with near|away
  · linarith only [hz.1,near,norm_le_norm_sub_add z (a i)]
  have aux := norm_le_norm_sub_add (a i) z
  rw [norm_sub_rev] at aux
  linarith only [hz.2,away,aux,norm_nonneg z]

theorem avoids (h : Separate s a r R) (hz : z ∈ ringSet r R) :
    (den s a).eval z ≠ 0 := by
  rw [evaluation,Finset.prod_ne_zero_iff]
  intro i hi
  have live : 0 < ‖z-a i‖ := by
    linarith only [h.pos,hz.1,separation h hz hi]
  exact pow_ne_zero _ (norm_pos_iff.mp live)

theorem distortion (h : Separate s a r R) (hz : z ∈ ringSet r R) (lo : ‖y‖ ≤ 2*‖z‖) :
    ‖(den s a).eval y‖ ≤ 2^(6*s.card) * ‖(den s a).eval z‖ := by
  have factor (i) (hi : i ∈ s) : ‖y - a i‖ ≤ 8 * ‖z - a i‖ := by
    have aux := norm_le_norm_sub_add (a i) z
    rw [norm_sub_rev] at aux
    linarith only [lo,separation h hz hi,aux,norm_sub_le y (a i),norm_nonneg (z-a i)]
  rw [evaluation,evaluation,norm_prod,norm_prod,pow_mul,← Finset.prod_const,
    ← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
  intro i hi
  rw [norm_pow,norm_pow]
  exact (pow_le_pow_left₀ (norm_nonneg _) (factor i hi) 2).trans_eq (by ring)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionDenominator
