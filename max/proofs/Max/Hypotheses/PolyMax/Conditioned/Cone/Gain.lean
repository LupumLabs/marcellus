import Max.Hypotheses.PolyMax.Conditioned.Cone.Reflection
import Max.Hypotheses.PolyMax.Conditioned.Barrier.Taylor
import Mathlib.Analysis.Normed.Module.Normalize

/-! # Angular mass controls the minimum gain

Weight the squared sines by the absolute inverse-cube strengths.
After reflection, an opposite sign costs at most twice its weight in
minimum gain. It contributes two thirds of its weight to the defect.
-/

namespace Max.Hypotheses.PolyMax.Conditioned.Cone

open Electrostatics Finset NormedSpace
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x e : Space} {sg : ℝ}

def loss (e u : Space) (sg a : ℝ) : ℝ :=
  if 0 ≤ sg*a then 1 - ⟪e,u⟫^2 else 2/3

def defect (p : Fin n → Space) (q : Fin n → ℝ) (x e : Space) (sg : ℝ) : ℝ :=
  ∑ i, |q i| / dist x (p i)^3 * loss e (NormedSpace.normalize (x - p i)) sg (q i)

private theorem weighted {u : Space} {d : ℝ} (pos : 0 < d)
    (unit : ‖e‖ = 1) (hu : ‖u‖ = 1) (sign : |sg| = 1) (a : ℝ) (v : Space) :
    (|a| / d^3 - 3 * (|a| / d^3 * loss e u sg a)) * (‖v‖^2 + ⟪e,v⟫^2) ≤
      sg * (a / d^3 * factor e u v) := by
  have eq : |sg*a| = |a| := by rw [abs_mul, sign, one_mul]
  have nn : 0 ≤ |a| / d^3 := by positivity
  obtain ⟨lo,hi⟩ := factor_bounds unit hu v
  rw [← mul_assoc sg, ← mul_div_assoc sg]
  unfold loss
  split
  · rename_i same
    rw [abs_of_nonneg same] at eq
    rw [eq]
    linarith only [mul_le_mul_of_nonneg_left lo nn]
  · rename_i opposite
    rw [abs_of_neg (not_le.mp opposite)] at eq
    rw [show sg*a = -|a| from neg_eq_iff_eq_neg.mp eq, neg_div]
    linarith only [mul_le_mul_of_nonneg_left hi nn]

private theorem projection (off : ∀ i, x ≠ p i) (q : Fin n → ℝ) (e v : Space) :
    ⟪fderiv ℝ (field p q) x v, reflect e v⟫ =
      ∑ i, q i / dist x (p i)^3 * factor e (NormedSpace.normalize (x-p i)) v := by
  rw [fderiv_field off,jacobian_apply,sum_inner]
  refine sum_congr rfl fun i _ => ?_
  rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, factor,
    NormedSpace.normalize, real_inner_smul_left, real_inner_smul_left, ← dist_eq_norm]
  have := dist_ne_zero.mpr (off i)
  field_simp

/-- A signed angular estimate for the entire derivative. The axis and
reference sign can be chosen separately at every observation point. -/
theorem gain (off : ∀ i, x ≠ p i) (q : Fin n → ℝ) (unit : ‖e‖ = 1)
    (sign : |sg| = 1) (v : Space) :
    (slope p q x - 3 * defect p q x e sg) * ‖v‖ ≤ ‖fderiv ℝ (field p q) x v‖ := by
  by_cases hz : v = 0
  · simp [hz]
  rcases le_or_gt (slope p q x - 3 * defect p q x e sg) 0 with low | pos
  · exact (mul_nonpos_of_nonpos_of_nonneg low (norm_nonneg v)).trans (norm_nonneg _)
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hz)
  rw [mul_assoc, ← sq]
  let D := fderiv ℝ (field p q) x v
  calc
    _ ≤ (slope p q x - 3 * defect p q x e sg) * (‖v‖^2 + ⟪e,v⟫^2) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) pos.le
    _ ≤ sg * ⟪D,reflect e v⟫ := by
      unfold D
      rw [projection off, slope, defect, mul_sum, ← sum_sub_distrib, sum_mul, mul_sum]
      exact sum_le_sum fun i _ => weighted (dist_pos.mpr (off i)) unit
        (norm_normalize (sub_ne_zero.mpr (off i))) sign (q i) v
    _ ≤ |sg * ⟪D,reflect e v⟫| := le_abs_self _
    _ ≤ _ := by
      rw [abs_mul,sign,one_mul, ← norm_reflect unit v]
      exact abs_real_inner_le_norm _ _

end
end Max.Hypotheses.PolyMax.Conditioned.Cone
