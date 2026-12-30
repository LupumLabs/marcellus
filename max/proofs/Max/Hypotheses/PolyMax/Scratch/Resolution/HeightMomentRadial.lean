import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFlatKernel

/-! # Radial divided differences as moment multipliers

Anchor the inverse-cube law at a single observation. Its analytic
divided difference extends through zero with value 3/2. On any finite
sample where the radial argument costs at most 1/2, this divided
difference costs at most 16. No gap between observations is needed.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightMomentRadial

open BranchFlatMoment BranchFlatCost BranchFlatSeries Conditioned.InvCube

set_option autoImplicit false
noncomputable section

def shift (z : ℝ) := if z = 0 then 3/2 else (value z - 1)/z

theorem identity (z : ℝ) : shift z * z = value z - 1 := by
  by_cases e : z = 0
  · simp [shift, e, value]
  rw [shift, if_neg e, div_mul_cancel₀ _ e]

theorem origin : shift 0 = 3/2 := by simp [shift]

theorem expansion {z : ℝ} (lt : |z| < 1) :
    HasSum (fun j => coeff (j+1) * z^j) (shift z) := by
  by_cases e : z = 0
  · subst z
    rw [origin]
    have eq : (fun j : ℕ => coeff (j+1) * (0:ℝ)^j) =
        fun j => if j = 0 then 3/2 else 0 := by
      funext j
      cases j <;> simp [coeff]
    rw [eq]
    exact hasSum_ite_eq (0 : ℕ) (3/2 : ℝ)
  have h := (tail_abs 1 lt).div_const z
  rw [show truncation 1 z = 1 by simp [truncation, coeff]] at h
  rw [shift, if_neg e]
  simpa only [pow_succ, ← mul_assoc, mul_div_cancel_right₀ _ e] using h

private theorem half : value (1/2) ≤ 8 := by
  have pos : 0 < Real.sqrt (1-(1/2:ℝ)) := by norm_num
  have le : (1:ℝ)/2 ≤ Real.sqrt (1-1/2) :=
    (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  rw [value, div_le_iff₀ (by positivity)]
  linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) le 3]

variable {ι : Type} [Fintype ι] {v : ι → Space} {z : ι → ℝ}

theorem first (box : UnitBox v) (h : Cost v z (1/2)) :
    Cost v (fun i => value (z i)) 8 := by
  have term (j : ℕ) : Cost v (fun i => coeff j * (z i)^j) (coeff j * (1/2)^j) := by
    simpa only [abs_of_pos (coeff_pos _)] using (h.pow j).scale (coeff j)
  have sum {x : ℝ} (lt : |x| < 1) : HasSum (fun j => coeff j * x^j) (value x) := by
    simpa [truncation] using tail_abs 0 lt
  exact (series term (fun i => sum ((h.point box i).trans_lt (by norm_num)))
    (sum (by norm_num))).mono half

theorem second (box : UnitBox v) (h : Cost v z (1/2)) :
    Cost v (fun i => shift (z i)) 16 := by
  have term (j : ℕ) : Cost v (fun i => coeff (j+1) * (z i)^j) (coeff (j+1) * (1/2)^j) := by
    simpa only [abs_of_pos (coeff_pos _)] using (h.pow j).scale (coeff (j+1))
  refine (series term (fun i => expansion ((h.point box i).trans_lt (by norm_num)))
    (expansion (by norm_num))).mono ?_
  linarith only [half, identity (1/2)]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightMomentRadial
