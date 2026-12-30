import Max.Hypotheses.PolyMax.Conditioned.Tail
import Mathlib.Analysis.Real.Pi.Bounds

/-! # Independent uniform perturbations about arbitrary sites -/

namespace Max.Hypotheses.PolyMax.Conditioned.Perturbation

open Electrostatics MeasureTheory Metric ProbabilityTheory
open scoped ENNReal

set_option autoImplicit false
noncomputable section

variable {n : ℕ}

/-- One labeled site receives an additive error of norm at most 2^(-b). -/
def site (x : Space) (b : ℕ) : Measure Space :=
  cond volume (closedBall x (1/2^b))

instance (x : Space) (b : ℕ) : IsProbabilityMeasure (site x b) := by
  apply cond_isProbabilityMeasure_of_finite
  · rw [EuclideanSpace.volume_closedBall_fin_three]
    positivity
  · exact measure_closedBall_lt_top.ne

abbrev law (p : Fin n → Space) (b : ℕ) : Measure (Fin n → Space) :=
  Measure.pi fun i => site (p i) b

theorem near (p : Fin n → Space) (b : ℕ) :
    ∀ᵐ z ∂law p b, ∀ i, dist (z i) (p i) ≤ 1/2^b := by
  apply ae_all_iff.mpr
  intro i
  have mem : ∀ᵐ x ∂site (p i) b, x ∈ closedBall (p i) (1/2^b) :=
    ae_cond_mem measurableSet_closedBall
  exact (measurePreserving_eval (fun j => site (p j) b) i).quasiMeasurePreserving.ae mem

theorem bounded {p : Fin n → Space} (small : ∀ i, ‖p i‖ ≤ 1) (b : ℕ) :
    ∀ᵐ z ∂law p b, ∀ i, ‖z i‖ ≤ 2 := by
  filter_upwards [near p b] with z hz
  intro i
  have one : 1/(2:ℝ)^b ≤ 1 := div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
  rw [← dist_zero_right]
  exact (dist_triangle (z i) (p i) 0).trans (by rw [dist_zero_right]; linarith [hz i,small i])

private theorem density (x : Space) (b : ℕ) :
    (volume (closedBall x (1/2^b)))⁻¹ ≤ (2 : ℝ≥0∞)^(3*b) := by
  have pi : 1 ≤ ENNReal.ofReal (Real.pi * 4 / 3) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith [Real.pi_gt_three])
  rw [EuclideanSpace.volume_closedBall_fin_three]
  refine (ENNReal.inv_le_inv.mpr
    (le_mul_of_one_le_right (bot_le) pi)).trans_eq ?_
  rw [one_div,ENNReal.ofReal_inv_of_pos (by positivity),ENNReal.ofReal_pow (by norm_num),
    ENNReal.ofReal_ofNat,← ENNReal.inv_pow,inv_inv,← pow_mul,mul_comm b]

theorem sections (p : Fin n → Space) (b : ℕ) : SectionBound (law p b) (2^(3*b)) := by
  apply SectionBound.product
  intro i S
  rw [site,ProbabilityTheory.cond,Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul]
  exact mul_le_mul' (density _ _) (Measure.restrict_le_self _)

end
end Max.Hypotheses.PolyMax.Conditioned.Perturbation
