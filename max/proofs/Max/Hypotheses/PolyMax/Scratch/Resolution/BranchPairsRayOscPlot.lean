import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayOscGraph

/-! # Filling the entire real axial interval

The complex displacement estimates restrict to a strict contraction
in the real Euclidean norm. Every real parameter of magnitude at
most gap/(2^(20+L)) gives an actual pole-free observation on the
affine field line, at distance at most eight times that radius.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayOscPlot

open Electrostatics SplitScale BranchComplexVector BranchPairsRayOscFrame
open BranchPairsRayOscLift BranchPairsRayOscGraph Metric Set
open BranchComplexChart (box)
open BranchChartLine (radius)
open scoped RealInnerProductSpace NNReal

set_option autoImplicit false
noncomputable section

theorem norm (v : Space) : ‖v‖ ≤ 7/4 * ‖embed v‖ := by
  have bd : ‖v‖^2 ≤ 3*‖embed v‖^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine (Finset.sum_le_sum (g := fun _ => ‖embed v‖^2) ?_).trans_eq (by simp)
    intro i _
    have e := norm_le_pi_norm (embed v) i
    rw [coe,Complex.norm_real] at e
    exact pow_le_pow_left₀ (norm_nonneg _) e 2
  nlinarith only [bd,sq_nonneg ‖embed v‖,norm_nonneg v,norm_nonneg (embed v)]

variable {n L : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {x c : Space} {t : ℝ} (C : Frame p q x c L)

def project (h : Space) := ⟪C.e,h⟫ • C.e + C.B (field p q (x+h) - field p q x)

theorem approximation :
    ApproximatesLinearOn (project C)
      (ContinuousLinearEquiv.refl ℝ Space : Space →L[ℝ] Space)
      (ball 0 (box p x L)) (7/8 : ℝ≥0) := by
  intro u hu v hv
  have near (a : Space) (h : a ∈ ball 0 (box p x L)) : ‖embed a‖ < box p x L :=
    (size _).trans_lt (by simpa using h)
  have le := comparison C (near u hu) (near v hv)
  rw [projection,projection,← map_sub,← map_sub,← map_sub] at le
  have cap := le.trans (div_le_div_of_nonneg_right (size _) (by norm_num))
  change ‖project C u - project C v - (u-v)‖ ≤ ((7/8:ℝ≥0) : ℝ) * ‖u-v‖
  rw [NNReal.coe_div,NNReal.coe_ofNat,NNReal.coe_ofNat]
  exact (norm _).trans ((mul_le_mul_of_nonneg_left cap (by norm_num : (0:ℝ) ≤ 7/4)).trans_eq
    (by ring))

theorem cover (ht : |t| ≤ radius p x L) :
    ∃ h : Space, ‖h‖ ≤ 2 * reach p x L ∧ project C h = t • C.e := by
  let A := ContinuousLinearEquiv.refl ℝ Space
  have one : ‖(A.symm : Space →L[ℝ] Space)‖₊ = 1 := by
    change ‖ContinuousLinearMap.id ℝ Space‖₊ = 1
    simp
  have rp := reach_pos C.off L
  have surj := (approximation C).surjOn_closedBall_of_nonlinearRightInverse
    A.toNonlinearRightInverse (b := 0) (by positivity : 0 ≤ 2*reach p x L)
    (closedBall_subset_ball (by unfold box; linarith))
  have zero : project C 0 = 0 := by simp [project]
  change SurjOn _ _ (closedBall (project C 0)
    (((‖(A.symm : Space →L[ℝ] Space)‖₊:ℝ)⁻¹ - (↑(7/8 : ℝ≥0) : ℝ)) * (2*reach p x L))) at surj
  rw [one,zero] at surj
  obtain ⟨h,near,eq⟩ := surj (show t • C.e ∈ _ by
    rw [mem_closedBall,dist_zero_right,norm_smul,C.unit,Real.norm_eq_abs,mul_one]
    norm_num
    unfold radius at ht
    linarith)
  exact ⟨h,by simpa using near,eq⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayOscPlot
