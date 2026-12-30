import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchSixPattern

/-! # A six-site circle with a regular transverse derivative

The three antipodal pairs lie on the same unit circle at t=0.
The signs are ++ ++ −−. At the center the derivative kills the
normal but not the first coordinate, so the real height chart
exists with a fixed positive radius.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchSixData

open Electrostatics BranchArcSystem BranchSixPattern BranchCircleInverse BranchArcFrame
open Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

def W : Space := !₂[3/5,4/5,0]

def p (t : ℝ) : Fin 6 → Space :=
  ![Real.sqrt (1+t) • X,-(Real.sqrt (1+t) • X),
    Real.sqrt (1-t) • Y,-(Real.sqrt (1-t) • Y),W,-W]

def q (h t : ℝ) : Fin 6 → ℝ :=
  ![1+A h*t,1+A h*t,1-A h*t,1-A h*t,-2+B h*t^2,-2+B h*t^2]

def data (h t : ℝ) : Data 6 := (p t,q h t)

def base : Data 6 := data 0 0

attribute [local simp] Matrix.cons_val_two

theorem distinct : Function.Injective (p 0) := by
  intro i j eq
  have h := congrArg (fun z : Space => z 0 + 2*z 1) eq
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | norm_num [p,X,Y,BranchCircleData.u,BranchCircleSystem.axis,W,PiLp.single_apply] at h

theorem live (i : Fin 6) : q 0 0 i ≠ 0 := by fin_cases i <;> norm_num [q]

theorem norm_Z : ‖Z‖ = 1 := by simp [Z,BranchCircleData.e]

theorem norm_W : ‖W‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one,EuclideanSpace.real_norm_sq_eq]
  norm_num [W,Fin.sum_univ_three]

theorem circle : BranchCircleSites.Ring (p 0) 0 Z 1 := by
  refine ⟨norm_Z,?_,?_⟩
  · intro i
    fin_cases i <;> norm_num [p,X,Y,Z,BranchCircleData.u,BranchCircleData.e,
      BranchCircleSystem.axis,W,PiLp.single_apply,EuclideanSpace.inner_single_left] <;> decide
  intro i
  fin_cases i <;> norm_num [p,X,Y,BranchCircleData.u,BranchCircleSystem.axis,norm_W]

theorem distance (i : Fin 6) : dist 0 (p 0 i) = 1 := by
  simpa [dist_zero_left] using circle.radius i

theorem root : Equilibrium (p 0) (q 0 0) 0 := by
  refine ⟨fun i => dist_pos.mp (by rw [distance]; norm_num),?_⟩
  simp only [field,weight,distance]
  norm_num [p,q,Fin.sum_univ_succ]

theorem balanced : ∑ i, weight (p 0) (q 0 0) 0 i = 0 := by
  simp only [weight,distance]
  norm_num [q,Fin.sum_univ_succ]

theorem frame : Frame (p 0) 0 Z 0 0 1 := by
  refine ⟨norm_Z,inner_zero_right _,?_,?_,by norm_num⟩
  · intro i
    have u := circle.plane i
    rw [← neg_sub,inner_neg_right,u]
    ring
  intro i
  rw [distance,inner_zero_left]
  ring

theorem strong : fderiv ℝ (field (p 0) (q 0 0)) 0 ≠ 0 := by
  intro zero
  have h := congrArg (fun J : Space →L[ℝ] Space => J X 0) zero
  rw [fderiv_field root.1] at h
  simp only [jacobian_apply,distance] at h
  norm_num [p,q,X,Y,W,Fin.sum_univ_succ,BranchCircleData.u,BranchCircleSystem.axis,
    EuclideanSpace.inner_single_right,PiLp.single_apply] at h

theorem chart : ∃ L, Nonempty (BranchChartLine.Param (p 0) (q 0 0) 0 Z L L) :=
  BranchArcChart.chart root ⟨0,live _⟩ norm_Z (BranchArcKernel.tangent frame root balanced) strong

theorem tendsto (h : ℝ) : Tendsto (data h) (𝓝 0) (𝓝 base) := by
  have cp : Continuous p := by
    refine continuous_pi fun i => ?_
    fin_cases i <;> simp only [p] <;> fun_prop
  have cq : Continuous (q h) := by
    refine continuous_pi fun i => ?_
    fin_cases i <;> simp only [q] <;> fun_prop
  have eq : data h 0 = base := by simp [data,base,q]
  simpa only [eq] using (show Continuous (data h) from cp.prodMk cq).tendsto 0

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchSixData
