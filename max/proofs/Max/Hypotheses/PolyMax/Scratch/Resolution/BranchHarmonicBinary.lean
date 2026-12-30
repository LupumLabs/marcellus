import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchHarmonicZonal

/-! # The invariant-axis limit of the harmonic chart

Three antipodal pairs on a unit circle give a nonzero binary cubic
at a root with zero full derivative. Its invariant axis passes the
tangent zero test but gives coefficient zero. The triad must replace
this direction to obtain its negative coefficient.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchHarmonicBinary

open Electrostatics Conditioned NormedSpace Finset SplitScale BranchSpectrum
open BranchFlatField BranchFlatKernel BranchFlatNormal BranchBinarySlice
open BranchHarmonicCubic BranchHarmonicPeak BranchHarmonicTriad BranchHarmonicPlane
open BranchFlatDualPhysical BranchFlatRayAxis BranchFlatRay
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

def u : Space := !₂[4/5,-3/5,0]
def v : Space := !₂[-4/5,-3/5,0]

def p : Fin 6 → Space := ![-basis 1,basis 1,-u,u,-v,v]
def q : Fin 6 → ℝ := ![6,-6,5,-5,5,-5]

theorem distinct : Function.Injective p := by
  intro i j eq
  have a := congrArg (fun z : Space => z 0) eq
  have b := congrArg (fun z : Space => z 1) eq
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | norm_num [p,basis,u,v] at a <;> norm_num [p,basis,u,v] at b

theorem active (k : Fin 6) : q k ≠ 0 := by fin_cases k <;> norm_num [q]

attribute [local simp] Matrix.cons_val_two

theorem distance (k : Fin 6) : dist 0 (p k) = 1 := by
  rw [dist_zero_left,← sq_eq_sq₀ (norm_nonneg _) zero_le_one,EuclideanSpace.real_norm_sq_eq]
  fin_cases k <;> norm_num [p,basis,u,v,Fin.sum_univ_three]

theorem off (k : Fin 6) : 0 ≠ p k := by rw [← dist_pos,distance]; norm_num

theorem gap_one : gap p 0 = 1 := by
  refine le_antisymm ((nearest p 0 0).trans_eq (distance 0)) ?_
  apply le_inf'
  exact fun i _ => (distance i).ge

theorem slope_eq : slope p q 0 = 32 := by
  norm_num [Conditioned.slope,distance,q,Fin.sum_univ_succ]

theorem root : Equilibrium p q 0 := by
  refine ⟨off,?_⟩
  simp only [field,weight,distance]
  ext i
  fin_cases i <;> norm_num [q,p,u,v,basis,Fin.sum_univ_succ]

theorem derivative : fderiv ℝ (field p q) 0 = 0 := by
  ext w
  rw [fderiv_field off,jacobian_apply]
  simp only [distance]
  norm_num [p,q,Fin.sum_univ_succ,inner_neg_left]

theorem flat (L : ℕ) : Flat p q 0 L := by
  rw [Flat,derivative,norm_zero,slope_eq]
  norm_num

theorem response (w : Space) : leading p q 0 w =
    (1/16:ℝ) • ((6:ℝ) • quad (basis 1) w + (5:ℝ) • quad u w + (5:ℝ) • quad v w) := by
  have eq (k : Fin 6) : normalize (0-p k) = -p k := by
    rw [NormedSpace.normalize,← dist_eq_norm,distance,inv_one,one_smul,zero_sub]
  simp only [leading,gap_one,slope_eq,term,eq,distance]
  norm_num [p,q,Fin.sum_univ_succ,BranchHarmonicZonal.odd]
  module

theorem vector (w : Space) : leading p q 0 w =
    !₂[-18/5*w 0*w 1,9/5*(w 1^2 - w 0^2),0] := by
  have a : ⟪u,w⟫ = 4/5*w 0 - 3/5*w 1 := by
    norm_num [u,PiLp.inner_apply,Fin.sum_univ_three,Real.inner_apply]
    ring
  have b : ⟪v,w⟫ = -4/5*w 0 - 3/5*w 1 := by
    norm_num [v,PiLp.inner_apply,Fin.sum_univ_three,Real.inner_apply]
    ring
  simp only [response,quad,basis_inner,a,b]
  ext i
  fin_cases i <;> norm_num [u,v,basis] <;> ring

theorem formula (w : Space) : cubic p q 0 w = 9/5*(w 1^3 - 3*w 1*w 0^2) := by
  rw [cubic,BranchBinarySlice.diagonal off,vector]
  norm_num [PiLp.inner_apply,Fin.sum_univ_three,Real.inner_apply]
  ring

theorem top : Top p q 0 (9/5) := by
  refine ⟨by norm_num,?_,?_⟩
  · rw [formula]
    norm_num [basis]
  intro z
  have h : z 0^2 + z 1^2 ≤ ‖z‖^2 := by
    rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three]
    exact le_add_of_nonneg_right (sq_nonneg _)
  rw [formula,← sq_le_sq₀ (abs_nonneg _) (by positivity),sq_abs]
  linarith only [pow_le_pow_left₀ (by positivity) h 3,sq_nonneg (3*z 1^2*z 0-z 0^3)]

theorem invariant_axis : Invariant p q 0 (basis 2) := by
  intro w t
  rw [vector,vector]
  simp [basis]

theorem no_gain (K : ℕ) : ¬ SecondGain p q 0 K := by
  refine (failure ⟨0,active 0⟩ off).mpr ⟨basis 2,?_,invariant_axis⟩ K
  exact norm_pos_iff.mp (by rw [unit]; norm_num)

theorem large : Large p q 0 0 := BranchHarmonicZonal.test ⟨0,active 0⟩ off top (by norm_num)

theorem replacement :
    cubic p q 0 (basis 2) = 0 ∧ coefficient p q 0 (basis 2) = 0 ∧
    ∃ w, BranchHarmonicNodal.Node p q 0 w ∧ coefficient p q 0 w ≤ -(9/5)/2 ∧
      w ≠ basis 2 := by
  have z : cubic p q 0 (basis 2) = 0 := by rw [formula]; norm_num [basis]; simp
  have b : coefficient p q 0 (basis 2) = 0 := by
    rw [coefficient,BranchBinarySlice.diagonal off,vector,basis_inner]
    norm_num [basis]; simp
  obtain ⟨w,n,h⟩ := choose off top z
  refine ⟨z,b,w,n,h,?_⟩
  rintro rfl
  linarith only [h,b]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchHarmonicBinary
