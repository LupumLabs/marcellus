import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchHarmonicBox
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFlatModel

/-! # The zonal limit of the harmonic chart

Four real active axial sites give a stationary point with zero
Jacobian, nonzero normalized second derivative and zero cubic on
the whole tangent plane. The negative coefficient in the chart is
exactly half the maximal amplitude, the boundary case of the triad
inequality.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchHarmonicZonal

open Electrostatics Conditioned NormedSpace Finset SplitScale BranchSpectrum
open BranchFlatField BranchFlatKernel BranchFlatNormal BranchBinarySlice
open BranchHarmonicCubic BranchHarmonicPeak BranchHarmonicTriad BranchHarmonicPlane
open BranchFlatDualPhysical
open BranchFlatModel (offset strength label)
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

theorem test {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
    {x : Space} {A : ℝ} (live : ∃ i, q i ≠ 0) (off : ∀ i, x ≠ p i)
    (top : Top p q x A) (size : 1/2 ≤ A) : Large p q x 0 := by
  let N := normalized p q x
  have hi : A ≤ ‖N‖ := by
    rw [← top.value,cubic,basis_inner]
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    refine (PiLp.norm_apply_le _ _).trans (((N (basis 1)).le_opNorm _).trans ?_)
    rw [unit,mul_one]
    exact (N.le_opNorm _).trans_eq (by rw [unit,mul_one])
  rw [large_iff live off]
  change 1 ≤ (2:ℝ)^((0:ℕ)+1) * ‖N‖
  norm_num
  linarith

def p (k : Fin 4) := BranchFlatModel.p (label (1,k))
def q := strength

theorem distinct : Function.Injective p := fun _ _ eq =>
  congrArg Prod.snd (label.injective (BranchFlatModel.distinct eq))

theorem active (k : Fin 4) : q k ≠ 0 := by fin_cases k <;> norm_num [q,strength]

theorem off (k : Fin 4) : 0 ≠ p k := BranchFlatModel.off _

theorem displacement (k : Fin 4) : 0 - p k = offset k • basis 1 :=
  BranchFlatModel.displacement _ _

theorem distance (k : Fin 4) : dist 0 (p k) = |offset k| :=
  BranchFlatModel.distance _ _

theorem gap_one : gap p 0 = 1 := by
  refine le_antisymm ((nearest p 0 0).trans_eq (by rw [distance]; norm_num [offset])) ?_
  apply le_inf'
  intro i _
  rw [distance]
  fin_cases i <;> norm_num [offset]

attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three

theorem slope_three : slope p q 0 = 3 := by
  norm_num [Conditioned.slope,distance,q,Fin.sum_univ_four,strength,offset]

theorem root : Equilibrium p q 0 := by
  refine ⟨off,?_⟩
  simp only [field,weight,distance,displacement]
  norm_num [q,Fin.sum_univ_four,strength,offset,smul_smul]

theorem derivative : fderiv ℝ (field p q) 0 = 0 := by
  ext v
  rw [fderiv_field off,jacobian_apply]
  simp only [distance,displacement]
  norm_num [q,Fin.sum_univ_four,strength,offset,real_inner_smul_left,smul_smul]

theorem flat (L : ℕ) : Flat p q 0 L := by
  rw [Flat,derivative,norm_zero,slope_three]
  norm_num

theorem odd (u w : Space) : quad (-u) w = -quad u w := by
  rw [quad,quad,inner_neg_left]
  module

theorem response (w : Space) : leading p q 0 w = (1/2:ℝ) • quad (basis 1) w := by
  have eq (k : Fin 4) : normalize (0-p k) = (|offset k|⁻¹ * offset k) • basis 1 := by
    rw [NormedSpace.normalize,← dist_eq_norm,distance,displacement,smul_smul]
  simp only [leading,gap_one,slope_three,term,eq,distance]
  norm_num [q,Fin.sum_univ_four,strength,offset,odd]
  module

theorem formula (w : Space) :
    cubic p q 0 w = 3/4 * (5*w 1^3 - 3*w 1*‖w‖^2) := by
  rw [cubic,diagonal off,response,quad,basis_inner,real_inner_smul_right,inner_sub_right,
    real_inner_smul_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
    real_inner_comm (basis 1),basis_inner]
  ring

theorem top : Top p q 0 (3/2) := by
  refine ⟨by norm_num,?_,?_⟩
  · rw [formula,unit]
    norm_num [basis]
  intro z
  have h : z 1 ^ 2 ≤ ‖z‖^2 := by
    have hi := pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le z 1) 2
    rwa [Real.norm_eq_abs,sq_abs] at hi
  have non : 0 ≤ 25 * (z 1)^4 - 5 * (z 1)^2 * ‖z‖^2 + 4 * ‖z‖^4 := by
    linarith only [sq_nonneg (5 * z 1^2 - ‖z‖^2 / 2),sq_nonneg (‖z‖^2)]
  rw [formula,← sq_le_sq₀ (abs_nonneg _) (by positivity),sq_abs]
  linarith only [mul_nonneg (sub_nonneg.mpr h) non]

theorem tangential (w : Space) (h : ⟪basis 1,w⟫ = 0) : cubic p q 0 w = 0 := by
  rw [basis_inner] at h
  rw [formula,h]
  ring

theorem sharp : tensor p q 0 1 2 2 = -(3/2)/2 := by
  rw [← index off,diagonal off,response,quad,orthogonal (by decide : (1:Fin 3) ≠ 2),unit]
  norm_num [real_inner_smul_right,real_inner_self_eq_norm_sq,unit]

theorem chart : Plane p q 0 (3/2) (3/4) (Real.sqrt (1/2)) := by
  have a : 0 ≤ Real.sqrt (1/2) := Real.sqrt_nonneg _
  have b : Real.sqrt (1/2)^2 = 1/2 := Real.sq_sqrt (by norm_num)
  refine ⟨⟨top,tangential _ (orthogonal (by decide)),sharp.le⟩,
    by norm_num,?_,by norm_num,?_,?_,?_⟩
  · rw [sharp]
    norm_num
  all_goals nlinarith

theorem large : Large p q 0 0 := test ⟨0,active 0⟩ off top (by norm_num)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchHarmonicZonal
