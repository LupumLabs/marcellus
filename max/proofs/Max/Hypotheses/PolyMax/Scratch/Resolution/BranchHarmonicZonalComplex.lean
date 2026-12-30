import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchHarmonicZonal
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFlatDualComplex

/-! # A real physical chart missed by all the fourth-degree minors

The four-site zonal example has a common complex zero at (1,0,i),
so every maximal minor of the three-variable test vanishes. There is
no nonzero real common zero. The real two-variable chart applies at
the exact boundary of its coefficient inequality.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchHarmonicZonalComplex

open Electrostatics BranchBinarySlice BranchFlatNormal BranchFlatKernel
open BranchFlatDualMatrix BranchFlatDualPhysical BranchFlatDualMinor
open BranchHarmonicCubic BranchHarmonicPeak BranchHarmonicZonal
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

theorem real {w : Space} (zero : leading p q 0 w = 0) : w = 0 := by
  have h := congrArg (fun z => ⟪basis 1,z⟫) zero
  simp only [response,quad,basis_inner,real_inner_smul_right,inner_sub_right,inner_zero_right,
    real_inner_self_eq_norm_sq,unit] at h
  have m : ‖w‖^2 = 3*w 1^2 := by linarith only [h]
  have vanished : cubic p q 0 w = 0 := by rw [cubic,diagonal off,zero,inner_zero_right]
  rw [formula,m] at vanished
  have y : w 1 = 0 := by
    by_contra ne
    apply pow_ne_zero 3 ne
    linarith only [vanished]
  rw [y] at m
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg w])

theorem equator (w : Space) (h : w 1 = 0) :
    leading p q 0 w = (-(3/4)*‖w‖^2) • basis 1 := by
  rw [response,quad,basis_inner,h]
  module

private theorem two : leading p q 0 (basis 0) = leading p q 0 (basis 2) := by
  rw [equator _ (by simp [basis]),
    equator (basis 2) (by simp [basis]),unit,unit]

private theorem cross : normalized p q 0 (basis 0) (basis 2) = 0 := by
  have plus : leading p q 0 (basis 0 + basis 2) =
      leading p q 0 (basis 0) + leading p q 0 (basis 2) := by
    rw [equator _ (by simp [basis]),
      equator (basis 0) (by simp [basis]),
      equator (basis 2) (by simp [basis]),
      norm_add_sq_real,orthogonal (by decide)]
    module
  rw [← diagonal off,← diagonal off,← diagonal off,map_add (normalized p q 0),
    add_apply,map_add,map_add,symmetric off q (basis 0) (basis 2)] at plus
  have twice : (2:ℝ) • normalized p q 0 (basis 0) (basis 2) = 0 := by
    rw [two_smul]
    exact add_left_cancel (a := normalized p q 0 (basis 0) (basis 0) +
      normalized p q 0 (basis 2) (basis 2)) (by rw [add_zero]; abel_nf at plus ⊢; exact plus)
  exact (smul_eq_zero.mp twice).resolve_left (by norm_num)

def z : Fin 3 → ℂ := ![1,0,Complex.I]

theorem complex : BranchFlatDualComplex.vanishes (tensor p q 0) z := by
  intro a
  have eq : tensor p q 0 a 0 0 = tensor p q 0 a 2 2 := by
    rw [← entry off,← entry off,diagonal off,diagonal off,two]
  have zero : tensor p q 0 a 0 2 = 0 := by rw [← entry off,cross]; rfl
  have zero' := ((harmonic off q).right a 2 0).trans zero
  simp [BranchFlatDualComplex.eval,z,Fin.sum_univ_three,eq,zero,zero',mul_assoc]

theorem minors (σ : Row → Column) : minor (tensor p q 0) σ = 0 :=
  BranchFlatDualComplex.zero ⟨0,by norm_num [z]⟩ complex σ

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchHarmonicZonalComplex
