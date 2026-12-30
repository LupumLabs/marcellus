import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleRigidity

/-! # Four rational sites with a curved equilibrium arc

At ε=0 the array is the inversion of an equatorial balanced ring,
followed by a translation and a dilation. The calculations below use
the rational coordinates directly. The one-parameter charge change
preserves the central equilibrium and moves its axial eigenvalue by 6ε.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleData

open Electrostatics SplitScale BranchCircleFrame
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

def u : Space := EuclideanSpace.single 0 1
def e : Space := EuclideanSpace.single 2 1

def p (i : Fin 4) : Space := WithLp.toLp 2 (
  (![![1,0,0],![1/7,0,0],![4/25,3/25,0],![4/25,-3/25,0]] : Fin 4 → Fin 3 → ℝ) i)

def q (ε : ℝ) : Fin 4 → ℝ := ![1-ε,1/7+ε/49,-1/5,-1/5]
def r : Fin 4 → ℝ := ![1,1/7,1/5,1/5]
def w (ε : ℝ) : Fin 4 → ℝ := ![1-ε,49+7*ε,-25,-25]
def diag (ε : ℝ) : Fin 3 → ℝ := ![-54-12*ε,54+6*ε,6*ε]

variable {ε : ℝ}

theorem distinct : Function.Injective p := by
  intro i j h
  have a := congrArg (fun x : Space => x 0 + 2*x 1) h
  fin_cases i <;> fin_cases j <;> first | rfl | norm_num [p] at a

theorem active (lo : 0 ≤ ε) (hi : ε ≤ 1/4) (i : Fin 4) : q ε i ≠ 0 := by
  fin_cases i <;> norm_num [q] <;> linarith

theorem total (ε : ℝ) : ∑ i, q ε i = 26/35-48*ε/49 := by
  simp [q,Fin.sum_univ_four]
  ring

theorem distance (i) : dist 0 (p i) = r i := by
  rw [dist_zero_left]
  apply (sq_eq_sq₀ (norm_nonneg _) (by fin_cases i <;> norm_num [r])).mp
  rw [EuclideanSpace.norm_sq_eq]
  fin_cases i <;> norm_num [Fin.sum_univ_three,p,r] <;> rfl

theorem clearance : gap p 0 = 1/7 := by
  apply le_antisymm
  · exact (nearest p 0 1).trans_eq (distance _)
  apply Finset.le_inf'
  intro i _
  rw [distance]
  fin_cases i <;> norm_num [r]

theorem frame : Frame p 0 e u := by
  refine ⟨by simp [e],by simp [u],by simp [e,u,EuclideanSpace.inner_single_left],?_,?_⟩
  · intro i
    fin_cases i <;> norm_num [p,e,EuclideanSpace.inner_single_left] <;> rfl
  intro i
  rw [distance]
  fin_cases i <;> norm_num [p,u,r,EuclideanSpace.inner_single_left]

theorem weights (ε : ℝ) (i) : weight p (q ε) 0 i = w ε i := by
  rw [weight,distance]
  fin_cases i <;> norm_num [q,r,w]
  ring

theorem value (ε : ℝ) : BranchCircleField.value p (q ε) 0 = 6*ε := by
  simp [BranchCircleField.value,weights,w,Fin.sum_univ_four]
  ring

theorem root (ε : ℝ) : Equilibrium p (q ε) 0 := by
  refine ⟨off frame,?_⟩
  ext i
  rw [field]
  simp only [weights,Fin.sum_univ_four]
  fin_cases i <;> simp [w,p] <;> ring

theorem unsigned (lo : 0 ≤ ε) (hi : ε ≤ 1/4) :
    Conditioned.slope p (q ε) 0 = 100+6*ε := by
  simp only [Conditioned.slope,distance,Fin.sum_univ_four]
  simp [q,r,abs_of_nonneg (by linarith : 0 ≤ 1-ε)]
  rw [abs_of_nonneg (show 0 ≤ 7⁻¹+ε/49 by positivity)]
  norm_num
  ring

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleData
