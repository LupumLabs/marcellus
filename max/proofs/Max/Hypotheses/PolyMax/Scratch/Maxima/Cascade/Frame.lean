import Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.Types
import Max.Hypotheses.PolyMax.Splitting.Coulomb

/-! # Computing the derivative in a moving orthonormal frame

The normal of the site plane will be the third vector for a planar
observation. For a spatial observation it is convenient to exchange
the last two vectors. The trace and determinant tests are unchanged.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.Frame

open Electrostatics Challenge Filter Topology Offplane Module
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

structure Axes (u w v : Space) : Prop where
  first : ‖u‖ = 1
  second : ‖w‖ = 1
  third : ‖v‖ = 1
  uw : ⟪u,w⟫ = 0
  vu : ⟪v,u⟫ = 0
  vw : ⟪v,w⟫ = 0

variable {u w v : Space} {L : Space →L[ℝ] Space} {A B C D F : ℝ}

namespace Axes

theorem swap (h : Axes u w v) : Axes u v w :=
  ⟨h.first,h.third,h.second,(real_inner_comm _ _).trans h.vu,
    (real_inner_comm _ _).trans h.uw,(real_inner_comm _ _).trans h.vw⟩

theorem flip (h : Axes u w v) : Axes u w (-v) :=
  ⟨h.first,h.second,by simp [h.third],h.uw,by simp [h.vu],by simp [h.vw]⟩

theorem block (h : Axes u w v)
    (hu : L u = A • u + B • w) (hw : L w = C • u + D • w) (hv : L v = F • v) :
    L.det = (A * D - B * C) * F ∧ LinearMap.trace ℝ Space L.toLinearMap = A + D + F := by
  have hon : Orthonormal ℝ ![u,w,v] := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [h.first,h.second,h.third,h.uw,h.vu,h.vw,real_inner_comm u w,
        real_inner_comm v u,real_inner_comm v w]
  let bs := basisOfOrthonormalOfCardEqFinrank hon
    (by rw [Fintype.card_fin,finrank_euclideanSpace_fin])
  have eq : L.toLinearMap = Matrix.toLin bs bs !![A,C,0; B,D,0; 0,0,F] := by
    refine bs.ext fun j => ?_
    rw [Matrix.toLin_self,Fin.sum_univ_three]
    fin_cases j <;> simp [bs,hu,hw,hv]
  rw [ContinuousLinearMap.det,eq,LinearMap.det_toLin,Matrix.det_fin_three,
    Matrix.trace_toLin_eq]
  simp [Matrix.trace,Fin.sum_univ_three]
  ring

theorem diagonal (h : Axes u w v) (hu : L u = A • u) (hw : L w = D • w)
    (hv : L v = F • v) :
    L.det = A * D * F ∧ LinearMap.trace ℝ Space L.toLinearMap = A + D + F := by
  simpa using h.block (L := L) (B := 0) (C := 0) (A := A) (D := D)
    (by simpa using hu) (by simpa using hw) hv

theorem rotate (h : Axes u w v) {x y : ℝ} (sq : x^2 + y^2 = 1) :
    Axes (x • u + y • w) ((-y) • u + x • w) v := by
  have wu : ⟪w,u⟫ = 0 := (real_inner_comm _ _).trans h.uw
  refine ⟨?_,?_,h.third,?_,?_,?_⟩
  all_goals
    try rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one,← real_inner_self_eq_norm_sq]
  all_goals
    simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
      h.uw,wu,h.vu,h.vw,real_inner_self_eq_norm_sq,norm_smul,Real.norm_eq_abs,
      h.first,h.second,mul_one,sq_abs]
    nlinarith

end Axes

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.Frame
