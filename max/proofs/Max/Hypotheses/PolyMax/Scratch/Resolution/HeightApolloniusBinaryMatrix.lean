import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinaryGram
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-! # Explicit comparison in arbitrary coordinates

The hit matrix and the comparison matrix may use any one basis
of the input space. The transfer matrix formed by dividing the
adjugate expression by the Gram determinant is unchanged by an
invertible change of basis. Only its defining unscaled identity
and its lower bound are needed below.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinaryMatrix

open HeightApolloniusBinaryGram Matrix Module

set_option autoImplicit false
noncomputable section

variable {α ι E : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
  [AddCommGroup E] [Module ℝ E] {ε : ℝ}

def rows (B : Basis ι ℝ E) (f : E →ₗ[ℝ] α → ℝ) :=
  LinearMap.toMatrix B (Pi.basisFun ℝ α) f

theorem eval (B : Basis ι ℝ E) (f : E →ₗ[ℝ] α → ℝ) (x : E) :
    rows B f *ᵥ B.equivFun x = f x := by
  rw [rows,Basis.equivFun_apply,LinearMap.toMatrix_mulVec_repr]
  exact funext fun _ => Pi.basisFun_repr ..

theorem full (B : Basis ι ℝ E) {f : E →ₗ[ℝ] α → ℝ} (inj : ∀ x, f x = 0 → x = 0) :
    (G (rows B f)).det ≠ 0 := by
  apply live
  intro v
  obtain ⟨x,rfl⟩ := B.equivFun.surjective v
  rw [eval]
  intro zero
  rw [inj x zero,map_zero]

theorem compare (B : Basis ι ℝ E) (f g : E →ₗ[ℝ] α → ℝ) (x : E) (nz : f x ≠ 0)
    (ep : 0 ≤ ε) (fit : ∀ i, |f x i| ≤ ε * |g x i|) :
    ∃ i, |(G (rows B f)).det| ≤ ε * total (rows B f) (rows B g) i := by
  apply required (B.equivFun x) _ ep
  · rw [eval,eval]
    exact fit
  rw [eval]
  exact nz

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinaryMatrix
