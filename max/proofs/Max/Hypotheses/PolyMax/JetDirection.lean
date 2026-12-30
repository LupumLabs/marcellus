import Max.Hypotheses.PolyMax.Basic
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Contraction of a real jet with a complex null direction

Pairing a real vector with the two axes gives a complex linear coordinate.
The operator ∂u + i ∂v kills this coordinate. Its iterates can be read
directly from the real Fréchet derivatives.
-/

namespace Max.Hypotheses.PolyMax

open Complex
open scoped ContDiff Pointwise

set_option autoImplicit false
noncomputable section

/-- The real and imaginary parts of a complex vector with bilinear square zero. -/
structure NullDirection where
  u : Space
  v : Space
  orthogonal : inner ℝ u v = 0
  equal_norm : ‖u‖ = ‖v‖

namespace NullDirection

variable (z : NullDirection)

def coord : Space →L[ℝ] ℂ :=
  ofRealCLM.comp (innerSL ℝ z.u) + I • ofRealCLM.comp (innerSL ℝ z.v)

theorem coord_apply (y : Space) :
    z.coord y = (inner ℝ z.u y : ℂ) + I * inner ℝ z.v y := rfl

theorem null : z.coord z.u + I * z.coord z.v = 0 := by
  rw [coord_apply, coord_apply, z.orthogonal, real_inner_comm z.u z.v, z.orthogonal,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, z.equal_norm]
  simp [← mul_assoc]

/-- Choose the first axis to separate the points, then complete the pair. -/
theorem exists_injOn {s : Set Space} (hs : s.Finite) : ∃ z : NullDirection, s.InjOn z.coord := by
  let d := {x | x ∈ s - s ∧ x ≠ (0 : Space)}
  have hd : d.Finite := (hs.sub hs).subset fun _ h => h.1
  letI := hd.to_subtype
  obtain ⟨u, hu⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists
    (fun y : d => (innerSL ℝ y.val).toLinearMap)
    (fun y => ⟨y.val, inner_self_ne_zero.mpr y.property.2⟩)
  have pair : ∃ v : Space, inner ℝ u v = 0 ∧ ‖u‖ = ‖v‖ := by
    by_cases h : u = 0
    · exact ⟨0, by simp [h]⟩
    letI : Fact (Module.finrank ℝ Space = 2 + 1) := ⟨by simp [Space]⟩
    let b := OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 2 h
    have horth := Submodule.mem_orthogonal_singleton_iff_inner_right.mp (b 0).property
    refine ⟨‖u‖ • (b 0 : Space), ?_, ?_⟩
    · rw [real_inner_smul_right, horth, mul_zero]
    · rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _), Submodule.norm_coe,
        b.norm_eq_one, mul_one]
  obtain ⟨v, huv, he⟩ := pair
  refine ⟨⟨u, v, huv, he⟩, ?_⟩
  intro x hx y hy h
  have hr : inner ℝ u x = inner ℝ u y := by
    simpa [coord_apply] using congrArg Complex.re h
  by_contra hne
  apply hu ⟨x - y, Set.sub_mem_sub hx hy, sub_ne_zero.mpr hne⟩
  change inner ℝ (x - y) u = 0
  rw [real_inner_comm, inner_sub_right, hr, sub_self]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Apply a complex-valued functional to the output of a real multilinear map,
and contract each input with the complex direction. -/
def contract (A : E →L[ℝ] ℂ) : (k : ℕ) → (Space [×k]→L[ℝ] E) →L[ℝ] ℂ
  | 0 => A.comp (continuousMultilinearCurryFin0 ℝ Space E).toContinuousLinearEquiv.toContinuousLinearMap
  | k + 1 =>
    let curry := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k+1) => Space) E)
      |>.toContinuousLinearEquiv.toContinuousLinearMap
    let atAxis (w : Space) := (contract A k).comp ((ContinuousLinearMap.apply ℝ _ w).comp curry)
    atAxis z.u + I • atAxis z.v

theorem contract_zero (A : E →L[ℝ] ℂ) (g : Space → E) (x : Space) :
    z.contract A 0 (iteratedFDeriv ℝ 0 g x) = A (g x) := by
  simp [contract, iteratedFDeriv_zero_eq_comp]

theorem contract_succ (A : E →L[ℝ] ℂ) {g : Space → E} {x : Space}
    (hg : ContDiffAt ℝ ∞ g x) (k : ℕ) :
    z.contract A (k+1) (iteratedFDeriv ℝ (k+1) g x) =
      fderiv ℝ (z.contract A k ∘ iteratedFDeriv ℝ k g) x z.u +
        I * fderiv ℝ (z.contract A k ∘ iteratedFDeriv ℝ k g) x z.v := by
  have hd := hg.differentiableAt_iteratedFDeriv (m := k) (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top k))
  rw [fderiv_comp x (z.contract A k).differentiableAt hd, (z.contract A k).fderiv,
    fderiv_iteratedFDeriv, contract]
  rfl

end NullDirection

end
end Max.Hypotheses.PolyMax
