import Max.Hypotheses.PolyMax.Bidegree.Divided.Jacobian
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Instances.Matrix

/-! # Continuation in the two-block coordinates

The Jacobian uses sum coordinates for columns, though the unknown
lives in a product of two spaces. This lets the implicit function and
the determinant test use the same derivative without choosing bases.
-/

namespace Max.Hypotheses.PolyMax.Bidegree

open Filter Topology

set_option autoImplicit false
noncomputable section

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- The reverse direction of the Jacobian test, in the given coordinate order. -/
theorem simple_of_det_jacobian_ne_zero {F : Point α β → α ⊕ β → ℝ} {z : Point α β}
    (nz : (jacobian F z).det ≠ 0) : Function.Bijective (fderiv ℝ F z) := by
  have unit : IsUnit (jacobian F z) := by rwa [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  constructor
  · intro u v h
    rw [← jacobian_mulVec, ← jacobian_mulVec] at h
    have eq := Matrix.mulVec_injective_iff_isUnit.mpr unit h
    exact Prod.ext (funext fun i => congrFun eq (.inl i)) (funext fun i => congrFun eq (.inr i))
  intro v
  obtain ⟨w,hw⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr unit v
  rw [jacobian_mulVec_eq] at hw
  exact ⟨_,hw⟩

namespace Stability

variable {L : ℝ → Point α β → α ⊕ β → ℝ} {p : ℝ} {x : Point α β}

private theorem det_continuous : Continuous
    (fun D : Point α β →L[ℝ] (α ⊕ β → ℝ) =>
      (Matrix.of fun i j => D (direction j) i).det) := by
  apply Continuous.matrix_det
  exact continuous_matrix fun i j => (continuous_apply i).comp
    (continuous_id.clm_apply (continuous_const (y := direction j)))

/-- A simple root moves along a locally unique continuous branch,
with continuous Jacobian determinant and nonvanishing derivative determinant. -/
theorem branch (hf : ContDiffAt ℝ 1 (Function.uncurry L) (p,x))
    (root : L p x = 0) (simple : Function.Bijective (fderiv ℝ (L p) x)) :
    ∃ g : ℝ → Point α β, g p = x ∧ ContinuousAt g p ∧
      ContinuousAt (fun r => (jacobian (L r) (g r)).det) p ∧
      (∀ᶠ r in 𝓝 p, L r (g r) = 0 ∧ Function.Bijective (fderiv ℝ (L r) (g r))) ∧
      ∀ᶠ z : ℝ × Point α β in 𝓝 (p,x), L z.1 z.2 = 0 → g z.1 = z.2 := by
  have hd : fderiv ℝ (Function.uncurry L) (p,x) ∘L
      ContinuousLinearMap.inr ℝ ℝ (Point α β) = fderiv ℝ (L p) x := by
    have hi := (hasFDerivAt_const (𝕜 := ℝ) p x).prodMk (hasFDerivAt_id x)
    exact ((hf.differentiableAt one_ne_zero).hasFDerivAt.comp x hi).fderiv.symm
  have inv : (fderiv ℝ (Function.uncurry L) (p,x) ∘L
      ContinuousLinearMap.inr ℝ ℝ (Point α β)).IsInvertible := by
    rw [hd]
    exact ⟨(LinearEquiv.ofBijective (fderiv ℝ (L p) x).toLinearMap simple).toContinuousLinearEquiv,rfl⟩
  let g := hf.implicitFunction one_ne_zero inv
  have hg : g p = x := hf.implicitFunction_apply_self one_ne_zero inv
  have hc : ContDiffAt ℝ 1 g p := hf.contDiffAt_implicitFunction one_ne_zero inv
  have hj : ContinuousAt (fun r => fderiv ℝ (L r) (g r)) p := by
    have h : ContDiffAt ℝ 1 (Function.uncurry L) (p,g p) := hg.symm ▸ hf
    exact (h.fderiv (hc.of_le (m := 0) (by simp)) (by simp)).continuousAt
  have cont : ContinuousAt (fun r => (jacobian (L r) (g r)).det) p :=
    det_continuous.continuousAt.comp hj
  refine ⟨g,hg,hc.continuousAt,cont,?_,?_⟩
  · have nz : (jacobian (L p) (g p)).det ≠ 0 := by
      rw [hg]
      exact det_jacobian_ne_zero simple
    filter_upwards [hf.eventually_apply_implicitFunction one_ne_zero inv,
      cont.eventually_ne nz] with r hr ne
    exact ⟨hr.trans root,simple_of_det_jacobian_ne_zero ne⟩
  filter_upwards [hf.eventually_apply_eq_iff_implicitFunction one_ne_zero inv] with z hz he
  exact hz.mp (he.trans root.symm)

end Stability
end
end Max.Hypotheses.PolyMax.Bidegree
