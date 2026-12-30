import Max.Hypotheses.PolyMax.Bidegree.Arrangement.Geometry
import Max.Hypotheses.PolyMax.Bidegree.Smooth
import Mathlib.Analysis.Calculus.FDeriv.Add

/-! # Solving all balanced choices of affine factors -/

namespace Max.Hypotheses.PolyMax.Bidegree.Arrangement

open Finset

set_option autoImplicit false
noncomputable section

variable {α β ι : Type} [Fintype α] [Fintype β] {D : ι → Degree} {t : Label D → ℝ}

omit [Fintype α] [Fintype β] in
private theorem slope {γ : Type} [Fintype γ] (L : γ → Point α β →L[ℝ] ℝ) (u : ℝ) :
    ∃ A : Point α β →L[ℝ] ℝ, ∀ z,
      affine (fun i z => L i z) u z = A z + affine (fun i z => L i z) u 0 := by
  refine ⟨∑ j : Fin (Fintype.card γ), (u ^ j.val) • L ((Fintype.equivFin γ).symm j),?_⟩
  intro z
  simp [affine,Finset.sum_apply]

private theorem factor_slope (t : Label D → ℝ) (i : ι) (a : Slot D i) :
    ∃ A : Point α β →L[ℝ] ℝ, ∀ z, face t i a z = A z + face t i a (0 : Point α β) := by
  unfold face
  split
  · exact slope (fun j : α => (ContinuousLinearMap.proj j).comp
      (ContinuousLinearMap.fst ℝ (α → ℝ) (β → ℝ))) _
  · exact slope (fun j : β => (ContinuousLinearMap.proj j).comp
      (ContinuousLinearMap.snd ℝ (α → ℝ) (β → ℝ))) _

variable [Fintype ι] {w : Choice D}

theorem rank (size : Fintype.card ι = Fintype.card α + Fintype.card β) :
    Module.finrank ℝ (Point α β) = Module.finrank ℝ (ι → ℝ) := by
  rw [Module.finrank_prod,Module.finrank_pi,Module.finrank_pi,Module.finrank_pi,size]

/-- The unique common zero of the selected factors also has independent
differentials. This includes the empty system in dimension zero. -/
theorem solve (inj : Function.Injective t)
    (size : Fintype.card ι = Fintype.card α + Fintype.card β)
    (valid : Fintype.card α = (first w).card) :
    ∃ z : Point α β, (∀ i, face t i (w i) z = 0) ∧
      ∀ u, (∀ i, fderiv ℝ (face t i (w i)) z u = 0) → u = 0 := by
  choose A eq using fun i => factor_slope (α := α) (β := β) t i (w i)
  let B := ContinuousLinearMap.pi A
  have injective : Function.Injective B := by
    intro x y e
    apply determine inj size valid
    intro i
    rw [eq i x,eq i y,show A i x = A i y from congrFun e i]
  have surjective : Function.Surjective B :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (rank size)).mp injective
  obtain ⟨z,hz⟩ := surjective (fun i => -face t i (w i) (0 : Point α β))
  refine ⟨z,fun i => ?_,fun u hu => ?_⟩
  · rw [eq i z,show A i z = -face t i (w i) (0 : Point α β) from congrFun hz i,neg_add_cancel]
  apply injective
  rw [map_zero]
  funext i
  have deriv : HasFDerivAt (face t i (w i)) (A i) z := by
    have e : face t i (w i) = fun x => A i x + face t i (w i) (0 : Point α β) := funext (eq i)
    rw [e]
    exact (A i).hasFDerivAt.add_const _
  exact (congrArg (fun F : Point α β →L[ℝ] ℝ => F u) deriv.fderiv.symm).trans (hu i)

end
end Max.Hypotheses.PolyMax.Bidegree.Arrangement
