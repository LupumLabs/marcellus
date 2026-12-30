import Max.Hypotheses.PolyMax.Challenge.Folds.Motion
import Max.Hypotheses.PolyMax.Challenge.Folds.System
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Linear functionals on the augmented system -/

namespace Max.Hypotheses.PolyMax.Challenge.Folds

open Electrostatics Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {E V W : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem onto [FiniteDimensional ℝ W] {L : V →L[ℝ] W}
    (kill : ∀ φ : W →L[ℝ] ℝ, (∀ v, φ (L v) = 0) → ∀ w, φ w = 0) :
    Function.Surjective L := by
  by_contra hn
  have h : LinearMap.range L.toLinearMap < ⊤ := lt_top_iff_ne_top.mpr
    (fun e => hn (LinearMap.range_eq_top.mp e))
  obtain ⟨f,hf,le⟩ := Submodule.exists_le_ker_of_lt_top _ h
  exact hf (LinearMap.ext (kill f.toContinuousLinearMap
    (fun v => LinearMap.mem_ker.mp (le ⟨v,rfl⟩))))

theorem pullback {F : V → W} {z : V} (d : DifferentiableAt ℝ F z)
    {φ : W →L[ℝ] ℝ} (kill : ∀ v, φ (fderiv ℝ F z v) = 0)
    {g : E → V} {a : E} (h : DifferentiableAt ℝ g a) (eq : g a = z) :
    Flat (fun u => φ (F (g u))) a := by
  subst z
  apply flat_of_deriv
  have zero : φ.comp (fderiv ℝ F (g a)) = 0 := ContinuousLinearMap.ext kill
  have comp := φ.hasFDerivAt.comp (g a) d.hasFDerivAt
  rw [zero] at comp
  exact comp.comp a h.hasFDerivAt

theorem coordinates (φ : State →L[ℝ] ℝ) :
    ∃ (c : ℝ) (a b : Space), ∀ (t : ℝ) (x v : Space),
      φ (t,x,v) = c*t + ⟪x,a⟫ + ⟪v,b⟫ := by
  let L : Space →L[ℝ] ℝ := φ.comp ((ContinuousLinearMap.inr ℝ ℝ (Space × Space)).comp
    (ContinuousLinearMap.inl ℝ Space Space))
  let M : Space →L[ℝ] ℝ := φ.comp ((ContinuousLinearMap.inr ℝ ℝ (Space × Space)).comp
    (ContinuousLinearMap.inr ℝ Space Space))
  refine ⟨φ (1,0,0),(InnerProductSpace.toDual ℝ Space).symm L,
    (InnerProductSpace.toDual ℝ Space).symm M,fun t x v => ?_⟩
  have ex : ⟪x,(InnerProductSpace.toDual ℝ Space).symm L⟫ = φ (0,x,0) := by
    rw [real_inner_comm]
    exact InnerProductSpace.toDual_symm_apply
  have ev : ⟪v,(InnerProductSpace.toDual ℝ Space).symm M⟫ = φ (0,0,v) := by
    rw [real_inner_comm]
    exact InnerProductSpace.toDual_symm_apply
  rw [ex,ev,show (t,x,v) = t • ((1,0,0) : State) + (0,x,0) + (0,0,v) by
    simp [Prod.smul_mk,Prod.mk_add_mk],map_add,map_add,map_smul,smul_eq_mul,mul_comm t]

/-- Functionals vanishing on every derivative with time frozen are
proportional if the full space-time derivative is onto. -/
theorem proportional {L : State →L[ℝ] State} (hl : Function.Surjective L)
    {φ ψ : State →L[ℝ] ℝ} (ne : ∃ z, ψ z ≠ 0)
    (hφ : ∀ v : Space × Space, φ (L (0,v)) = 0)
    (hψ : ∀ v : Space × Space, ψ (L (0,v)) = 0) :
    ∃ c : ℝ, ∀ z, φ z = c * ψ z := by
  let e : State := (1,0)
  have eq (f : State →L[ℝ] ℝ) (h : ∀ v : Space × Space, f (L (0,v)) = 0)
      (z : State) : f (L z) = z.1 * f (L e) := by
    have dec : z = z.1 • e + (0,z.2) := by simp [e,Prod.smul_mk,Prod.mk_add_mk]
    conv_lhs => rw [dec,map_add,map_smul,map_add,map_smul,smul_eq_mul,h,add_zero]
  obtain ⟨z,hz⟩ := ne
  obtain ⟨w,rfl⟩ := hl z
  have he : ψ (L e) ≠ 0 := fun h => hz (by rw [eq ψ hψ,h,mul_zero])
  refine ⟨φ (L e) / ψ (L e),fun z => ?_⟩
  obtain ⟨u,rfl⟩ := hl z
  rw [eq φ hφ u,eq ψ hψ u]
  field_simp

end
end Max.Hypotheses.PolyMax.Challenge.Folds
