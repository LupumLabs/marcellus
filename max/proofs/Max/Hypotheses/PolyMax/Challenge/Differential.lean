import Max.Hypotheses.PolyMax.Challenge.Statement
import Max.Hypotheses.PolyMax.JetMoments
import Max.Hypotheses.Electrostatics.CoulombDerivative

/-! # The physical field, the potential, and its Hessian -/

namespace Max.Hypotheses.PolyMax.Challenge

open Electrostatics Set
open scoped Gradient

set_option autoImplicit false
noncomputable section

open Filter Topology
open scoped RealInnerProductSpace

variable {n : ℕ} {a : Fin n → Space} {x : Space} {q : Fin n → ℝ}

theorem gradient_eq (away : ∀ j, x ≠ a j) (q : Fin n → ℝ) :
    ∇ (potential q a) x = -field a q x := by
  rw [gradient, fderiv_kelvin_potential away q, map_neg]
  exact congrArg Neg.neg ((InnerProductSpace.toDual ℝ Space).symm_apply_apply _)

theorem hessian_apply (away : ∀ j, x ≠ a j) (q : Fin n → ℝ) (v w : Space) :
    iteratedFDeriv ℝ 2 (potential q a) x ![v, w] =
      -⟪fderiv ℝ (field a q) x v, w⟫ := by
  let A : Space →L[ℝ] Space →L[ℝ] ℝ := -innerSL ℝ
  have h : fderiv ℝ (potential q a) =ᶠ[𝓝 x] A ∘ field a q :=
    (eventually_all.mpr fun j => eventually_ne_nhds (away j)).mono fun _ hy =>
      fderiv_kelvin_potential hy q
  rw [iteratedFDeriv_two_apply, h.fderiv_eq,
    (A.hasFDerivAt.comp x (hasStrictFDerivAt_field away).hasFDerivAt).fderiv,
    fderiv_field away]
  rfl

theorem hessian_iff (away : ∀ j, x ≠ a j) :
    HasNondegenerateHessianAt (potential q a) x ↔ Function.Bijective (fderiv ℝ (field a q) x) := by
  let L := (fderiv ℝ (field a q) x).toLinearMap
  constructor
  · intro h
    have inj : Function.Injective L := by
      apply LinearMap.ker_eq_bot.mp
      apply LinearMap.ker_eq_bot'.mpr
      intro v hv
      by_contra ne
      obtain ⟨w,hw⟩ := h v ne
      apply hw
      rw [hessian_apply away, show fderiv ℝ (field a q) x v = 0 from hv, inner_zero_left, neg_zero]
    exact ⟨inj, LinearMap.injective_iff_surjective.mp inj⟩
  · intro h v hv
    have nz : fderiv ℝ (field a q) x v ≠ 0 := (map_ne_zero_iff _ h.1).mpr hv
    exact ⟨_, by rw [hessian_apply away]; exact neg_ne_zero.mpr (inner_self_ne_zero.mpr nz)⟩

theorem mem_iff : x ∈ equilibria q a ↔ Equilibrium a q x := by
  have off : x ∉ range a ↔ ∀ i, x ≠ a i := by simp [eq_comm]
  change (x ∉ range a ∧ _) ↔ _
  rw [off]
  exact and_congr_right fun away => by rw [gradient_eq away, neg_eq_zero]

theorem mem_nondegenerate_iff : x ∈ nondegenerateEquilibria q a ↔ Nondegenerate a q x := by
  change (x ∈ equilibria q a ∧ _) ↔ _
  rw [mem_iff]
  exact and_congr_right fun h => hessian_iff h.1

end
end Max.Hypotheses.PolyMax.Challenge
