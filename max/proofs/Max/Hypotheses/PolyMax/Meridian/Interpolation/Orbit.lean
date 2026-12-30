import Max.Hypotheses.PolyMax.Meridian.Interpolation.Target
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! # Spatial orders on a circle of revolution

A reflection fixes the axis pointwise and takes any point to its
upper meridian representative. It preserves the norms of all spatial
derivatives of the field.
-/

namespace Max.Hypotheses.PolyMax.Meridian.Interpolation

open Electrostatics Orders
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ}

/-- Axial coordinate and unsigned distance to the axis. -/
def representative (y : Space) : ℂ := Complex.mk (y 0) (Real.sqrt (y 1 ^ 2 + y 2 ^ 2))

theorem representative_upper (y : Space) : 0 ≤ (representative y).im :=
  Real.sqrt_nonneg _

@[simp] theorem representative_embed (z : ℂ) :
    representative (embed z) = Complex.mk z.re |z.im| := by
  change Complex.mk z.re (Real.sqrt (z.im ^ 2 + (0 : ℝ) ^ 2)) = _
  simp [Real.sqrt_sq_eq_abs]

/-- This is a singleton for a target on the axis. -/
def Target.orbit (T : Target) : Set Space := {y | representative y = T.z}

theorem Target.mem_orbit_iff (T : Target) (y : Space) :
    y ∈ T.orbit ↔ y 0 = T.z.re ∧ y 1 ^ 2 + y 2 ^ 2 = T.z.im ^ 2 := by
  constructor
  · intro h
    change representative y = T.z at h
    rw [← h]
    exact ⟨rfl,(Real.sq_sqrt (by positivity : 0 ≤ y 1 ^ 2 + y 2 ^ 2)).symm⟩
  · rintro ⟨re,im⟩
    apply Complex.ext re
    change Real.sqrt (y 1 ^ 2 + y 2 ^ 2) = _
    rw [im,Real.sqrt_sq T.upper]

theorem Target.location_mem (T : Target) (j : Fin T.copies) :
    embed (T.location j) ∈ T.orbit := by
  change representative _ = _
  rw [representative_embed,T.location_re,T.location_height]

theorem Target.embed_mem (T : Target) : embed T.z ∈ T.orbit :=
  T.location_mem ⟨0,T.copies_pos⟩

private theorem reflect (y : Space) :
    ∃ R : Space ≃ₗᵢ[ℝ] Space, (∀ t, R (axis t) = axis t) ∧ R y = embed (representative y) := by
  have norms : ‖y‖ = ‖embed (representative y)‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, embed.norm_map,
      Complex.sq_norm, Complex.normSq_apply]
    simp [representative,Fin.sum_univ_three,← sq,Real.sq_sqrt (by positivity :
      0 ≤ y 1 ^ 2 + y 2 ^ 2),add_assoc]
  refine ⟨_,?_,Submodule.reflection_sub norms⟩
  intro t
  apply Submodule.reflection_mem_subspace_eq_self
  rw [Submodule.mem_orthogonal_singleton_iff_inner_left, PiLp.inner_apply]
  simp [axis, Fin.sum_univ_three]
  exact Or.inl (sub_self (y 0))

private theorem commute (a q : Fin n → ℝ) (R : Space ≃ₗᵢ[ℝ] Space)
    (fix : ∀ t, R (axis t) = axis t) :
    R ∘ field (axis ∘ a) q = field (axis ∘ a) q ∘ R := by
  have d (y : Space) (t : ℝ) : dist (R y) (axis t) = dist y (axis t) := by
    simpa only [fix] using R.isometry.dist_eq (x := y) (y := axis t)
  funext y
  simp only [Function.comp_apply,field,weight,map_sum,map_smul,map_sub,fix,d]

theorem equilibrium_representative (a q : Fin n → ℝ) (y : Space) :
    Equilibrium (axis ∘ a) q y ↔ Equilibrium (axis ∘ a) q (embed (representative y)) := by
  obtain ⟨R,fix,eq⟩ := reflect y
  have field_eq : R (field (axis ∘ a) q y) = field (axis ∘ a) q (R y) :=
    congrFun (commute a q R fix) y
  have away (j : Fin n) : R y ≠ axis (a j) ↔ y ≠ axis (a j) := by
    rw [← fix (a j), R.injective.ne_iff, fix]
  rw [← eq]
  simp only [Equilibrium,Function.comp_apply,away,← field_eq,map_eq_zero_iff _ R.injective]

theorem jet_representative (a q : Fin n → ℝ) (y : Space) (k : ℕ) :
    iteratedFDeriv ℝ k (field (axis ∘ a) q) y = 0 ↔
      iteratedFDeriv ℝ k (field (axis ∘ a) q) (embed (representative y)) = 0 := by
  obtain ⟨R,fix,eq⟩ := reflect y
  rw [← norm_eq_zero,← eq,
    ← R.norm_iteratedFDeriv_comp_left (field (axis ∘ a) q) y k,commute a q R fix,
    R.norm_iteratedFDeriv_comp_right,norm_eq_zero]

end
end Max.Hypotheses.PolyMax.Meridian.Interpolation
