import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

/-! # A spanning support detects every affine functional -/

namespace Max.Hypotheses.Electrostatics

open AffineSubspace
open scoped Pointwise

set_option autoImplicit false

variable {ι V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {p : ι → V}

theorem zero_of_constant_inner (span : affineSpan ℝ (Set.range p) = ⊤)
    {v : V} {a : ℝ} (eq : ∀ i, inner ℝ v (p i) = a) : v = 0 ∧ a = 0 := by
  have h : vectorSpan ℝ (Set.range p) ≤ (ℝ ∙ v)ᗮ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    simp only [vsub_eq_sub, inner_sub_right, eq, sub_self]
  rw [← direction_affineSpan, span, direction_top] at h
  have hv := inner_self_eq_zero.mp (Submodule.mem_orthogonal_singleton_iff_inner_right.mp
    (h (Submodule.mem_top : v ∈ (⊤ : Submodule ℝ V))))
  obtain ⟨_, i, _⟩ := nonempty_of_affineSpan_eq_top ℝ V V span
  exact ⟨hv, by rw [← eq i, hv, inner_zero_left]⟩

end Max.Hypotheses.Electrostatics
