import Max.Hypotheses.Electrostatics.QuartetGeometry
import Max.Hypotheses.Electrostatics.SpherePadding

/-! # Frozen ratios with nonunit scale

On the unit sphere, every site at radius 1/2 pairs with its inverse
at radius 2. The geometry alone does not constrain the charges.
-/

namespace Max.Hypotheses.Electrostatics.Quartet

set_option autoImplicit false
open Module

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private theorem sphere_escape (dim : finrank ℝ V = 3) :
    ¬∃ T, {x : V | ‖x‖ = 1} ⊆ T ∧ (IsLine T ∨ IsCircle T) := by
  classical
  rintro ⟨T, sub, shape⟩
  have plane : ∃ o e f : V, ∀ x ∈ T, ∃ a b : ℝ, x = o + (a • e + b • f) := by
    rcases shape with ⟨o, e, _, rfl⟩ | ⟨o, e, f, _, _, _, _, _, rfl⟩
    · refine ⟨o, e, 0, ?_⟩
      rintro _ ⟨a, rfl⟩
      exact ⟨a, 0, by simp⟩
    refine ⟨o, e, f, ?_⟩
    rintro x ⟨a, b, _, h⟩
    exact ⟨a, b, h⟩
  obtain ⟨o, e, f, rep⟩ := plane
  let B : Fin 2 → V := ![e, f]
  let W := Submodule.span ℝ (Set.range B)
  have mem (x : V) (hx : ‖x‖ = 1) : x - o ∈ W := by
    obtain ⟨a, b, h⟩ := rep x (sub hx)
    rw [h, add_sub_cancel_left]
    exact W.add_mem (W.smul_mem a (Submodule.subset_span ⟨0, rfl⟩))
      (W.smul_mem b (Submodule.subset_span ⟨1, rfl⟩))
  have top : W = ⊤ := by
    refine top_unique fun v _ => ?_
    by_cases hv : v = 0
    · rw [hv]
      exact W.zero_mem
    let u := ‖v‖⁻¹ • v
    have hu : ‖u‖ = 1 := by simp [u, norm_smul, hv]
    have h := W.sub_mem (mem u hu) (mem (-u) (by rwa [norm_neg]))
    rw [sub_sub_sub_cancel_right, sub_neg_eq_add, ← two_smul ℝ u] at h
    have hu' : u ∈ W := by simpa using W.smul_mem (2 : ℝ)⁻¹ h
    simpa [u, hv] using W.smul_mem ‖v‖ hu'
  have bound : finrank ℝ W ≤ Fintype.card (Fin 2) := finrank_range_le_card B
  rw [top, finrank_top, dim, Fintype.card_fin] at bound
  omega

/-- At squared ratio four, the common symmetry can only be inversion. -/
theorem inverted_pair [FiniteDimensional ℝ V] (e : OrthonormalBasis (Fin 3) ℝ V) :
    let a := (1 / 2 : ℝ) • e 0
    let b := (2 : ℝ) • e 0
    let S := {x : V | ‖x‖ = 1}
    FixedRatio S a b 4 ∧ ∃ z : V, ∃ R : ℝ, 0 < R ∧ (∀ x ∈ S, dist x z = R) ∧
      ∀ c d v, FixedRatio S c d v →
        R ^ 2 = v * dist c z ^ 2 ∧ d = EuclideanGeometry.inversion z R c := by
  intro a b S
  have dim : finrank ℝ V = 3 := by rw [finrank_eq_card_basis e.toBasis, Fintype.card_fin]
  have ratio : FixedRatio S a b 4 := by
    refine ⟨fun h => ?_, by norm_num, ?_⟩
    · have eq := congrArg norm h
      norm_num [a, b, norm_smul, e.orthonormal.1] at eq
    intro x hx
    change ‖x‖ = 1 at hx
    norm_num [a, b, dist_eq_norm, norm_sub_sq_real, real_inner_smul_right, norm_smul,
      e.orthonormal.1, hx]
    ring
  refine ⟨ratio, (ratio.common_symmetry dim (SpherePolynomial.Grid.infinite_sphere e)
    (sphere_escape dim)).resolve_left ?_⟩
  rintro ⟨_, _, _, _, _, reflect⟩
  have := (reflect a b 4 ratio).1
  norm_num at this

end Max.Hypotheses.Electrostatics.Quartet
