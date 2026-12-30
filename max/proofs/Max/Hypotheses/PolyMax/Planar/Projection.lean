import Max.Hypotheses.PolyMax.JetDirection
import Max.Hypotheses.PolyMax.Planar.Moments
import Max.Hypotheses.PolyMax.Planar.Support
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Normed.Module.Normalize

/-! # Null projections on a plane or sphere through zero

Choose the last coordinate along the normal to the original site plane.
The inverted displacements satisfy Z = h ‖w‖², with h zero precisely for
an observation point on the plane.
-/

namespace Max.Hypotheses.PolyMax.Planar

open Complex NormedSpace
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

private abbrev Frame := OrthonormalBasis (Fin 3) ℝ Space

private theorem frame {v : Space} (hv : ‖v‖ = 1) : ∃ e : Frame, e 2 = v := by
  let s : Set (Fin 3) := {2}
  have h : Orthonormal ℝ (s.restrict (fun _ => v)) := by
    refine ⟨fun _ => hv, fun i j hij => ?_⟩
    exact (hij (Subsingleton.elim _ _)).elim
  obtain ⟨e, he⟩ := h.exists_orthonormalBasis_extension_of_card_eq (by simp [Space])
  exact ⟨e, he 2 rfl⟩

private def axis (e : Frame) (t : ℝ) : NullDirection where
  u := (1 - t ^ 2) • e 0 + (2*t) • e 2
  v := (1 + t ^ 2) • e 1
  orthogonal := by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_right,
      e.orthonormal.inner_eq_zero (by decide : (0 : Fin 3) ≠ 1),
      e.orthonormal.inner_eq_zero (by decide : (2 : Fin 3) ≠ 1)]
    ring
  equal_norm := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right,
      e.orthonormal.inner_eq_zero (by decide : (0 : Fin 3) ≠ 2)]
    simp only [norm_smul, e.norm_eq_one, mul_one, Real.norm_eq_abs, sq_abs]
    ring

variable {ι : Type*} {w : ι → Space} {h : ℝ}

private def coords (e : Frame) (surf : ∀ i, ⟪e 2, w i⟫ = h * ‖w i‖ ^ 2) :
    Coordinates ι where
  a i := (⟪e 0, w i⟫ : ℂ) + I * ⟪e 1, w i⟫
  b i := -(⟪e 0, w i⟫ : ℂ) + I * ⟪e 1, w i⟫
  z i := ⟪e 2, w i⟫
  surface := by
    by_cases he : h = 0
    · exact Or.inl (by simp [surf, he])
    right
    refine ⟨(h : ℂ)⁻¹, fun i => ?_⟩
    have hid : ⟪e 0, w i⟫ ^ 2 + ⟪e 1, w i⟫ ^ 2 + ⟪e 2, w i⟫ ^ 2 = h⁻¹ * ⟪e 2, w i⟫ := by
      rw [← Fin.sum_univ_three (fun j => ⟪e j, w i⟫ ^ 2), e.sum_sq_inner_right,
        surf, inv_mul_cancel_left₀ he]
    have eq := congrArg Complex.ofReal hid
    push_cast at eq
    linear_combination eq - (⟪e 1, w i⟫ : ℂ)^2 * Complex.I_sq

private theorem affine (e : Frame) (surf : ∀ i, ⟪e 2, w i⟫ = h * ‖w i‖ ^ 2)
    (u : Space) (b : ℝ) :
    ∃ A B Z C : ℂ, ∀ i, (⟪u, w i⟫ - b : ℝ) =
      A * (coords e surf).a i + B * (coords e surf).b i + Z * (coords e surf).z i + C := by
  let U (j) : ℂ := ⟪u, e j⟫
  refine ⟨(U 0 - I * U 1)/2, -(U 0 + I * U 1)/2, U 2, -b, fun i => ?_⟩
  rw [← e.sum_inner_mul_inner u (w i), Fin.sum_univ_three]
  simp only [U, coords, ofReal_sub, ofReal_add, ofReal_mul]
  linear_combination (⟪u, e 1⟫ : ℂ) * (⟪e 1, w i⟫ : ℂ) * Complex.I_sq

theorem cancels_of_null [Fintype ι] {v : Space} (hv : ‖v‖ = 1)
    (surf : ∀ i, ⟪v, w i⟫ = h * ‖w i‖ ^ 2)
    {c : ι → ℂ} {d : ℕ} (mom : ∀ z : NullDirection, ∀ k ≤ d, ∑ i, c i * z.coord (w i) ^ k = 0) :
    Cancels w c d := by
  obtain ⟨e, rfl⟩ := frame hv
  let P := coords e surf
  have eq (i : ι) (t : ℝ) : P.L i t = (axis e t).coord (w i) := by
    simp only [P, Coordinates.L, coords, NullDirection.coord_apply, axis, inner_add_left,
      real_inner_smul_left, ofReal_add, ofReal_mul, ofReal_sub, ofReal_one, ofReal_pow, ofReal_ofNat]
    ring
  have vanish : P.Vanish c d := by
    intro k hk t _
    simpa only [eq] using mom (axis e t) k hk
  clear mom
  induction d generalizing c with
  | zero => simpa [Cancels] using vanish 0 le_rfl 1 one_pos
  | succ d ih =>
    rw [Cancels]
    refine ⟨by simpa using vanish 0 (Nat.zero_le _) 1 one_pos, ?_⟩
    intro u b
    obtain ⟨A, B, Z, C, hcut⟩ := affine e surf u b
    apply ih
    unfold cut
    simpa only [hcut, P] using vanish.affine A B Z C

end
end Max.Hypotheses.PolyMax.Planar
