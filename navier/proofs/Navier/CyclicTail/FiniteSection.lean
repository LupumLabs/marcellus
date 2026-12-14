import Navier.CyclicTail.CubeProjection
import Navier.AccretiveSchurReturn

/-! Existence and norm control for finite sections of a coercive operator. -/

namespace Navier.CyclicTail.Lattice

open scoped InnerProductSpace
open ContinuousLinearMap

set_option autoImplicit false

noncomputable section

/-- Zero extension of a solution of the equations on the closed cube. -/
structure Galerkin (N : ℕ) (f z : Lattice) : Prop where
  supported : exterior N z = 0
  residual : exterior N (operator z - f) = operator z - f

/-- Complete the finite section by the identity outside. -/
theorem galerkin_map_of_floor (A : Lattice →L[ℝ] Lattice) {γ : ℝ} (hg : 0 < γ)
    (h1 : γ ≤ 1) (hA : ∀ x, γ * ‖x‖ ^ 2 ≤ ⟪A x, x⟫_ℝ) (N : ℕ) :
    ∃ W : Lattice →L[ℝ] Lattice, ∀ f, exterior N (W f) = 0 ∧
      exterior N (A (W f) - f) = A (W f) - f := by
  let Q := inside N
  let T := Q.comp (A.comp Q) + exterior N
  have acc (x : Lattice) : γ * ‖x‖ ^ 2 ≤ ⟪T x, x⟫_ℝ := by
    have p : ⟪exterior N x, x⟫_ℝ = ‖exterior N x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← exterior_inner, exterior_idem]
    have mass : ‖Q x‖ ^ 2 = ‖x‖ ^ 2 - ‖exterior N x‖ ^ 2 := by
      change ‖x - exterior N x‖ ^ 2 = _
      rw [norm_sub_sq_real, real_inner_comm, p]
      ring
    have h := hA (Q x)
    rw [mass] at h
    change _ ≤ ⟪A (Q x) - exterior N (A (Q x)) + exterior N x, x⟫_ℝ
    rw [inner_add_left, p, inner_sub_left, exterior_inner, ← inner_sub_right]
    change _ ≤ ⟪A (Q x), Q x⟫_ℝ + _
    linarith only [h, mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖exterior N x‖)]
  obtain ⟨H, hH, _⟩ := AccretiveSchurReturn.inverse_of_floor T hg acc
  refine ⟨Q.comp H.symm.toContinuousLinearMap, fun f => ?_⟩
  let u := H.symm f
  have hu : T u = f := by rw [← hH]; exact H.apply_symm_apply f
  change exterior N (Q u) = 0 ∧ exterior N (A (Q u) - f) = A (Q u) - f
  refine ⟨by simp [Q, inside, exterior_idem], ?_⟩
  have he : A (Q u) - f = exterior N (A (Q u) - u) := by
    rw [← hu, map_sub]
    change A (Q u) - (A (Q u) - exterior N (A (Q u)) + exterior N u) = _
    abel
  rw [he, exterior_idem]

theorem galerkin_exists_of_floor (A : Lattice →L[ℝ] Lattice) {γ : ℝ} (hg : 0 < γ)
    (h1 : γ ≤ 1) (hA : ∀ x, γ * ‖x‖ ^ 2 ≤ ⟪A x, x⟫_ℝ) (N : ℕ) (f : Lattice) :
    ∃ z, exterior N z = 0 ∧ exterior N (A z - f) = A z - f := by
  obtain ⟨W, hW⟩ := galerkin_map_of_floor A hg h1 hA N
  exact ⟨W f, hW f⟩

theorem galerkin_exists (N : ℕ) (f : Lattice) : ∃ z, Galerkin N f z := by
  obtain ⟨z, hs, hr⟩ := galerkin_exists_of_floor operator (by norm_num) (by norm_num) floor N f
  exact ⟨z, hs, hr⟩

theorem norm_exterior_le (N : ℕ) (x : Lattice) : ‖exterior N x‖ ≤ ‖x‖ := by
  refine lp.norm_mono (by norm_num) fun k => ?_
  rw [exterior_apply]
  split <;> simp

theorem energy_norm {γ : ℝ} (hγ : 0 < γ) {f x : Lattice}
    (h : γ * ‖x‖ ^ 2 ≤ ⟪f, x⟫_ℝ) : ‖x‖ ≤ γ⁻¹ * ‖f‖ := by
  by_cases hx : x = 0
  · rw [hx, norm_zero]
    positivity
  rw [← div_eq_inv_mul, le_div_iff₀ hγ]
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hx)
  linarith only [h.trans (real_inner_le_norm _ _)]

theorem finite_norm_of_floor (A : Lattice →L[ℝ] Lattice) {γ : ℝ} (hγ : 0 < γ)
    (hA : ∀ x, γ * ‖x‖ ^ 2 ≤ ⟪A x, x⟫_ℝ) {N : ℕ} {f w : Lattice}
    (hw : exterior N w = 0) (hr : exterior N (A w - f) = A w - f) :
    ‖w‖ ≤ γ⁻¹ * ‖f‖ := by
  have h := supported_inner hr hw
  rw [inner_sub_left, sub_eq_zero] at h
  exact energy_norm hγ ((hA w).trans_eq h)

end

end Navier.CyclicTail.Lattice

/-- info: 'Navier.CyclicTail.Lattice.galerkin_exists' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.galerkin_exists
