import Navier.CyclicTail.Galerkin
import Navier.CyclicTail.HybridFloor

/-! Low-mode return with a bounded, possibly long-range perturbation.
Only the reference solutions use the slab estimates. -/

namespace Navier.CyclicTail.Lattice

open scoped InnerProductSpace
open ContinuousLinearMap

set_option autoImplicit false

noncomputable section

/-- The dual comparison solves the reference adjoint equation with forcing
`-E* y`. The new term pays for arbitrarily many further scatterings. -/
theorem hybrid_dual (r d : ℕ) (E : Lattice →L[ℝ] Lattice) {η D : ℝ}
    (hE : ‖E‖ ≤ η) (hη : η < 16 / 25) (hD : 0 ≤ D)
    (hb : 3 * (25 / 16 : ℝ) ^ 2 ≤ attenuation .Adjoint r (d + 1) * D ^ 2)
    {g : Lattice} (hg : exterior r g = 0) :
    ∃ y, adjoint (operator + E) y = g ∧ ‖y‖ ≤ (16 / 25 - η)⁻¹ * ‖g‖ ∧
      ‖exterior (r + d + 1) y‖ ≤ (D + η * (25 / 16) / (16 / 25 - η)) * ‖g‖ := by
  obtain ⟨y, hy, hn⟩ := dual_of_inverse (hybrid_inverse E hE hη) g
  obtain ⟨z, hz, hzn⟩ := dual_of_inverse square_inverse g
  refine ⟨y, hy, hn, ?_⟩
  have ref : ‖exterior (r + d + 1) z‖ ≤ D * ‖g‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    apply le_of_mul_le_mul_left _ (attenuation_pos .Adjoint r (d + 1))
    refine (adjoint_exterior_sq r (d + 1) hg hz).trans ?_
    calc
      _ ≤ 3 * (25 / 16 * ‖g‖) ^ 2 := by gcongr
      _ ≤ _ := by
        rw [mul_pow, mul_pow D, ← mul_assoc, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hb (sq_nonneg _)
  have diff : adjoint operator (y - z) = -adjoint E y := by
    rw [map_add, add_apply] at hy
    rw [map_sub, hz, ← hy]
    abel
  have bound : ‖y - z‖ ≤ (25 / 16) * ‖adjoint E y‖ := by
    have he := square_floor (y - z)
    rw [real_inner_comm, ← adjoint_inner_left, diff] at he
    simpa only [inv_div, norm_neg] using energy_norm (by norm_num) he
  have he : ‖adjoint E y‖ ≤ η * ((16 / 25 - η)⁻¹ * ‖g‖) := by
    refine ((adjoint E).le_opNorm y).trans ?_
    rw [adjoint.norm_map]
    exact mul_le_mul hE hn (norm_nonneg _) ((norm_nonneg E).trans hE)
  rw [← sub_add_cancel y z, add_comm (y - z), map_add]
  refine (norm_add_le _ _).trans ?_
  calc
    _ ≤ D * ‖g‖ + 25 / 16 * (η * ((16 / 25 - η)⁻¹ * ‖g‖)) :=
      add_le_add ref ((norm_exterior_le _ _).trans
        (bound.trans (mul_le_mul_of_nonneg_left he (by norm_num))))
    _ = _ := by ring

/-- Charge the retained residual at the full inverse norm. Only the omitted
residual receives the gain from the low readout. Neither input needs support. -/
theorem hybrid_error (r d : ℕ) (E : Lattice →L[ℝ] Lattice) {η D : ℝ}
    (hE : ‖E‖ ≤ η) (hη : η < 16 / 25) (hD : 0 ≤ D)
    (hb : 3 * (25 / 16 : ℝ) ^ 2 ≤ attenuation .Adjoint r (d + 1) * D ^ 2)
    (f x w : Lattice) (hx : (operator + E) x = f) :
    ‖inside r (w - x)‖ ≤ ‖inside (r + d + 1) ((operator + E) w - f)‖ / (16 / 25 - η) +
      (D + η * (25 / 16) / (16 / 25 - η)) * ‖exterior (r + d + 1) ((operator + E) w - f)‖ := by
  let N := r + d + 1
  let R := (operator + E) w - f
  let g := inside r (w - x)
  have hg : exterior r g = 0 := by simp [g, inside, exterior_idem]
  have hγ := sub_pos.mpr hη
  have hη₀ := (norm_nonneg E).trans hE
  by_cases h : g = 0
  · rw [show inside r (w - x) = 0 from h, norm_zero]
    positivity
  obtain ⟨y, hy, hn, hq⟩ := hybrid_dual r d E hE hη hD hb hg
  have hid : ‖g‖ ^ 2 = ⟪inside N R, y⟫_ℝ + ⟪exterior N R, exterior N y⟫_ℝ := by
    calc
      _ = ⟪w - x, g⟫_ℝ := by
        rw [← real_inner_self_eq_norm_sq]
        conv_lhs => lhs; unfold g inside; rw [sub_apply, id_apply]
        rw [inner_sub_left, exterior_inner, hg, inner_zero_right, sub_zero]
      _ = ⟪R, y⟫_ℝ := by rw [← hy, adjoint_inner_right, map_sub, hx]
      _ = _ := by
        rw [← exterior_inner, exterior_idem, inside, sub_apply, id_apply, ← inner_add_left,
          sub_add_cancel]
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr h)
  change ‖g‖ * ‖g‖ ≤ _
  rw [← sq, hid]
  calc
    _ ≤ ‖inside N R‖ * ((16 / 25 - η)⁻¹ * ‖g‖) +
        ‖exterior N R‖ * ((D + η * (25 / 16) / (16 / 25 - η)) * ‖g‖) :=
      add_le_add ((real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hn (norm_nonneg _)))
        ((real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hq (norm_nonneg _)))
    _ = _ := by unfold N R; ring

end

end Navier.CyclicTail.Lattice

/-- info: 'Navier.CyclicTail.Lattice.hybrid_error' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.hybrid_error
