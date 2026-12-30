import Max.Hypotheses.PolyMax.ComplexDegree.Power

/-! # Complex roots of quadratics with no real zero -/

namespace Max.Hypotheses.PolyMax.ComplexDegree

open Annulus ComplexRoots Filter Topology

set_option autoImplicit false
noncomputable section

open Polynomial

/-- A genuine real quadratic having no real zeros contributes exactly
two distinct complex values. -/
theorem quadratic {a b c : ℝ} (nz : a ≠ 0)
    (off : ∀ z : ℂ, a * z^2 + b * z + c = 0 → z.im ≠ 0) :
    ∃ S : Finset ℂ, S.card = 2 ∧ ∀ z : ℂ, z ∈ S ↔ a * z^2 + b * z + c = 0 := by
  classical
  let D : ℂ := (b : ℂ)^2 - 4 * a * c
  let y (z : ℂ) := 2 * a * z + b
  let u (v : ℂ) := (v - b) / (2 * a)
  have an := Complex.ofReal_ne_zero.mpr nz
  have nz₂ := mul_ne_zero (show (2 : ℂ) ≠ 0 by norm_num) an
  have yu (v) : y (u v) = v := by
    dsimp [y, u]
    rw [mul_div_cancel₀ _ nz₂, sub_add_cancel]
  have uy (z) : u (y z) = z := by
    dsimp [y, u]
    rw [add_sub_cancel_right, mul_div_cancel_left₀ _ nz₂]
  have eq (z) : y z ^ 2 = D ↔ a * z^2 + b * z + c = 0 := by
    dsimp [D, y]
    rw [← sub_eq_zero, show ((2 : ℂ) * a * z + b) ^ 2 - ((b : ℂ)^2 - 4 * a * c) =
        (4 * a) * (a * z^2 + b * z + c) by ring]
    exact mul_eq_zero_iff_left (mul_ne_zero (by norm_num) an)
  have dn : D ≠ 0 := by
    intro h
    apply off (u 0) ((eq _).mp (by rw [yu, h]; ring))
    have t : u 0 = ((-b / (2 * a) : ℝ) : ℂ) := by simp [u]
    rw [t, Complex.ofReal_im]
  refine ⟨(nthRootsFinset 2 D).image u, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ (Function.LeftInverse.injective yu),
      card_roots (by decide) dn]
  intro z
  rw [← eq, Finset.mem_image]
  constructor
  · rintro ⟨v,hv,rfl⟩
    rw [yu]
    exact (mem_nthRootsFinset (by decide : 0 < 2) D).mp hv
  · intro h
    exact ⟨y z, (mem_nthRootsFinset (by decide : 0 < 2) D).mpr h, uy z⟩

end
end Max.Hypotheses.PolyMax.ComplexDegree
