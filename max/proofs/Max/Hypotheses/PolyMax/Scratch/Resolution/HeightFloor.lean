import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightData

/-! # An arithmetic floor on the physical sheet

For each regular root of a bounded integer array, the absolute spatial
determinant divided by the cube of the unsigned slope has a positive
lower bound independent of that root. Other roots can be singular and
the total charge may vanish. The estimate uses no complex root count.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightFloor

open Electrostatics Lift LiftInteger HeightData

set_option autoImplicit false
noncomputable section

def bits (n h : ℕ) := Floor.cost (n + 4) 24 (128 * h)

variable {n h : ℕ} {a : Fin n → Fin 3 → ℤ} {q : Fin n → ℤ} {x : Space}

theorem active (live : ∃ i, q i ≠ 0) : ∃ i, charges q i ≠ 0 := by
  obtain ⟨i, hi⟩ := live
  exact ⟨i, Int.cast_ne_zero.mpr hi⟩

theorem lower (H : Data a q h) (live : ∃ i, q i ≠ 0)
    (reg : Nondegenerate (sites a) (charges q) x) :
    1 ≤ (2 : ℝ) ^ bits n h * |(Conditioned.slope (sites a) (charges q) x)⁻¹ ^ 3 *
      (fderiv ℝ (field (sites a) (charges q)) x).det| := by
  have pos := Conditioned.slope_pos (active live) reg.1.1
  have det := (det_ne_iff_bijective _).mpr reg.2
  have nz : Height.value (system a q none) (center (sites a) (charges q) x) ≠ 0 := by
    rw [observable a q reg.1.1]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero pos.ne')) det
  have floor := Floor.lower (fun i => (cost H i).degree) (fun i => (cost H i).bits)
    (normalized reg (active live)) (equations a q) nz
  have card : Fintype.card (Slot n) = n + 4 := by
    simp only [Slot, Index, Annulus.Lift.Coord, Fintype.card_option, Fintype.card_sum,
      Fintype.card_fin]
    omega
  rw [card, observable a q reg.1.1] at floor
  exact floor

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightFloor
