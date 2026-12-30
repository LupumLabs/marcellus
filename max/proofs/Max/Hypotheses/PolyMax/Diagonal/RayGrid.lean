import Max.Hypotheses.PolyMax.Resolution.SplitScale
import Max.Hypotheses.PolyMax.Resolution.HeightMomentGrid

/-! # Small diameter cells on spatial shells

A common box at a radius controlled by the pole gap has diameter
at most the comparison radius used at each observation.
-/

namespace Max.Hypotheses.PolyMax.Diagonal.RayGrid

open Electrostatics Resolution Resolution.SplitScale Resolution.HeightMomentGrid
set_option autoImplicit false
noncomputable section

variable {n L : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {x c a : Space} {t R : ℝ} {S : Set Space}

abbrev Cells (L : ℕ) := Grid L 6

def Shell (p : Fin n → Space) (a : Space) (R : ℝ) (x : Space) :=
  0 < R ∧ dist x a < 2*R ∧ R ≤ 256 * gap p x

theorem close {w : Cells L} (h : Shell p a R c)
    (hc : HeightMomentGrid.box a R w c) (hx : HeightMomentGrid.box a R w x) :
    dist c x ≤ reach p c L := by
  apply (diameter h.1 hc hx).trans
  rw [width,reach,show L+6+21 = L+27 by omega,pow_add,← mul_div_assoc,
    div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right h.2.2 (show (0:ℝ) ≤ 2^L by positivity)]

end
end Max.Hypotheses.PolyMax.Diagonal.RayGrid
