import Max.Hypotheses.PolyMax.Basic

/-! # Collinear fields in a meridian plane

Each off-axis equilibrium circle meets the meridian twice. Both points
are counted. Charges may have either sign or vanish.
-/

namespace Max.Hypotheses.PolyMax.Meridian

open Electrostatics

set_option autoImplicit false
noncomputable section

def axis (a : ℝ) : Space := !₂[a, 0, 0]

def plane (x : ℝ × ℝ) : Space := !₂[x.1, x.2, 0]

def force {n : ℕ} (a q : Fin n → ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (field (axis ∘ a) q (plane x) 0, field (axis ∘ a) q (plane x) 1)

end
end Max.Hypotheses.PolyMax.Meridian
