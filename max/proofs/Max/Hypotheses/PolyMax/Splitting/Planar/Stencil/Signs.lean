import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Pi

/-! # A common choice of signs for the translated array

The two tests in a quadrant need not be independent across different
points. Flip the last free sign first, then the one at the order of
the point. Each quadrant contributes exactly one quarter in the mean.
-/

namespace Max.Hypotheses.PolyMax.Stencil

set_option autoImplicit false
noncomputable section

variable {K : ℕ}

abbrev Signs (K : ℕ) := Fin (K + 2) → Bool

def side (ε : Bool) : ℝ := if ε then 1 else -1

theorem side_ne (ε : Bool) : side ε ≠ 0 := by cases ε <;> simp [side]

theorem side_sq (ε : Bool) : side ε ^ 2 = 1 := by cases ε <;> simp [side]

/-- The zeroth moment is fixed. Only signs 1 through K+1 are used. -/
def sign (σ : Signs K) (d : ℕ) : ℝ :=
  if h : 0 < d ∧ d < K + 2 then side (σ ⟨d,h.2⟩) else 1

@[simp] theorem sign_zero (σ : Signs K) : sign σ 0 = 1 := by simp [sign]

theorem sign_ne (σ : Signs K) (d : ℕ) : sign σ d ≠ 0 := by
  unfold sign
  split
  · exact side_ne _
  exact one_ne_zero

theorem sign_sq (σ : Signs K) (d : ℕ) : sign σ d ^ 2 = 1 := by
  unfold sign
  split
  · exact side_sq _
  exact one_pow _

end
end Max.Hypotheses.PolyMax.Stencil
