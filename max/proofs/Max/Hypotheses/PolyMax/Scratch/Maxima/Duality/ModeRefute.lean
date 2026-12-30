import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.ModeFormula

/-! # Three source tests contradict the two contact conditions

Use observations (0,0) and (1,0). The first mark has slopes 15/8 and
84/13. The second has slopes 0 and 220/21. The orders are opposite.
These rational slopes, and all six test slopes, have rational radii.

Any supporting functional would have to vanish to first order at both
marked points. The resulting six equations and three weak inequalities
force the two gradient coefficients to vanish. The nonsingular contact
system then forces the entire functional to vanish.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.ModeRefute

open ModeChord ModeContact ModeHermite ModeFormula
open Angular (Weights)

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

private theorem root {p u : ℝ} (pos : 0 ≤ u) (eq : p ^ 2 + 1 = u ^ 2) : R p = u :=
  (sq_eq_sq₀ (radius_pos' p).le pos).mp ((square p).trans eq)

theorem r₀ : R 0 = 1 := root (by norm_num) (by norm_num)
theorem r₁ : R (15/8) = 17/8 := root (by norm_num) (by norm_num)
theorem r₂ : R (84/13) = 85/13 := root (by norm_num) (by norm_num)
theorem r₃ : R (220/21) = 221/21 := root (by norm_num) (by norm_num)
theorem r₄ : R (-7/24) = 25/24 := root (by norm_num) (by norm_num)
theorem r₅ : R (-1860/61) = 1861/61 := root (by norm_num) (by norm_num)
theorem r₆ : R (-840/41) = 841/41 := root (by norm_num) (by norm_num)
theorem r₇ : R (3/4) = 5/4 := root (by norm_num) (by norm_num)

/-- The interpolation is nonsingular, so a nonzero certificate must have
a nonzero gradient coefficient. -/
theorem regular : det (15/8) (84/13) 0 (220/21) ≠ 0 := by
  norm_num [det,entry,scale,drift,r₀,r₁,r₂,r₃]

theorem incompatible {W : Weights}
    (h : Touch W (15/8) (84/13)) (g : Touch W 0 (220/21))
    (u : 0 ≤ kernel W (-7/24) (-1860/61))
    (v : 0 ≤ kernel W (-7/24) (-840/41))
    (w : 0 ≤ kernel W (3/4) (-1860/61)) :
    W.m = 0 ∧ W.n = 0 := by
  obtain ⟨a,b,c⟩ := h
  obtain ⟨d,e,f⟩ := g
  simp only [kernel,left,right,blockValue,chord,force,cost,curve,dquad,drift,scale,load,slope,
    r₀,r₁,r₂,r₃,r₄,r₅,r₆,r₇] at a b c d e f u v w
  ring_nf at a b c d e f u v w
  constructor <;> apply le_antisymm <;> linarith only [a,b,c,d,e,f,u,v,w]

theorem impossible (W : Weights) : ¬Support W (15/8) (84/13) 0 (220/21) := by
  intro h
  obtain ⟨a,b⟩ := both h (by norm_num) (by norm_num)
  have nz : W.m ≠ 0 ∨ W.n ≠ 0 := nonzero.mp (by
    rw [unique (by norm_num) (by norm_num) regular a b]
    exact h.ne)
  obtain ⟨m,n⟩ := incompatible a b (h.all _ _ (by norm_num))
    (h.all _ _ (by norm_num)) (h.all _ _ (by norm_num))
  exact nz.elim (· m) (· n)

/-- Unrestricted universal two-point separation is false. -/
theorem not_separates : ¬Exclusion.Separates := by
  intro h
  obtain ⟨W,g⟩ := ordered_iff.mp h (15/8) (84/13) 0 (220/21)
    (by norm_num) (by norm_num) (by norm_num)
  exact impossible W g

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.ModeRefute
