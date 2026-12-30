import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.ModeFormula

/-! # A sign obstruction in the gradient plane

The second contact stays fixed at slopes 4/3 and 7/24. Moving just the
second slope of the first contact from 3/4 to 12/5 forces the horizontal
gradient coefficient to change sign. The vertical one has to be positive
in both cases. Only two further physical source tests are needed each time.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.ModeQuadrants

open ModeContact ModeChord ModeHermite ModeFormula
open Angular (Weights)

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

private theorem root {p u : ℝ} (pos : 0 ≤ u) (eq : p ^ 2 + 1 = u ^ 2) : R p = u :=
  (sq_eq_sq₀ (radius_pos' p).le pos).mp ((square p).trans eq)

theorem r₀ : R 0 = 1 := root (by norm_num) (by norm_num)
theorem r₁ : R (3/4) = 5/4 := root (by norm_num) (by norm_num)
theorem r₂ : R (4/3) = 5/3 := root (by norm_num) (by norm_num)
theorem r₃ : R (7/24) = 25/24 := root (by norm_num) (by norm_num)
theorem r₄ : R (12/5) = 13/5 := root (by norm_num) (by norm_num)
theorem r₅ : R (-3/4) = 5/4 := root (by norm_num) (by norm_num)
theorem r₆ : R (-7/24) = 25/24 := root (by norm_num) (by norm_num)
theorem r₇ : R (5/12) = 13/12 := root (by norm_num) (by norm_num)

variable {W : Weights} {q : ℝ}

def Pair (q : ℝ) (W : Weights) := Support W 0 q (4/3) (7/24)

private theorem live (h : Pair q W) (ne : q ≠ 0) (ns : q ≠ 7 / 24)
    (nz : det 0 q (4/3) (7/24) ≠ 0) : W.m ≠ 0 ∨ W.n ≠ 0 := by
  obtain ⟨a,b⟩ := both h ne.symm (by norm_num)
  exact nonzero.mp (by rw [unique (by norm_num) ns nz a b]; exact h.ne)

/-- North-west quadrant forced by a pair of rational marks. -/
theorem west (h : Pair (3/4) W) : W.m < 0 ∧ 0 < W.n := by
  have nz := live h (by norm_num) (by norm_num)
    (by norm_num [det,entry,scale,drift,r₀,r₁,r₂,r₃])
  obtain ⟨⟨a,b,c⟩,⟨d,e,f⟩⟩ := both h (by norm_num) (by norm_num)
  have u := h.all (12/5) (-3/4) (by norm_num)
  have v := h.all (-7/24) (12/5) (by norm_num)
  simp only [kernel,left,right,blockValue,chord,force,cost,curve,dquad,drift,scale,load,slope,
    r₀,r₁,r₂,r₃,r₄,r₅,r₆] at a b c d e f u v
  ring_nf at a b c d e f u v
  rcases nz with m | n
  · rcases m.lt_or_gt with m | m <;> constructor <;> linarith only [a,b,c,d,e,f,u,v,m]
  rcases n.lt_or_gt with n | n <;> constructor <;> linarith only [a,b,c,d,e,f,u,v,n]

/-- North-east quadrant forced by changing just one slope. -/
theorem east (h : Pair (12/5) W) : 0 < W.m ∧ 0 < W.n := by
  have nz := live h (by norm_num) (by norm_num)
    (by norm_num [det,entry,scale,drift,r₀,r₄,r₂,r₃])
  obtain ⟨⟨a,b,c⟩,⟨d,e,f⟩⟩ := both h (by norm_num) (by norm_num)
  have u := h.all (3/4) (4/3) (by norm_num)
  have v := h.all (7/24) (5/12) (by norm_num)
  simp only [kernel,left,right,blockValue,chord,force,cost,curve,dquad,drift,scale,load,slope,
    r₀,r₁,r₂,r₃,r₄,r₇] at a b c d e f u v
  ring_nf at a b c d e f u v
  rcases nz with m | n
  · rcases m.lt_or_gt with m | m <;> constructor <;> linarith only [a,b,c,d,e,f,u,v,m]
  rcases n.lt_or_gt with n | n <;> constructor <;> linarith only [a,b,c,d,e,f,u,v,n]

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.ModeQuadrants
