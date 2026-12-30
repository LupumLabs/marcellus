import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Statements of the sheets report

Lean statements from the report of the angle "sheets of the charge map" (fifteenth session,
round one of the attack on M ≤ m; `reports/Sheets.txt`, items E1, A1 and P15). Two are proved:
`edge_form` and `triangle_form_pos`, the algebra of the edge-weight form E1 of the Hessian of the
positive potential in the inverse distances u = (1/r_a, 1/r_b). Two are open and stated as `def`s
of type `Prop`: `ElevatedConcave` (A1) and `GradInjOnOfStrictConcave` (P15). The source file had
them as theorems `elevated_concave` and `grad_injOn_of_strictConcave` with placeholder proofs; the
verifier (`reports/SheetsCheck.txt`) found both statements true but wrote no proof.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Sheets.Stmt

/-- E1 (edge-weight form of the u-Hessian, algebraic core).  `y i > 0` are the squared
distances (third one is 1 in the chart), `g i`, `h i j` the first and second derivatives of a
function homogeneous of degree `-1/2` (so Euler's relations `e1 e2 e3` hold), `d i` the
logarithmic variations `ε i / u i`.  The left side is the second derivative of
`u ↦ G (u₁⁻², u₂⁻², u₃⁻²)` on `ε`. -/
theorem edge_form (y1 y2 y3 h11 h12 h13 h22 h23 h33 g1 g2 g3 d1 d2 d3 : ℝ)
    (e1 : y1 * h11 + y2 * h12 + y3 * h13 = -(3 / 2) * g1)
    (e2 : y1 * h12 + y2 * h22 + y3 * h23 = -(3 / 2) * g2)
    (e3 : y1 * h13 + y2 * h23 + y3 * h33 = -(3 / 2) * g3) :
    4 * (h11 * y1 * y1 * d1 * d1 + h22 * y2 * y2 * d2 * d2 + h33 * y3 * y3 * d3 * d3
        + 2 * h12 * y1 * y2 * d1 * d2 + 2 * h13 * y1 * y3 * d1 * d3 + 2 * h23 * y2 * y3 * d2 * d3)
      + 6 * (g1 * y1 * d1 ^ 2 + g2 * y2 * d2 ^ 2 + g3 * y3 * d3 ^ 2)
      = -4 * (y1 * y2 * h12 * (d1 - d2) ^ 2 + y1 * y3 * h13 * (d1 - d3) ^ 2
        + y2 * y3 * h23 * (d2 - d3) ^ 2) := by
  linear_combination (4 * y1 * d1 ^ 2) * e1 + (4 * y2 * d2 ^ 2) * e2 + (4 * y3 * d3 ^ 2) * e3

/-- E1 (the triangle form is positive definite iff the edge weights lie in the round cone). -/
theorem triangle_form_pos (E1 E2 E3 : ℝ) :
    (∀ x y : ℝ, (x, y) ≠ (0, 0) → 0 < E3 * (x - y) ^ 2 + E1 * y ^ 2 + E2 * x ^ 2) ↔
      0 < E1 * E2 + E2 * E3 + E3 * E1 ∧ 0 < E2 + E3 := by
  constructor
  · intro h
    have hx := h 1 0 (by simp)
    have hy := h 0 1 (by simp)
    have hz := h E3 (E2 + E3) (by
      intro e
      have h1 : E3 = 0 := by simpa using congrArg Prod.fst e
      have h2 : E2 + E3 = 0 := by simpa using congrArg Prod.snd e
      have : (0:ℝ) < E3 * (1 - 0) ^ 2 + E1 * (0:ℝ) ^ 2 + E2 * 1 ^ 2 := hx
      nlinarith)
    have h23 : 0 < E2 + E3 := by nlinarith
    refine ⟨?_, h23⟩
    have key : E3 * (E3 - (E2 + E3)) ^ 2 + E1 * (E2 + E3) ^ 2 + E2 * E3 ^ 2
        = (E2 + E3) * (E1 * E2 + E2 * E3 + E3 * E1) := by ring
    rw [key] at hz
    exact (pos_iff_pos_of_mul_pos hz).mp h23
  · rintro ⟨h2, h23⟩ x y hxy
    have key : (E2 + E3) * (E3 * (x - y) ^ 2 + E1 * y ^ 2 + E2 * x ^ 2)
        = ((E2 + E3) * x - E3 * y) ^ 2 + (E1 * E2 + E2 * E3 + E3 * E1) * y ^ 2 := by ring
    have hpos : 0 < ((E2 + E3) * x - E3 * y) ^ 2 + (E1 * E2 + E2 * E3 + E3 * E1) * y ^ 2 := by
      by_cases hy : y = 0
      · subst hy
        have hx : x ≠ 0 := fun h => hxy (by simp [h])
        have : 0 < ((E2 + E3) * x) ^ 2 := by positivity
        simpa using this
      · have : 0 < (E1 * E2 + E2 * E3 + E3 * E1) * y ^ 2 := by positivity
        nlinarith [sq_nonneg ((E2 + E3) * x - E3 * y)]
    have := key ▸ hpos
    exact (pos_iff_pos_of_mul_pos (by rw [key]; exact hpos)).mp h23

/-- A1 (a charge of the perpendicular plane over the segment and outside the sphere on `ab`):
its potential on the plane is concave in the inverse distances `u = (1/r_a, 1/r_b)`.

Open: the report proves it on paper (a weighted power mean of order -2 of `(u_a, u_b, 1)`; by E1
the form is `Σ c_i c_j (δ_i - δ_j)² ≥ 0`), the verifier finds the statement true; no Lean proof.
In the source this was the theorem `elevated_concave`, with a placeholder proof. -/
def ElevatedConcave : Prop :=
  ∀ (la lb lc : ℝ), 0 ≤ la → 0 ≤ lb → 0 ≤ lc → 0 < la + lb + lc →
    ConcaveOn ℝ {u : ℝ × ℝ | 0 < u.1 ∧ 0 < u.2}
      (fun u => (la / u.1 ^ 2 + lb / u.2 ^ 2 + lc) ^ (-(1 / 2 : ℝ)))

/-- The mechanism behind "one sheet": a function with strictly antitone gradient pairing on a
convex set has an injective gradient there.

Open: the verifier finds the statement true (strict concavity gives `P v < P u + P' u (v - u)`
and `P u < P v + P' v (u - v)`; add) but wrote no Lean proof. In the source this was the theorem
`grad_injOn_of_strictConcave`, with a placeholder proof. -/
def GradInjOnOfStrictConcave : Prop :=
  ∀ (s : Set (ℝ × ℝ)), Convex ℝ s →
    ∀ (P : ℝ × ℝ → ℝ) (P' : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ)),
      (∀ u ∈ s, HasFDerivAt P (P' u) u) → StrictConcaveOn ℝ s P → Set.InjOn P' s

end Max.Hypotheses.PolyMax.Scratch.Maxima.Sheets.Stmt
