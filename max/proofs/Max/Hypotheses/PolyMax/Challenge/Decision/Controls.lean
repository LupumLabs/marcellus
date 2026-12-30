import Max.Hypotheses.PolyMax.Challenge.Decision

/-! # Executable controls for the count reduction

Use only tractable thresholds and exact candidate witnesses. The
worst-case mesh is not constructed by this file.
-/

namespace Max.Hypotheses.PolyMax.Challenge.Decision.Controls

open Feasibility Height

set_option autoImplicit false

-- Include both signed endpoints, and reject the first point outside.
#guard Search.anyBox 2 (fun p : Fin 3 → ℤ => decide (p 0 = -2 ∧ p 1 = 2 ∧ p 2 = -1))
#guard !Search.anyBox 2 (fun p : Fin 3 → ℤ => decide (p 2 = 3))
#guard Search.anyBox 0 (fun _ : Fin 0 → ℤ => true)
#guard !Search.anyBox 0 (fun _ : Fin 0 → ℤ => false)
#guard !Search.hasZero (Term.lit (-18) : Term (Fin 2))

private def poles (i : Fin 2) (a : Fin 3) : ℤ :=
  if a = 0 then (if i = 0 then -1 else 1) else 0

/-- Midpoint of two unit charges. The inverse derivative is diagonal. -/
private def midpoint {k : ℕ} : Feasibility.Slot 2 k → ℚ
  | (_,.inl (.inl _)) => 0
  | (_,.inl (.inr _)) => 1
  | (_,.inr (.inl _)) => 1
  | (_,.inr (.inr (.inl (c,.inl a)))) =>
    if c = a then (if c = 0 then -1/4 else 1/2) else 0
  | (_,.inr (.inr (.inl (c,.inr j)))) =>
    if c = 0 then (if j = 0 then 1/4 else -1/4) else 0
  | (_,.inr (.inr (.inr _))) => 0

#guard !inBox 1 0 0
#guard inBox 2 0 1
#guard atLeast 0 (fun _ => 1) poles
#guard (Feasibility.test 1 (fun _ => 1) poles).eval midpoint == 0
-- Duplicate point, broken inverse, wrong branch, pole collision.
#guard (Feasibility.test 2 (fun _ => 1) poles).eval midpoint != 0
#guard (Feasibility.test 1 (fun _ => 1) poles).eval (Function.update midpoint (column 0 0 0) 0) != 0
#guard (Feasibility.test 1 (fun _ => 1) poles).eval (Function.update midpoint (Feasibility.radius 0 0) (-1)) != 0
#guard (Feasibility.test 1 (fun _ => 1) poles).eval (Function.update midpoint (loc 0 0) 1) != 0
#guard (Feasibility.test 1 (n := 0) (fun _ => 0) (fun _ _ => 0)).eval (fun _ => (0 : ℚ)) != 0

#guard lastTrue (fun k => decide (k ≤ 31)) 4 128 == 31
#guard count 1 == 0
#guard count 2 == 1
#guard 24 ≤ lower 5 && reaches 5 24
#guard 9201 ≤ lower 96 && reaches 96 9201
#guard 10001 ≤ lower 100 && violation 1 2 100
#guard !violation 1 3 1

end Max.Hypotheses.PolyMax.Challenge.Decision.Controls
