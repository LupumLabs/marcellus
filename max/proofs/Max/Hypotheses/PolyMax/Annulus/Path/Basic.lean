import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Fin

/-! # A path through the distance labels

Edges have their own finite index type, also for an empty path or a singleton.
Both the sign average and the crossing count use these same oriented edges.
-/

namespace Max.Hypotheses.PolyMax.Annulus.Path

set_option autoImplicit false

noncomputable section

variable {n : ℕ}

/-- Initial vertex of an edge. -/
def src (i : Fin (n-1)) : Fin n := ⟨i, by omega⟩

/-- Terminal vertex of an edge. -/
def dst (i : Fin (n-1)) : Fin n := ⟨i.val + 1, by omega⟩

@[simp] theorem src_succ (i : Fin n) : src (n := n+1) i = i.castSucc := rfl

@[simp] theorem dst_succ (i : Fin n) : dst (n := n+1) i = i.succ := rfl

/-- A multiplicative weight on a signed choice of square roots. -/
def weight (r : Fin n → ℂ) : ℂ :=
  ∏ i, (1 + r (src i) / r (dst i))

/-- Independent sign changes of the entries. -/
def flip (s : Fin n → Bool) (r : Fin n → ℂ) (i : Fin n) : ℂ :=
  (if s i then 1 else -1 : ℂ) * r i

/-- Total variation along the path of the logarithm of the squared moduli. -/
def variation (r : Fin n → ℂ) : ℝ :=
  ∑ i, |Real.log (‖r (src i) / r (dst i)‖ ^ 2)|

open scoped Classical in
/-- Number of edges with precisely one endpoint in a specified set. -/
def crossings (s : Set (Fin n)) : ℕ :=
  (Finset.univ.filter fun i => ¬ (src i ∈ s ↔ dst i ∈ s)).card

end

end Max.Hypotheses.PolyMax.Annulus.Path
