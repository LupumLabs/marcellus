import Max.Hypotheses.Diophantine.Scratch.ThreeLog.Small

/-! # Three logarithms, ordinary branch

At the indicated precision, the small primitive vector and nonzero minor
branches are both impossible. The only remaining case is a short primitive
integer relation, orthogonal to the exponent vector. This statement assumes
that the last coordinate is a unit at p. The choice of pivot is local to the
three-variable construction.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.Ordinary

open Pullback Character Schedule Envelope LogBounds
open Max.Arithmetic.CubeProjectionAndThreeLogSchedule

set_option autoImplicit false
noncomputable section

variable {p s n B : ℕ} [hp : Fact p.Prime] {γ c : Triple}

/-- Arithmetic assumptions before a choice of pivot. The ceiling condition
only needs the upper bound for the logarithm. -/
structure Data (S : RealLogSpec) (p s n B : ℕ) (γ c : Triple) : Prop where
  depth : 0 < s
  even : p = 2 → 3 ≤ s
  large : 20 ≤ n
  pos : 0 < B
  ceil : S.L (2 * B) ≤ n
  bases : ∀ i, 0 < γ i
  prod : S.L (product γ) ≤ 26
  principal : ∀ i, (p : ℤ) ^ s ∣ γ i - 1
  height : vecInfNorm c ≤ B
  primitive : IsPrimitive3 c
  nonzero : difference γ c ≠ 0

/-- Exact precision used by the perturbed interpolation theorem. -/
def cutoff (s n : ℕ) : ℕ := s * (order (100 * n) * (100 * n) - 1)

variable {S : RealLogSpec}

theorem high (h : Data S p s n B γ c) (hg : 1 < γ 0) (hc : ¬(p : ℤ) ∣ c 2)
    (hV : (p : ℤ) ^ cutoff s n ∣ difference γ c) : Relation c (100 * n) := by
  have hl : 0 < 100 * n := by have := h.large; omega
  have hz : c 2 ≠ 0 := fun e => hc (e.symm ▸ dvd_zero _)
  rcases Schedule.alternative hl h.primitive hz h.bases hg with small | relation | ⟨e, he⟩
  · exact (Small.low S hp.out.pos (depth_log S hp.out.two_le h.depth h.even)
      h.bases h.prod h.nonzero hl small hV).elim
  · exact relation
  exact (he (Lower.vanishes S h.depth h.even h.large h.pos h.ceil h.bases h.prod
    h.principal hc h.height hV e)).elim

theorem alternative (h : Data S p s n B γ c) (hg : 1 < γ 0) (hc : ¬(p : ℤ) ∣ c 2) :
    padicValInt p (difference γ c) < cutoff s n ∨ Relation c (100 * n) := by
  rcases lt_or_ge (padicValInt p (difference γ c)) (cutoff s n) with low | high'
  · exact Or.inl low
  exact Or.inr (high h hg hc ((padicValInt_dvd_iff _ _).mpr (Or.inr high')))

theorem cutoff_le (s n : ℕ) : cutoff s n ≤ s * 1000000000000000 * n ^ 3 := by
  unfold cutoff order
  refine (Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans_eq ?_
  ring

end
end Max.Hypotheses.Diophantine.Scratch.ThreeLog.Ordinary
