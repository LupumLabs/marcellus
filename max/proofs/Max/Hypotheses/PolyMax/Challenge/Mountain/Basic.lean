import Mathlib.Topology.Connected.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Card

/-! # Local upper branches of continuous functions -/

namespace Max.Hypotheses.PolyMax.Challenge.Mountain

open Set Filter Topology

set_option autoImplicit false

variable {X : Type*} [TopologicalSpace X]

/-- The same k representatives suffice for all nearby points above this level. -/
def PiecesIn (D : Set X) (f : X → ℝ) (x : X) (k : ℕ) : Prop :=
  ∃ s : Finset X, s.card ≤ k ∧ ∀ᶠ y in 𝓝 x, f x < f y →
    ∃ a ∈ s, y ∈ connectedComponentIn {z ∈ D | f x < f z} a

def Pieces (f : X → ℝ) (x : X) (k : ℕ) : Prop := PiecesIn univ f x k

end Max.Hypotheses.PolyMax.Challenge.Mountain
