import Mathlib.Combinatorics.SetFamily.Shatter
import Mathlib.Data.Set.Card

/-! # Cubic dual shatter growth

Each range is a subset of the finite set of labels. A list of ranges assigns
a membership pattern to each label. Repetition of ranges is allowed.
-/

namespace Max.Hypotheses.PolyMax.Annulus.Matching

set_option autoImplicit false

noncomputable section

variable {n k : ℕ}

/-- How many different patterns of range membership occur on the labels? -/
def patterns (s : Fin k → Set (Fin n)) : ℕ :=
  (Set.range fun i : Fin n => {j | i ∈ s j}).ncard

/-- Cubic bound for the number of patterns, uniform over the selected ranges. -/
def Cubic (R : Set (Set (Fin n))) (C : ℕ) : Prop :=
  ∀ k : ℕ, ∀ s : Fin k → Set (Fin n), (∀ j, s j ∈ R) → patterns s ≤ C * (k+1)^3

end

end Max.Hypotheses.PolyMax.Annulus.Matching
