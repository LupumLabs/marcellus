import Max.Hypotheses.PolyMax.Packing.Coulomb.Group

/-! # Sign and line hypotheses for counting incidences in disjoint shells -/

namespace Max.Hypotheses.PolyMax.Packing.Incidence

open Electrostatics Metric

set_option autoImplicit false

/-- Boundary of the axis-parallel cube of half-side s. -/
def Boundary (x : Space) (s : ℝ) (y : Space) : Prop :=
  (∀ i, |y i - x i| ≤ s) ∧ ∃ i, |y i - x i| = s

/-- Opposite signs on two small balls with centers on the same cube boundary. -/
def Signs (u : Space → ℝ) (x : Space) (s w : ℝ) : Prop :=
  (∃ y, Boundary x s y ∧ ∀ z ∈ ball y (w/8), 0 < u z) ∧
    (∃ y, Boundary x s y ∧ ∀ z ∈ ball y (w/8), u z < 0)

/-- At most L zeros away from the sites on any line parallel to a coordinate axis. -/
def Lines {n : ℕ} (p : Fin n → Space) (u : Space → ℝ) (L : ℕ) : Prop :=
  ∀ (i : Fin 3) (a : Space) (T : Finset Space),
    (∀ y ∈ T, (∀ j, y ≠ p j) ∧ u y = 0 ∧ ∀ k, k ≠ i → y k = a k) → T.card ≤ L

/-- At least half of the 1600n equal intervals in [r/8,r/4] provide
separated cube boundaries carrying both signs. -/
def Many {n : ℕ} (p : Fin n → Space) (q : Fin n → ℝ) (u : Space → ℝ) : Prop :=
  ∀ x, Equilibrium p q x → ∀ r : ℝ, 0 < r → (∀ i, 2*r ≤ dist x (p i)) →
    ∃ S : Finset ℝ, 800*n ≤ S.card ∧
      (∀ s ∈ S, r/8 ≤ s ∧ s ≤ r/4 ∧ Signs u x s (r/(12800*n))) ∧
      ∀ s ∈ S, ∀ t ∈ S, s ≠ t → r/(12800*n) ≤ |s-t|

end Max.Hypotheses.PolyMax.Packing.Incidence
