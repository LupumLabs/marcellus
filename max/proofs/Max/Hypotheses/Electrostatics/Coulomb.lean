import Mathlib.Analysis.InnerProductSpace.Basic

/-! # Coulomb equilibria and affine relations

At a zero of the inverse-cube weight sum, the field equation reduces
to a linear relation among the sites. Distances still constrain which
relations can occur.
-/

namespace Max.Hypotheses.Electrostatics

set_option autoImplicit false
noncomputable section

variable {ι V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def weight (p : ι → V) (q : ι → ℝ) (x : V) (i : ι) : ℝ :=
  q i / dist x (p i) ^ 3

variable [Fintype ι]

def field (p : ι → V) (q : ι → ℝ) (x : V) : V :=
  ∑ i, weight p q x i • (x - p i)

/-- Totalized division in the field formula must never admit a pole. -/
def Equilibrium (p : ι → V) (q : ι → ℝ) (x : V) : Prop :=
  (∀ i, x ≠ p i) ∧ field p q x = 0

/-- The exceptional locus left over when one divides by the weight sum. -/
def Exceptional (p : ι → V) (q : ι → ℝ) (x : V) : Prop :=
  Equilibrium p q x ∧ ∑ i, weight p q x i = 0

def Relation (p : ι → V) (w : ι → ℝ) : Prop :=
  ∑ i, w i = 0 ∧ ∑ i, w i • p i = 0

theorem field_eq (p : ι → V) (q : ι → ℝ) (x : V) :
    field p q x = (∑ i, weight p q x i) • x - ∑ i, weight p q x i • p i := by
  simp only [field, smul_sub, Finset.sum_sub_distrib, Finset.sum_smul]

theorem exceptional_iff (p : ι → V) (q : ι → ℝ) (x : V) :
    Exceptional p q x ↔ (∀ i, x ≠ p i) ∧ Relation p (weight p q x) := by
  unfold Exceptional Equilibrium Relation
  rw [field_eq]
  constructor
  · rintro ⟨⟨away, h⟩, hsum⟩
    exact ⟨away, hsum, by simpa [hsum] using h⟩
  · rintro ⟨away, hsum, h⟩
    exact ⟨⟨away, by rw [hsum, h, zero_smul, sub_zero]⟩, hsum⟩

theorem not_exceptional_of_pos [Nonempty ι] {p : ι → V} {q : ι → ℝ}
    (positive : ∀ i, 0 < q i) (x : V) : ¬ Exceptional p q x := by
  rintro ⟨⟨away, _⟩, h⟩
  exact (Finset.sum_pos (fun i _ => div_pos (positive i)
    (pow_pos (dist_pos.mpr (away i)) 3)) Finset.univ_nonempty).ne' h

end
end Max.Hypotheses.Electrostatics
