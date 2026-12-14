import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # Complex projective equations for seven cospherical sites

The affine relations form W. Coordinates of the weight vector are cubes
of the variables. Squared distances annihilate W, giving the second test.
-/

namespace Max.Hypotheses.Electrostatics.SevenSystem

set_option autoImplicit false
noncomputable section

variable {ι : Type*}

def cube (t : ι → ℂ) : ι → ℂ := fun i => t i ^ 3

variable [Fintype ι]

structure Solution (W : Submodule ℂ (ι → ℂ)) (a t : ι → ℂ) : Prop where
  ne : ∀ i, t i ≠ 0
  mem : cube t ∈ W
  grad : ∀ w ∈ W, ∑ i, a i * w i / t i ^ 2 = 0

/-- Projected weight ratios, with both linear constraints in force. -/
def ratios (W L : Submodule ℂ (ι → ℂ)) (a : ι → ℂ) (i j : ι) : Set ℂ :=
  {z | ∃ t, Solution W a t ∧ cube t ∈ L ∧ cube t i / cube t j = z}

/-- Variation of a ratio witnesses projectively distinct weight vectors. -/
def Many (W L : Submodule ℂ (ι → ℂ)) (a : ι → ℂ) : Prop :=
  ∃ j k : ι, (ratios W L a j k).Infinite

def Sparse (W : Submodule ℂ (ι → ℂ)) : Prop :=
  ∀ w ∈ W, w ≠ 0 → (Finset.univ.filter fun i => w i = 0).card ≤ 3

end
end Max.Hypotheses.Electrostatics.SevenSystem
