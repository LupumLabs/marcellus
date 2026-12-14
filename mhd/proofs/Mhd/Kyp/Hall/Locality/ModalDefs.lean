import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# Real modal tests for homogeneous Hall cycles

A positive singular value of the centered difference pairs magnetic
coordinates with rephased velocities. The four entries are ordered
as in the physical state, with the two velocity coordinates rephased.
-/

namespace Mhd.Kyp.Hall.Model.Cycle
noncomputable section

open Matrix

def modeG (s : ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![s*x 1 - s^2*x 2, -s*x 0, s*x 3 + s^2*x 0, -s*x 2]

def modePerformance (s l : ℝ) (U : Matrix (Fin 4) (Fin 4) ℝ) (x : Fin 4 → ℝ) : ℝ :=
  -(x 0)^2 - (x 1)^2 + 7/5*((x 2)^2 + (x 3)^2) + 4*l*((U *ᵥ x) ⬝ᵥ modeG s x) -
    15/4 * (((U *ᵥ x) 2 - 6/5*x 2)^2 + ((U *ᵥ x) 3 - 6/5*x 3)^2)

/-- Both storage bounds and strict performance at one common rate. -/
structure ModeTrial (s l : ℝ) (U : Matrix (Fin 4) (Fin 4) ℝ) : Prop where
  symmetric : U.IsSymm
  bounds : ∀ x, x ≠ 0 →
    (1/2:ℝ) * (x ⬝ᵥ x) < x ⬝ᵥ (U *ᵥ x) ∧ x ⬝ᵥ (U *ᵥ x) < 2 * (x ⬝ᵥ x)
  strict : ∀ x, x ≠ 0 → 0 < modePerformance s l U x

end
end Mhd.Kyp.Hall.Model.Cycle
