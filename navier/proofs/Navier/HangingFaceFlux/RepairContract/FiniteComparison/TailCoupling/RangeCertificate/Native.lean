import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-! Exact range admission for a diagonal mass and a finite matrix of native constraints.
The rows may be dependent. Over ℚ the converse also produces rational multipliers. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.RangeCertificate

open Matrix

section Coordinates

variable {K ι ρ : Type*} [Field K] [Fintype ι] [Fintype ρ]

/-- Physical pairing in orthogonal coordinates with diagonal mass `m`. -/
def massPair (m x y : ι → K) : K := (fun j => m j * x j) ⬝ᵥ y

/-- The field reconstructed from multipliers on the original rows. -/
def rangeField (m : ι → K) (A : Matrix ρ ι K) (l : ρ → K) (j : ι) : K :=
  (Aᵀ *ᵥ l) j / m j

/-- Native orthogonality is tested against the entire kernel in the physical metric. -/
def InQuotient (m : ι → K) (A : Matrix ρ ι K) (x : ι → K) : Prop :=
  ∀ y, A *ᵥ y = 0 → massPair m x y = 0

/-- Pairing a reconstructed field tests precisely the multiplier-weighted native rows. -/
theorem rangeField_pair (m : ι → K) (hm : ∀ j, m j ≠ 0) (A : Matrix ρ ι K)
    (l : ρ → K) (y : ι → K) :
    massPair m (rangeField m A l) y = l ⬝ᵥ (A *ᵥ y) := by
  have cancel : (fun j => m j * rangeField m A l j) = Aᵀ *ᵥ l := by
    funext j
    exact mul_div_cancel₀ _ (hm j)
  rw [massPair, cancel, mulVec_transpose, dotProduct_mulVec]

/-- Any final multiplier vector is admissible, including arbitrary changes from rounding. -/
theorem rangeField_mem (m : ι → K) (hm : ∀ j, m j ≠ 0) (A : Matrix ρ ι K) (l : ρ → K) :
    InQuotient m A (rangeField m A l) := by
  intro y hy
  rw [rangeField_pair m hm, hy, dotProduct_zero]

omit [Fintype ι] in
/-- A change of multipliers produces exactly the field of the multiplier difference. -/
theorem rangeField_add (m : ι → K) (A : Matrix ρ ι K) (l δ : ρ → K) :
    rangeField m A (l + δ) = rangeField m A l + rangeField m A δ := by
  funext j
  simp [rangeField, Matrix.mulVec_add, add_div]

/-- The weighted orthogonal complement of the native kernel is exactly the weighted transpose
range. The proof extends the annihilating functional across the row image, including when the
matrix has redundant rows. For given multipliers, `rangeField_mem` establishes orthogonality. -/
theorem inQuotient_iff_exists_multiplier (m : ι → K) (hm : ∀ j, m j ≠ 0)
    (A : Matrix ρ ι K) (x : ι → K) :
    InQuotient m A x ↔ ∃ l, rangeField m A l = x := by
  classical
  refine ⟨fun hx => ?_, ?_⟩
  · let f := dotProductEquiv K ι (fun j => m j * x j)
    have hf : f ∈ (LinearMap.ker A.mulVecLin).dualAnnihilator :=
      ((LinearMap.ker A.mulVecLin).mem_dualAnnihilator f).mpr fun y hy => hx y hy
    rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hf
    obtain ⟨g, hg⟩ := hf
    obtain ⟨l, rfl⟩ := (dotProductEquiv K ρ).surjective g
    have hcov : Aᵀ *ᵥ l = fun j => m j * x j := by
      apply dotProduct_eq
      intro y
      rw [mulVec_transpose, ← dotProduct_mulVec]
      exact congrArg (fun p : Module.Dual K (ι → K) => p y) hg
    refine ⟨l, ?_⟩
    funext j
    simp [rangeField, hcov, hm j]
  · rintro ⟨l, rfl⟩
    exact rangeField_mem m hm A l

end Coordinates

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.RangeCertificate
