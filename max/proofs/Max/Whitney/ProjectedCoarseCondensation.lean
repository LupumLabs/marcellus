import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Tactic.Abel

/-! A hidden coarse coordinate can have zero pressure image while its energy
coupling still changes the visible correction. The checked cross solve suffices
even when the hidden pivot is singular. -/

namespace Max.ProjectedCoarseCondensation

set_option autoImplicit false

open Matrix

variable {𝕜 h v : Type*} [Field 𝕜] [Fintype h] [Fintype v]

omit [Fintype v] in
private theorem cross_annihilates_kernel {D : Matrix h h 𝕜} {C X : Matrix h v 𝕜}
    (symmetric : D.IsSymm) (solves : D * X = C) {z : h → 𝕜}
    (hidden : D *ᵥ z = 0) : Cᵀ *ᵥ z = 0 := by
  rw [← solves, transpose_mul, symmetric.eq, ← mulVec_mulVec, hidden, mulVec_zero]

/-- A pressure load has zero hidden component. Eliminating the hidden coordinates
preserves the visible solution and carries precisely the hidden pivot kernel. -/
theorem solve_iff {D : Matrix h h 𝕜} {C X : Matrix h v 𝕜} {A : Matrix v v 𝕜}
    (symmetric : D.IsSymm) (solves : D * X = C) (x : h → 𝕜) (y load : v → 𝕜) :
    (D *ᵥ x + C *ᵥ y = 0 ∧ Cᵀ *ᵥ x + A *ᵥ y = load) ↔
      D *ᵥ (x + X *ᵥ y) = 0 ∧ (A - Cᵀ * X) *ᵥ y = load := by
  have top : D *ᵥ (x + X *ᵥ y) = D *ᵥ x + C *ᵥ y := by
    rw [mulVec_add, mulVec_mulVec, solves]
  have bottom (hidden : D *ᵥ (x + X *ᵥ y) = 0) :
      Cᵀ *ᵥ x + A *ᵥ y = (A - Cᵀ * X) *ᵥ y := by
    have cross := cross_annihilates_kernel symmetric solves hidden
    rw [mulVec_add] at cross
    have hx := congrArg (fun z => z - Cᵀ *ᵥ (X *ᵥ y)) cross
    simp only [add_sub_cancel_right, zero_sub] at hx
    rw [hx, sub_mulVec, ← mulVec_mulVec]
    abel
  constructor
  · rintro ⟨hidden, visible⟩
    have retained := top.trans hidden
    exact ⟨retained, (bottom retained).symm.trans visible⟩
  · rintro ⟨hidden, visible⟩
    exact ⟨top.symm.trans hidden, (bottom hidden).trans visible⟩

/-- Every visible solution lifts. An observation that vanishes on the removed
coordinates therefore has the same set of responses in both equations. -/
theorem exists_hidden_iff {D : Matrix h h 𝕜} {C X : Matrix h v 𝕜} {A : Matrix v v 𝕜}
    (symmetric : D.IsSymm) (solves : D * X = C) (y load : v → 𝕜) :
    (∃ x : h → 𝕜, D *ᵥ x + C *ᵥ y = 0 ∧ Cᵀ *ᵥ x + A *ᵥ y = load) ↔
      (A - Cᵀ * X) *ᵥ y = load := by
  constructor
  · rintro ⟨x, hx⟩
    exact ((solve_iff symmetric solves x y load).mp hx).2
  · intro reduced
    refine ⟨-(X *ᵥ y), (solve_iff symmetric solves _ y load).mpr ⟨?_, reduced⟩⟩
    rw [neg_add_cancel, mulVec_zero]

end Max.ProjectedCoarseCondensation

/-- info: 'Max.ProjectedCoarseCondensation.exists_hidden_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ProjectedCoarseCondensation.exists_hidden_iff
