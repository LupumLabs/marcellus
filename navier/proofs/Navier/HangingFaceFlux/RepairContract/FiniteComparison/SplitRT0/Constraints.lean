import Navier.HangingFaceFlux.RepairContract.FiniteComparison.SplitRT0.LinearAlgebra

/-! In each child the two components are affine in their own coordinate. The reference
coordinates equal `-1` and `1` at the cell endpoints and have derivative `4`. -/

open scoped Matrix

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.SplitRT0

noncomputable section

/-- Index of a child coefficient in the broken flux basis. -/
def coefficientIndex (cx cy : Fin 2) (mode : Fin 4) : Fin 16 :=
  ⟨8 * cx.val + 4 * cy.val + mode.val, by omega⟩

/-- First component evaluated in the child's centered horizontal coordinate. -/
def horizontalComponent (u : Fin 16 → ℝ) (cx cy : Fin 2) (ξ : ℝ) : ℝ :=
  u (coefficientIndex cx cy 0) + ξ * u (coefficientIndex cx cy 1)

/-- Second component evaluated in the child's centered vertical coordinate. -/
def verticalComponent (u : Fin 16 → ℝ) (cx cy : Fin 2) (η : ℝ) : ℝ :=
  u (coefficientIndex cx cy 2) + η * u (coefficientIndex cx cy 3)

def cellDivergence (u : Fin 16 → ℝ) (cx cy : Fin 2) : ℝ :=
  4 * (u (coefficientIndex cx cy 1) + u (coefficientIndex cx cy 3))

/-- Homogeneous constraints consist of the four divergence identities, four internal
full normal-trace equalities, and eight frozen outer normal-trace zeros. -/
structure Homogeneous (u : Fin 16 → ℝ) : Prop where
  divergence : ∀ i j, cellDivergence u i j = 0
  internalX : ∀ j, horizontalComponent u 0 j 1 = horizontalComponent u 1 j (-1)
  internalY : ∀ i, verticalComponent u i 0 1 = verticalComponent u i 1 (-1)
  west : ∀ j, horizontalComponent u 0 j (-1) = 0
  east : ∀ j, horizontalComponent u 1 j 1 = 0
  south : ∀ i, verticalComponent u i 0 (-1) = 0
  north : ∀ i, verticalComponent u i 1 1 = 0

/-- The physical coefficient identities determine the same line as the Gram kernel. -/
theorem homogeneous_iff (u : Fin 16 → ℝ) : Homogeneous u ↔ ∃ t : ℝ, u = t • zReal := by
  constructor
  · intro h
    have hd00 := h.divergence 0 0
    have hd01 := h.divergence 0 1
    have hd10 := h.divergence 1 0
    have hd11 := h.divergence 1 1
    have hx0 := h.internalX 0
    have hx1 := h.internalX 1
    have hy0 := h.internalY 0
    have hy1 := h.internalY 1
    have hw0 := h.west 0
    have hw1 := h.west 1
    have he0 := h.east 0
    have he1 := h.east 1
    have hs0 := h.south 0
    have hs1 := h.south 1
    have hn0 := h.north 0
    have hn1 := h.north 1
    norm_num [cellDivergence, horizontalComponent, verticalComponent, coefficientIndex]
      at hd00 hd01 hd10 hd11 hx0 hx1 hy0 hy1 hw0 hw1 he0 he1 hs0 hs1 hn0 hn1
    refine ⟨u 15, funext fun i => ?_⟩
    fin_cases i <;> norm_num [Pi.smul_apply, smul_eq_mul, zReal, z] <;>
      linarith! only [hd00, hd01, hd10, hd11, hx0, hx1, hy0, hy1,
        hw0, hw1, he0, he1, hs0, hs1, hn0, hn1]
  · rintro ⟨t, rfl⟩
    constructor
    all_goals
      intro i
      fin_cases i
    · intro j
      fin_cases j <;>
        norm_num [cellDivergence, coefficientIndex, Pi.smul_apply, smul_eq_mul, zReal, z]
    · intro j
      fin_cases j <;>
        norm_num [cellDivergence, coefficientIndex, Pi.smul_apply, smul_eq_mul, zReal, z]
    all_goals
      norm_num [horizontalComponent, verticalComponent, coefficientIndex, Pi.smul_apply,
        smul_eq_mul, zReal, z]

theorem coupling_zero_iff_homogeneous (u : Fin 16 → ℝ) :
    realMatrix B *ᵥ u = 0 ↔ Homogeneous u :=
  (coupling_kernel_iff u).trans (homogeneous_iff u).symm

end

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.SplitRT0
