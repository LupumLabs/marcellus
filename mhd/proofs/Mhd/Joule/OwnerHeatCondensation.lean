import Mhd.Joule.CurrentCondensation
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.FinCases

/-! # Joule heat on disjoint owner interiors

Retained trace coordinates can be shared. Each eliminated coordinate belongs to exactly
one owner, and that owner's heat form uses only its own interior coordinates. The global
trace and source equations must use the blocks assembled from those same forms. -/

namespace Mhd.OwnerHeatCondensation

open Matrix CurrentCondensation

section Assembly

variable {Owner : Type*} {Interior : Owner → Type*} {Face Velocity R : Type*}
  [CommRing R]

/-- Assemble the rows of a coupling or source map on the disjoint interior coordinates. -/
def stackRows {Cols : Type*} (C : ∀ i, Matrix (Interior i) Cols R) :
    Matrix (Σ i, Interior i) Cols R :=
  Matrix.of fun row c => C row.1 row.2 c

private theorem stackRows_mulVec {Cols : Type*} [Fintype Cols]
    (C : ∀ i, Matrix (Interior i) Cols R) (x : Cols → R) (i : Owner) (j : Interior i) :
    (stackRows C *ᵥ x) ⟨i, j⟩ = (C i *ᵥ x) j := rfl

variable [Fintype Owner] [DecidableEq Owner] [∀ i, Fintype (Interior i)]

private theorem blockDiagonal_mulVec (H : ∀ i, Matrix (Interior i) (Interior i) R)
    (z : (Σ i, Interior i) → R) (i : Owner) (j : Interior i) :
    (blockDiagonal' H *ᵥ z) ⟨i, j⟩ = (H i *ᵥ fun k => z ⟨i, k⟩) j := by
  simp only [mulVec, dotProduct, Fintype.sum_sigma]
  rw [Fintype.sum_eq_single i]
  · simp only [blockDiagonal'_apply_eq]
  · intro other hother
    exact Finset.sum_eq_zero fun k _ => by
      rw [blockDiagonal'_apply_ne H j k hother.symm, zero_mul]

omit [DecidableEq Owner] in
private theorem stackRows_transpose_mulVec {Cols : Type*}
    (C : ∀ i, Matrix (Interior i) Cols R) (z : (Σ i, Interior i) → R) :
    (stackRows C)ᵀ *ᵥ z = ∑ i, (C i)ᵀ *ᵥ (fun j => z ⟨i, j⟩) := by
  funext j
  simp only [mulVec, dotProduct, transpose_apply, Fintype.sum_sigma, Finset.sum_apply]
  rfl

variable [Fintype Face] [Fintype Velocity]

variable {H : ∀ i, Matrix (Interior i) (Interior i) R}
  {B : ∀ i, Matrix (Interior i) Face R} {G : ∀ i, Matrix (Interior i) Velocity R}
  {f : Face → R} {u : Velocity → R}

/-- The assembled resistance evaluates to the sum of the authoritative owner forms,
even before the interior solve. -/
theorem assembled_heat_eq_sum (D : Owner → Matrix Face Face R) (z : (Σ i, Interior i) → R) :
    let j := Sum.elim f z
    j ⬝ᵥ (fromBlocks (∑ i, D i) (stackRows B)ᵀ (stackRows B) (blockDiagonal' H) *ᵥ j) =
      ∑ i, let jᵢ := Sum.elim f (fun k => z ⟨i, k⟩)
           jᵢ ⬝ᵥ (fromBlocks (D i) (B i)ᵀ (B i) (H i) *ᵥ jᵢ) := by
  dsimp only
  simp only [fromBlocks_mulVec, Function.comp_def, Sum.elim_inl, Sum.elim_inr,
    sumElim_dotProduct_sumElim]
  have interiorWork :
      z ⬝ᵥ (stackRows B *ᵥ f + blockDiagonal' H *ᵥ z) =
        ∑ i, (fun j => z ⟨i, j⟩) ⬝ᵥ (B i *ᵥ f + H i *ᵥ fun j => z ⟨i, j⟩) := by
    simp only [Pi.add_apply, dotProduct, Fintype.sum_sigma, stackRows_mulVec, blockDiagonal_mulVec]
  rw [sum_mulVec, stackRows_transpose_mulVec, ← Finset.sum_add_distrib, dotProduct_sum,
    interiorWork, Finset.sum_add_distrib]

/-- The global interior equation is exactly the collection of owner equations for the
same assembled blocks. -/
theorem interior_equation_iff (z : (Σ i, Interior i) → R) :
    stackRows B *ᵥ f + blockDiagonal' H *ᵥ z = stackRows G *ᵥ u ↔
      ∀ i, B i *ᵥ f + H i *ᵥ (fun j => z ⟨i, j⟩) = G i *ᵥ u := by
  constructor
  · intro global i
    funext j
    simpa only [Pi.add_apply, stackRows_mulVec, blockDiagonal_mulVec] using
      congrFun global ⟨i, j⟩
  · intro owners
    funext row
    rcases row with ⟨i, j⟩
    simpa only [Pi.add_apply, stackRows_mulVec, blockDiagonal_mulVec] using
      congrFun (owners i) j

/-- Restrict checked trace and source responses to the same owner's heat block. -/
def restrictResponses
    (r : LocalResponses (blockDiagonal' H) (stackRows B) (stackRows G) f u) (i : Owner) :
    LocalResponses (H i) (B i) (G i) f u where
  trace j := r.trace ⟨i, j⟩
  source j := r.source ⟨i, j⟩
  trace_eq := by
    funext j
    simpa only [stackRows_mulVec, blockDiagonal_mulVec] using congrFun r.trace_eq ⟨i, j⟩
  source_eq := by
    funext j
    simpa only [stackRows_mulVec, blockDiagonal_mulVec] using congrFun r.source_eq ⟨i, j⟩

/-- The owner's full resistance form has only its own interior coordinates. Its heat
after the checked global recovery equals its local trace and source heats. -/
theorem owner_heat_after_elimination (D : Owner → Matrix Face Face R) (i : Owner)
    (hH : (H i)ᵀ = H i)
    (r : LocalResponses (blockDiagonal' H) (stackRows B) (stackRows G) f u) :
    let j := Sum.elim f (fun k => r.current ⟨i, k⟩)
    j ⬝ᵥ (fromBlocks (D i) (B i)ᵀ (B i) (H i) *ᵥ j) =
      f ⬝ᵥ (D i *ᵥ f - (B i)ᵀ *ᵥ (restrictResponses r i).trace) +
      (restrictResponses r i).source ⬝ᵥ (G i *ᵥ u) := by
  dsimp only
  have current : (fun k : Interior i => r.current ⟨i, k⟩) = (restrictResponses r i).current := rfl
  simp only [current, fromBlocks_mulVec, Function.comp_def, Sum.elim_inl, Sum.elim_inr,
    sumElim_dotProduct_sumElim]
  exact heat_after_elimination (D i) hH (restrictResponses r i)

end Assembly

section Pullback

variable {Current Drive R : Type*} [Fintype Current] [Fintype Drive]
  [CommRing R] [PartialOrder R] [StarRing R] [TrivialStar R]

/-- Pulling back a positive semidefinite owner form along a current map
preserves its heat and positive semidefiniteness, including for shared interiors. -/
theorem owner_heat_pullback (Q : Matrix Current Current R) (L : Matrix Current Drive R)
    (hQ : Q.PosSemidef) :
    (Lᵀ * Q * L).PosSemidef ∧
      ∀ x, x ⬝ᵥ ((Lᵀ * Q * L) *ᵥ x) = (L *ᵥ x) ⬝ᵥ (Q *ᵥ (L *ᵥ x)) := by
  refine ⟨?_, fun x => ?_⟩
  · simpa only [conjTranspose_eq_transpose_of_trivial] using hQ.conjTranspose_mul_mul_same L
  · rw [← mulVec_mulVec x (Lᵀ * Q) L, ← mulVec_mulVec (L *ᵥ x) Lᵀ Q,
      dotProduct_mulVec x Lᵀ, vecMul_transpose]

end Pullback

namespace SharedInterior

/-- The two owners both act on the same retained and interior coordinates. -/
def plusForm : Matrix (Fin 2) (Fin 2) ℚ := !![1 / 2, 1 / 2; 1 / 2, 1 / 2]

def minusForm : Matrix (Fin 2) (Fin 2) ℚ := !![1 / 2, -1 / 2; -1 / 2, 1 / 2]

def heat (Q : Matrix (Fin 2) (Fin 2) ℚ) (f z : ℚ) : ℚ :=
  ![f, z] ⬝ᵥ (Q *ᵥ ![f, z])

theorem plus_heat (f z : ℚ) : heat plusForm f z = (f + z) ^ 2 / 2 := by
  simp [heat, plusForm, mulVec, dotProduct, Fin.sum_univ_two]
  ring

theorem minus_heat (f z : ℚ) : heat minusForm f z = (f - z) ^ 2 / 2 := by
  simp [heat, minusForm, mulVec, dotProduct, Fin.sum_univ_two]
  ring

theorem local_heat_nonneg (f z : ℚ) : 0 ≤ heat plusForm f z ∧ 0 ≤ heat minusForm f z := by
  rw [plus_heat, minus_heat]
  exact ⟨div_nonneg (sq_nonneg _) (by norm_num), div_nonneg (sq_nonneg _) (by norm_num)⟩

/-- Assembly gives the same resistance under either labeling. The interior row is `z`,
so the exact condensed response to source `u` is `z = u`. -/
theorem total_form : plusForm + minusForm = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [plusForm, minusForm, Matrix.one_apply]

theorem interior_response_iff (f z u : ℚ) :
    ((plusForm + minusForm) *ᵥ ![f, z]) 1 = u ↔ z = u := by
  simp [total_form]

/-- With the exact global response `z = u`, the first owner's interior row varies
with the trace at fixed `u`. -/
theorem shared_row_not_owner_equation :
    ¬ ∃ ownerLoad : ℚ → ℚ, ∀ f u, (plusForm *ᵥ ![f, u]) 1 = ownerLoad u := by
  rintro ⟨ownerLoad, law⟩
  have contradiction := (law 0 0).trans (law 1 0).symm
  norm_num [plusForm, mulVec, dotProduct, Fin.sum_univ_two] at contradiction

/-- Swapping the labels leaves every pure trace and pure source observation unchanged. -/
theorem pure_tests_indistinguishable :
    (∀ f, heat plusForm f 0 = heat minusForm f 0) ∧
    (∀ u, heat plusForm 0 u = heat minusForm 0 u) := by
  constructor
  · intro f
    simp [plus_heat, minus_heat]
  · intro u
    simp [plus_heat, minus_heat]

/-- Retaining only the two pure terms gives the same owner heat in both models. The
exact shared-interior response instead gives opposite allocations at this drive. -/
theorem mixed_drive_swaps_owner_heat :
    (heat plusForm 1 1, heat minusForm 1 1) = (2, 0) ∧
    (heat minusForm 1 1, heat plusForm 1 1) = (0, 2) ∧
    (heat plusForm 1 0 + heat plusForm 0 1, heat minusForm 1 0 + heat minusForm 0 1) =
      (1, 1) := by
  norm_num [plus_heat, minus_heat]

/-- Reversing the shared interior candidate preserves the exact total heat at this
drive, exchanges the owner heats, and has nonzero interior residual. -/
theorem wrong_interior_passes_total_but_swaps_heat :
    let exactHeat := (heat plusForm 1 1, heat minusForm 1 1)
    let candidateHeat := (heat plusForm 1 (-1), heat minusForm 1 (-1))
    exactHeat = (2, 0) ∧ candidateHeat = (0, 2) ∧
      exactHeat.1 + exactHeat.2 = candidateHeat.1 + candidateHeat.2 ∧
      1 - ((plusForm + minusForm) *ᵥ ![1, -1]) 1 = 2 := by
  norm_num [plus_heat, minus_heat, total_form]

end SharedInterior

/--
info: 'Mhd.OwnerHeatCondensation.assembled_heat_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms assembled_heat_eq_sum

/--
info: 'Mhd.OwnerHeatCondensation.interior_equation_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms interior_equation_iff

/--
info: 'Mhd.OwnerHeatCondensation.owner_heat_after_elimination' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms owner_heat_after_elimination

/--
info: 'Mhd.OwnerHeatCondensation.owner_heat_pullback' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms owner_heat_pullback

/--
info: 'Mhd.OwnerHeatCondensation.SharedInterior.pure_tests_indistinguishable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SharedInterior.pure_tests_indistinguishable

/--
info: 'Mhd.OwnerHeatCondensation.SharedInterior.shared_row_not_owner_equation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SharedInterior.shared_row_not_owner_equation

/--
info: 'Mhd.OwnerHeatCondensation.SharedInterior.mixed_drive_swaps_owner_heat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SharedInterior.mixed_drive_swaps_owner_heat

/--
info: 'Mhd.OwnerHeatCondensation.SharedInterior.wrong_interior_passes_total_but_swaps_heat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SharedInterior.wrong_interior_passes_total_but_swaps_heat

end Mhd.OwnerHeatCondensation
