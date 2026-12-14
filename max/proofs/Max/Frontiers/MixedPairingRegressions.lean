import Max.Frontiers.MixedPairing
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Exact witnesses for independent requirements of a mixed-action certificate. -/

namespace Max.MixedPairingRegressions

open Matrix Max.MixedPairing
open scoped BigOperators

set_option autoImplicit false

private def scalar (x : ℚ) : Matrix (Fin 1) (Fin 1) ℚ := fun _ _ => x

private def invisible : Piece (Fin 2) (Fin 1) ℚ :=
  ⟨!![0; 1], 0, !![1, 0; 0, 0], scalar 1⟩

private def hidden : Fin 2 → ℚ := ![0, 1]

/-- A unit mixed action on a zero-energy current direction violates the
local block check even though the global current space can have full rank. -/
theorem kernel_violation :
    energy invisible.current hidden = 0 ∧
    mixed invisible.center hidden (fun _ => 1) = 1 ∧
    ¬ QuadraticNonnegative (centerBlock invisible) := by
  have zeroEnergy : energy invisible.current hidden = 0 := by
    norm_num [energy, mixed, invisible, hidden, dotProduct, mulVec, Fin.sum_univ_two]
  have unitAction : mixed invisible.center hidden (fun _ => 1) = 1 := by
    norm_num [mixed, invisible, hidden, dotProduct, mulVec, Fin.sum_univ_two]
  refine ⟨zeroEnergy, unitAction, ?_⟩
  intro accepted
  have enclosed : Enclosed invisible invisible.center := by
    simp [Enclosed, invisible]
  have bound := piece_squared invisible invisible.center accepted enclosed hidden (fun _ => 1)
  have charge : currentCharge invisible = invisible.current := by
    simp [currentCharge, invisible]
  rw [charge, zeroEnergy, unitAction] at bound
  norm_num at bound

private def select (j : Fin 2) (i : Fin 2) : ℚ :=
  if i = j then 1 else 0

private def overlapPiece (j : Fin 2) : Piece (Fin 2) (Fin 1) ℚ where
  center := fun i _ => select j i
  radius := 0
  current := vecMulVec (select j) (select j)
  field := scalar 1

private def overlapFactor (j : Fin 2) : Matrix (Fin 1) (Fin 2 ⊕ Fin 1) ℚ :=
  fun _ => Sum.elim (select j) (fun _ => 1)

private theorem overlap_centers (j : Fin 2) :
    QuadraticNonnegative (centerBlock (overlapPiece j)) := by
  apply weightedGram_nonnegative _ (overlapFactor j) (fun _ => 1) (fun _ => zero_le_one)
  ext i e
  rcases i with i | i
  · rcases e with e | e <;>
      simp [centerBlock, overlapPiece, overlapFactor, Matrix.mul_apply, vecMulVec_apply]
  · rcases e with e | e <;>
      simp [centerBlock, overlapPiece, overlapFactor, scalar, Matrix.mul_apply]

private theorem overlap_current_sum :
    (∑ j, currentCharge (overlapPiece j)) = (1 : Matrix (Fin 2) (Fin 2) ℚ) := by
  ext i k
  fin_cases i <;> fin_cases k <;>
    norm_num [Matrix.sum_apply, Fin.sum_univ_two, overlapPiece, select, currentCharge,
      vecMulVec_apply, Matrix.one_apply]

private theorem overlap_field_sum :
    (∑ j, fieldCharge (overlapPiece j)) = (2 : ℚ) • (1 : Matrix (Fin 1) (Fin 1) ℚ) := by
  ext i k
  fin_cases i
  fin_cases k
  norm_num [Matrix.sum_apply, Fin.sum_univ_two, overlapPiece, scalar, fieldCharge, Matrix.one_apply]

private theorem zeroQuadratic {n : Type*} [Fintype n] :
    QuadraticNonnegative (0 : Matrix n n ℚ) := by
  intro v
  simp [energy, mixed]

/-- Both local centers pass. Charging their shared field energy twice
gives the exact squared uniform bound of two. -/
theorem overlap_charged :
    UniformBound (∑ j, (overlapPiece j).center) (1 : Matrix (Fin 2) (Fin 2) ℚ)
      (1 : Matrix (Fin 1) (Fin 1) ℚ) 2 := by
  have checked : Certificate overlapPiece 1 1 1 2 := by
    refine ⟨overlap_centers, ?_, ?_, by norm_num, by norm_num⟩
    · rw [overlap_current_sum, one_smul, sub_self]
      exact zeroQuadratic
    · rw [overlap_field_sum, sub_self]
      exact zeroQuadratic
  have enclosed (j : Fin 2) : Enclosed (overlapPiece j) (overlapPiece j).center := by
    simp [Enclosed, overlapPiece]
  simpa only [one_mul] using uniform_squared overlapPiece (fun j => (overlapPiece j).center)
    1 1 1 1 1 2 checked enclosed (fun _ => le_rfl) (fun _ => le_rfl)

/-- Counting the shared field energy once would claim a false bound of one.
The probe uses unit field coordinates and both current coordinates equal to one. -/
theorem overlap_uncharged :
    (∀ j, QuadraticNonnegative (centerBlock (overlapPiece j))) ∧
      ¬ UniformBound (∑ j, (overlapPiece j).center) (1 : Matrix (Fin 2) (Fin 2) ℚ)
        (1 : Matrix (Fin 1) (Fin 1) ℚ) 1 := by
  refine ⟨overlap_centers, ?_⟩
  intro bound
  have probe := bound (fun _ => 1) (fun _ => 1)
  norm_num [energy, mixed, dotProduct, mulVec, Fin.sum_univ_two, Matrix.sum_apply,
    overlapPiece, select, Matrix.one_apply] at probe

private def signedPiece (j : Fin 2) : Piece (Fin 1) (Fin 1) ℚ :=
  ⟨scalar (if j = 0 then 1 else -1), scalar (1 / 4), scalar 1, scalar 1⟩

private def signedActual (j : Fin 2) : Matrix (Fin 1) (Fin 1) ℚ :=
  (signedPiece j).center + scalar (1 / 4)

/-- Opposite signed centers cancel. Their two positive endpoint residuals
are independent and produce a total action of one half. -/
theorem cancellation_retains_radii :
    (∀ j, Enclosed (signedPiece j) (signedActual j)) ∧
      (∑ j, (signedPiece j).center) = 0 ∧
      mixed (∑ j, signedActual j) (fun _ => 1) (fun _ => 1) = 1 / 2 ∧
      ¬ UniformBound (∑ j, signedActual j) 1 1 0 := by
  have half : mixed (∑ j, signedActual j) (fun _ => 1) (fun _ => 1) = 1 / 2 := by
    norm_num [mixed, dotProduct, mulVec, Matrix.sum_apply, Fin.sum_univ_two, signedActual,
      signedPiece, scalar]
  refine ⟨?_, ?_, half, ?_⟩
  · intro j i e
    fin_cases j <;> norm_num [signedActual, signedPiece, scalar]
  · ext i e
    norm_num [Matrix.sum_apply, Fin.sum_univ_two, signedPiece, scalar]
  · intro bound
    have probe := bound (fun _ => 1) (fun _ => 1)
    rw [half] at probe
    norm_num at probe

/-- The center and its radius exhaust each energy budget at the upper endpoint. -/
theorem radius_exact_budget :
    UniformBound (scalar (5 / 4)) 1 1 (25 / 16) ∧
      (mixed (scalar (5 / 4)) (fun _ => 1) (fun _ => 1))^2 = 25 / 16 := by
  let pieces : Fin 1 → Piece (Fin 1) (Fin 1) ℚ := fun _ => signedPiece 0
  let actual : Fin 1 → Matrix (Fin 1) (Fin 1) ℚ := fun _ => signedActual 0
  have center : QuadraticNonnegative (centerBlock (signedPiece 0)) := by
    apply weightedGram_nonnegative _ (fun (_ : Fin 1) (_ : Fin 1 ⊕ Fin 1) => 1)
      (fun _ => 1) (fun _ => zero_le_one)
    ext i e
    rcases i with i | i <;> rcases e with e | e <;>
      norm_num [centerBlock, signedPiece, scalar, Matrix.mul_apply]
  have current : (∑ j, currentCharge (pieces j)) = (5 / 4 : ℚ) • (1 : Matrix (Fin 1) (Fin 1) ℚ) := by
    ext i e
    fin_cases i
    fin_cases e
    norm_num [pieces, currentCharge, signedPiece, scalar, Matrix.one_apply]
  have field : (∑ j, fieldCharge (pieces j)) = (5 / 4 : ℚ) • (1 : Matrix (Fin 1) (Fin 1) ℚ) := by
    ext i e
    fin_cases i
    fin_cases e
    norm_num [pieces, fieldCharge, signedPiece, scalar, Matrix.one_apply]
  have checked : Certificate pieces 1 1 (5 / 4) (5 / 4) := by
    refine ⟨fun _ => center, ?_, ?_, by norm_num, by norm_num⟩
    · rw [current, sub_self]
      exact zeroQuadratic
    · rw [field, sub_self]
      exact zeroQuadratic
  have enclosed (j : Fin 1) : Enclosed (pieces j) (actual j) :=
    cancellation_retains_radii.1 0
  have total : (∑ j, actual j) = scalar (5 / 4) := by
    ext i e
    norm_num [Matrix.sum_apply, actual, signedActual, signedPiece, scalar]
  constructor
  · have bound := uniform_squared pieces actual 1 1 1 1 (5 / 4) (5 / 4) checked enclosed
      (fun _ => le_rfl) (fun _ => le_rfl)
    rw [total, show (5 / 4 : ℚ) * (5 / 4) = 25 / 16 by norm_num] at bound
    exact bound
  · norm_num [mixed, dotProduct, mulVec, scalar]

private def volume (small : ℚ) (region : Fin 2) : ℚ :=
  if region = 0 then small else 1 - small

private def supported (region : Fin 2) : ℚ :=
  if region = 0 then 1 else 0

private def physicalMoment (small : ℚ) : ℚ :=
  ∑ region, volume small region * supported region * supported region

private def retainedMoment (small : ℚ) : ℚ :=
  volume small 1 * supported 1 * supported 1

/-- The same supported reconstruction in both spaces gives a unit squared
bound for the error from omitting its entire support. -/
theorem omission_unit_bound (small : ℚ) :
    UniformBound (scalar (retainedMoment small - physicalMoment small))
      (scalar (physicalMoment small)) (scalar (physicalMoment small)) 1 := by
  intro i e
  norm_num [energy, mixed, dotProduct, mulVec, scalar, retainedMoment, physicalMoment,
    volume, supported, Fin.sum_univ_two]
  ring_nf
  exact le_rfl

/-- A unit probe in each coordinate attains the bound after normalizing by
the two physical energies, even at arbitrarily small positive volume. -/
theorem omission_unit_lower (small boundSq : ℚ) (positive : 0 < small) (belowUnit : boundSq < 1) :
    ¬ UniformBound (scalar (retainedMoment small - physicalMoment small))
      (scalar (physicalMoment small)) (scalar (physicalMoment small)) boundSq := by
  intro bound
  have probe := bound (fun _ => 1) (fun _ => 1)
  have gap : 0 < (1 - boundSq) * (small * small) :=
    mul_pos (sub_pos.mpr belowUnit) (mul_pos positive positive)
  norm_num [energy, mixed, dotProduct, mulVec, scalar, retainedMoment, physicalMoment,
    volume, supported, Fin.sum_univ_two] at probe
  nlinarith only [probe, gap]

/-- A small measure alone does not imply a small normalized omission error. -/
theorem omission_concentration (small : ℚ) (positive : 0 < small) (proper : small < 1) :
    ¬ UniformBound (scalar (retainedMoment small - physicalMoment small))
      (scalar (physicalMoment small)) (scalar (physicalMoment small)) small :=
  omission_unit_lower small small positive proper

end Max.MixedPairingRegressions
