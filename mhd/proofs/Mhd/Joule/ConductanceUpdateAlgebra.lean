import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Exact sparse conductance updates

`A` acts on grounded vertex coordinates, `U` contains the signed incidence columns
of the edited edges, and `D` records the conductance increments. A physical edit
uses a diagonal `D` after removing zero net increments. The residual identity
holds for any `D`, and the exact solve needs invertibility of `A`, `D`, and the
updated operator. The incidence columns may be dependent. -/

namespace Mhd.ConductanceUpdateAlgebra

open Matrix

section Update

variable {R vertex edit monitor source : Type*} [Field R]
variable [Fintype vertex] [DecidableEq vertex] [Fintype edit]
variable [Fintype source]

/-- Grounded operator after applying the edit. -/
def updated (A : Matrix vertex vertex R) (U : Matrix vertex edit R)
    (D : Matrix edit edit R) : Matrix vertex vertex R :=
  A + U * D * Uᵀ

/-- Signed drops read by the columns of `Q` under demand `b`. -/
noncomputable def signedDrop (A : Matrix vertex vertex R) (Q : Matrix vertex monitor R)
    (b : vertex → R) : monitor → R :=
  Qᵀ *ᵥ (A⁻¹ *ᵥ b)

/-- Transfer from signed source columns `F` to signed monitor columns `Q`. -/
noncomputable def transfer (A : Matrix vertex vertex R) (Q : Matrix vertex monitor R)
    (F : Matrix vertex source R) : Matrix monitor source R :=
  Qᵀ * A⁻¹ * F

/-- The exact coefficient matrix in the edit coordinates. -/
noncomputable def smallMatrix [DecidableEq edit] (A : Matrix vertex vertex R)
    (U : Matrix vertex edit R) (D : Matrix edit edit R) : Matrix edit edit R :=
  D⁻¹ + transfer A U U

/-- The old inverse applied to the demand corrected by a trial edit vector. -/
noncomputable def trialPotential (A : Matrix vertex vertex R) (U : Matrix vertex edit R)
    (b : vertex → R) (h : edit → R) : vertex → R :=
  A⁻¹ *ᵥ (b - U *ᵥ h)

/-- Edited-edge coefficients of the new residual, formed without reciprocals of edits. -/
noncomputable def coordinateResidual (A : Matrix vertex vertex R) (U : Matrix vertex edit R)
    (D : Matrix edit edit R) (b : vertex → R) (h : edit → R) : edit → R :=
  D *ᵥ (signedDrop A U b - transfer A U U *ᵥ h) - h

private theorem inverse_action {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n R} (hA : IsUnit A) (x : n → R) : A *ᵥ (A⁻¹ *ᵥ x) = x := by
  rw [mulVec_mulVec, mul_nonsing_inv _ (A.isUnit_iff_isUnit_det.mp hA), one_mulVec]

private theorem eq_inverse_action {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n R} (hA : IsUnit A) {x b : n → R} (action : A *ᵥ x = b) :
    x = A⁻¹ *ᵥ b := by
  apply mulVec_injective_of_isUnit hA
  rw [action, inverse_action hA]

theorem transfer_action (A : Matrix vertex vertex R) (Q : Matrix vertex monitor R)
    (F : Matrix vertex source R) (x : source → R) :
    transfer A Q F *ᵥ x = signedDrop A Q (F *ᵥ x) := by
  simp only [transfer, signedDrop, ← mulVec_mulVec]

theorem trial_signedDrop (A : Matrix vertex vertex R) (U : Matrix vertex edit R)
    (Q : Matrix vertex monitor R) (b : vertex → R) (h : edit → R) :
    Qᵀ *ᵥ trialPotential A U b h = signedDrop A Q b - transfer A Q U *ᵥ h := by
  simp only [trialPotential, signedDrop, transfer, mulVec_sub, ← mulVec_mulVec]

/-- The residual is in the span of the edited columns, with the sign `A' p_h - b`. -/
theorem trial_residual {A : Matrix vertex vertex R} (hA : IsUnit A)
    (U : Matrix vertex edit R) (D : Matrix edit edit R) (b : vertex → R) (h : edit → R) :
    updated A U D *ᵥ trialPotential A U b h - b = U *ᵥ coordinateResidual A U D b h := by
  have oldAction : A *ᵥ trialPotential A U b h = b - U *ᵥ h := inverse_action hA _
  simp only [updated, add_mulVec, ← mulVec_mulVec, oldAction, trial_signedDrop, coordinateResidual,
    mulVec_sub]
  abel

/-- The trial error is the new inverse applied to the routed residual. -/
theorem trial_error {A : Matrix vertex vertex R} {U : Matrix vertex edit R}
    {D : Matrix edit edit R} (hA : IsUnit A) (hUpdated : IsUnit (updated A U D))
    (b : vertex → R) (h : edit → R) :
    trialPotential A U b h - (updated A U D)⁻¹ *ᵥ b =
      (updated A U D)⁻¹ *ᵥ (U *ᵥ coordinateResidual A U D b h) := by
  apply eq_inverse_action hUpdated
  rw [mulVec_sub, inverse_action hUpdated, trial_residual hA]

variable [DecidableEq edit]

theorem coordinateResidual_eq {A : Matrix vertex vertex R} {D : Matrix edit edit R}
    (hD : IsUnit D) (U : Matrix vertex edit R) (b : vertex → R) (h : edit → R) :
    coordinateResidual A U D b h = D *ᵥ (signedDrop A U b - smallMatrix A U D *ᵥ h) := by
  simp only [coordinateResidual, smallMatrix, add_mulVec, mulVec_sub, mulVec_add, inverse_action hD]
  abel

/-- Invertibility of the grounded operators and `D` suffices even on an edited cycle. -/
theorem smallMatrix_isUnit {A : Matrix vertex vertex R} {U : Matrix vertex edit R}
    {D : Matrix edit edit R} (hA : IsUnit A) (hUpdated : IsUnit (updated A U D))
    (hD : IsUnit D) : IsUnit (smallMatrix A U D) := by
  have kernel (h : edit → R) (hh : smallMatrix A U D *ᵥ h = 0) : h = 0 := by
    have residual : coordinateResidual A U D 0 h = 0 := by
      simp only [coordinateResidual_eq hD, signedDrop, mulVec_zero, hh, sub_zero]
    have trialZero : trialPotential A U 0 h = 0 := by
      apply mulVec_injective_of_isUnit hUpdated
      simpa only [residual, mulVec_zero, sub_zero] using
        (trial_residual hA U D 0 h)
    have oldAction : A *ᵥ trialPotential A U 0 h = 0 - U *ᵥ h := inverse_action hA _
    have editedLoad : U *ᵥ h = 0 := by
      rw [trialZero, mulVec_zero, zero_sub] at oldAction
      exact neg_eq_zero.mp oldAction.symm
    have transferZero : transfer A U U *ᵥ h = 0 := by
      simp only [transfer_action, editedLoad, signedDrop, mulVec_zero]
    have inverseZero : D⁻¹ *ᵥ h = 0 := by
      simpa only [smallMatrix, add_mulVec, transferZero, add_zero] using hh
    simpa only [inverse_action hD, mulVec_zero] using congrArg (fun z => D *ᵥ z) inverseZero
  apply mulVec_injective_iff_isUnit.mp
  intro y z equal
  apply sub_eq_zero.mp (kernel (y - z) ?_)
  rw [mulVec_sub, equal, sub_self]

theorem existsUnique_small_solve {A : Matrix vertex vertex R} {U : Matrix vertex edit R}
    {D : Matrix edit edit R} (hA : IsUnit A) (hUpdated : IsUnit (updated A U D))
    (hD : IsUnit D) (b : vertex → R) :
    ∃! y : edit → R, smallMatrix A U D *ᵥ y = signedDrop A U b := by
  have unit := smallMatrix_isUnit hA hUpdated hD
  refine ⟨(smallMatrix A U D)⁻¹ *ᵥ signedDrop A U b, inverse_action unit _, ?_⟩
  exact fun _ hy => eq_inverse_action unit hy

/-- A checked small solve recovers the exact new signed drops on arbitrary monitors. -/
theorem updated_signedDrop_of_solve {A : Matrix vertex vertex R} {U : Matrix vertex edit R}
    {D : Matrix edit edit R} (hA : IsUnit A) (hUpdated : IsUnit (updated A U D))
    (hD : IsUnit D) (Q : Matrix vertex monitor R) {b : vertex → R} {y : edit → R}
    (solve : smallMatrix A U D *ᵥ y = signedDrop A U b) :
    signedDrop (updated A U D) Q b = signedDrop A Q b - transfer A Q U *ᵥ y := by
  have action : updated A U D *ᵥ trialPotential A U b y = b := by
    apply sub_eq_zero.mp
    rw [trial_residual hA, coordinateResidual_eq hD, solve, sub_self, mulVec_zero, mulVec_zero]
  calc
    signedDrop (updated A U D) Q b = Qᵀ *ᵥ trialPotential A U b y := by
      rw [eq_inverse_action hUpdated action, signedDrop]
    _ = signedDrop A Q b - transfer A Q U *ᵥ y := trial_signedDrop A U Q b y

theorem updated_signedDrop {A : Matrix vertex vertex R} {U : Matrix vertex edit R}
    {D : Matrix edit edit R} (hA : IsUnit A) (hUpdated : IsUnit (updated A U D))
    (hD : IsUnit D) (Q : Matrix vertex monitor R) (b : vertex → R) :
    signedDrop (updated A U D) Q b =
      signedDrop A Q b - transfer A Q U *ᵥ ((smallMatrix A U D)⁻¹ *ᵥ signedDrop A U b) :=
  updated_signedDrop_of_solve hA hUpdated hD Q (inverse_action (smallMatrix_isUnit hA hUpdated hD) _)

/-- Replacing the demand by probe columns gives the updated signed transfer block. -/
theorem updated_transfer {A : Matrix vertex vertex R} {U : Matrix vertex edit R}
    {D : Matrix edit edit R} (hA : IsUnit A) (hUpdated : IsUnit (updated A U D))
    (hD : IsUnit D) (Q : Matrix vertex monitor R) (F : Matrix vertex source R) :
    transfer (updated A U D) Q F =
      transfer A Q F - transfer A Q U * (smallMatrix A U D)⁻¹ * transfer A U F := by
  apply Matrix.ext_iff_mulVec.mpr
  intro x
  simpa only [sub_mulVec, ← mulVec_mulVec, transfer_action] using
    updated_signedDrop hA hUpdated hD Q (F *ᵥ x)

end Update

namespace MixedTriangle

/-- Increasing orientations on `(0,1), (1,2), (0,2)`, with vertex `2` grounded. -/
def incidence : Matrix (Fin 2) (Fin 3) ℚ := !![-1, 0, -1; 1, -1, 0]

def oldConductance : Fin 3 → ℚ := 1
def newConductance : Fin 3 → ℚ := ![9, 9, 1 / 8]
def frozenCurrent : Fin 3 → ℚ := ![0, 0, 1]

def anchor : Matrix (Fin 2) (Fin 2) ℚ := incidence * diagonal oldConductance * incidenceᵀ
def increments : Matrix (Fin 3) (Fin 3) ℚ := diagonal (newConductance - oldConductance)
def demand : Fin 2 → ℚ := incidence *ᵥ frozenCurrent

theorem conductance_positive (e : Fin 3) : 0 < oldConductance e ∧ 0 < newConductance e := by
  fin_cases e <;> norm_num [oldConductance, newConductance]

theorem dependent_columns : ∃ z : Fin 3 → ℚ, z ≠ 0 ∧ incidence *ᵥ z = 0 := by
  refine ⟨![1, 1, -1], ?_, ?_⟩
  · intro zero
    have first := congrFun zero 0
    norm_num at first
  · ext i
    fin_cases i <;> norm_num [incidence, mulVec, dotProduct, Fin.sum_univ_three, cons_val_two]

theorem incidence_surjective : Function.Surjective incidence.mulVec := by
  intro b
  refine ⟨![-b 0, -b 0 - b 1, 0], ?_⟩
  ext i
  fin_cases i <;> norm_num [incidence, mulVec, dotProduct, Fin.sum_univ_three, cons_val_two]

theorem updated_eq_material :
    updated anchor incidence increments = incidence * diagonal newConductance * incidenceᵀ := by
  have diagonalDifference : diagonal (newConductance - oldConductance) =
      diagonal newConductance - diagonal oldConductance := (diagonal_sub _ _).symm
  rw [updated, anchor, increments, diagonalDifference, Matrix.mul_sub, Matrix.sub_mul]
  abel

private theorem anchor_eq : anchor = !![2, -1; -1, 2] := by
  rw [anchor, oldConductance, diagonal_one', Matrix.mul_one]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [incidence, Matrix.mul_apply, transpose_apply, Fin.sum_univ_three, cons_val_two]

private theorem anchor_right_inverse : anchor * !![2 / 3, 1 / 3; 1 / 3, 2 / 3] = 1 := by
  rw [anchor_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]

private theorem increments_right_inverse :
    increments * diagonal (![1 / 8, 1 / 8, -8 / 7] : Fin 3 → ℚ) = 1 := by
  rw [increments, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  ext i
  fin_cases i <;> norm_num [oldConductance, newConductance, Pi.sub_apply]

private theorem updated_isUnit : IsUnit (updated anchor incidence increments) := by
  have entries : updated anchor incidence increments = !![73 / 8, -9; -9, 18] := by
    rw [updated_eq_material]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [incidence, newConductance, Matrix.mul_apply, vecMul_diagonal,
        transpose_apply, Fin.sum_univ_three, cons_val_two]
  rw [entries, Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]
  norm_num [isUnit_iff_ne_zero]

theorem old_transfer : transfer anchor incidence incidence =
    !![2 / 3, -1 / 3, 1 / 3; -1 / 3, 2 / 3, 1 / 3; 1 / 3, 1 / 3, 2 / 3] := by
  rw [transfer, inv_eq_right_inv anchor_right_inverse]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [incidence, Matrix.mul_apply, transpose_apply, Fin.sum_univ_two]

theorem old_signedDrop : signedDrop anchor incidence demand = ![1 / 3, 1 / 3, 2 / 3] := by
  rw [demand, ← transfer_action, old_transfer]
  ext i
  fin_cases i <;> norm_num [frozenCurrent, mulVec, dotProduct, Fin.sum_univ_three, cons_val_two]

theorem exact_smallMatrix : smallMatrix anchor incidence increments =
    !![19 / 24, -1 / 3, 1 / 3; -1 / 3, 19 / 24, 1 / 3; 1 / 3, 1 / 3, -10 / 21] := by
  rw [smallMatrix, inv_eq_right_inv increments_right_inverse, old_transfer]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [diagonal_apply, Matrix.add_apply]

/-- The small matrix of the valid update takes opposite signs on two coordinate vectors. -/
theorem smallMatrix_mixed_forms : ∃ x y : Fin 3 → ℚ,
    0 < x ⬝ᵥ (smallMatrix anchor incidence increments *ᵥ x) ∧
      y ⬝ᵥ (smallMatrix anchor incidence increments *ᵥ y) < 0 := by
  refine ⟨![1, 0, 0], ![0, 0, 1], ?_, ?_⟩ <;> rw [exact_smallMatrix] <;>
    norm_num [mulVec, dotProduct, Fin.sum_univ_three, cons_val_two]

noncomputable def newCurrent : Fin 3 → ℚ :=
  frozenCurrent - diagonal newConductance *ᵥ signedDrop (updated anchor incidence increments)
    incidence demand

/-- Exact correction, signed drops and currents for the mixed update on all three edges. -/
theorem exact_replay :
    (∀ y : Fin 3 → ℚ, smallMatrix anchor incidence increments *ᵥ y =
      signedDrop anchor incidence demand ↔ y = ![32 / 37, 32 / 37, -7 / 37]) ∧
    signedDrop (updated anchor incidence increments) incidence demand = ![4 / 37, 4 / 37, 8 / 37] ∧
    newCurrent = ![-36 / 37, -36 / 37, 36 / 37] := by
  let y : Fin 3 → ℚ := ![32 / 37, 32 / 37, -7 / 37]
  have solves : smallMatrix anchor incidence increments *ᵥ y =
      signedDrop anchor incidence demand := by
    rw [exact_smallMatrix, old_signedDrop]
    ext i
    fin_cases i <;> norm_num [y, mulVec, dotProduct, Fin.sum_univ_three, cons_val_two]
  have hA : IsUnit anchor := anchor.isUnit_iff_isUnit_det.mpr
    (isUnit_det_of_right_inverse anchor_right_inverse)
  have hD : IsUnit increments := increments.isUnit_iff_isUnit_det.mpr
    (isUnit_det_of_right_inverse increments_right_inverse)
  have drops : signedDrop (updated anchor incidence increments) incidence demand =
      ![4 / 37, 4 / 37, 8 / 37] := by
    rw [updated_signedDrop_of_solve hA updated_isUnit hD incidence solves, old_signedDrop, old_transfer]
    ext i
    fin_cases i <;> norm_num [y, mulVec, dotProduct, Fin.sum_univ_three, Pi.sub_apply, cons_val_two]
  refine ⟨fun z => ⟨fun hz => ?_, fun equal => equal.symm ▸ solves⟩, drops, ?_⟩
  · exact mulVec_injective_of_isUnit (smallMatrix_isUnit hA updated_isUnit hD) (hz.trans solves.symm)
  · rw [newCurrent, drops]
    ext i
    fin_cases i <;>
      norm_num [frozenCurrent, newConductance, Pi.sub_apply, mulVec_diagonal, cons_val_two]

/-- The vertex-zero owner takes one half-slot from each incident edge `0` and `2`. -/
theorem half_slot_heat :
    (1 / 2 : ℚ) * ((newCurrent 0) ^ 2 / newConductance 0 +
      (newCurrent 2) ^ 2 / newConductance 2) = 5256 / 1369 := by
  rw [exact_replay.2.2]
  norm_num [newConductance, cons_val_two]

end MixedTriangle

/-- info: 'Mhd.ConductanceUpdateAlgebra.trial_residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms trial_residual

/-- info: 'Mhd.ConductanceUpdateAlgebra.trial_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms trial_error

/-- info: 'Mhd.ConductanceUpdateAlgebra.existsUnique_small_solve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms existsUnique_small_solve

/-- info: 'Mhd.ConductanceUpdateAlgebra.updated_signedDrop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms updated_signedDrop

/-- info: 'Mhd.ConductanceUpdateAlgebra.updated_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms updated_transfer

/-- info: 'Mhd.ConductanceUpdateAlgebra.MixedTriangle.exact_replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MixedTriangle.exact_replay

/-- info: 'Mhd.ConductanceUpdateAlgebra.MixedTriangle.half_slot_heat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MixedTriangle.half_slot_heat

end Mhd.ConductanceUpdateAlgebra
