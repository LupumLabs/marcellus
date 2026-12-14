import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Exact transport of an affine face output through finite pressure condensation. -/

namespace Navier.HangingFaceCondensation

open Matrix

section Blocks

variable {R E K : Type*} [Fintype R] [Fintype E] [CommRing K]

/-- Original eliminated balance residual of a full trial. -/
def eliminatedResidual (D : Matrix R E K) (C : Matrix E E K)
    (fE : E → K) (uR : R → K) (uE : E → K) : E → K :=
  fE - Dᵀ *ᵥ uR - C *ᵥ uE

/-- Original retained balance residual of a full trial. -/
def retainedResidual (A : Matrix R R K) (D : Matrix R E K)
    (fR uR : R → K) (uE : E → K) : R → K :=
  fR - A *ᵥ uR - D *ᵥ uE

/-- Retained right-hand side after eliminating the load or adjoint goal. -/
def condensedRhs (D : Matrix R E K) (bR : R → K) (w : E → K) : R → K :=
  bR - D *ᵥ w

/-- The affine contribution of the eliminated load to the physical output. -/
def condensedOffset (d : K) (w fE : E → K) : K :=
  d + w ⬝ᵥ fE

/-- Exact output identity for arbitrary full trials. The multiplier solves the
eliminated goal equation; its pairing with the eliminated primal residual is
the remaining difference between the full and condensed readouts. -/
theorem output_elimination (D : Matrix R E K) (C : Matrix E E K)
    (fE bE w uE : E → K) (bR uR : R → K) (d : K)
    (symmetric : Cᵀ = C) (multiplier : C *ᵥ w = bE) :
    d + bR ⬝ᵥ uR + bE ⬝ᵥ uE =
      condensedOffset d w fE + condensedRhs D bR w ⬝ᵥ uR -
        w ⬝ᵥ eliminatedResidual D C fE uR uE := by
  have coupling : w ⬝ᵥ Dᵀ *ᵥ uR = D *ᵥ w ⬝ᵥ uR := by
    rw [dotProduct_mulVec, vecMul_transpose]
  have eliminated : w ⬝ᵥ C *ᵥ uE = bE ⬝ᵥ uE := by
    rw [← symmetric, dotProduct_mulVec, vecMul_transpose, multiplier]
  simp only [condensedOffset, condensedRhs, eliminatedResidual, dotProduct_sub, sub_dotProduct]
  rw [coupling, eliminated]
  ring

/-- The original output is affine in the retained coordinates after solving
the eliminated primal rows, including when the retained rows have residual. -/
theorem output_of_eliminated_rows (D : Matrix R E K) (C : Matrix E E K)
    (fE bE w uE : E → K) (bR uR : R → K) (d : K)
    (symmetric : Cᵀ = C) (multiplier : C *ᵥ w = bE)
    (eliminated : eliminatedResidual D C fE uR uE = 0) :
    d + bR ⬝ᵥ uR + bE ⬝ᵥ uE =
      condensedOffset d w fE + condensedRhs D bR w ⬝ᵥ uR := by
  rw [output_elimination D C fE bE w uE bR uR d symmetric multiplier, eliminated,
    dotProduct_zero, sub_zero]

/-- For the original-row signed residual correction, the coefficient of the
eliminated primal residual changes from `yE` to `yE - w`. -/
theorem corrected_output_elimination (A : Matrix R R K) (D : Matrix R E K)
    (C : Matrix E E K) (fE bE w uE yE : E → K) (fR bR uR yR : R → K) (d : K)
    (symmetric : Cᵀ = C) (multiplier : C *ᵥ w = bE) :
    d + bR ⬝ᵥ uR + bE ⬝ᵥ uE + yR ⬝ᵥ retainedResidual A D fR uR uE +
        yE ⬝ᵥ eliminatedResidual D C fE uR uE =
      condensedOffset d w fE + condensedRhs D bR w ⬝ᵥ uR +
        yR ⬝ᵥ retainedResidual A D fR uR uE +
        (yE - w) ⬝ᵥ eliminatedResidual D C fE uR uE := by
  rw [output_elimination D C fE bE w uE bR uR d symmetric multiplier, sub_dotProduct]
  ring

/-- A particular eliminated load solution `z` and coupling solve `T` lift
any retained trial to a trial with exact eliminated rows. -/
def lift (T : Matrix E R K) (z : E → K) (uR : R → K) : E → K :=
  z - T *ᵥ uR

/-- The matrix acting on retained coordinates after the coupling solve. -/
def schur (A : Matrix R R K) (D : Matrix R E K) (T : Matrix E R K) : Matrix R R K :=
  A - D * T

/-- No inverse is needed in the premises. The two supplied solves give zero
eliminated residual and identify the remaining residual with the Schur rows.
The same identity applies to a dual trial using its own load. -/
theorem trial_residuals (A : Matrix R R K) (D : Matrix R E K) (C : Matrix E E K)
    (T : Matrix E R K) (fE z : E → K) (fR uR : R → K)
    (coupling : C * T = Dᵀ) (load : C *ᵥ z = fE) :
    eliminatedResidual D C fE uR (lift T z uR) = 0 ∧
      retainedResidual A D fR uR (lift T z uR) =
        condensedRhs D fR z - schur A D T *ᵥ uR := by
  constructor
  · rw [eliminatedResidual, lift, mulVec_sub, mulVec_mulVec, coupling, load, sub_self]
  · simp only [retainedResidual, lift, schur, condensedRhs, mulVec_sub, mulVec_mulVec, sub_mulVec]
    funext i
    simp only [Pi.sub_apply]
    ring

/-- The residual-corrected condensed output equals the residual-corrected
original output for arbitrary retained trials after the affine primal lift. -/
theorem corrected_lift (A : Matrix R R K) (D : Matrix R E K) (C : Matrix E E K)
    (T : Matrix E R K) (fE bE z w yE : E → K) (fR bR uR yR : R → K) (d : K)
    (symmetric : Cᵀ = C) (coupling : C * T = Dᵀ) (load : C *ᵥ z = fE)
    (multiplier : C *ᵥ w = bE) :
    let uE := lift T z uR
    d + bR ⬝ᵥ uR + bE ⬝ᵥ uE + yR ⬝ᵥ retainedResidual A D fR uR uE +
        yE ⬝ᵥ eliminatedResidual D C fE uR uE =
      condensedOffset d w fE + condensedRhs D bR w ⬝ᵥ uR +
        yR ⬝ᵥ (condensedRhs D fR z - schur A D T *ᵥ uR) := by
  dsimp only
  have ⟨eliminated, retained⟩ := trial_residuals A D C T fE z fR uR coupling load
  rw [corrected_output_elimination A D C fE bE w (lift T z uR) yE fR bR uR yR d symmetric multiplier,
    eliminated, retained, dotProduct_zero, add_zero]

end Blocks

namespace SixCell

/-! Exact six-cell reference with unit internal conductance and exterior
conductance two. Original cell order is `a,b,c,d,e,f`, with rows `a,b,c` below
`d,e,f`. The upper internal face has fixed normal from `e` to `f`. -/

def originalRows : Matrix (Fin 6) (Fin 6) ℚ :=
  !![6, -1, 0, -1, 0, 0;
     -1, 5, -1, 0, -1, 0;
     0, -1, 6, 0, 0, -1;
     -1, 0, 0, 6, -1, 0;
     0, -1, 0, -1, 5, -1;
     0, 0, -1, 0, -1, 6]

/-- Twice the incident exterior Dirichlet averages, with a unit volume source
in cell `a` when requested. -/
def originalLoad (unitSource : Bool) : Fin 6 → ℚ :=
  ![2 * (7 / 48 - 1 / 4) + (if unitSource then 1 else 0),
    2 * (-2 / 3), 2 * (-35 / 48 - 13 / 12), 2 * (25 / 48 + 3 / 4),
    2 * (5 / 6), 2 * (19 / 48 + 11 / 12)]

def originalGoal : Fin 6 → ℚ :=
  ![0, 0, 0, 0, 1, -1]

/-- Columns for the coarse average and the lower and upper fine pressures, in that order. -/
def retainedBasis : Matrix (Fin 6) (Fin 3) ℚ :=
  !![1, 0, 0; 1, 0, 0; 0, 1, 0; 1, 0, 0; 1, 0, 0; 0, 0, 1]

/-- The last three columns change the individual coarse pressures with zero
change to the coarse average. -/
def differenceBasis : Matrix (Fin 6) (Fin 3) ℚ :=
  !![1, 0, 0; 0, 1, 0; 0, 0, 0; 0, 0, 1; -1, -1, -1; 0, 0, 0]

def reconstruct (uR uE : Fin 3 → ℚ) : Fin 6 → ℚ :=
  retainedBasis *ᵥ uR + differenceBasis *ᵥ uE

theorem retained_are_coarse_fine (uR uE : Fin 3 → ℚ) :
    let u := reconstruct uR uE
    (u 0 + u 1 + u 3 + u 4) / 4 = uR 0 ∧ u 2 = uR 1 ∧ u 5 = uR 2 := by
  change let u := reconstruct uR uE
    (u 0 + u 1 + u 3 + u 4) / 4 = uR 0 ∧ u 2 = uR 1 ∧ u (4 : Fin 5).succ = uR 2
  norm_num [reconstruct, retainedBasis, differenceBasis, mulVec, dotProduct, Fin.sum_univ_succ,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four]
  ring

def retainedBlock : Matrix (Fin 3) (Fin 3) ℚ :=
  retainedBasisᵀ * originalRows * retainedBasis

def couplingBlock : Matrix (Fin 3) (Fin 3) ℚ :=
  retainedBasisᵀ * originalRows * differenceBasis

def eliminatedBlock : Matrix (Fin 3) (Fin 3) ℚ :=
  differenceBasisᵀ * originalRows * differenceBasis

def retainedLoad (unitSource : Bool) : Fin 3 → ℚ :=
  retainedBasisᵀ *ᵥ originalLoad unitSource

def eliminatedLoad (unitSource : Bool) : Fin 3 → ℚ :=
  differenceBasisᵀ *ᵥ originalLoad unitSource

def retainedGoal : Fin 3 → ℚ :=
  retainedBasisᵀ *ᵥ originalGoal

def eliminatedGoal : Fin 3 → ℚ :=
  differenceBasisᵀ *ᵥ originalGoal

private theorem original_symmetric : originalRowsᵀ = originalRows := by
  funext i j
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem eliminated_symmetric : eliminatedBlockᵀ = eliminatedBlock := by
  simp [eliminatedBlock, transpose_mul, original_symmetric, Matrix.mul_assoc]

theorem projected_balance (unitSource : Bool) (uR uE : Fin 3 → ℚ) :
    let original := originalLoad unitSource - originalRows *ᵥ reconstruct uR uE
    retainedResidual retainedBlock couplingBlock (retainedLoad unitSource) uR uE =
        retainedBasisᵀ *ᵥ original ∧
      eliminatedResidual couplingBlock eliminatedBlock (eliminatedLoad unitSource) uR uE =
        differenceBasisᵀ *ᵥ original := by
  simp only [retainedResidual, retainedBlock, couplingBlock, retainedLoad, eliminatedResidual,
    eliminatedBlock, eliminatedLoad, reconstruct, transpose_mul, transpose_transpose,
    original_symmetric, mulVec_sub, mulVec_add, mulVec_mulVec, Matrix.mul_assoc]
  constructor <;> funext i <;> simp only [Pi.add_apply, Pi.sub_apply] <;> ring

theorem projected_goal (uR uE : Fin 3 → ℚ) :
    originalGoal ⬝ᵥ reconstruct uR uE = retainedGoal ⬝ᵥ uR + eliminatedGoal ⬝ᵥ uE := by
  simp only [reconstruct, retainedGoal, eliminatedGoal, dotProduct_add, dotProduct_mulVec,
    mulVec_transpose]

def goalMultiplier : Fin 3 → ℚ :=
  ![-26 / 451, -18 / 451, -15 / 451]

def couplingLift : Matrix (Fin 3) (Fin 3) ℚ :=
  !![1 / 11, 15 / 451, 26 / 451;
     -1 / 11, -59 / 451, 18 / 451;
     1 / 11, 26 / 451, 15 / 451]

def loadLift (unitSource : Bool) : Fin 3 → ℚ :=
  if unitSource then ![-51 / 1804, -1493 / 3608, 543 / 1804]
  else ![-265 / 1804, -1373 / 3608, 593 / 1804]

theorem goal_multiplier_solves : eliminatedBlock *ᵥ goalMultiplier = eliminatedGoal := by
  funext i
  fin_cases i <;> decide +kernel

theorem coupling_lift_solves : eliminatedBlock * couplingLift = couplingBlockᵀ := by
  funext i j
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem load_lift_solves (unitSource : Bool) :
    eliminatedBlock *ᵥ loadLift unitSource = eliminatedLoad unitSource := by
  funext i
  cases unitSource <;> fin_cases i <;> decide +kernel

theorem condensed_pressure_matrix :
    schur retainedBlock couplingBlock couplingLift =
      !![152 / 11, -12 / 11, -12 / 11;
         -12 / 11, 2647 / 451, -433 / 451;
         -12 / 11, -433 / 451, 2647 / 451] := by
  funext i j
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem condensed_upper_row :
    condensedRhs couplingBlock retainedGoal goalMultiplier = ![12 / 11, -18 / 451, -392 / 451] := by
  funext i
  fin_cases i <;> decide +kernel

def referenceRetained (unitSource : Bool) : Fin 3 → ℚ :=
  if unitSource then ![7 / 30, -2903 / 5040, 2119 / 5040]
  else ![1 / 6, -7 / 12, 5 / 12]

def referenceDifferences (unitSource : Bool) : Fin 3 → ℚ :=
  if unitSource then ![-55 / 1008, -349 / 720, 1507 / 5040]
  else ![-1 / 6, -11 / 24, 1 / 3]

def referencePotential (unitSource : Bool) : Fin 6 → ℚ :=
  reconstruct (referenceRetained unitSource) (referenceDifferences unitSource)

theorem original_reference_solves (unitSource : Bool) :
    originalRows *ᵥ referencePotential unitSource = originalLoad unitSource := by
  funext i
  cases unitSource <;> fin_cases i <;> decide +kernel

theorem reference_lift (unitSource : Bool) :
    referenceDifferences unitSource =
      lift couplingLift (loadLift unitSource) (referenceRetained unitSource) := by
  funext i
  cases unitSource <;> fin_cases i <;> decide +kernel

theorem condensed_reference_solves (unitSource : Bool) :
    schur retainedBlock couplingBlock couplingLift *ᵥ referenceRetained unitSource =
      condensedRhs couplingBlock (retainedLoad unitSource) (loadLift unitSource) := by
  have balance := (projected_balance unitSource (referenceRetained unitSource)
    (referenceDifferences unitSource)).1
  change retainedResidual retainedBlock couplingBlock (retainedLoad unitSource)
      (referenceRetained unitSource) (referenceDifferences unitSource) =
    retainedBasisᵀ *ᵥ (originalLoad unitSource - originalRows *ᵥ referencePotential unitSource)
    at balance
  rw [original_reference_solves, sub_self, mulVec_zero, reference_lift] at balance
  have rows := (trial_residuals retainedBlock couplingBlock eliminatedBlock couplingLift
    (eliminatedLoad unitSource) (loadLift unitSource) (retainedLoad unitSource)
    (referenceRetained unitSource) coupling_lift_solves (load_lift_solves unitSource)).2
  rw [rows] at balance
  exact (sub_eq_zero.mp balance).symm

def physicalUpper (unitSource : Bool) : ℚ :=
  originalGoal ⬝ᵥ referencePotential unitSource

def upperOffset (unitSource : Bool) : ℚ :=
  condensedOffset 0 goalMultiplier (eliminatedLoad unitSource)

def upperWithoutOffset (unitSource : Bool) : ℚ :=
  condensedRhs couplingBlock retainedGoal goalMultiplier ⬝ᵥ referenceRetained unitSource

/-- Both exact solves use the same transformed physical goal, with the offset
computed from their respective eliminated loads. -/
theorem physical_upper_transport (unitSource : Bool) :
    physicalUpper unitSource = upperOffset unitSource + upperWithoutOffset unitSource := by
  unfold physicalUpper upperOffset upperWithoutOffset referencePotential
  rw [projected_goal, ← zero_add (retainedGoal ⬝ᵥ referenceRetained unitSource), reference_lift]
  exact output_of_eliminated_rows couplingBlock eliminatedBlock (eliminatedLoad unitSource)
    eliminatedGoal goalMultiplier (lift couplingLift (loadLift unitSource)
      (referenceRetained unitSource)) retainedGoal (referenceRetained unitSource) 0
    eliminated_symmetric goal_multiplier_solves
    (trial_residuals retainedBlock couplingBlock eliminatedBlock couplingLift
      (eliminatedLoad unitSource) (loadLift unitSource) (retainedLoad unitSource)
      (referenceRetained unitSource) coupling_lift_solves (load_lift_solves unitSource)).1

/-- This lifted trial satisfies the eliminated rows and transports the physical
output even though its retained coarse row has nonzero residual. -/
theorem zero_retained_trial_has_residual :
    let uR : Fin 3 → ℚ := 0
    let uE := lift couplingLift (loadLift false) uR
    eliminatedResidual couplingBlock eliminatedBlock (eliminatedLoad false) uR uE = 0 ∧
      retainedResidual retainedBlock couplingBlock (retainedLoad false) uR uE 0 = 82 / 33 ∧
      originalGoal ⬝ᵥ reconstruct uR uE = upperOffset false := by
  dsimp only
  refine ⟨(trial_residuals retainedBlock couplingBlock eliminatedBlock couplingLift
    (eliminatedLoad false) (loadLift false) (retainedLoad false) 0 coupling_lift_solves
    (load_lift_solves false)).1, ?_, ?_⟩
  · decide +kernel
  · decide +kernel

/-- The exact pressure reduction reverses the upper face sign when its affine
output recovery is replaced with its linear part. -/
theorem omitted_offset_reverses_sign :
    physicalUpper false = 1 / 24 ∧ upperOffset false = 717 / 3608 ∧
      upperWithoutOffset false = -425 / 2706 ∧ 0 < physicalUpper false ∧
      upperWithoutOffset false < 0 := by
  decide +kernel

/-- Adding unit volume load to cell `a` leaves the exterior data and the linear
goal fixed. It changes the required offset and still gives a sign reversal if
the offset is omitted. -/
theorem volume_source_changes_offset :
    upperOffset true - upperOffset false = -26 / 451 ∧
      upperOffset true = 509 / 3608 ∧ physicalUpper true = 67 / 1260 ∧
      upperWithoutOffset true = -99901 / 1136520 ∧ 0 < physicalUpper true ∧
      upperWithoutOffset true < 0 := by
  decide +kernel

end SixCell

end Navier.HangingFaceCondensation
