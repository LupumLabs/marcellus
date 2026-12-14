import Navier.HangingFaceFluxSource.RT0Repair.Arithmetic
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.BudgetEvidence
import Navier.HangingFaceFlux.RepairContract.RectangularSweep.RT0BudgetGeometry
import Navier.HangingFaceFlux.RepairContract.RectangularSweep.RT0BudgetWitness
import Navier.HangingFaceFlux.RepairContract.RectangularSweep.RT0WeakWitness.Soundness

/-! Physical meanings of the Rust RT₀ verifier words. -/

open Aeneas Aeneas.Std Result InnerProductSpace
open Navier.HangingFaceFlux.RepairContract
open Navier.HangingFaceFlux.RepairContract.RectangularSweep

namespace Navier.HangingFaceFluxSource.RT0Repair

open NavierRt0RepairSource
open OldOptimum (Faces)
open Reflection (V)
open RT0BudgetGeometry (faceField solutionFaces form faceField_sub faceField_norm_sq
  faceField_inner_witness)
open RT0Schedule (PatchData Solution)
open RT0Weak (WeakFeasible weakKernel)

noncomputable section

def wordScale : ℝ := leaf.RT0_WORD_SCALE.val

def squaredDenominator : ℝ := 12 * wordScale ^ 2

@[simp] theorem wordScale_eq : wordScale = 65536 := by
  norm_num [wordScale, leaf.RT0_WORD_SCALE]

theorem squaredDenominator_pos : 0 < squaredDenominator := by
  norm_num [squaredDenominator]

theorem squared_denominator_spec :
    leaf.RT0_SQUARED_MISMATCH_DENOMINATOR ⦃ d => (d.val : ℝ) = squaredDenominator ⦄ := by
  unfold leaf.RT0_SQUARED_MISMATCH_DENOMINATOR leaf.RT0_WORD_SCALE
  step as ⟨scale, hscale⟩
  step as ⟨weighted, hweighted⟩
  step as ⟨scale', hscale'⟩
  step as ⟨d, hd⟩
  have h : (IScalar.hcast .U128 (65536#i32)).val = 65536 := by decide
  rw [hd, hweighted, hscale, hscale', h]
  norm_num [squaredDenominator]

def decodeWord (x : I32) : ℝ := x.val / wordScale

def decodeFactor (x : U16) : ℝ := x.val / (leaf.RT0_FACTOR_SCALE.val : ℝ)

def decodeFaces (p : leaf.Rt0Faces) : Faces :=
  ⟨decodeWord p.west, decodeWord p.east, decodeWord p.south, decodeWord p.north⟩

def decodePatch (p : leaf.Rt0Patch) : Solution :=
  ⟨decodeFaces p.coarse, decodeFaces p.lower_left, decodeFaces p.lower_right,
    decodeFaces p.upper_right, decodeFaces p.upper_left⟩

def decodeData (d : leaf.Rt0PatchData) : PatchData where
  coarseSource := decodeWord d.coarse_source
  coarseWest := decodeWord d.coarse_west
  coarseSouth := decodeWord d.coarse_south
  coarseNorth := decodeWord d.coarse_north
  fineSource ij := decodeWord <|
    if ij.1 = 0 then if ij.2 = 0 then d.lower_left_source else d.upper_left_source
    else if ij.2 = 0 then d.lower_right_source else d.upper_right_source
  fineEast j := decodeWord (if j = 0 then d.lower_right_east else d.upper_right_east)
  fineSouth i := decodeWord (if i = 0 then d.lower_left_south else d.lower_right_south)
  fineNorth i := decodeWord (if i = 0 then d.upper_left_north else d.upper_right_north)

def patchField (p : leaf.Rt0Patch) : Broken V :=
  faceField (solutionFaces (decodePatch p))

def witness (a : I32) : Broken V := decodeWord a • RT0BudgetWitness.field

/-- The submitted nodal words over `RT0_WORD_SCALE`. -/
def decodeNodes (w : leaf.Rt0WeakWitness) (i : Fin 7) (j : Fin 5) : ℝ :=
  (nodeWords w i j : ℝ) / wordScale

/-- The physical test of a submitted weak witness. -/
def submittedWitness (w : leaf.Rt0WeakWitness) : Broken V :=
  RT0WeakWitness.witnessField (decodeNodes w)

/-- The target minus the candidate is the broken field of the face-word differences. -/
theorem patch_difference (q c : leaf.Rt0Patch) :
    patchField q - patchField c = faceField fun i =>
      ⟨(westDifference q c i : ℝ) / wordScale, (eastDifference q c i : ℝ) / wordScale,
        (southDifference q c i : ℝ) / wordScale, (northDifference q c i : ℝ) / wordScale⟩ := by
  rw [patchField, patchField, ← faceField_sub]
  congr 1
  funext i
  fin_cases i <;>
    simp only [solutionFaces, decodePatch, decodeFaces, decodeWord, RT0Representation.faceSub,
      westDifference, eastDifference, southDifference, northDifference, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Matrix.cons_val, Int.cast_sub, sub_div]

private theorem coarse_row (p : leaf.Rt0Patch) :
    solutionFaces (decodePatch p) 0 = decodeFaces p.coarse := rfl

private theorem lower_left_row (p : leaf.Rt0Patch) :
    solutionFaces (decodePatch p) 1 = decodeFaces p.lower_left := rfl

private theorem lower_right_row (p : leaf.Rt0Patch) :
    solutionFaces (decodePatch p) 2 = decodeFaces p.lower_right := rfl

private theorem upper_right_row (p : leaf.Rt0Patch) :
    solutionFaces (decodePatch p) 3 = decodeFaces p.upper_right := rfl

private theorem upper_left_row (p : leaf.Rt0Patch) :
    solutionFaces (decodePatch p) 4 = decodeFaces p.upper_left := rfl

private theorem cell_form (q c : leaf.Rt0Faces) :
    form (RT0Representation.faceSub (decodeFaces q) (decodeFaces c)) =
      (cellNumerator q c : ℝ) / wordScale ^ 2 := by
  unfold form RT0Representation.faceSub decodeFaces decodeWord cellNumerator faceForm
  push_cast
  ring

/-- The exact numerator measures the submitted candidate on the physical cells. -/
theorem mismatch_eq (q c : leaf.Rt0Patch) :
    ‖patchField q - patchField c‖ ^ 2 = (mismatchNumerator q c : ℝ) / squaredDenominator := by
  rw [patchField, patchField, ← faceField_sub, faceField_norm_sq]
  simp only [coarse_row, lower_left_row, lower_right_row, upper_right_row, upper_left_row,
    cell_form, mismatchNumerator, squaredDenominator]
  push_cast
  ring

private theorem witness_pairing (q c : leaf.Rt0Patch) :
    inner ℝ (patchField q - patchField c) RT0BudgetWitness.field =
      (pairingNumerator q c : ℝ) / (24 * wordScale) := by
  unfold patchField
  rw [← faceField_sub]
  change inner ℝ _ (faceField RT0BudgetWitness.faces) = _
  rw [RT0BudgetWitness.faces, faceField_inner_witness]
  simp only [coarse_row, lower_left_row, lower_right_row, upper_right_row, upper_left_row,
    RT0Representation.faceSub,
    decodeFaces, decodeWord, pairingNumerator]
  push_cast
  ring

/-- The signed completed square is the actual dual score of the submitted witness. -/
theorem dual_eq (q c : leaf.Rt0Patch) (a : I32) :
    FiniteComparison.dualLower (patchField q - patchField c) (witness a) =
      (dualNumerator q c a.val : ℝ) / squaredDenominator := by
  rw [FiniteComparison.dualLower, witness, real_inner_smul_right, witness_pairing, norm_smul,
    mul_pow, RT0BudgetWitness.field_norm_sq, mul_one, Real.norm_eq_abs, sq_abs]
  unfold decodeWord dualNumerator squaredDenominator
  push_cast
  ring

/-- The captured score numerator is the completed-square score of the submitted witness. -/
theorem witness_score_eq (q c : leaf.Rt0Patch) (w : leaf.Rt0WeakWitness) :
    FiniteComparison.dualLower (patchField q - patchField c) (submittedWitness w) =
      (scoreNumerator q c w : ℝ) / (15 * squaredDenominator) := by
  have h := RT0WeakWitness.witness_dual_words wordScale (westDifference q c) (eastDifference q c)
    (southDifference q c) (northDifference q c) (nodeWords w)
  rw [patch_difference, submittedWitness]
  unfold decodeNodes
  rw [h, scoreNumerator, squaredDenominator]
  ring

/-- An admitted candidate anchors exactly the weak affine constraints of the prescribed data. -/
theorem weak_affine {d : PatchData} {c : Broken V} (hc : WeakFeasible d c) (v : Broken V) :
    WeakFeasible d v ↔ v - c ∈ weakKernel := by
  rw [RT0Weak.weakKernel_iff]
  unfold WeakFeasible at hc ⊢
  simp only [inner_sub_right, hc, sub_eq_zero]

/-- Relative and witnessed budgets compare against every weak-feasible field for the same data. -/
def MeetsBudget (r : leaf.Rt0RepairRequest) : Prop :=
  let q := patchField r.target
  let c := patchField r.candidate
  match r.budget with
  | .Absolute cap => ‖q - c‖ ^ 2 ≤ (cap.val : ℝ) / squaredDenominator
  | .Relative factor _ =>
    ∀ v, WeakFeasible (decodeData r.data) v → ‖q - c‖ ≤ decodeFactor factor * ‖q - v‖
  | .Witnessed factor _ =>
    ∀ v, WeakFeasible (decodeData r.data) v → ‖q - c‖ ≤ decodeFactor factor * ‖q - v‖

end
end Navier.HangingFaceFluxSource.RT0Repair
