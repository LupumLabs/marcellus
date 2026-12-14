import Navier.XPatchPressureScanCapture.Centered
import Navier.XPatchPressureScanCapture.Traversal

open Aeneas Aeneas.Std Result
open NavierXPatchPressureScanCapture
open cartesian.stokes3 (Stokes3Budget)
open cartesian.grid3 (Axis3)
open cartesian.stokes3.certificate.patch_pressure
open Navier.Grid3 (AdmittedIntegerLayout)
open Navier.Grid3.FaceTable (Cells wordOfFin wordOfFin_val)
open Navier.XPatchPressureLaplacianCapture (FieldLengths Represents RepresentsPair stencil residualAt dualAt
  laplacians_outward)

namespace Navier.XPatchPressureScanCapture

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

noncomputable section

def CoefficientBounds (a : Array Enclosure 3#usize) (c : Axis3 → ℚ) : Prop :=
  ∃ x y z, a = Array.make 3#usize [x, y, z] ∧
    Represents x (c .X) ∧ Represents y (c .Y) ∧ Represents z (c .Z)

private theorem bind_ok {T U : Type} (call : Result T) (next : T → Result U) (out : U)
    (actual : (do let returned ← call; next returned) = ok out) :
    ∃ returned, call = ok returned ∧ next returned = ok out := by
  cases call with
  | fail error => cases actual
  | div => cases actual
  | ok returned => exact ⟨returned, rfl, actual⟩

private theorem branch_ok {T E : Type} (item : T) :
    core.result.Result.Insts.CoreOpsTry.branch (.Ok item : core.result.Result T E) =
      ok (.Continue item) := rfl

private theorem pair_first {T : Type} (x y : T) :
    Array.index_usize (Array.make 2#usize [x,y]) 0#usize = ok x := rfl

private theorem pair_second {T : Type} (x y : T) :
    Array.index_usize (Array.make 2#usize [x,y]) 1#usize = ok y := rfl

/-- A successful native cell pays two work credits and updates each of the
distinct square ceilings using the corresponding actual signed value. -/
theorem push_real (inputs : PatchInputs) (tables : TablesFit inputs)
    (layout : AdmittedIntegerLayout inputs.grid.layout) (fields : FieldLengths inputs.grid inputs.fields)
    (coefficients : Array Enclosure 3#usize) (c : Axis3 → ℚ)
    (coefficientBounds : CoefficientBounds coefficients c)
    (factors : Cells inputs.grid.layout → ℝ × ℝ × ℝ)
    (weights : FactorBounds inputs tables layout factors)
    (area mean : Enclosure) (a m : ℝ) (areaRep : RepresentsReal area a)
    (meanRep : RepresentsReal mean m) (cell : Cells inputs.grid.layout)
    (budget after : Stokes3Budget) (sums out : Array Enclosure 2#usize) (e p : ℝ)
    (prior : UpperPair sums e p)
    (actual : push_cell inputs coefficients area mean (wordOfFin inputs.grid.layout.cells cell)
      sums budget = ok (.Ok out, after)) :
    let r := (stencil inputs.grid layout c (residualAt fields) cell : ℝ)
    let lw := (stencil inputs.grid layout c (dualAt fields) cell : ℝ)
    let row := centeredFactor inputs.patch.orientation a m (factors cell)
    UpperPair out (e + (row - lw) ^ 2) (p + r ^ 2) ∧
      Stokes3Budget.charge budget 2#usize = ok (.Ok (), after) := by
  let index := wordOfFin inputs.grid.layout.cells cell
  obtain ⟨x, y, z, rfl, xRep, yRep, zRep⟩ := coefficientBounds
  obtain ⟨defect, residual, rfl, ePrior, pPrior⟩ := prior
  change push_cell inputs _ area mean index _ budget = _ at actual
  unfold push_cell at actual
  simp only [pair_first, pair_second, bind_tc_ok] at actual
  obtain ⟨debit, debitCall, actual⟩ := bind_ok (Stokes3Budget.charge budget 2#usize) _ _ actual
  rcases debit with ⟨debit, spent⟩
  cases debit
  case Err reason => cases actual
  case' Ok credited => skip
  obtain ⟨status, stencilCall, actual⟩ := bind_ok
    (laplacians inputs.grid (Array.make 3#usize [x,y,z]) inputs.fields index) _ _ actual
  cases status
  case Err reason => cases actual
  case' Ok both => simp only [branch_ok, bind_tc_ok] at actual
  obtain ⟨lapR, lapW, rfl, lapRRep, lapWRep⟩ :=
    laplacians_outward fields layout cell c xRep yRep zRep both stencilCall
  simp only [pair_first, pair_second, bind_tc_ok] at actual
  obtain ⟨status, centeredCall, actual⟩ := bind_ok (centered_row inputs area mean index) _ _ actual
  cases status
  case Err reason => cases actual
  case' Ok row => simp only [branch_ok, bind_tc_ok] at actual
  have rowRep := centered_row_real inputs tables layout cell factors weights area mean row a m
    areaRep meanRep centeredCall
  obtain ⟨status, defectCall, actual⟩ :=
    bind_ok (cartesian.stokes3.certificate.dyadic.Enclosure.subtract row lapW) _ _ actual
  cases status
  case Err reason => cases actual
  case' Ok discrepancy => simp only [branch_ok, bind_tc_ok] at actual
  have discrepancyRep := subtract_real rowRep (represents_cast lapWRep) defectCall
  obtain ⟨status, eCall, actual⟩ := bind_ok (add_square defect discrepancy) _ _ actual
  cases status
  case Err reason => cases actual
  case' Ok eNext => simp only [branch_ok, bind_tc_ok] at actual
  obtain ⟨status, pCall, actual⟩ := bind_ok (add_square residual lapR) _ _ actual
  cases status with
  | Err reason => cases actual
  | Ok pNext =>
    have returned := Result.ok.inj actual
    have outputEq := core.result.Result.Ok.inj (congrArg Prod.fst returned)
    have budgetEq : spent = after := congrArg Prod.snd returned
    subst spent
    cases credited
    exact ⟨⟨eNext,pNext,outputEq.symm,
      add_square_upper ePrior discrepancyRep eCall,
      add_square_upper pPrior (represents_cast lapRRep) pCall⟩, debitCall⟩

def layoutCell (inputs : PatchInputs) (count : inputs.cells = inputs.grid.layout.cells) :
    Fin inputs.cells.val → Cells inputs.grid.layout :=
  fun i => ⟨i.val, by rw [← count]; exact i.isLt⟩

/-- The source row proof discharges the two ordered cell obligations in the
actual scan. The remaining interval inputs describe the supplied area and mean. -/
theorem scan_real (inputs : PatchInputs) (count : inputs.cells = inputs.grid.layout.cells)
    (tables : TablesFit inputs) (layout : AdmittedIntegerLayout inputs.grid.layout)
    (fields : FieldLengths inputs.grid inputs.fields) (coefficients : Array Enclosure 3#usize)
    (c : Axis3 → ℚ) (coefficientBounds : CoefficientBounds coefficients c)
    (factors : Cells inputs.grid.layout → ℝ × ℝ × ℝ)
    (weights : FactorBounds inputs tables layout factors) (area mean : Enclosure)
    (a m : ℝ) (areaRep : RepresentsReal area a) (meanRep : RepresentsReal mean m)
    (budget after : Stokes3Budget) (out : Array Enclosure 2#usize)
    (actual : squared_sums inputs coefficients area mean budget = ok (.Ok out, after)) :
    let r := fun i => (stencil inputs.grid layout c (residualAt fields) (layoutCell inputs count i) : ℝ)
    let d := fun i =>
      let cell := layoutCell inputs count i
      centeredFactor inputs.patch.orientation a m (factors cell) -
        (stencil inputs.grid layout c (dualAt fields) cell : ℝ)
    UpperPair out (∑ i, d i ^ 2) (∑ i, r i ^ 2) := by
  dsimp only
  refine squared_sums_upper inputs coefficients area mean _ _ ?_ budget after out actual
  intro cell inside before spent sums result e p prior called
  let gridCell := layoutCell inputs count ⟨cell.val, inside⟩
  have word : wordOfFin inputs.grid.layout.cells gridCell = cell := by
    apply UScalar.eq_of_val_eq
    simp only [wordOfFin_val, gridCell, layoutCell]
  have step := push_real inputs tables layout fields coefficients c coefficientBounds factors weights
    area mean a m areaRep meanRep gridCell before spent sums result e p prior (word.symm ▸ called)
  exact step.1

end

end Navier.XPatchPressureScanCapture

/-- info: 'Navier.XPatchPressureScanCapture.scan_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.XPatchPressureScanCapture.scan_real
