import Navier.XPatchPressureScanCapture.Funs
import Navier.XPatchPressureScanCapture.RealIntervals

open Aeneas Aeneas.Std Result ControlFlow WP
open NavierXPatchPressureScanCapture
open cartesian.stokes3 (Stokes3Budget)
open cartesian.stokes3.certificate.patch_pressure
open NavierStokes3DyadicShiftCapture (NormalizedWord value)

namespace Navier.XPatchPressureScanCapture

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

noncomputable section

def UpperPair (a : Array Enclosure 2#usize) (defect residual : ℝ) : Prop :=
  ∃ e p, a = Array.make 2#usize [e, p] ∧ SumUpper e defect ∧ SumUpper p residual

private abbrev ScanError := cartesian.stokes3.certificate.patch_pressure.Error

private theorem unroll (inputs : PatchInputs) (coefficients : Array Enclosure 3#usize)
    (area mean : Enclosure) (budget : Stokes3Budget) (sums : Array Enclosure 2#usize)
    (cell : Usize) (refused : Option ScanError) :
    squared_sums_loop inputs coefficients area mean budget sums cell refused =
      match squared_sums_loop.body inputs coefficients area mean budget sums cell refused with
      | .ok (.cont (after, values, cursor, status)) =>
        squared_sums_loop inputs coefficients area mean after values cursor status
      | .ok (.done result) => ok result
      | .fail error => .fail error
      | .div => .div := by
  unfold squared_sums_loop
  rw (occs := [1]) [loop.eq_def]
  dsimp only
  cases squared_sums_loop.body inputs coefficients area mean budget sums cell refused with
  | fail error => rfl
  | div => rfl
  | ok flow =>
    cases flow with
    | done result => rfl
    | cont state =>
      rcases state with ⟨after, values, cursor, status⟩
      rfl

private theorem finished (inputs : PatchInputs) (coefficients : Array Enclosure 3#usize)
    (area mean : Enclosure) (budget : Stokes3Budget) (sums : Array Enclosure 2#usize)
    (cell : Usize) (refused : Option ScanError) (exhausted : ¬cell < inputs.cells) :
    squared_sums_loop inputs coefficients area mean budget sums cell refused =
      ok (budget, sums, refused) := by
  rw [unroll]
  simp only [squared_sums_loop.body, if_neg exhausted]

private def remaining {n : Nat} (terms : Fin n → ℝ) (cursor : Nat) : ℝ :=
  ∑ i, if cursor ≤ i.val then terms i else 0

private theorem remaining_start {n : Nat} (f : Fin n → ℝ) :
    remaining f 0 = ∑ i, f i := by simp [remaining]

private theorem remaining_end {n : Nat} (terms : Fin n → ℝ) {cursor : Nat} (endAt : n ≤ cursor) :
    remaining terms cursor = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  exact if_neg (by have := i.isLt; omega)

private theorem remaining_advance {n : Nat} (terms : Fin n → ℝ) (i : Fin n) :
    remaining terms i.val = terms i + remaining terms (i.val + 1) := by
  unfold remaining
  have alone : (∑ j, if i = j then terms j else 0) = terms i := by simp
  rw [← alone, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases same : i = j
  · subst j
    simp
  · have different : i.val ≠ j.val := fun eq => same (Fin.ext eq)
    by_cases later : i.val < j.val
    · simp [same, later.le, show i.val + 1 ≤ j.val by omega]
    · simp [same, show ¬i.val ≤ j.val by omega, show ¬i.val + 1 ≤ j.val by omega]

/-- The cell obligation applies only to a successful emitted step, with its
own borrowed inputs, consecutive cell cursor and updated native budget. -/
def CellUpper (inputs : PatchInputs) (coefficients : Array Enclosure 3#usize)
    (area mean : Enclosure) (defect residual : Fin inputs.cells.val → ℝ) : Prop :=
  ∀ (cell : Usize) (inside : cell.val < inputs.cells.val) (budget after : Stokes3Budget)
    (sums out : Array Enclosure 2#usize) (e p : ℝ),
    UpperPair sums e p →
    push_cell inputs coefficients area mean cell sums budget = ok (.Ok out, after) →
    UpperPair out (e + defect ⟨cell.val, inside⟩ ^ 2) (p + residual ⟨cell.val, inside⟩ ^ 2)

private theorem loop_upper (inputs : PatchInputs) (coefficients : Array Enclosure 3#usize)
    (area mean : Enclosure) (defect residual : Fin inputs.cells.val → ℝ)
    (cellUpper : CellUpper inputs coefficients area mean defect residual)
    (cursor : Usize) (budget final : Stokes3Budget) (sums out : Array Enclosure 2#usize)
    (e p : ℝ) (prior : UpperPair sums e p)
    (actual : squared_sums_loop inputs coefficients area mean budget sums cursor none =
      ok (final, out, none)) :
    UpperPair out (e + remaining (fun i => defect i ^ 2) cursor.val)
      (p + remaining (fun i => residual i ^ 2) cursor.val) := by
  have ranked : ∀ rank : Nat, ∀ (cell : Usize) (before : Stokes3Budget)
      (old : Array Enclosure 2#usize) (e p : ℝ),
      inputs.cells.val - cell.val = rank → UpperPair old e p →
      squared_sums_loop inputs coefficients area mean before old cell none = ok (final, out, none) →
      UpperPair out (e + remaining (fun i => defect i ^ 2) cell.val)
        (p + remaining (fun i => residual i ^ 2) cell.val) := by
    intro rank
    induction rank using Nat.strong_induction_on with
    | h rank smaller =>
      intro cell before old e p rankEq prior actual
      by_cases active : cell < inputs.cells
      · rw [unroll] at actual
        cases event : push_cell inputs coefficients area mean cell old before with
        | fail error =>
          simp only [squared_sums_loop.body, if_pos active, event] at actual
          cases actual
        | div =>
          simp only [squared_sums_loop.body, if_pos active, event] at actual
          cases actual
        | ok pair =>
          rcases pair with ⟨status, after⟩
          cases status with
          | Err reason =>
            have terminal : squared_sums_loop.body inputs coefficients area mean before old cell none =
                ok (.cont (after, old, inputs.cells, some reason)) := by
              simp only [squared_sums_loop.body, if_pos active, event, bind_tc_ok]
              rfl
            rw [terminal] at actual
            change squared_sums_loop inputs coefficients area mean after old inputs.cells
              (some reason) = _ at actual
            rw [finished inputs _ _ _ _ _ _ _ (lt_irrefl _)] at actual
            cases actual
          | Ok updated =>
            obtain ⟨next, increment, nextValue⟩ := spec_imp_exists
              (Usize.add_spec (x := cell) (y := 1#usize) (by scalar_tac))
            have step : squared_sums_loop.body inputs coefficients area mean before old cell none =
                ok (.cont (after, updated, next, none)) := by
              simp only [squared_sums_loop.body, if_pos active, event, bind_tc_ok, increment]
              rfl
            rw [step] at actual
            have inside : cell.val < inputs.cells.val := active
            have nextIndex : next.val = cell.val + 1 := by scalar_tac
            have decreases : inputs.cells.val - next.val < rank := by omega
            have advanced := cellUpper cell inside before after old updated e p prior event
            have rest := smaller _ decreases next after updated _ _ rfl advanced actual
            rw [nextIndex] at rest
            simpa only [remaining_advance (fun i => defect i ^ 2) ⟨cell.val, inside⟩,
              remaining_advance (fun i => residual i ^ 2) ⟨cell.val, inside⟩, add_assoc] using rest
      · rw [finished inputs _ _ _ _ _ _ _ active] at actual
        have same : old = out := congrArg (fun v => v.2.1) (Result.ok.inj actual)
        subst old
        have exhausted : inputs.cells.val ≤ cell.val := le_of_not_gt active
        simpa only [remaining_end _ exhausted, add_zero] using prior
  exact ranked _ cursor budget sums e p rfl prior actual

private abbrev zero := cartesian.stokes3.certificate.dyadic.Enclosure.ZERO

private theorem zero_upper : UpperPair (Array.repeat 2#usize zero) 0 0 := by
  have norm : SumUpper zero 0 := by
    unfold zero cartesian.stokes3.certificate.dyadic.Enclosure.ZERO
      NavierXPatchPressureLaplacianCapture.cartesian.stokes3.certificate.dyadic.Enclosure.ZERO
    simp [NavierXPatchPressureLaplacianCapture.cartesian.stokes3.certificate.dyadic.Dyadic.ZERO,
      NavierStokes3DyadicProductCapture.cartesian.stokes3.certificate.dyadic.Dyadic.ZERO,
      NormalizedWord, value, SumUpper, NavierStokes3DyadicProductCapture.NormalizedEndpoints]
  exact ⟨zero, zero, rfl, norm, norm⟩

/-- A successful emitted scan has both ordered square totals and no refused
prefix. The local CellUpper premise is the actual native row obligation. -/
theorem squared_sums_upper (inputs : PatchInputs) (coefficients : Array Enclosure 3#usize)
    (area mean : Enclosure) (defect residual : Fin inputs.cells.val → ℝ)
    (cellUpper : CellUpper inputs coefficients area mean defect residual)
    (budget final : Stokes3Budget) (out : Array Enclosure 2#usize)
    (actual : squared_sums inputs coefficients area mean budget = ok (.Ok out, final)) :
    UpperPair out (∑ i, defect i ^ 2) (∑ i, residual i ^ 2) := by
  unfold squared_sums at actual
  dsimp only at actual
  cases ran : squared_sums_loop inputs coefficients area mean budget
      (Array.repeat 2#usize zero) 0#usize none with
  | fail error =>
    rw [ran] at actual
    cases actual
  | div =>
    rw [ran] at actual
    cases actual
  | ok result =>
    rcases result with ⟨after, sums, refused⟩
    rw [ran] at actual
    cases refused with
    | some reason => cases actual
    | none =>
      have outputEq : sums = out := core.result.Result.Ok.inj
        (congrArg Prod.fst (Result.ok.inj actual))
      have budgetEq : after = final := congrArg Prod.snd (Result.ok.inj actual)
      subst after sums
      have bound := loop_upper inputs coefficients area mean defect residual cellUpper
        0#usize budget final _ out 0 0 zero_upper ran
      simpa only [UScalar.ofNatCore_val_eq, remaining_start, zero_add] using bound

end

end Navier.XPatchPressureScanCapture

/-- info: 'Navier.XPatchPressureScanCapture.squared_sums_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.XPatchPressureScanCapture.squared_sums_upper
