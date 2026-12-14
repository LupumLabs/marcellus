import Navier.XPatchReductionSource.Push

/-! A returned emitted loop visits consecutive native cells and retains the
first refusal. Successful X sums contain precisely the terms it visited. -/

namespace Navier.XPatchReductionSource

open Aeneas Aeneas.Std Result ControlFlow WP
open Navier.Grid3 FaceTable
open NavierXPatchReductionSource
open cartesian.stokes3 (Stokes3Budget)
open cartesian.stokes3.stress.patch (PatchTraction3Error)
open cartesian.stokes3.stress.patch.arithmetic (Interval)
open cartesian.stokes3.stress.patch.reduction (PreparedPatch)
open Navier.PeriodicPatchTractionSource.SharedArithmetic (intDenote)

set_option autoImplicit false

noncomputable section

private abbrev LoopOutput := Stokes3Budget × Interval × Interval × Interval × Option PatchTraction3Error

private abbrev call (self : PreparedPatch) (cell : Usize) (budget : Stokes3Budget)
    (sums : Sums) (refused : Option PatchTraction3Error) : Result LoopOutput :=
  PreparedPatch.evaluate_loop self budget sums.1 sums.2.1 sums.2.2 self.grid.layout.cells cell refused

private abbrev body (self : PreparedPatch) (cell : Usize) (budget : Stokes3Budget)
    (sums : Sums) (refused : Option PatchTraction3Error) :=
  PreparedPatch.evaluate_loop.body self self.grid.layout.cells budget sums.1 sums.2.1 sums.2.2 cell refused

private theorem unroll (self : PreparedPatch) (cell : Usize) (budget : Stokes3Budget)
    (sums : Sums) (refused : Option PatchTraction3Error) :
    call self cell budget sums refused = match body self cell budget sums refused with
      | .ok (.cont (next, x, y, z, cursor, status)) => call self cursor next (x, y, z) status
      | .ok (.done output) => ok output
      | .fail error => .fail error
      | .div => .div := by
  unfold call PreparedPatch.evaluate_loop
  rw (occs := [1]) [loop.eq_def]
  simp only [body]
  cases PreparedPatch.evaluate_loop.body self self.grid.layout.cells budget sums.1 sums.2.1 sums.2.2 cell refused with
  | fail error => rfl
  | div => rfl
  | ok flow =>
    cases flow with
    | done result => rfl
    | cont state =>
      rcases state with ⟨budget, x, y, z, cursor, status⟩
      rfl

private theorem at_end (self : PreparedPatch) (cell : Usize) (budget : Stokes3Budget)
    (sums : Sums) (refused : Option PatchTraction3Error) (endReached : ¬ cell < self.grid.layout.cells) :
    call self cell budget sums refused = ok (budget, sums.1, sums.2.1, sums.2.2, refused) := by
  rw [unroll]
  simp only [body, PreparedPatch.evaluate_loop.body, if_neg endReached]

private theorem advance_word {cell count : Usize} (active : cell < count) :
    ∃ next, cell + 1#usize = ok next ∧ next.val = cell.val + 1 := by
  have bound : cell.val + (1#usize).val ≤ Usize.max := by scalar_tac
  obtain ⟨next, increment, value⟩ := spec_imp_exists (Usize.add_spec (x := cell) (y := 1#usize) bound)
  exact ⟨next, increment, by simpa using value⟩

/-- Each `advanced` constructor records one actual successful cell, followed
by the next native index. Refusal keeps the last sums and returned budget. -/
inductive Prefix (prepared : PreparedPatch) :
    Usize → Stokes3Budget → Sums → Stokes3Budget → Sums → Option PatchTraction3Error → Prop where
  | finished (cell : Usize) (budget : Stokes3Budget) (sums : Sums)
      (endReached : prepared.grid.layout.cells ≤ cell) : Prefix prepared cell budget sums budget sums none
  | refused (cell : Usize) (budget after : Stokes3Budget) (sums : Sums) (reason : PatchTraction3Error)
      (active : cell < prepared.grid.layout.cells)
      (called : PreparedPatch.push_cell prepared sums cell budget = ok (.Err reason, after)) :
      Prefix prepared cell budget sums after sums (some reason)
  | advanced (cell next : Usize) (budget after final : Stokes3Budget) (sums added out : Sums)
      (status : Option PatchTraction3Error) (active : cell < prepared.grid.layout.cells)
      (called : PreparedPatch.push_cell prepared sums cell budget = ok (.Ok added, after))
      (increment : cell + 1#usize = ok next) (value : next.val = cell.val + 1)
      (rest : Prefix prepared next after added final out status) : Prefix prepared cell budget sums final out status

/-- Recover the actual consecutive successful prefix and first refusal from
an ordinary loop return. The initial refusal flag is clear. -/
theorem evaluate_loop_trace (self : PreparedPatch) (cell : Usize) (budget final : Stokes3Budget)
    (sums out : Sums) (status : Option PatchTraction3Error)
    (actual : PreparedPatch.evaluate_loop self budget sums.1 sums.2.1 sums.2.2 self.grid.layout.cells cell none =
      ok (final, out.1, out.2.1, out.2.2, status)) : Prefix self cell budget sums final out status := by
  have byRank : ∀ rank : Nat, ∀ (atCell : Usize) (remaining : Stokes3Budget) (prior : Sums),
      self.grid.layout.cells.val - atCell.val = rank →
      call self atCell remaining prior none = ok (final, out.1, out.2.1, out.2.2, status) →
      Prefix self atCell remaining prior final out status := by
    intro rank
    induction rank using Nat.strong_induction_on with
    | h rank smaller =>
      intro atCell remaining prior rankEq called
      by_cases active : atCell < self.grid.layout.cells
      · rw [unroll] at called
        cases event : PreparedPatch.push_cell self prior atCell remaining with
        | fail error =>
          simp only [body, PreparedPatch.evaluate_loop.body, if_pos active, event] at called
          cases called
        | div =>
          simp only [body, PreparedPatch.evaluate_loop.body, if_pos active, event] at called
          cases called
        | ok next =>
          obtain ⟨returned, after⟩ := next
          cases returned with
          | Err error =>
            have step : body self atCell remaining prior none =
                ok (.cont (after, prior.1, prior.2.1, prior.2.2, self.grid.layout.cells, some error)) := by
              simp only [body, PreparedPatch.evaluate_loop.body, if_pos active, event, bind_tc_ok]
              rfl
            rw [step] at called
            change call self self.grid.layout.cells after prior (some error) = _ at called
            rw [at_end self _ _ _ _ (lt_irrefl _)] at called
            have same := Result.ok.inj called
            have afterEq : after = final := congrArg Prod.fst same
            have sumsEq : prior = out := congrArg (fun result => (result.2.1, result.2.2.1, result.2.2.2.1)) same
            have statusEq : some error = status := congrArg (fun result => result.2.2.2.2) same
            subst final out status
            exact Prefix.refused _ _ _ _ _ active event
          | Ok added =>
            obtain ⟨advanced, increment, value⟩ := advance_word active
            have step : body self atCell remaining prior none =
                ok (.cont (after, added.1, added.2.1, added.2.2, advanced, none)) := by
              simp only [body, PreparedPatch.evaluate_loop.body, if_pos active, event, bind_tc_ok, increment]
              rcases added with ⟨x, y, z⟩
              rfl
            rw [step] at called
            have activeValue : atCell.val < self.grid.layout.cells.val := active
            have less : self.grid.layout.cells.val - advanced.val < rank := by omega
            exact Prefix.advanced _ _ _ _ _ _ _ _ _ active event increment value
              (smaller _ less advanced after added rfl called)
      · rw [at_end self _ _ _ _ active] at called
        have same := Result.ok.inj called
        have afterEq : remaining = final := congrArg Prod.fst same
        have sumsEq : prior = out := congrArg (fun result => (result.2.1, result.2.2.1, result.2.2.2.1)) same
        have statusEq : none = status := congrArg (fun result => result.2.2.2.2) same
        subst final out status
        exact Prefix.finished _ _ _ (le_of_not_gt active)
  exact byRank _ cell budget sums rfl actual

/-- Exact term calls for the visited source cell suffix, in its native order. -/
def CellTerm (self : PreparedPatch) (fit : XInputs self) (cell : Cells self.grid.layout) (term : Interval) : Prop :=
  cartesian.stokes3.stress.patch.kernel.term (sampleX self fit cell) self.lengths (weightsX self fit cell) = ok (.Ok term)

private theorem prefix_sums (self : PreparedPatch) (fit : XInputs self) (cell : Usize)
    (budget final : Stokes3Budget) (sums out : Sums) (status : Option PatchTraction3Error)
    (ran : Prefix self cell budget sums final out status) (clear : status = none) :
    ∃ terms, List.Forall₂ (CellTerm self fit) ((List.finRange self.grid.layout.cells.val).drop cell.val) terms ∧
      intDenote out.1.lower = intDenote sums.1.lower + (terms.map (fun term => intDenote term.lower)).sum ∧
      intDenote out.1.upper = intDenote sums.1.upper + (terms.map (fun term => intDenote term.upper)).sum := by
  induction ran with
  | finished cell budget sums endReached =>
    have count_le : self.grid.layout.cells.val ≤ cell.val := endReached
    have noneLeft : (List.finRange self.grid.layout.cells.val).drop cell.val = [] :=
      List.drop_eq_nil_of_le (by simpa only [List.length_finRange] using count_le)
    rw [noneLeft]
    exact ⟨[], List.Forall₂.nil, by simp, by simp⟩
  | refused cell budget after sums reason active called => cases clear
  | advanced cell next budget after final sums added out status active called increment value rest induction =>
    have inside : cell.val < self.grid.layout.cells.val := active
    let current : Cells self.grid.layout := ⟨cell.val, inside⟩
    have sourceWord : wordOfFin self.grid.layout.cells current = cell := UScalar.eq_of_val_eq (wordOfFin_val _ _)
    have actual := push_cell_successful self fit current sums added budget after (sourceWord.symm ▸ called)
    obtain ⟨term, _, _, termCalled, _, lo, hi⟩ := actual
    obtain ⟨later, remaining, laterLo, laterHi⟩ := induction clear
    have order : (List.finRange self.grid.layout.cells.val).drop cell.val =
        current :: (List.finRange self.grid.layout.cells.val).drop next.val := by
      rw [List.drop_eq_getElem_cons (by simpa only [List.length_finRange] using inside),
        List.getElem_finRange, value]
      rfl
    rw [order]
    refine ⟨term :: later, List.Forall₂.cons termCalled remaining, ?_, ?_⟩
    · simp only [List.map_cons, List.sum_cons]
      rw [laterLo, lo, add_assoc]
    · simp only [List.map_cons, List.sum_cons]
      rw [laterHi, hi, add_assoc]

/-- A successful actual loop adds exactly the native diagonal-X terms in
cell order. The caller's initial cursor is explicit. -/
theorem evaluate_loop_sums (self : PreparedPatch) (fit : XInputs self) (cell : Usize)
    (budget final : Stokes3Budget) (sums out : Sums)
    (actual : PreparedPatch.evaluate_loop self budget sums.1 sums.2.1 sums.2.2 self.grid.layout.cells cell none =
      ok (final, out.1, out.2.1, out.2.2, none)) :
    ∃ terms, List.Forall₂ (CellTerm self fit) ((List.finRange self.grid.layout.cells.val).drop cell.val) terms ∧
      intDenote out.1.lower = intDenote sums.1.lower + (terms.map (fun term => intDenote term.lower)).sum ∧
      intDenote out.1.upper = intDenote sums.1.upper + (terms.map (fun term => intDenote term.upper)).sum :=
  prefix_sums self fit cell budget final sums out none
    (evaluate_loop_trace self cell budget final sums out none actual) rfl

end
end Navier.XPatchReductionSource

/-- info: 'Navier.XPatchReductionSource.evaluate_loop_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.XPatchReductionSource.evaluate_loop_trace

/-- info: 'Navier.XPatchReductionSource.evaluate_loop_sums' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.XPatchReductionSource.evaluate_loop_sums
