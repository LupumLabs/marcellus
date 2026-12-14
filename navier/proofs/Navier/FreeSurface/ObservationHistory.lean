import Navier.FreeSurface.ObservationAccumulation
import Navier.FreeSurface.ObservationShutter

/-! Complete ordered source history of the privately owned observing wrapper. -/

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceObservationSource

namespace Navier.FreeSurface.ObservationHistory

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

private instance : Inhabited free_surface.observation.CellMass := ⟨⟨0#u32, 0#u32⟩⟩

def cellAt (shutter : free_surface.observation.Shutter) (i : ℕ) : free_surface.observation.CellMass :=
  shutter.cells.val[i]!

def chargeSum (receipts : List free_surface.CellReceipt) (field : free_surface.CellCharge → ℕ) : ℕ :=
  (receipts.map (fun r => field r.charge)).sum

noncomputable def phaseSum (shutter : free_surface.observation.Shutter) (offset : ℕ) :
    List free_surface.CellReceipt → Fin 2 → ℤ
  | [], _ => 0
  | receipt :: receipts, i => ObservationAccumulation.phaseIncrement receipt.reconstruction
      (cellAt shutter offset).covered i + phaseSum shutter (offset + 1) receipts i

theorem phaseSum_eq_fin (shutter : free_surface.observation.Shutter) (offset : ℕ)
    (receipts : List free_surface.CellReceipt) (phase : Fin 2) :
    phaseSum shutter offset receipts phase =
      ∑ i : Fin receipts.length, ObservationAccumulation.phaseIncrement receipts[i.val].reconstruction
        (cellAt shutter (offset + i.val)).covered phase := by
  induction receipts generalizing offset with
  | nil => simp [phaseSum]
  | cons receipt receipts ih =>
    simp only [List.length_cons]
    rw [phaseSum, Fin.sum_univ_succ, ih]
    simp only [Fin.val_zero, List.getElem_cons_zero, Nat.add_zero, Fin.val_succ, List.getElem_cons_succ]
    simp only [Nat.add_assoc, Nat.add_comm 1]

theorem shutter_mass_sum (cells : Slice free_surface.observation.CellMass)
    (shutter : free_surface.observation.Shutter)
    (actual : free_surface.observation.Shutter.new cells = ok (.Ok shutter)) :
    (∑ i : Fin shutter.length.val, (cellAt shutter i.val).original.val) = shutter.original.val ∧
    (∑ i : Fin shutter.length.val, (cellAt shutter i.val).covered.val) = shutter.covered.val := by
  have admitted := ObservationShutter.new_success cells shutter actual
  have length : shutter.length.val = cells.length := by simpa only [Slice.len_val] using congrArg UScalar.val admitted.length_eq
  constructor
  · calc
      _ = ∑ i ∈ Finset.range shutter.length.val, (cellAt shutter i).original.val :=
        Fin.sum_univ_eq_sum_range _ _
      _ = ObservationShutter.massSum cells cells.length ObservationShutter.originalWord := by
        rw [length]
        apply Finset.sum_congr rfl
        intro i inside
        simp only [cellAt, admitted.cells_eq i (Finset.mem_range.mp inside),
          ObservationShutter.originalWord]
      _ = _ := admitted.original.symm
  · calc
      _ = ∑ i ∈ Finset.range shutter.length.val, (cellAt shutter i).covered.val :=
        Fin.sum_univ_eq_sum_range _ _
      _ = ObservationShutter.massSum cells cells.length ObservationShutter.coveredWord := by
        rw [length]
        apply Finset.sum_congr rfl
        intro i inside
        simp only [cellAt, admitted.cells_eq i (Finset.mem_range.mp inside),
          ObservationShutter.coveredWord]
      _ = _ := admitted.covered.symm

structure Meaning (history final : Observation.History) (receipts : List free_surface.CellReceipt) : Prop where
  start : final.start = history.start
  shutter : final.shutter = history.shutter
  completed : final.completed.val = history.completed.val + receipts.length
  forcing : final.accumulation.forcing_q80.val = history.accumulation.forcing_q80.val +
    chargeSum receipts (fun c => c.forcing_squared.val)
  residual : final.accumulation.residual_q80.val = history.accumulation.residual_q80.val +
    chargeSum receipts (fun c => c.residual_squared.val)
  kinematic : final.accumulation.kinematic_q64.val = history.accumulation.kinematic_q64.val +
    chargeSum receipts (fun c => c.kinematic.val)
  jump : final.accumulation.jump_q64.val = history.accumulation.jump_q64.val +
    chargeSum receipts (fun c => c.jump.val)
  phase0 : Word.signedValue final.accumulation.phase0 = Word.signedValue history.accumulation.phase0 +
    phaseSum history.shutter history.completed.val receipts 0
  phase1 : Word.signedValue final.accumulation.phase1 = Word.signedValue history.accumulation.phase1 +
    phaseSum history.shutter history.completed.val receipts 1
  height_monotone : history.accumulation.height_q32.val ≤ final.accumulation.height_q32.val
  height_start : ∀ r ∈ receipts, ObservationAccumulation.heightMagnitude r.reconstruction.eta_start ≤
    final.accumulation.height_q32.val * 2 ^ 12
  height_end : ∀ r ∈ receipts, ObservationAccumulation.heightMagnitude r.reconstruction.eta_end ≤
    final.accumulation.height_q32.val * 2 ^ 12
  first_preserved : 0 < history.completed.val →
    final.accumulation.first_jump_q64 = history.accumulation.first_jump_q64

/-- An actual successful wrapper execution determines its entire retained prefix:
the fixed shutter, nonwrapping cut, phase numerator, exact source charges and
endpoint height enclosure. No packet sequence is used as a history identity. -/
theorem executed_meaning {history final : Observation.History}
    {budget remaining : free_surface.UpdateBudget} {packets : List (Slice Std.U8)}
    {receipts : List free_surface.CellReceipt}
    (execution : Observation.Executed history budget packets receipts final remaining)
    (bounded : history.shutter.length.val ≤ 513) : Meaning history final receipts := by
  induction execution with
  | nil history budget =>
    refine ⟨rfl, rfl, by simp, ?_, ?_, ?_, ?_, ?_, ?_, le_rfl, ?_, ?_, fun _ => rfl⟩
    all_goals simp [chargeSum, phaseSum]
  | @cons history after final budget debit remaining bytes packets receipt receipts actual _ _ ih =>
    obtain ⟨_, start, shutter, count, prepared, cell, read, record, reconstruction, charge⟩ :=
      Observation.advance_success _ _ _ _ _ _ actual
    have room : history.completed.val < history.shutter.length.val := by
      by_contra full
      have refused := Observation.full_refusal history bytes budget (by scalar_tac)
      rw [actual] at refused
      cases refused
    have slot : history.completed.val < history.shutter.cells.length := by
      have := history.shutter.cells.property
      scalar_tac
    obtain ⟨entry, called, entryEq⟩ := spec_imp_exists
      (Array.index_usize_spec history.shutter.cells history.completed slot)
    rw [read] at called
    cases called
    have cellEq : cell = cellAt history.shutter history.completed.val := by
      simpa only [cellAt, getElem!_pos history.shutter.cells.val history.completed.val slot] using entryEq
    have step := ObservationAccumulation.record_success _ _ _ _ _ _ record
    rw [← reconstruction, ← charge, cellEq] at step
    have tail := ih (by simpa only [shutter] using bounded)
    refine ⟨tail.start.trans start, tail.shutter.trans shutter, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      step.height_monotone.trans tail.height_monotone, ?_, ?_, ?_⟩
    · simp only [List.length_cons]
      have := tail.completed
      omega
    · rw [tail.forcing, step.forcing]
      simp only [chargeSum, List.map_cons, List.sum_cons, Nat.add_assoc]
    · rw [tail.residual, step.residual]
      simp only [chargeSum, List.map_cons, List.sum_cons, Nat.add_assoc]
    · rw [tail.kinematic, step.kinematic]
      simp only [chargeSum, List.map_cons, List.sum_cons, Nat.add_assoc]
    · rw [tail.jump, step.jump]
      simp only [chargeSum, List.map_cons, List.sum_cons, Nat.add_assoc]
    · rw [tail.phase0, step.phase0]
      simp only [phaseSum, shutter, count]
      omega
    · rw [tail.phase1, step.phase1]
      simp only [phaseSum, shutter, count]
      omega
    · intro r membership
      rcases List.mem_cons.mp membership with same | rest
      · subst r
        exact step.height_start.trans (Nat.mul_le_mul_right _ tail.height_monotone)
      · exact tail.height_start r rest
    · intro r membership
      rcases List.mem_cons.mp membership with same | rest
      · subst r
        exact step.height_end.trans (Nat.mul_le_mul_right _ tail.height_monotone)
      · exact tail.height_end r rest
    · intro positive
      rw [tail.first_preserved (by omega), step.first_jump]
      have nonzero : history.completed ≠ 0#usize := by scalar_tac
      have positiveCase : decide (history.completed = 0#usize) = false := by simp [nonzero]
      simp only [positiveCase, Bool.false_eq_true, ↓reduceIte]

theorem first_jump {history final : Observation.History}
    {budget remaining : free_surface.UpdateBudget} {bytes : Slice Std.U8}
    {packets : List (Slice Std.U8)} {receipt : free_surface.CellReceipt}
    {receipts : List free_surface.CellReceipt}
    (execution : Observation.Executed history budget (bytes :: packets) (receipt :: receipts) final remaining)
    (fresh : history.completed = 0#usize) (bounded : history.shutter.length.val ≤ 513) :
    final.accumulation.first_jump_q64 = receipt.charge.jump := by
  cases execution with
  | cons actual _ tail =>
    obtain ⟨_, _, shutter, count, prepared, cell, _, record, reconstruction, charge⟩ :=
      Observation.advance_success _ _ _ _ _ _ actual
    have step := ObservationAccumulation.record_success _ _ _ _ _ _ record
    have rest := executed_meaning tail (by simpa only [shutter] using bounded)
    rw [rest.first_preserved (by rw [count, fresh]; decide), step.first_jump, fresh]
    simpa using congrArg NavierFreeSurfaceSource.free_surface.CellCharge.jump charge.symm

theorem fresh_meaning (producer : free_surface.Producer) (shutter : free_surface.observation.Shutter)
    (history final : Observation.History) (budget remaining : free_surface.UpdateBudget)
    (packets : List (Slice Std.U8)) (receipts : List free_surface.CellReceipt)
    (constructed : free_surface.observation.History.new producer shutter = ok history)
    (execution : Observation.Executed history budget packets receipts final remaining)
    (bounded : shutter.length.val ≤ 513) :
    final.start = producer.current ∧ final.shutter = shutter ∧ final.completed.val = receipts.length ∧
    final.accumulation.forcing_q80.val = chargeSum receipts (fun c => c.forcing_squared.val) ∧
    final.accumulation.residual_q80.val = chargeSum receipts (fun c => c.residual_squared.val) ∧
    final.accumulation.kinematic_q64.val = chargeSum receipts (fun c => c.kinematic.val) ∧
    final.accumulation.jump_q64.val = chargeSum receipts (fun c => c.jump.val) ∧
    Word.signedValue final.accumulation.phase0 = phaseSum shutter 0 receipts 0 ∧
    Word.signedValue final.accumulation.phase1 = phaseSum shutter 0 receipts 1 := by
  have same := Result.ok.inj ((Observation.new_exact producer shutter).symm.trans constructed)
  subst history
  have folded := executed_meaning execution bounded
  refine ⟨folded.start, folded.shutter, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using folded.completed
  · simpa only [free_surface.observation.Accumulation.ZERO, show (0#u128).val = 0 from rfl, Nat.zero_add] using folded.forcing
  · simpa only [free_surface.observation.Accumulation.ZERO, show (0#u128).val = 0 from rfl, Nat.zero_add] using folded.residual
  · simpa only [free_surface.observation.Accumulation.ZERO, show (0#u128).val = 0 from rfl, Nat.zero_add] using folded.kinematic
  · simpa only [free_surface.observation.Accumulation.ZERO, show (0#u128).val = 0 from rfl, Nat.zero_add] using folded.jump
  · simpa only [free_surface.observation.Accumulation.ZERO, Word.signedValue, show (0#u128).val = 0 from rfl, show (0#usize).val = 0 from rfl, Bool.false_eq_true,
      ↓reduceIte, Int.natCast_zero, zero_add] using folded.phase0
  · simpa only [free_surface.observation.Accumulation.ZERO, Word.signedValue, show (0#u128).val = 0 from rfl, show (0#usize).val = 0 from rfl, Bool.false_eq_true,
      ↓reduceIte, Int.natCast_zero, zero_add] using folded.phase1

theorem fresh_first_jump (producer : free_surface.Producer) (shutter : free_surface.observation.Shutter)
    (history final : Observation.History) (budget remaining : free_surface.UpdateBudget)
    (packets : List (Slice Std.U8)) (receipts : List free_surface.CellReceipt)
    (constructed : free_surface.observation.History.new producer shutter = ok history)
    (execution : Observation.Executed history budget packets receipts final remaining)
    (bounded : shutter.length.val ≤ 513) (nonempty : 0 < receipts.length) :
    final.accumulation.first_jump_q64 = receipts[0].charge.jump := by
  have same := Result.ok.inj ((Observation.new_exact producer shutter).symm.trans constructed)
  subst history
  cases execution with
  | nil => simp at nonempty
  | cons actual meaning tail =>
    exact first_jump (.cons actual meaning tail) rfl bounded

end Navier.FreeSurface.ObservationHistory
