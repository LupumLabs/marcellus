import Navier.Stokes3ArchivedRowMaximumCapture.InputIndex

open Aeneas Aeneas.Std Result
open NavierStokes3MixedCoreCapture

namespace NavierStokes3ArchivedRowMaximumCapture.SlotControls

open NavierStokes3ArchivedRowMaximumCapture.cartesian.stokes3.certificate.observation.row.mixed_core
  (input_at)
open NavierStokes3MixedCoreCapture.cartesian.stokes3.certificate.observation.row.mixed_core
  (mixed_core_q40 screen HALF_WIDTHS)

set_option autoImplicit false

private theorem mode_words_injective : Function.Injective modeOfWords := by
  intro a b same
  apply Subtype.ext
  apply List.ext_getElem
  · rw [a.length_eq, b.length_eq]
  · intro j ha hb
    apply IScalar.eq_of_val_eq
    have length : a.val.length = 3 := a.length_eq
    exact congrFun same ⟨j, by omega⟩

private theorem input_at_of_coordinates (k : I32) (low : 0 ≤ k.val) (high : k.val < 7657)
    (w : ModeWords)
    (meaning : modeOfWords w = ![k.val / 589 - 6, k.val / 31 % 19 - 9, k.val % 31 - 15]) :
    input_at k = ok w := by
  obtain ⟨actual, call, exactMode⟩ := input_at_returns k low high
  rw [mode_words_injective (exactMode.trans meaning.symm)] at call
  exact call

theorem zero_slot :
    (do let a ← input_at 3828#i32; mixed_core_q40 a) = ok (.Ok none) := by
  let words := Array.make 3#usize [0#i32, 0#i32, 0#i32]
  have decoder : input_at 3828#i32 = ok words :=
    input_at_of_coordinates _ (by decide) (by decide) words (by
      funext i; fin_cases i <;> decide)
  rw [decoder, bind_tc_ok]
  have admission : screen words = ok (.Ok none) := by
    unfold words screen HALF_WIDTHS
    with_unfolding_all rfl
  simp only [mixed_core_q40, admission, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]

theorem off_lattice_slot :
    (do let a ← input_at 4417#i32; mixed_core_q40 a) = ok (.Ok none) := by
  let words := Array.make 3#usize [1#i32, 0#i32, 0#i32]
  have decoder : input_at 4417#i32 = ok words :=
    input_at_of_coordinates _ (by decide) (by decide) words (by
      funext i; fin_cases i <;> decide)
  rw [decoder, bind_tc_ok]
  have admission : screen words = ok (.Ok none) := by
    unfold words screen HALF_WIDTHS
    with_unfolding_all rfl
  simp only [mixed_core_q40, admission, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]

theorem far_slot :
    (do let a ← input_at 7656#i32; mixed_core_q40 a) = ok (.Ok none) := by
  let words := Array.make 3#usize [6#i32, 9#i32, 15#i32]
  have decoder : input_at 7656#i32 = ok words :=
    input_at_of_coordinates _ (by decide) (by decide) words (by
      funext i; fin_cases i <;> decide)
  rw [decoder, bind_tc_ok]
  have admission : screen words = ok (.Ok none) := by
    unfold words screen HALF_WIDTHS
    with_unfolding_all rfl
  simp only [mixed_core_q40, admission, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]

end NavierStokes3ArchivedRowMaximumCapture.SlotControls

/-- info: 'NavierStokes3ArchivedRowMaximumCapture.SlotControls.zero_slot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ArchivedRowMaximumCapture.SlotControls.zero_slot
/-- info: 'NavierStokes3ArchivedRowMaximumCapture.SlotControls.off_lattice_slot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ArchivedRowMaximumCapture.SlotControls.off_lattice_slot
/-- info: 'NavierStokes3ArchivedRowMaximumCapture.SlotControls.far_slot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ArchivedRowMaximumCapture.SlotControls.far_slot
