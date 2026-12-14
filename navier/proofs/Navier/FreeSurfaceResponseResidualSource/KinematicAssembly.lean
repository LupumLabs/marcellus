import Navier.FreeSurfaceResponseResidualSource.FunsParts.TransverseKinematic
import Navier.FreeSurfaceResponseResidualSource.ResidualAssemblyCore

/-! The actual kinematic residual uses the time derivative of stored height
and the complete signed top evaluation of the ten stored velocity slots. -/

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceResponseResidualSource
open scoped BigOperators

namespace Navier.FreeSurfaceResponseResidualSource.KinematicAssembly

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

open free_surface.response.residual ResidualAssemblyCore

noncomputable section

def topPrefix (polynomial : PrimitiveAssembly.Polynomial 10#usize) (time count : Nat) : ℤ :=
  ∑ index ∈ Finset.range count, PrimitiveAssembly.coefficientValue polynomial time index 0 false

def rateValue (workspace : Workspace) (time : Nat) : ℤ :=
  if active : time < 2 then
    SignedArithmetic.denote (readAt workspace.eta ⟨time+1, by change time+1 < 3; omega⟩) * (time+1)
  else 0

def kinematicValue (inputs : assembly.Inputs) (workspace : Workspace) (time : Nat) : ℤ :=
  rateValue workspace time * inputValue inputs 7 - topPrefix workspace.w time 10 * inputValue inputs 6

private theorem topPrefix_next (polynomial : PrimitiveAssembly.Polynomial 10#usize) (time index : Nat) :
    topPrefix polynomial time (index+1) = topPrefix polynomial time index +
      PrimitiveAssembly.coefficientValue polynomial time index 0 false := by
  simp only [topPrefix, Finset.sum_range_succ]

set_option backward.isDefEq.respectTransparency false in
theorem kinematic_loop_spec (inputs : assembly.Inputs) (polynomial : PrimitiveAssembly.Polynomial 10#usize)
    (time : Usize) (rate top : Integer64) (start : Usize) (base : ℤ)
    (time_bound : time.val ≤ 2) (start_bound : start.val ≤ 10)
    (initial : SignedArithmetic.denote top = base + topPrefix polynomial time.val start.val) :
    assembly.kinematic_loop0 inputs polynomial time rate top start ⦃ returned =>
      SignedArithmetic.Meaning (fun output => SignedArithmetic.denote output =
        SignedArithmetic.denote rate * inputValue inputs 7 -
          (base + topPrefix polynomial time.val 10) * inputValue inputs 6) returned ⦄ := by
  unfold assembly.kinematic_loop0
  apply loop.spec_decr_nat
    (measure := fun (_, index) => 10-index.val)
    (inv := fun (current, index) => index.val ≤ 10 ∧
      SignedArithmetic.denote current = base + topPrefix polynomial time.val index.val)
    (post := fun returned => SignedArithmetic.Meaning (fun output => SignedArithmetic.denote output =
      SignedArithmetic.denote rate * inputValue inputs 7 -
        (base + topPrefix polynomial time.val 10) * inputValue inputs 6) returned)
    (body := fun (current, index) => assembly.kinematic_loop0.body inputs polynomial time rate current index)
    (x := (top, start))
  · rintro ⟨current, index⟩ ⟨within, current_value⟩
    dsimp only
    unfold assembly.kinematic_loop0.body
    by_cases active : index.val < 10
    · have guard : index < 10#usize := by scalar_tac
      obtain ⟨next, advanced, next_value⟩ := spec_imp_exists
        (Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
      have next_eq : next.val = index.val+1 := by scalar_tac
      rw [if_pos guard, readAt_call polynomial time (by scalar_tac), bind_tc_ok]
      rw [readAt_call (readAt polynomial ⟨time.val, by scalar_tac⟩) index (by scalar_tac), bind_tc_ok]
      factor_capacity (SignedArithmetic.add_spec current
        (readAt (readAt polynomial ⟨time.val, by scalar_tac⟩) ⟨index.val, by scalar_tac⟩)) as added with added_value
      dsimp only [SignedArithmetic.Meaning] at added_value
      rw [advanced, bind_tc_ok, spec_ok]
      dsimp only
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      rw [added_value, current_value, stored_coefficient polynomial time index (by omega) (by scalar_tac),
        next_eq, topPrefix_next]
      ring
    · have guard : ¬index < 10#usize := by scalar_tac
      have last : index.val = 10 := by omega
      rw [if_neg guard, inputValue_call inputs 7#usize (by decide), bind_tc_ok]
      factor_capacity (SignedArithmetic.scale_spec 64#usize rate (FactorAssembly.inputRegister inputs ⟨(7#usize : Usize).val, by decide⟩)) as scaled_rate with rate_value
      rw [inputValue_call inputs 6#usize (by decide), bind_tc_ok]
      factor_capacity (SignedArithmetic.scale_spec 64#usize current (FactorAssembly.inputRegister inputs ⟨(6#usize : Usize).val, by decide⟩)) as scaled_top with top_value
      dsimp only [SignedArithmetic.Meaning] at rate_value top_value
      obtain ⟨returned, called, meaning⟩ := spec_imp_exists
        (SignedArithmetic.subtract_spec scaled_rate scaled_top)
      rw [called, bind_tc_ok, spec_ok]
      cases returned with
      | Err _ => trivial
      | Ok output =>
        change SignedArithmetic.denote output = _
        change SignedArithmetic.denote output = _ at meaning
        rw [meaning, rate_value, top_value, current_value, last]
        rfl
  · exact ⟨start_bound, initial⟩

theorem kinematic_loop1_call (inputs : assembly.Inputs) (workspace : Workspace)
    (time : Usize) (rate top : Integer64) (start : Usize) :
    assembly.kinematic_loop1 inputs workspace time rate top start =
      assembly.kinematic_loop0 inputs workspace.w time rate top start := by
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem kinematic_spec (inputs : assembly.Inputs) (workspace : Workspace) (time : Usize)
    (time_bound : time.val ≤ 2) :
    assembly.kinematic inputs workspace time ⦃ returned => SignedArithmetic.Meaning
      (fun output => SignedArithmetic.denote output = kinematicValue inputs workspace time.val) returned ⦄ := by
  unfold assembly.kinematic
  by_cases active : time.val < 2
  · have guard : time < 2#usize := by scalar_tac
    obtain ⟨next, advanced, next_value⟩ := spec_imp_exists
      (Usize.add_spec (x := time) (y := 1#usize) (by scalar_tac))
    have next_eq : next.val = time.val+1 := by scalar_tac
    have next_bound : next.val < 3 := by omega
    have cast_value : (UScalar.cast .U64 next).val = next.val :=
      UScalar.cast_val_mod_pow_of_inBounds_eq .U64 next (by scalar_tac)
    rw [if_pos guard, advanced, bind_tc_ok, readAt_call workspace.eta next next_bound, bind_tc_ok]
    simp only [lift, bind_tc_ok]
    factor_capacity (SignedArithmetic.scale_word_spec
      (readAt workspace.eta ⟨next.val, next_bound⟩) (UScalar.cast .U64 next)) as rate with rate_value
    dsimp only [SignedArithmetic.Meaning] at rate_value
    have exact_rate : SignedArithmetic.denote rate = rateValue workspace time.val := by
      rw [rate_value, cast_value]
      simp only [rateValue, dif_pos active, next_eq, Nat.cast_add, Nat.cast_one]
    have zero_prefix : SignedArithmetic.denote (arithmetic.Integer.ZERO 64#usize) =
        0 + topPrefix workspace.w time.val 0 := by
      simp only [SignedArithmetic.zero_value, topPrefix, Finset.range_zero, Finset.sum_empty, add_zero]
    have result := kinematic_loop_spec inputs workspace.w time rate (arithmetic.Integer.ZERO 64#usize)
      0#usize 0 time_bound (by decide) zero_prefix
    simpa only [kinematicValue, exact_rate, zero_add] using result
  · have guard : ¬time < 2#usize := by scalar_tac
    rw [if_neg guard, kinematic_loop1_call]
    have zero_prefix : SignedArithmetic.denote (arithmetic.Integer.ZERO 64#usize) =
        0 + topPrefix workspace.w time.val 0 := by
      simp only [SignedArithmetic.zero_value, topPrefix, Finset.range_zero, Finset.sum_empty, add_zero]
    have result := kinematic_loop_spec inputs workspace.w time (arithmetic.Integer.ZERO 64#usize)
      (arithmetic.Integer.ZERO 64#usize) 0#usize 0 time_bound (by decide) zero_prefix
    simpa only [kinematicValue, rateValue, dif_neg active, SignedArithmetic.zero_value, zero_add] using result

theorem kinematic_successful (inputs : assembly.Inputs) (workspace : Workspace) (time : Usize)
    (time_bound : time.val ≤ 2) (output : Integer64)
    (called : assembly.kinematic inputs workspace time = ok (.Ok output)) :
    SignedArithmetic.denote output = kinematicValue inputs workspace time.val := by
  have result := kinematic_spec inputs workspace time time_bound
  simpa only [called, spec_ok, SignedArithmetic.Meaning] using result

end
end Navier.FreeSurfaceResponseResidualSource.KinematicAssembly
