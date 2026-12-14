import Navier.FreeSurfaceResponseResidualSource.ResidualAssemblyCore
import Navier.FreeSurfaceResponseResidualSource.ReconstructionArithmetic
import Navier.FreeSurfaceResponseResidualSource.OwnerWords

/-! Actual affine endpoint traction reads and signed catalogue projections.
The catalogue direction is kept separate from the parameter-derived physical
wave-number factors. No finite-word or arithmetic-fit premise is required. -/

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceResponseResidualSource

namespace Navier.FreeSurfaceResponseResidualSource.LoadAssembly

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

open free_surface.response.residual ResidualAssemblyCore

noncomputable section

abbrev Receipt := free_surface.response.Receipt

def tractionFloat (load : free_surface.response.Traction) (phase : Fin 2) (component : Fin 3) : F64 :=
  if normal : component.val = 0 then readAt load.normal phase
  else readAt (readAt load.shear ⟨component.val-1, by change component.val-1 < 2; have := component.isLt; omega⟩) phase

def endpointWord (receipt : Receipt) (last : Bool) (mode : Fin 3) (phase : Fin 2) (component : Fin 3) : U64 :=
  (tractionFloat (readAt (if last then receipt.end_load else receipt.start_load) mode) phase component).bits

def affineLoad (receipt : Receipt) (mode : Fin 3) (phase : Fin 2) (time : Nat) (component : Fin 3) : ℚ :=
  if time = 0 then Navier.FreeSurfaceResponse.ResidualWords.rationalWord (endpointWord receipt false mode phase component).val
  else if time = 1 then
    Navier.FreeSurfaceResponse.ResidualWords.rationalWord (endpointWord receipt true mode phase component).val -
      Navier.FreeSurfaceResponse.ResidualWords.rationalWord (endpointWord receipt false mode phase component).val
  else 0

def loadValue (receipt : Receipt) (inputs : assembly.Inputs) (mode : Fin 3) (phase : Fin 2)
    (time : Nat) (component : Fin 3) : ℚ :=
  5040 * (2 : ℚ)^inputs.fractional_bits.val * affineLoad receipt mode phase time component

private def selectTraction (load : free_surface.response.Traction) (phase component : Usize) : Result F64 := do
  if component = 0#usize then Array.index_usize load.normal phase
  else
    let index ← component - 1#usize
    let row ← Array.index_usize load.shear index
    Array.index_usize row phase

private theorem selectTraction_call (load : free_surface.response.Traction) (phase component : Usize)
    (phase_bound : phase.val < 2) (component_bound : component.val < 3) :
    selectTraction load phase component = ok (tractionFloat load ⟨phase.val, phase_bound⟩ ⟨component.val, component_bound⟩) := by
  unfold selectTraction
  by_cases normal : component = 0#usize
  · have zero : component.val = 0 := by rw [normal]; rfl
    rw [if_pos normal, readAt_call load.normal phase phase_bound]
    simp only [tractionFloat, dif_pos zero]
    rfl
  · have nonzero : component.val ≠ 0 := by scalar_tac
    obtain ⟨index, subtracted, index_value⟩ := spec_imp_exists
      (Usize.sub_spec (x := component) (y := 1#usize) (by scalar_tac))
    have index_eq : index.val = component.val-1 := by scalar_tac
    have index_bound : index.val < 2 := by omega
    rw [if_neg normal, subtracted, bind_tc_ok, readAt_call load.shear index index_bound, bind_tc_ok]
    rw [readAt_call (readAt load.shear ⟨index.val, index_bound⟩) phase phase_bound]
    simp only [tractionFloat, dif_neg nonzero, index_eq]
    rfl

private theorem scaled_word_rational_spec (word : U64) (bits : U32) (bound : bits.val < 256) :
    scaled_word word bits ⦃ returned => SignedArithmetic.Meaning (fun output => rational output =
      Navier.FreeSurfaceResponse.ResidualWords.rationalWord word.val * (2 : ℚ)^bits.val) returned ⦄ := by
  obtain ⟨returned, called, meaning⟩ := spec_imp_exists (WordAdmission.scaled_word_spec word bits bound)
  rw [called, spec_ok]
  cases returned with
  | Err _ => trivial
  | Ok output =>
    exact (div_eq_iff (pow_ne_zero _ (by norm_num : (2 : ℚ) ≠ 0))).1 meaning.2.1

set_option backward.isDefEq.respectTransparency false in
theorem load_spec (receipt : Receipt) (inputs : assembly.Inputs) (mode phase time component : Usize)
    (bits_bound : inputs.fractional_bits.val < 256) (mode_bound : mode.val < 3)
    (phase_bound : phase.val < 2) (component_bound : component.val < 3) :
    assembly.load receipt inputs mode phase time component ⦃ returned => SignedArithmetic.Meaning
      (fun output => rational output = loadValue receipt inputs ⟨mode.val, mode_bound⟩ ⟨phase.val, phase_bound⟩
        time.val ⟨component.val, component_bound⟩) returned ⦄ := by
  unfold assembly.load
  by_cases inactive : 2 ≤ time.val
  · have guard : time ≥ 2#usize := by scalar_tac
    rw [if_pos guard, spec_ok]
    simp only [SignedArithmetic.Meaning, rational, SignedArithmetic.zero_value, Int.cast_zero, loadValue, affineLoad,
      if_neg (by omega : time.val ≠ 0), if_neg (by omega : time.val ≠ 1), mul_zero]
  · have active : time.val < 2 := by omega
    have guard : ¬time ≥ 2#usize := by scalar_tac
    rw [if_neg guard, readAt_call receipt.start_load mode mode_bound, bind_tc_ok,
      readAt_call receipt.end_load mode mode_bound, bind_tc_ok]
    change (do
      let first ← selectTraction (readAt receipt.start_load ⟨mode.val, mode_bound⟩) phase component
      let last ← selectTraction (readAt receipt.end_load ⟨mode.val, mode_bound⟩) phase component
      let word ← core.f64.F64.to_bits first
      let r ← scaled_word word inputs.fractional_bits
      let branch ← core.result.Result.Insts.CoreOpsTry.branch r
      match branch with
      | .Continue value => do
        let r ← arithmetic.Integer.scale_word value assembly.L
        let branch ← core.result.Result.Insts.CoreOpsTry.branch r
        match branch with
        | .Continue scaled =>
          if time = 0#usize then ok (.Ok scaled) else do
            let word ← core.f64.F64.to_bits last
            let r ← scaled_word word inputs.fractional_bits
            let branch ← core.result.Result.Insts.CoreOpsTry.branch r
            match branch with
            | .Continue value => do
              let r ← arithmetic.Integer.scale_word value assembly.L
              let branch ← core.result.Result.Insts.CoreOpsTry.branch r
              match branch with
              | .Continue scaled_last => arithmetic.Integer.subtract scaled_last scaled
              | .Break residual => (core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual Integer64 (core.convert.FromSame arithmetic.Capacity) residual)
            | .Break residual => (core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual Integer64 (core.convert.FromSame arithmetic.Capacity) residual)
        | .Break residual => (core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual Integer64 (core.convert.FromSame arithmetic.Capacity) residual)
      | .Break residual => (core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual Integer64 (core.convert.FromSame arithmetic.Capacity) residual)) ⦃ _ ⦄
    rw [selectTraction_call _ phase component phase_bound component_bound, bind_tc_ok,
      selectTraction_call _ phase component phase_bound component_bound, bind_tc_ok]
    simp only [core.f64.F64.to_bits, bind_tc_ok]
    factor_capacity (scaled_word_rational_spec _ inputs.fractional_bits bits_bound) as first with first_value
    factor_capacity (scale_word_rational_spec first assembly.L) as first_scaled with first_scaled_value
    dsimp only [SignedArithmetic.Meaning] at first_value first_scaled_value
    have L_value : assembly.L.val = 5040 := by rw [assembly.L]; rfl
    by_cases zero : time = 0#usize
    · have zero_value : time.val = 0 := by rw [zero]; rfl
      rw [if_pos zero, spec_ok]
      change rational first_scaled = _
      rw [first_scaled_value, first_value, L_value]
      simp only [loadValue, affineLoad, zero_value, ↓reduceIte, endpointWord, Bool.false_eq_true]
      ring
    · have one : time.val = 1 := by
        have nonzero : time.val ≠ 0 := by scalar_tac
        omega
      rw [if_neg zero]
      factor_capacity (scaled_word_rational_spec _ inputs.fractional_bits bits_bound) as last with last_value
      factor_capacity (scale_word_rational_spec last assembly.L) as last_scaled with last_scaled_value
      dsimp only [SignedArithmetic.Meaning] at last_value last_scaled_value
      obtain ⟨returned, called, meaning⟩ := spec_imp_exists (subtract_rational_spec last_scaled first_scaled)
      rw [called, spec_ok]
      cases returned with
      | Err _ => trivial
      | Ok output =>
        change rational output = _
        change rational output = _ at meaning
        rw [meaning, first_scaled_value, last_scaled_value, first_value, last_value, L_value]
        simp only [loadValue, affineLoad, one, Nat.one_ne_zero, ↓reduceIte, endpointWord, Bool.false_eq_true]
        ring

def direction (mode : Fin 3) (transverse : Bool) (axis : Fin 2) : ℤ :=
  let wave := readAt free_surface.response.WAVES mode
  if transverse then if axis.val = 0 then -(readAt wave ⟨1, by decide⟩).val else (readAt wave ⟨0, by decide⟩).val
  else (readAt wave axis).val

def projectedLoadValue (receipt : Receipt) (inputs : assembly.Inputs) (mode : Fin 3) (phase : Fin 2)
    (time : Nat) (transverse : Bool) : ℚ :=
  loadValue receipt inputs mode phase time 1 * (direction mode transverse 0 : ℚ) +
    loadValue receipt inputs mode phase time 2 * (direction mode transverse 1 : ℚ)

private theorem wave_bounds (mode : Fin 3) (axis : Fin 2) :
    0 ≤ (readAt (readAt free_surface.response.WAVES mode) axis).val ∧
      (readAt (readAt free_surface.response.WAVES mode) axis).val ≤ 2 := by
  fin_cases mode <;> fin_cases axis <;>
    norm_num [free_surface.response.WAVES, Array.make, readAt]

set_option backward.isDefEq.respectTransparency false in
private theorem coefficients_spec (mode : Fin 3) (transverse : Bool) :
    (do
      let wave := readAt free_surface.response.WAVES mode
      if transverse then do
        let y ← Array.index_usize wave 1#usize
        let opposite ← -. y
        let x ← Array.index_usize wave 0#usize
        ok (Array.make 2#usize [opposite, x])
      else ok wave : Result (Array I32 2#usize)) ⦃ coefficients =>
        (readAt coefficients ⟨0, by decide⟩).val = direction mode transverse 0 ∧
        (readAt coefficients ⟨1, by decide⟩).val = direction mode transverse 1 ∧
        -2 ≤ (readAt coefficients ⟨0, by decide⟩).val ∧ (readAt coefficients ⟨0, by decide⟩).val ≤ 2 ∧
        -2 ≤ (readAt coefficients ⟨1, by decide⟩).val ∧ (readAt coefficients ⟨1, by decide⟩).val ≤ 2 ⦄ := by
  have x_bound : 0 ≤ (readAt (readAt free_surface.response.WAVES mode) ⟨0, by decide⟩).val ∧
      (readAt (readAt free_surface.response.WAVES mode) ⟨0, by decide⟩).val ≤ 2 := wave_bounds mode 0
  have y_bound : 0 ≤ (readAt (readAt free_surface.response.WAVES mode) ⟨1, by decide⟩).val ∧
      (readAt (readAt free_surface.response.WAVES mode) ⟨1, by decide⟩).val ≤ 2 := wave_bounds mode 1
  by_cases selected : transverse = true
  · rw [selected]
    have nonminimum : (readAt (readAt free_surface.response.WAVES mode)
        ⟨(1#usize : Usize).val, by decide⟩) ≠ IScalar.min .I32 := by
      have lower : 0 ≤ (readAt (readAt free_surface.response.WAVES mode)
          ⟨(1#usize : Usize).val, by decide⟩).val := y_bound.1
      scalar_tac
    obtain ⟨opposite, negated, opposite_value⟩ := spec_imp_exists
      (HNeg.hNeg.step (readAt (readAt free_surface.response.WAVES mode)
        ⟨(1#usize : Usize).val, by decide⟩) nonminimum)
    simp only [↓reduceIte]
    rw [readAt_call (readAt free_surface.response.WAVES mode) 1#usize (by decide), bind_tc_ok,
      negated, bind_tc_ok, readAt_call (readAt free_surface.response.WAVES mode) 0#usize (by decide),
      bind_tc_ok, spec_ok]
    simp only [show (0#usize : Usize).val = 0 from rfl,
      show (1#usize : Usize).val = 1 from rfl] at opposite_value ⊢
    change opposite.val = _ ∧ (readAt (readAt free_surface.response.WAVES mode) ⟨0, by decide⟩).val = _ ∧
      -2 ≤ opposite.val ∧ opposite.val ≤ 2 ∧
      -2 ≤ (readAt (readAt free_surface.response.WAVES mode) ⟨0, by decide⟩).val ∧
      (readAt (readAt free_surface.response.WAVES mode) ⟨0, by decide⟩).val ≤ 2
    simp only [direction, ↓reduceIte, opposite_value]
    exact ⟨rfl, rfl, by omega, by omega, by omega, x_bound.2⟩
  · have unselected : transverse = false := Bool.eq_false_iff.mpr selected
    rw [unselected]
    simp only [Bool.false_eq_true, ↓reduceIte, spec_ok, direction]
    exact ⟨rfl, rfl, by omega, x_bound.2, by omega, y_bound.2⟩

private theorem signed_scale_rational_spec (input : Integer64) (coefficient : I64)
    (lower : -1000000000 ≤ coefficient.val) (upper : coefficient.val ≤ 1000000000) :
    assembly.signed_scale input coefficient ⦃ returned => SignedArithmetic.Meaning
      (fun output => rational output = rational input * (coefficient.val : ℚ)) returned ⦄ := by
  obtain ⟨returned, called, meaning⟩ := spec_imp_exists
    (ReconstructionArithmetic.signed_scale_spec input coefficient lower upper)
  rw [called, spec_ok]
  cases returned with
  | Err _ => trivial
  | Ok output =>
    dsimp only [SignedArithmetic.Meaning, rational] at *
    exact_mod_cast meaning

set_option backward.isDefEq.respectTransparency false in
theorem projected_load_spec (receipt : Receipt) (inputs : assembly.Inputs) (mode phase time : Usize)
    (transverse : Bool) (bits_bound : inputs.fractional_bits.val < 256)
    (mode_bound : mode.val < 3) (phase_bound : phase.val < 2) :
    assembly.projected_load receipt inputs mode phase time transverse ⦃ returned => SignedArithmetic.Meaning
      (fun output => rational output = projectedLoadValue receipt inputs ⟨mode.val, mode_bound⟩
        ⟨phase.val, phase_bound⟩ time.val transverse) returned ⦄ := by
  obtain ⟨coefficients, coefficients_call, first_direction, last_direction, first_lower,
      first_upper, last_lower, last_upper⟩ := spec_imp_exists
    (coefficients_spec ⟨mode.val, mode_bound⟩ transverse)
  have first_bounds : -2 ≤ (readAt coefficients ⟨(0#usize : Usize).val, by decide⟩).val ∧
      (readAt coefficients ⟨(0#usize : Usize).val, by decide⟩).val ≤ 2 := by
    simpa only [show (0#usize : Usize).val = 0 from rfl] using And.intro first_lower first_upper
  have last_bounds : -2 ≤ (readAt coefficients ⟨(1#usize : Usize).val, by decide⟩).val ∧
      (readAt coefficients ⟨(1#usize : Usize).val, by decide⟩).val ≤ 2 := by
    simpa only [show (1#usize : Usize).val = 1 from rfl] using And.intro last_lower last_upper
  unfold assembly.projected_load
  rw [readAt_call free_surface.response.WAVES mode mode_bound, bind_tc_ok,
    coefficients_call, bind_tc_ok]
  factor_capacity (load_spec receipt inputs mode phase time 1#usize bits_bound mode_bound phase_bound (by decide)) as first with first_value
  rw [readAt_call coefficients 0#usize (by decide), bind_tc_ok]
  simp only [lift, bind_tc_ok]
  factor_capacity (signed_scale_rational_spec first (core.convert.num.FromI64I32.from (readAt coefficients ⟨(0#usize : Usize).val, by decide⟩))
    (by rw [core.convert.num.FromI64I32.from_val_eq]; exact le_trans (by norm_num) first_bounds.1)
    (by rw [core.convert.num.FromI64I32.from_val_eq]; exact first_bounds.2.trans (by norm_num))) as scaled_first with scaled_first_value
  factor_capacity (load_spec receipt inputs mode phase time 2#usize bits_bound mode_bound phase_bound (by decide)) as last with last_value
  rw [readAt_call coefficients 1#usize (by decide), bind_tc_ok]
  factor_capacity (signed_scale_rational_spec last (core.convert.num.FromI64I32.from (readAt coefficients ⟨(1#usize : Usize).val, by decide⟩))
    (by rw [core.convert.num.FromI64I32.from_val_eq]; exact le_trans (by norm_num) last_bounds.1)
    (by rw [core.convert.num.FromI64I32.from_val_eq]; exact last_bounds.2.trans (by norm_num))) as scaled_last with scaled_last_value
  obtain ⟨returned, called, meaning⟩ := spec_imp_exists (add_rational_spec scaled_first scaled_last)
  rw [called, spec_ok]
  cases returned with
  | Err _ => trivial
  | Ok output =>
    change rational output = _
    dsimp only [SignedArithmetic.Meaning] at first_value last_value scaled_first_value scaled_last_value meaning
    simp only [core.convert.num.FromI64I32.from_val_eq,
      show (0#usize : Usize).val = 0 from rfl] at scaled_first_value
    simp only [core.convert.num.FromI64I32.from_val_eq,
      show (1#usize : Usize).val = 1 from rfl] at scaled_last_value
    rw [meaning, scaled_first_value, scaled_last_value, first_value, last_value,
      first_direction, last_direction]
    rfl

theorem load_successful (receipt : Receipt) (inputs : assembly.Inputs) (mode phase time component : Usize)
    (bits_bound : inputs.fractional_bits.val < 256) (mode_bound : mode.val < 3)
    (phase_bound : phase.val < 2) (component_bound : component.val < 3) (output : Integer64)
    (called : assembly.load receipt inputs mode phase time component = ok (.Ok output)) :
    rational output = loadValue receipt inputs ⟨mode.val, mode_bound⟩ ⟨phase.val, phase_bound⟩
      time.val ⟨component.val, component_bound⟩ := by
  have result := load_spec receipt inputs mode phase time component bits_bound mode_bound phase_bound component_bound
  simpa only [called, spec_ok, SignedArithmetic.Meaning] using result

theorem projected_load_successful (receipt : Receipt) (inputs : assembly.Inputs) (mode phase time : Usize)
    (transverse : Bool) (bits_bound : inputs.fractional_bits.val < 256)
    (mode_bound : mode.val < 3) (phase_bound : phase.val < 2) (output : Integer64)
    (called : assembly.projected_load receipt inputs mode phase time transverse = ok (.Ok output)) :
    rational output = projectedLoadValue receipt inputs ⟨mode.val, mode_bound⟩
      ⟨phase.val, phase_bound⟩ time.val transverse := by
  have result := projected_load_spec receipt inputs mode phase time transverse bits_bound mode_bound phase_bound
  simpa only [called, spec_ok, SignedArithmetic.Meaning] using result

end
end Navier.FreeSurfaceResponseResidualSource.LoadAssembly
