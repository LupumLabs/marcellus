import Navier.FreeSurfaceResponseCurl.Source.JetValue
import Navier.FreeSurfaceResponseCurl.Source.Scale
import Navier.FreeSurfaceResponseCurl.Source.ShiftArithmetic

/-! The actual signed Cartesian integer assembly and its common denominator. -/

open Aeneas Aeneas.Std Result WP NavierCurlSource

namespace Navier.FreeSurfaceResponseCurl.Source

open Navier.FreeSurfaceResponseDetailSource.ArrayFacts (entry entry_call)
open Navier.FreeSurfaceResponseSurfaceNormalSource.ResultFacts (bind_success)
open free_surface.response.residual.arithmetic free_surface.response.vorticity
open SharedArithmetic
open scoped Navier.FreeSurfaceResponseVerticalEnstrophy.Source.SharedArithmetic

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

abbrev WideInteger := Integer 292#usize

def phaseSign (phase : Usize) : ℤ := if phase = 0#usize then 1 else -1

def rawPoloidal (scale : kernel.PhysicalScale) (norm : U64) (other : kernel.Jets)
    (phase : Usize) : ℤ :=
  phaseSign phase * (intDenote other.w_rr * 2 ^ scale.w_rr_shift.val -
    intDenote other.w * (scale.k0.val : ℤ) ^ 2 * norm.val * (scale.h.val : ℤ) ^ 2 *
      2 ^ scale.w_shift.val)

def rawTransverseGradient (scale : kernel.PhysicalScale) (norm : U64) (same : kernel.Jets) : ℤ :=
  intDenote same.b_r * (scale.k0.val : ℤ) ^ 2 * norm.val * scale.h.val * 2 ^ scale.b_r_shift.val

def rawNumerator (same other : kernel.Jets) (phase : Usize) (wave : Array I32 2#usize)
    (scale : kernel.PhysicalScale) (norm : U64) : Fin 3 → ℤ :=
  let poloidal := rawPoloidal scale norm other phase
  let gradient := rawTransverseGradient scale norm same
  let nx := (entry wave (0 : Fin 2)).val
  let ny := (entry wave (1 : Fin 2)).val
  ![-ny * poloidal - nx * gradient,
    nx * poloidal - ny * gradient,
    phaseSign phase * intDenote other.b * (scale.k0.val : ℤ) ^ 2 * norm.val]

structure AssembledPhase (same other : kernel.Jets) (phase : Usize) (wave : Array I32 2#usize)
    (scale : kernel.PhysicalScale) (norm : U64) (output : Array VorticityCoefficient 3#usize) : Prop where
  norm_eq : (norm.val : ℤ) = (entry wave (0 : Fin 2)).val ^ 2 + (entry wave (1 : Fin 2)).val ^ 2
  norm_pos : 0 < norm.val
  numerator_eq : ∀ axis : Fin 3, intDenote (entry output axis).signed_numerator =
    rawNumerator same other phase wave scale norm axis
  denominator_eq : ∀ axis : Fin 3, coefficientDenominator (entry output axis) =
    (if axis = 2 then 2520 else horizontalDenominatorUnit scale * norm.val)
  exponent_eq : ∀ axis : Fin 3, (entry output axis).binary_exponent =
    (if axis = 2 then scale.vertical_exponent else scale.horizontal_exponent)

private theorem shape_denominator : kernel.SHAPE_DENOMINATOR = 2520#u64 := by
  with_unfolding_all rfl

private theorem weighted_successful (input : Integer 220#usize) (scale : kernel.PhysicalScale)
    (norm : U64) (output : WideInteger)
    (actual : kernel.with_wave_square input scale norm = ok (.Ok output)) :
    intDenote output = intDenote input * (scale.k0.val : ℤ) ^ 2 * norm.val := by
  unfold kernel.with_wave_square at actual
  unwrap_checked (Integer.widen 292#usize input) as wide, widenCall at actual
  unwrap_checked (Integer.scale_word wide scale.k0) as first, firstCall at actual
  unwrap_checked (Integer.scale_word first scale.k0) as second, secondCall at actual
  rw [scale_word_successful _ _ _ actual, scale_word_successful _ _ _ secondCall,
    scale_word_successful _ _ _ firstCall, widen_successful _ _ _ widenCall]
  ring

private theorem denominator_successful (scale : kernel.PhysicalScale) (norm : U64)
    (output : reference.Register 3#usize)
    (actual : kernel.horizontal_denominator scale norm = ok (.Ok output)) :
    natDenote output = horizontalDenominatorUnit scale * norm.val := by
  unfold kernel.horizontal_denominator at actual
  unwrap_checked (natural 3#usize kernel.SHAPE_DENOMINATOR) as shape, shapeCall at actual
  unwrap_checked (mul_word shape norm) as mode, modeCall at actual
  unwrap_checked (mul_word mode scale.k0) as wave, waveCall at actual
  unwrap_checked (mul_word wave scale.h) as depth, depthCall at actual
  rw [mul_word_successful _ _ _ actual, mul_word_successful _ _ _ depthCall,
    mul_word_successful _ _ _ waveCall, mul_word_successful _ _ _ modeCall,
    natural_successful _ _ _ shapeCall, shape_denominator]
  unfold horizontalDenominatorUnit
  change 2520 * norm.val * scale.k0.val * scale.h.val * scale.h.val = _
  ring

private def rotatePair (phase : Usize) (poloidal vertical : WideInteger) :
    Result (WideInteger × WideInteger) :=
  if phase = 0#usize then ok (poloidal, vertical)
  else do
    let a ← Integer.negate poloidal
    let b ← Integer.negate vertical
    ok (a, b)

private theorem rotate_pair_successful (phase : Usize) (poloidal vertical a b : WideInteger)
    (actual : rotatePair phase poloidal vertical = ok (a, b)) :
    intDenote a = phaseSign phase * intDenote poloidal ∧
      intDenote b = phaseSign phase * intDenote vertical := by
  by_cases cosine : phase = 0#usize
  · simp only [rotatePair, if_pos cosine, Result.ok.injEq, Prod.mk.injEq] at actual
    rcases actual with ⟨rfl, rfl⟩
    simp [phaseSign, cosine]
  · simp only [rotatePair, if_neg cosine] at actual
    obtain ⟨negatedP, negatedPCall, rest⟩ := bind_success (Integer.negate poloidal) _ _ actual
    obtain ⟨negatedV, negatedVCall, rest⟩ := bind_success (Integer.negate vertical) _ _ rest
    cases rest
    simp only [signed_negate_successful _ _ negatedPCall, signed_negate_successful _ _ negatedVCall,
      phaseSign, if_neg cosine, neg_mul, one_mul, and_self]

/-- Successful source assembly checks the denominator and transports the actual
integer arithmetic. The shift law is shared with the depth evaluator. -/
theorem assemble_phase_integer
    (same other : kernel.Jets) (phase : Usize) (wave : Array I32 2#usize) (scale : kernel.PhysicalScale)
    (output : Array VorticityCoefficient 3#usize)
    (actual : kernel.assemble_phase same other phase wave scale = ok (.Ok output)) :
    ∃ norm, AssembledPhase same other phase wave scale norm output := by
  unfold kernel.assemble_phase at actual
  obtain ⟨norm, normCall, actual⟩ := bind_success (kernel.wave_square wave) _ _ actual
  by_cases zero : norm = 0#u64
  · simp [zero] at actual
  rw [if_neg zero] at actual
  unwrap_checked (kernel.with_wave_square other.w scale norm) as w, wCall at actual
  unwrap_checked (Integer.scale_word w scale.h) as wh, whCall at actual
  unwrap_checked (Integer.scale_word wh scale.h) as whh, whhCall at actual
  unwrap_checked (kernel.shifted 292#usize whh scale.w_shift) as ws, wsCall at actual
  unwrap_checked (kernel.shifted 292#usize other.w_rr scale.w_rr_shift) as wrr, wrrCall at actual
  unwrap_checked (Integer.subtract wrr ws) as poloidal, poloidalCall at actual
  unwrap_checked (kernel.with_wave_square same.b_r scale norm) as br, brCall at actual
  unwrap_checked (Integer.scale_word br scale.h) as brh, brhCall at actual
  unwrap_checked (kernel.shifted 292#usize brh scale.b_r_shift) as gradient, gradientCall at actual
  unwrap_checked (kernel.with_wave_square other.b scale norm) as b, bCall at actual
  obtain ⟨⟨p, z⟩, rotated, actual⟩ := bind_success (rotatePair phase poloidal b) _ _ actual
  simp only [entry_call wave 0#usize (by decide), entry_call wave 1#usize (by decide), lift, bind_tc_ok] at actual
  let nx := core.convert.num.FromI64I32.from (entry wave (0 : Fin 2))
  let ny := core.convert.num.FromI64I32.from (entry wave (1 : Fin 2))
  obtain ⟨negativeY, negativeYCall, actual⟩ := bind_success (-. ny) _ _ actual
  unwrap_checked (kernel.signed_scale p negativeY) as px, pxCall at actual
  unwrap_checked (kernel.signed_scale gradient nx) as bx, bxCall at actual
  unwrap_checked (Integer.subtract px bx) as x, xCall at actual
  unwrap_checked (kernel.signed_scale p nx) as py, pyCall at actual
  unwrap_checked (kernel.signed_scale gradient ny) as byTerm, byTermCall at actual
  unwrap_checked (Integer.subtract py byTerm) as y, yCall at actual
  unwrap_checked (kernel.horizontal_denominator scale norm) as horizontal, horizontalCall at actual
  rw [clone_call, bind_tc_ok] at actual
  unwrap_checked (natural 3#usize kernel.SHAPE_DENOMINATOR) as vertical, verticalCall at actual
  cases actual
  have phases := rotate_pair_successful phase poloidal b p z rotated
  have pValue : intDenote p = rawPoloidal scale norm other phase := by
    rw [phases.1, signed_subtract_successful _ _ _ poloidalCall,
      ShiftArithmetic.shifted_successful _ _ _ _ wrrCall, ShiftArithmetic.shifted_successful _ _ _ _ wsCall,
      scale_word_successful _ _ _ whhCall, scale_word_successful _ _ _ whCall,
      weighted_successful _ _ _ _ wCall]
    unfold rawPoloidal
    ring
  have gradientValue : intDenote gradient = rawTransverseGradient scale norm same := by
    rw [ShiftArithmetic.shifted_successful _ _ _ _ gradientCall,
      scale_word_successful _ _ _ brhCall, weighted_successful _ _ _ _ brCall]
    rfl
  have zValue : intDenote z = phaseSign phase * intDenote other.b * (scale.k0.val : ℤ) ^ 2 * norm.val := by
    rw [phases.2, weighted_successful _ _ _ _ bCall]
    ring
  have nxValue : nx.val = (entry wave (0 : Fin 2)).val := core.convert.num.FromI64I32.from_val_eq _
  have nyValue : ny.val = (entry wave (1 : Fin 2)).val := core.convert.num.FromI64I32.from_val_eq _
  have xValue : intDenote x = rawNumerator same other phase wave scale norm 0 := by
    rw [signed_subtract_successful _ _ _ xCall, signed_scale_successful _ _ _ pxCall,
      signed_scale_successful _ _ _ bxCall, neg_value negativeYCall, nxValue, nyValue, pValue, gradientValue]
    unfold rawNumerator
    simp only [Matrix.cons_val_zero]
    ring
  have yValue : intDenote y = rawNumerator same other phase wave scale norm 1 := by
    rw [signed_subtract_successful _ _ _ yCall, signed_scale_successful _ _ _ pyCall,
      signed_scale_successful _ _ _ byTermCall, nxValue, nyValue, pValue, gradientValue]
    unfold rawNumerator
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    ring
  have horizontalValue := denominator_successful _ _ _ horizontalCall
  have verticalValue : natDenote vertical = 2520 := by
    rw [natural_successful _ _ _ verticalCall, shape_denominator]
    rfl
  refine ⟨norm, wave_square_successful _ _ normCall, by scalar_tac, ?_, ?_, ?_⟩
  · intro axis
    fin_cases axis
    · exact xValue
    · exact yValue
    · exact zValue
  · intro axis
    fin_cases axis
    · exact horizontalValue
    · exact horizontalValue
    · exact verticalValue
  · intro axis
    fin_cases axis <;> rfl

end Navier.FreeSurfaceResponseCurl.Source
