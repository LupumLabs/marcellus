import Navier.FreeSurfaceResponseCurl.Source.Funs
import Navier.FreeSurfaceResponseVerticalEnstrophy.Source.SharedArithmetic
import Navier.FreeSurfaceResponseDetailSource.ArrayFacts

/-! Transport of already verified register operations to the vorticity extraction. -/

open Aeneas Aeneas.Std Result WP NavierCurlSource

namespace Navier.FreeSurfaceResponseCurl.Source.SharedArithmetic

open Navier.FreeSurfaceResponseResidualSource
open Navier.SourceProofs.Arithmetic Navier.SourceProofs.Inventory
open Navier.FreeSurfaceResponseDetailSource.ArrayFacts (entry entry_call)
open Navier.FreeSurfaceResponseSurfaceNormalSource.ResultFacts (bind_success)
open free_surface.response.residual free_surface.response.vorticity
open scoped Navier.FreeSurfaceResponseVerticalEnstrophy.Source.SharedArithmetic

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 400000
set_option maxRecDepth 8192

abbrev natDenote {N : Usize} (register : reference.Register N) : ℕ := denote register
abbrev intDenote {N : Usize} (integer : arithmetic.Integer N) : ℤ := SignedArithmetic.denote integer

theorem parts_successful (word : U64) (part : Parts) (actual : parts word = ok (some part)) :
    WordAdmission.Decoded word part := by
  have body : parts word = NavierFreeSurfaceResponseResidualSource.free_surface.response.residual.parts word := by
    rfl
  rw [body] at actual
  exact WordAdmission.parts_successful word part actual

theorem natural_successful (N : Usize) (word : U64) (output : reference.Register N)
    (actual : arithmetic.natural N word = ok (.Ok output)) : natDenote output = word.val := by
  have body : arithmetic.natural N word =
      NavierFreeSurfaceResponseSurfaceObservationSource.free_surface.response.residual.arithmetic.natural N word := by
    rfl
  rw [body] at actual
  exact Navier.FreeSurfaceResponseSurfaceObservationSource.SharedArithmetic.natural_successful _ _ _ actual

theorem clone_call {N : Usize} (value : reference.Register N) :
    reference.Register.Insts.CoreCloneClone.clone value = ok value := by
  have body : reference.Register.Insts.CoreCloneClone.clone value =
      NavierFreeSurfaceResponseResidualSource.reference.Register.Insts.CoreCloneClone.clone value := by
    rfl
  rw [body]
  exact RegisterOps.clone_call value

theorem mul_word_successful {N : Usize} (input output : reference.Register N) (factor : U64)
    (actual : arithmetic.mul_word input factor = ok (.Ok output)) :
    natDenote output = natDenote input * factor.val := by
  have body : arithmetic.mul_word input factor =
      NavierFreeSurfaceResponseResidualSource.free_surface.response.residual.arithmetic.mul_word input factor := by
    rfl
  rw [body] at actual
  exact RegisterOps.mul_word_successful _ _ _ actual

theorem signed_successful {N : Usize} (value : reference.Register N) (negative : Bool)
    (output : arithmetic.Integer N) (actual : arithmetic.Integer.signed value negative = ok output) :
    intDenote output = (if negative then -(natDenote value : ℤ) else (natDenote value : ℤ)) ∧
      output.magnitude = value ∧ (natDenote value = 0 → output.negative = false) := by
  have body : arithmetic.Integer.signed value negative =
      NavierFreeSurfaceResponseSurfaceObservationSource.free_surface.response.residual.arithmetic.Integer.signed
        value negative := by rfl
  rw [body] at actual
  exact Navier.FreeSurfaceResponseSurfaceObservationSource.SharedArithmetic.signed_successful _ _ _ actual

theorem zero_value (N : Usize) : intDenote (arithmetic.Integer.ZERO N) = 0 := by
  have body : arithmetic.Integer.ZERO N =
      NavierFreeSurfaceResponseResidualSource.free_surface.response.residual.arithmetic.Integer.ZERO N := by
    with_unfolding_all rfl
  rw [body]
  exact SignedArithmetic.zero_value N

theorem signed_add_successful {N : Usize} (left right output : arithmetic.Integer N)
    (actual : arithmetic.Integer.add left right = ok (.Ok output)) :
    intDenote output = intDenote left + intDenote right := by
  have body : arithmetic.Integer.add left right =
      NavierFreeSurfaceResponseResidualSource.free_surface.response.residual.arithmetic.Integer.add left right := by
    rfl
  rw [body] at actual
  exact SignedArithmetic.add_successful _ _ _ actual

theorem signed_subtract_successful {N : Usize} (left right output : arithmetic.Integer N)
    (actual : arithmetic.Integer.subtract left right = ok (.Ok output)) :
    intDenote output = intDenote left - intDenote right := by
  have body : arithmetic.Integer.subtract left right =
      NavierFreeSurfaceResponseResidualSource.free_surface.response.residual.arithmetic.Integer.subtract left right := by
    rfl
  rw [body] at actual
  exact SignedArithmetic.subtract_successful _ _ _ actual

theorem signed_negate_successful {N : Usize} (input output : arithmetic.Integer N)
    (actual : arithmetic.Integer.negate input = ok output) :
    intDenote output = -intDenote input := by
  have body : arithmetic.Integer.negate input =
      NavierFreeSurfaceResponseResidualSource.free_surface.response.residual.arithmetic.Integer.negate input := by
    rfl
  rw [body] at actual
  have meaning := SignedArithmetic.negate_value input
  simpa only [actual, spec_ok] using meaning

theorem scale_word_successful {N : Usize} (input output : arithmetic.Integer N) (factor : U64)
    (actual : arithmetic.Integer.scale_word input factor = ok (.Ok output)) :
    intDenote output = intDenote input * (factor.val : ℤ) := by
  have body : arithmetic.Integer.scale_word input factor =
      NavierFreeSurfaceResponseResidualSource.free_surface.response.residual.arithmetic.Integer.scale_word input factor := by
    rfl
  rw [body] at actual
  exact SignedArithmetic.scale_word_successful _ _ _ actual

theorem widen_successful {N : Usize} (O : Usize) (input : arithmetic.Integer N)
    (output : arithmetic.Integer O) (actual : arithmetic.Integer.widen O input = ok (.Ok output)) :
    intDenote output = intDenote input := by
  have body : arithmetic.Integer.widen O input =
      NavierFreeSurfaceResponseResidualSource.free_surface.response.residual.arithmetic.Integer.widen O input := by
    rfl
  rw [body] at actual
  exact SignedArithmetic.widen_successful _ _ _ actual

theorem shifted_limb_spec {N : Usize} (register : reference.Register N) (shift output : Usize) :
    reference.Register.shifted_limb register shift output ⦃ returned =>
      returned.val = natDenote register * 2 ^ shift.val / radix ^ output.val % radix ⦄ := by
  have body : reference.Register.shifted_limb register shift output =
      NavierArithmeticSource.reference.Register.shifted_limb register shift output := by rfl
  rw [body]
  exact Navier.SourceProofs.Arithmetic.shifted_limb_spec register shift output

theorem unsigned_abs64_spec (value : I64) :
    core.num.I64.unsigned_abs value ⦃ out => out.val = value.val.natAbs ⦄ := by
  have body : core.num.I64.unsigned_abs value = NavierVerticalEnstrophySource.core.num.I64.unsigned_abs value := by
    rfl
  rw [body]
  exact Navier.FreeSurfaceResponseVerticalEnstrophy.Source.SharedArithmetic.unsigned_abs64_spec value

theorem unsigned_abs32_spec (value : I32) :
    core.num.I32.unsigned_abs value ⦃ out => out.val = value.val.natAbs ⦄ := by
  have body : core.num.I32.unsigned_abs value = NavierVerticalEnstrophySource.core.num.I32.unsigned_abs value := by
    rfl
  rw [body]
  exact Navier.FreeSurfaceResponseVerticalEnstrophy.Source.SharedArithmetic.unsigned_abs32_spec value

theorem signed_scale_successful {N : Usize} (input output : arithmetic.Integer N) (factor : I64)
    (actual : kernel.signed_scale input factor = ok (.Ok output)) :
    intDenote output = intDenote input * factor.val := by
  unfold kernel.signed_scale at actual
  obtain ⟨magnitude, magnitudeCall, magnitudeValue⟩ := spec_imp_exists (unsigned_abs64_spec factor)
  rw [magnitudeCall, bind_tc_ok] at actual
  unwrap_checked (arithmetic.Integer.scale_word input magnitude) as scaled, scaledCall at actual
  have val := scale_word_successful _ _ _ scaledCall
  rw [magnitudeValue, Int.natCast_natAbs] at val
  by_cases negative : factor < 0#i64
  · rw [if_pos negative] at actual
    obtain ⟨negated, negatedCall, rest⟩ := bind_success (arithmetic.Integer.negate scaled) _ _ actual
    cases rest
    rw [signed_negate_successful _ _ negatedCall, val, abs_of_neg (by scalar_tac : factor.val < 0)]
    ring
  · rw [if_neg negative] at actual
    cases actual
    rw [val, abs_of_nonneg (by scalar_tac : 0 ≤ factor.val)]

theorem add_value {ty : IScalarTy} {left right output : IScalar ty}
    (actual : left + right = ok output) : output.val = left.val + right.val := by
  have meaning := IScalar.add_equiv left right
  rw [actual] at meaning
  exact meaning.2.1

theorem sub_value {ty : IScalarTy} {left right output : IScalar ty}
    (actual : left - right = ok output) : output.val = left.val - right.val := by
  have meaning := IScalar.sub_equiv left right
  rw [actual] at meaning
  exact meaning.2.1

theorem mul_value {ty : IScalarTy} {left right output : IScalar ty}
    (actual : left * right = ok output) : output.val = left.val * right.val := by
  have meaning := IScalar.mul_equiv left right
  change IScalar.mul left right = ok output at actual
  rw [actual] at meaning
  exact meaning.2.2.1

theorem neg_value {ty : IScalarTy} {input output : IScalar ty}
    (actual : -. input = ok output) : output.val = -input.val := by
  have meaning := IScalar.tryMk_eq ty (-input.val)
  change IScalar.tryMk ty (-input.val) = ok output at actual
  rw [actual] at meaning
  exact meaning.1

theorem unsigned_mul_value {ty : UScalarTy} {left right output : UScalar ty}
    (actual : left * right = ok output) : output.val = left.val * right.val := by
  have meaning := UScalar.mul_equiv left right
  change UScalar.mul left right = ok output at actual
  rw [actual] at meaning
  exact meaning.2.1

theorem unsigned_add_value {ty : UScalarTy} {left right output : UScalar ty}
    (actual : left + right = ok output) : output.val = left.val + right.val := by
  have meaning := UScalar.add_equiv left right
  rw [actual] at meaning
  exact meaning.2.1

theorem wave_square_successful (wave : Array I32 2#usize) (output : U64)
    (actual : kernel.wave_square wave = ok output) :
    (output.val : ℤ) = (entry wave (0 : Fin 2)).val ^ 2 + (entry wave (1 : Fin 2)).val ^ 2 := by
  let wx := entry wave (0 : Fin 2)
  let wy := entry wave (1 : Fin 2)
  unfold kernel.wave_square at actual
  simp only [entry_call wave 0#usize (by decide), entry_call wave 1#usize (by decide),
    bind_tc_ok] at actual
  obtain ⟨xAbs, xCall, rest⟩ := bind_success (core.num.I32.unsigned_abs wx) _ _ actual
  simp only [lift, bind_tc_ok] at rest
  obtain ⟨yAbs, yCall, rest⟩ := bind_success (core.num.I32.unsigned_abs wy) _ _ rest
  let x := core.convert.num.FromU64U32.from xAbs
  let y := core.convert.num.FromU64U32.from yAbs
  obtain ⟨xx, xxCall, rest⟩ := bind_success (x * x) _ _ rest
  obtain ⟨yy, yyCall, rest⟩ := bind_success (y * y) _ _ rest
  have xValue := unsigned_abs32_spec wx
  have yValue := unsigned_abs32_spec wy
  rw [xCall, spec_ok] at xValue
  rw [yCall, spec_ok] at yValue
  have xNat : x.val = wx.val.natAbs := (core.convert.num.FromU64U32.from_val_eq xAbs).trans xValue
  have yNat : y.val = wy.val.natAbs := (core.convert.num.FromU64U32.from_val_eq yAbs).trans yValue
  change (output.val : ℤ) = wx.val ^ 2 + wy.val ^ 2
  rw [unsigned_add_value rest, unsigned_mul_value xxCall, unsigned_mul_value yyCall, xNat, yNat]
  push_cast
  simp only [← pow_two, sq_abs]

end Navier.FreeSurfaceResponseCurl.Source.SharedArithmetic
