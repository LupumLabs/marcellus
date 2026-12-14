import Navier.FreeSurfaceResponseVerticalEnstrophy.Source.Funs
import Navier.FreeSurfaceResponseSurfaceObservationSource.SharedArithmetic
import Navier.FreeSurfaceResponseSurfaceNormalSource.ResultFacts
import Navier.Arithmetic.ShiftedLimb

/-! The shared types are aliases of the prior source captures. These equalities
check the actual emitted bodies before transporting their arithmetic specifications. -/

open Aeneas Aeneas.Std Result WP NavierVerticalEnstrophySource

namespace Navier.FreeSurfaceResponseVerticalEnstrophy.Source.SharedArithmetic

open Navier.FreeSurfaceResponseResidualSource
open Navier.SourceProofs.Arithmetic Navier.SourceProofs.Inventory
open free_surface.response.residual

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

abbrev natDenote {N : Usize} (register : reference.Register N) : ℕ := denote register

abbrev intDenote {N : Usize} (integer : arithmetic.Integer N) : ℤ := SignedArithmetic.denote integer

scoped macro "unwrap_checked " first:term " as " value:ident ", " called:ident " at " actual:ident : tactic =>
  `(tactic|
    (have saved := $actual
     clear $actual
     obtain ⟨reply, $called, $actual⟩ :=
       Navier.FreeSurfaceResponseSurfaceNormalSource.ResultFacts.bind_success $first _ _ saved
     clear saved
     have hasValue : ∃ input, reply = core.result.Result.Ok input := by
       cases reply with
       | Ok input => exact ⟨input, rfl⟩
       | Err error =>
         simp! [core.result.Result.Insts.CoreOpsTry.branch,
           core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
           core.convert.FromSame.from] at $actual:ident
     obtain ⟨$value, replyValue⟩ := hasValue
     rw [replyValue] at $called:ident $actual:ident
     clear replyValue reply
     simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at $actual:ident))

theorem parts_spec (word : U64) : parts word ⦃ returned => WordAdmission.PartsMeaning word returned ⦄ := by
  have body : parts word = NavierFreeSurfaceResponseResidualSource.free_surface.response.residual.parts word := rfl
  rw [body]
  exact WordAdmission.parts_spec word

theorem parts_successful (word : U64) (part : Parts) (called : parts word = ok (some part)) :
    WordAdmission.Decoded word part := by
  have body : parts word = NavierFreeSurfaceResponseResidualSource.free_surface.response.residual.parts word := rfl
  rw [body] at called
  exact WordAdmission.parts_successful word part called

theorem bit_length_successful (word : U64) (output : I32) (called : bit_length word = ok output) :
    output.val = (if word.val = 0 then 0 else (word.val.log2 + 1 : ℕ)) ∧
      0 ≤ output.val ∧ output.val ≤ 64 := by
  have body : bit_length word =
      NavierFreeSurfaceResponseSurfaceObservationSource.free_surface.response.residual.bit_length word := rfl
  rw [body] at called
  exact Navier.FreeSurfaceResponseSurfaceObservationSource.SharedArithmetic.bit_length_successful word output called

theorem natural_successful (N : Usize) (word : U64) (output : reference.Register N)
    (called : arithmetic.natural N word = ok (.Ok output)) : natDenote output = word.val := by
  have body : arithmetic.natural N word =
      NavierFreeSurfaceResponseSurfaceObservationSource.free_surface.response.residual.arithmetic.natural N word := rfl
  rw [body] at called
  exact Navier.FreeSurfaceResponseSurfaceObservationSource.SharedArithmetic.natural_successful N word output called

theorem add_successful {N : Usize} (left right output : reference.Register N)
    (called : arithmetic.add left right = ok (.Ok output)) :
    natDenote output = natDenote left + natDenote right := by
  have body : arithmetic.add left right =
      NavierFreeSurfaceResponseResidualSource.free_surface.response.residual.arithmetic.add left right := rfl
  rw [body] at called
  exact RegisterOps.add_successful left right output called

theorem mul_word_successful {N : Usize} (value output : reference.Register N) (factor : U64)
    (called : arithmetic.mul_word value factor = ok (.Ok output)) :
    natDenote output = natDenote value * factor.val := by
  have body : arithmetic.mul_word value factor =
      NavierFreeSurfaceResponseResidualSource.free_surface.response.residual.arithmetic.mul_word value factor := rfl
  rw [body] at called
  exact RegisterOps.mul_word_successful value output factor called

theorem multiply_successful {L R : Usize} (O : Usize) (left : reference.Register L)
    (right : reference.Register R) (output : reference.Register O)
    (called : arithmetic.multiply O left right = ok (.Ok output)) :
    natDenote output = natDenote left * natDenote right := by
  have body : arithmetic.multiply O left right =
      NavierFreeSurfaceResponseResidualSource.free_surface.response.residual.arithmetic.multiply O left right := by
    with_unfolding_all rfl
  rw [body] at called
  exact RegisterProduct.multiply_successful O left right output called

theorem signed_successful {N : Usize} (value : reference.Register N) (negative : Bool)
    (output : arithmetic.Integer N) (called : arithmetic.Integer.signed value negative = ok output) :
    intDenote output = (if negative then -(natDenote value : ℤ) else (natDenote value : ℤ)) ∧
      output.magnitude = value ∧ (natDenote value = 0 → output.negative = false) := by
  have body : arithmetic.Integer.signed value negative =
      NavierFreeSurfaceResponseSurfaceObservationSource.free_surface.response.residual.arithmetic.Integer.signed
        value negative := rfl
  rw [body] at called
  exact Navier.FreeSurfaceResponseSurfaceObservationSource.SharedArithmetic.signed_successful value negative output called

theorem zero_nat (N : Usize) : natDenote (reference.Register.ZERO N) = 0 := by
  have body : reference.Register.ZERO N =
      NavierFreeSurfaceResponseSurfaceObservationSource.reference.Register.ZERO N := by
    with_unfolding_all rfl
  rw [body]
  exact Navier.FreeSurfaceResponseSurfaceObservationSource.SharedArithmetic.zero_nat N

theorem zero_value (N : Usize) : intDenote (arithmetic.Integer.ZERO N) = 0 := by
  have body : arithmetic.Integer.ZERO N =
      NavierFreeSurfaceResponseResidualSource.free_surface.response.residual.arithmetic.Integer.ZERO N := by
    with_unfolding_all rfl
  rw [body]
  exact SignedArithmetic.zero_value N

theorem signed_add_successful {N : Usize} (left right output : arithmetic.Integer N)
    (called : arithmetic.Integer.add left right = ok (.Ok output)) :
    intDenote output = intDenote left + intDenote right := by
  have body : arithmetic.Integer.add left right =
      NavierFreeSurfaceResponseResidualSource.free_surface.response.residual.arithmetic.Integer.add left right := rfl
  rw [body] at called
  exact SignedArithmetic.add_successful left right output called

theorem signed_subtract_successful {N : Usize} (left right output : arithmetic.Integer N)
    (called : arithmetic.Integer.subtract left right = ok (.Ok output)) :
    intDenote output = intDenote left - intDenote right := by
  have body : arithmetic.Integer.subtract left right =
      NavierFreeSurfaceResponseResidualSource.free_surface.response.residual.arithmetic.Integer.subtract left right := rfl
  rw [body] at called
  exact SignedArithmetic.subtract_successful left right output called

theorem scale_word_successful {N : Usize} (value output : arithmetic.Integer N) (factor : U64)
    (called : arithmetic.Integer.scale_word value factor = ok (.Ok output)) :
    intDenote output = intDenote value * (factor.val : ℤ) := by
  have body : arithmetic.Integer.scale_word value factor =
      NavierFreeSurfaceResponseResidualSource.free_surface.response.residual.arithmetic.Integer.scale_word value factor := rfl
  rw [body] at called
  exact SignedArithmetic.scale_word_successful value output factor called

theorem signed_multiply_successful {N R : Usize} (O : Usize) (left : arithmetic.Integer N)
    (right : arithmetic.Integer R) (output : arithmetic.Integer O)
    (called : arithmetic.Integer.multiply O left right = ok (.Ok output)) :
    intDenote output = intDenote left * intDenote right := by
  have body : arithmetic.Integer.multiply O left right =
      NavierFreeSurfaceResponseResidualSource.free_surface.response.residual.arithmetic.Integer.multiply O left right := by
    with_unfolding_all rfl
  rw [body] at called
  exact SignedArithmetic.multiply_successful O left right output called

theorem shifted_limb_spec {N : Usize} (register : reference.Register N) (shift output : Usize) :
    reference.Register.shifted_limb register shift output ⦃ returned =>
      returned.val = natDenote register * 2 ^ shift.val / radix ^ output.val % radix ⦄ := by
  have body : reference.Register.shifted_limb register shift output =
      NavierArithmeticSource.reference.Register.shifted_limb register shift output := rfl
  rw [body]
  exact Navier.SourceProofs.Arithmetic.shifted_limb_spec register shift output

theorem transverse_coefficient_call (index power : Usize) :
    free_surface.response.basis.transverse_coefficient index power =
      NavierFreeSurfaceResponseSource.free_surface.response.basis.transverse_coefficient index power := by
  with_unfolding_all rfl

theorem unsigned_abs64_spec (value : I64) :
    core.num.I64.unsigned_abs value ⦃ out => out.val = value.val.natAbs ⦄ := by
  have bound : value.val.natAbs < 2^64 := by
    have lower := value.hmin
    have upper := value.hmax
    have integer : (value.val.natAbs : ℤ) < 2^64 := by
      rw [Int.natCast_natAbs, abs_lt]
      constructor <;> scalar_tac
    exact_mod_cast integer
  unfold core.num.I64.unsigned_abs
  simp only [spec_ok]
  change value.val.natAbs % 2^64 = value.val.natAbs
  exact Nat.mod_eq_of_lt bound

theorem unsigned_abs32_spec (value : I32) :
    core.num.I32.unsigned_abs value ⦃ out => out.val = value.val.natAbs ⦄ := by
  have bound : value.val.natAbs < 2^32 := by
    have lower := value.hmin
    have upper := value.hmax
    have integer : (value.val.natAbs : ℤ) < 2^32 := by
      rw [Int.natCast_natAbs, abs_lt]
      constructor <;> scalar_tac
    exact_mod_cast integer
  unfold core.num.I32.unsigned_abs
  simp only [spec_ok]
  change value.val.natAbs % 2^32 = value.val.natAbs
  exact Nat.mod_eq_of_lt bound

end Navier.FreeSurfaceResponseVerticalEnstrophy.Source.SharedArithmetic
