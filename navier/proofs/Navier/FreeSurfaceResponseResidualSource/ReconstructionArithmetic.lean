import Navier.FreeSurfaceResponseResidualSource.WordAdmission
import Mathlib.Data.Rat.Floor

/-! Actual signed reconstruction scaling and exact original-word integer units.
The floor is only a total definition; every successful conversion proves its
argument to be the exact integer returned by the source. -/

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceResponseResidualSource

namespace Navier.FreeSurfaceResponseResidualSource.ReconstructionArithmetic

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section
open free_surface.response.residual

abbrev Integer64 := arithmetic.Integer 64#usize

def scaledInteger (word : U64) (bits : U32) : ℤ :=
  ⌊Navier.FreeSurfaceResponse.ResidualWords.rationalWord word.val * (2 : ℚ)^bits.val⌋

def WordExact (word : U64) (bits : U32) : Prop :=
  Navier.SourceProofs.Word.exponent word < 2047 ∧
    (scaledInteger word bits : ℚ) =
      Navier.FreeSurfaceResponse.ResidualWords.rationalWord word.val * (2 : ℚ)^bits.val

theorem scaled_word_spec (word : U64) (bits : U32) (bound : bits.val < 256) :
    scaled_word word bits ⦃ returned => SignedArithmetic.Meaning (fun output =>
      SignedArithmetic.denote output = scaledInteger word bits ∧ WordExact word bits) returned ⦄ := by
  obtain ⟨returned, called, correct⟩ := spec_imp_exists (WordAdmission.scaled_word_spec word bits bound)
  rw [called, spec_ok]
  cases returned with
  | Err _ => trivial
  | Ok output =>
    rcases correct with ⟨finite, value, _⟩
    have integral : (SignedArithmetic.denote output : ℚ) =
        Navier.FreeSurfaceResponse.ResidualWords.rationalWord word.val * (2 : ℚ)^bits.val :=
      (div_eq_iff (pow_ne_zero _ (by norm_num : (2 : ℚ) ≠ 0))).1 value
    have same : SignedArithmetic.denote output = scaledInteger word bits := by
      unfold scaledInteger
      rw [← integral, Int.floor_intCast]
    exact ⟨same, finite, by simpa only [← same] using integral⟩

/-- Continuation form of the emitted Capacity propagation. -/
theorem branch_spec {β : Type} (first : Result (core.result.Result Integer64 arithmetic.Capacity))
    (next : core.ops.control_flow.ControlFlow
      (core.result.Result core.convert.Infallible arithmetic.Capacity) Integer64 → Result β)
    (P : Integer64 → Prop) (Q : Post β)
    (first_post : first ⦃ reply => SignedArithmetic.Meaning P reply ⦄)
    (refuses : ∀ error, next (.Break (.Err error)) ⦃ Q ⦄)
    (continues : ∀ value, P value → next (.Continue value) ⦃ Q ⦄) :
    (do let reply ← first
        let branch ← core.result.Result.Insts.CoreOpsTry.branch reply
        next branch) ⦃ Q ⦄ := by
  obtain ⟨reply, called, meaning⟩ := spec_imp_exists first_post
  rw [called, bind_tc_ok]
  cases reply with
  | Ok value =>
    simpa only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] using continues value meaning
  | Err error =>
    simpa only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] using refuses error

set_option backward.isDefEq.respectTransparency false in
theorem signed_scale_spec (input : Integer64) (coefficient : I64)
    (lower : -1000000000 ≤ coefficient.val) (upper : coefficient.val ≤ 1000000000) :
    assembly.signed_scale input coefficient ⦃ returned => SignedArithmetic.Meaning (fun output =>
      SignedArithmetic.denote output = SignedArithmetic.denote input * coefficient.val) returned ⦄ := by
  unfold assembly.signed_scale
  by_cases negative : coefficient.val < 0
  · have negative' : coefficient < 0#i64 := by scalar_tac
    obtain ⟨opposite, opposite_call, opposite_value⟩ := spec_imp_exists
      (HNeg.hNeg.step coefficient (by scalar_tac))
    let factor := IScalar.hcast .U64 opposite
    have factor_value : (factor.val : ℤ) = opposite.val := by
      have converted := IScalar.hcast_inBounds_spec .U64 opposite (by scalar_tac)
      exact converted
    rw [if_pos negative', opposite_call, bind_tc_ok, bind_tc_ok]
    obtain ⟨returned, called, meaning⟩ := spec_imp_exists (SignedArithmetic.scale_word_spec input factor)
    rw [called, bind_tc_ok]
    cases returned with
    | Err _ => trivial
    | Ok scaled =>
      change (if coefficient < 0#i64 then do
        let negated ← arithmetic.Integer.negate scaled
        ok (core.result.Result.Ok negated) else ok (core.result.Result.Ok scaled)) ⦃ _ ⦄
      rw [if_pos negative']
      obtain ⟨output, output_call, output_value⟩ := spec_imp_exists (SignedArithmetic.negate_value scaled)
      rw [output_call, bind_tc_ok, spec_ok]
      change SignedArithmetic.denote output = _
      change SignedArithmetic.denote scaled = _ at meaning
      rw [output_value, meaning, factor_value, opposite_value]
      ring
  · have negative' : ¬coefficient < 0#i64 := by scalar_tac
    let factor := IScalar.hcast .U64 coefficient
    have factor_value : (factor.val : ℤ) = coefficient.val := by
      have converted := IScalar.hcast_inBounds_spec .U64 coefficient (by scalar_tac)
      exact converted
    rw [if_neg negative', bind_tc_ok]
    obtain ⟨returned, called, meaning⟩ := spec_imp_exists (SignedArithmetic.scale_word_spec input factor)
    rw [called, bind_tc_ok]
    cases returned with
    | Err _ => trivial
    | Ok output =>
      change (if coefficient < 0#i64 then do
        let negated ← arithmetic.Integer.negate output
        ok (core.result.Result.Ok negated) else ok (core.result.Result.Ok output)) ⦃ _ ⦄
      rw [if_neg negative', spec_ok]
      change SignedArithmetic.denote output = _
      simpa only [factor_value, SignedArithmetic.Meaning] using meaning

end
end Navier.FreeSurfaceResponseResidualSource.ReconstructionArithmetic
