import Navier.FreeSurfaceResponseSurfaceObservationSource.SharedArithmetic
import Navier.FreeSurfaceResponseSurfaceNormalSource.ResultFacts

/-! Exact Q64 promotion and checked root predicates from the emitted source.
Promotion retains both U128 limbs, including the endpoint 2^64.
-/

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceResponseSurfaceObservationSource

namespace Navier.FreeSurfaceResponseSurfaceObservationSource.RootArithmetic

open Navier.SourceProofs.Inventory
open SharedArithmetic
open Navier.FreeSurfaceResponseSurfaceNormalSource.ResultFacts
open free_surface.response.catalogue_observation
open free_surface.response.residual.arithmetic

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

abbrev Natural := reference.Register 96#usize
abbrev unitNat : ℕ := 2 ^ 64
def unit : U128 := 18446744073709551616#u128

theorem unit_value : unit.val = unitNat := rfl

theorem unit_square : unitNat ^ 2 = (2 : ℕ) ^ 128 := by norm_num

theorem unit_call : CATALOGUE_OBSERVATION_UNIT_Q64 = ok unit := by
  unfold CATALOGUE_OBSERVATION_UNIT_Q64
  obtain ⟨output, called, value, _⟩ := spec_imp_exists
    (U128.ShiftLeft_IScalar_spec 1#u128 64#i32 (by decide) (by decide))
  have shiftedValue : (1#u128).val <<< (64#i32).toNat = (2 : ℕ) ^ 64 := by
    change (1 : ℕ) <<< 64 = (2 : ℕ) ^ 64
    simp only [Nat.shiftLeft_eq,one_mul]
  have bounded : (2 : ℕ) ^ 64 < 2 ^ 128 := by norm_num
  rw [shiftedValue,show U128.size = (2 : ℕ) ^ 128 from by norm_num [U128.size,U128.numBits],
    Nat.mod_eq_of_lt bounded] at value
  have same : output = unit := by
    apply UScalar.eq_imp
    exact value.trans unit_value.symm
  simpa only [same] using called

private def promoted (low high top : U64) : reference.Register 3#usize :=
  {limbs := Array.make 3#usize [low,high,top]}

private theorem promoted_value (low high top : U64) :
    natDenote (promoted low high top) = low.val + high.val * radix + top.val * radix ^ 2 := by
  change value [low,high,top] 3 = low.val + high.val * radix + top.val * radix ^ 2
  rw [value_succ,value_succ,value_succ,value_zero]
  simp only [List.getElem!_cons_zero,List.getElem!_cons_succ,
    Nat.zero_add,pow_zero,pow_one,mul_one]

private theorem promoted_zero_value (low high : U64) :
    natDenote (promoted low high 0#u64) = low.val + high.val * radix := by
  have identity := promoted_value low high 0#u64
  have removed : (0#u64).val * radix ^ 2 = 0 := Nat.zero_mul _
  exact identity.trans ((congrArg (fun term => low.val + high.val * radix + term) removed).trans
    (Nat.add_zero _))

private theorem q64_register_call (input high : U128)
    (shifted : input >>> 64#i32 = ok high) :
    kernel.q64_register input = ok (promoted (UScalar.cast .U64 input) (UScalar.cast .U64 high) 0#u64) := by
  unfold kernel.q64_register
  rw [show lift (UScalar.cast .U64 input) = ok (UScalar.cast .U64 input) from rfl,bind_tc_ok,
    shifted,bind_tc_ok]
  rfl

theorem q64_register_spec (input : U128) :
    kernel.q64_register input ⦃ output => natDenote output = input.val ⦄ := by
  obtain ⟨high, shifted, highValue, _⟩ := spec_imp_exists
    (U128.ShiftRight_IScalar_spec input 64#i32 (by decide) (by decide))
  have highNat : high.val = input.val / 2 ^ 64 := by
    simpa only [Nat.shiftRight_eq_div_pow, show (64#i32).toNat = 64 from rfl] using highValue
  have highBound : high.val < 2 ^ 64 := by
    rw [highNat]
    apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 64)).2
    have bound : input.val < 2 ^ 128 := input.bv.isLt
    simpa only [← pow_add, show 64 + 64 = 128 from rfl] using bound
  have lowNat : (UScalar.cast .U64 input).val = input.val % 2 ^ 64 := by
    simp [UScalar.cast_val_eq]
  have highCast : (UScalar.cast .U64 high).val = high.val :=
    UScalar.cast_val_mod_pow_of_inBounds_eq .U64 high highBound
  have denotation : natDenote (promoted (UScalar.cast .U64 input) (UScalar.cast .U64 high) 0#u64) = input.val := by
    refine (promoted_zero_value _ _).trans ?_
    rw [lowNat,highCast,highNat]
    change input.val % 2 ^ 64 + input.val / 2 ^ 64 * 2 ^ 64 = input.val
    exact Nat.mod_add_div' input.val (2 ^ 64)
  have called := q64_register_call input high shifted
  simpa only [called,spec_ok] using denotation

theorem q64_register_successful (input : U128) (output : reference.Register 3#usize)
    (actual : kernel.q64_register input = ok output) : natDenote output = input.val := by
  have specification := q64_register_spec input
  simpa only [actual, spec_ok] using specification

theorem q64_endpoint (output : reference.Register 3#usize)
    (actual : kernel.q64_register unit = ok output) : natDenote output = 2 ^ 64 := by
  exact (q64_register_successful unit output actual).trans unit_value

private def q128 : reference.Register 3#usize :=
  promoted 0#u64 0#u64 1#u64

private theorem q128_value : natDenote q128 = 2 ^ 128 := by
  have identity := promoted_value 0#u64 0#u64 1#u64
  have removed : (0#u64).val * radix = 0 := Nat.zero_mul _
  have first : (0#u64).val + (0#u64).val * radix = 0 :=
    (congrArg (fun term => (0#u64).val + term) removed).trans (Nat.zero_add 0)
  have top : (1#u64).val * radix ^ 2 = radix ^ 2 := Nat.one_mul _
  exact identity.trans ((congrArg₂ Nat.add first top).trans ((Nat.zero_add _).trans unit_square))

theorem times_q128_successful (input output : Natural)
    (actual : kernel.times_q128 input = ok (.Ok output)) :
    natDenote output = 2 ^ 128 * natDenote input := by
  unfold kernel.times_q128 at actual
  change free_surface.response.residual.arithmetic.multiply 96#usize input q128 = ok (.Ok output) at actual
  rw [multiply_successful 96#usize input q128 output actual, q128_value, Nat.mul_comm]

local macro "extract_checked " first:term " as " value:ident ", " called:ident " at " actual:ident : tactic =>
  `(tactic|
    (have saved := $actual
     clear $actual
     obtain ⟨reply, $called, $actual⟩ := bind_success $first _ _ saved
     clear saved
     have has_value : ∃ input, reply = core.result.Result.Ok input := by
       cases reply with
       | Ok input => exact ⟨input, rfl⟩
       | Err error =>
         simp! [core.result.Result.Insts.CoreOpsTry.branch,
           core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
           core.convert.FromSame.from] at $actual:ident
     obtain ⟨$value, reply_value⟩ := has_value
     rw [reply_value] at $called:ident $actual:ident
     simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at $actual:ident))

theorem lower_predicate_successful (input : U128) (total target : Natural) (answer : Bool)
    (actual : kernel.lower_predicate input total target = ok (.Ok answer)) :
    answer = true ↔ input.val ^ 2 * natDenote total ≤ natDenote target := by
  unfold kernel.lower_predicate at actual
  obtain ⟨promoted, promotedCall, actual⟩ := bind_success _ _ _ actual
  have promotedValue := q64_register_successful input promoted promotedCall
  extract_checked (multiply 96#usize promoted promoted) as square, squareCall at actual
  extract_checked (multiply 96#usize square total) as left, leftCall at actual
  obtain ⟨order, compared, actual⟩ := bind_success _ _ _ actual
  have ordered := compare_spec left target
  have comparison : Ordered (natDenote left) (natDenote target) order := by
    simpa only [compared, spec_ok] using ordered
  have leftValue : natDenote left = input.val ^ 2 * natDenote total := by
    rw [multiply_successful 96#usize square total left leftCall,
      multiply_successful 96#usize promoted promoted square squareCall, promotedValue, pow_two]
  rw [leftValue] at comparison
  cases order with
  | lt =>
    cases actual
    exact ⟨fun _ => comparison.le, fun _ => rfl⟩
  | eq =>
    cases actual
    exact ⟨fun _ => comparison.le, fun _ => rfl⟩
  | gt =>
    cases actual
    constructor
    · intro impossible; cases impossible
    · intro bounded
      exact False.elim ((Nat.not_le_of_gt comparison) bounded)

theorem upper_predicate_successful (input : U128) (denominator target : Natural) (answer : Bool)
    (actual : kernel.upper_predicate input denominator target = ok (.Ok answer)) :
    answer = true ↔ natDenote target ≤ input.val ^ 2 * natDenote denominator := by
  unfold kernel.upper_predicate at actual
  obtain ⟨promoted, promotedCall, actual⟩ := bind_success _ _ _ actual
  have promotedValue := q64_register_successful input promoted promotedCall
  extract_checked (multiply 96#usize promoted promoted) as square, squareCall at actual
  extract_checked (multiply 96#usize square denominator) as left, leftCall at actual
  obtain ⟨order, compared, actual⟩ := bind_success _ _ _ actual
  have ordered := compare_spec left target
  have comparison : Ordered (natDenote left) (natDenote target) order := by
    simpa only [compared, spec_ok] using ordered
  have leftValue : natDenote left = input.val ^ 2 * natDenote denominator := by
    rw [multiply_successful 96#usize square denominator left leftCall,
      multiply_successful 96#usize promoted promoted square squareCall, promotedValue, pow_two]
  rw [leftValue] at comparison
  cases order with
  | lt =>
    cases actual
    constructor
    · intro impossible; cases impossible
    · intro bounded
      exact False.elim ((Nat.not_le_of_gt comparison) bounded)
  | eq =>
    cases actual
    exact ⟨fun _ => comparison.ge, fun _ => rfl⟩
  | gt =>
    cases actual
    exact ⟨fun _ => comparison.le, fun _ => rfl⟩

end Navier.FreeSurfaceResponseSurfaceObservationSource.RootArithmetic
