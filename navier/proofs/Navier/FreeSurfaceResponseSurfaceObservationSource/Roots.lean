import Navier.FreeSurfaceResponseSurfaceObservationSource.RootSearch

/-! Source-return Q64 certificates. These theorems consume the actual emitted
root helpers, including their exact zero branches and checked search calls.
-/

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceResponseSurfaceObservationSource

namespace Navier.FreeSurfaceResponseSurfaceObservationSource.Roots

open Navier.SourceProofs.Inventory
open RootArithmetic RootSearch SharedArithmetic
open Navier.FreeSurfaceResponseSurfaceNormalSource.ResultFacts
open free_surface.response.catalogue_observation
open free_surface.response.residual.arithmetic

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

local macro "extract_checked " first:term " as " value:ident ", " called:ident " at " actual:ident : tactic =>
  `(tactic|
    (have saved := $actual
     clear $actual
     obtain ⟨reply, $called, $actual⟩ := bind_success $first _ _ saved
     clear saved
     have has_value : ∃ input, reply = core.result.Result.Ok input := by
       cases reply with
       | Ok input => exact ⟨input,rfl⟩
       | Err error => simp! [core.result.Result.Insts.CoreOpsTry.branch,
           core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
           core.convert.FromSame.from] at $actual:ident
     obtain ⟨$value, reply_value⟩ := has_value
     rw [reply_value] at $called:ident $actual:ident
     simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at $actual:ident))

theorem inverse_root_zero (numerator : Natural) (denominator : reference.NonZeroRegister 96#usize)
    (zero : natDenote numerator = 0) :
    kernel.inverse_root numerator denominator = ok (.Ok unit) := by
  obtain ⟨answer,called,specification⟩ := spec_imp_exists (is_zero_spec numerator)
  have isTrue := specification.mpr zero
  unfold kernel.inverse_root
  rw [called,bind_tc_ok,isTrue,if_pos rfl,unit_call,bind_tc_ok]

theorem difference_root_zero (numerator : Natural) (denominator : reference.NonZeroRegister 96#usize)
    (zero : natDenote numerator = 0) :
    kernel.difference_root numerator denominator = ok (.Ok 0#u128) := by
  obtain ⟨answer,called,specification⟩ := spec_imp_exists (is_zero_spec numerator)
  have isTrue := specification.mpr zero
  unfold kernel.difference_root
  rw [called,bind_tc_ok,isTrue,if_pos rfl]

theorem inverse_root_successful (numerator : Natural) (denominator : reference.NonZeroRegister 96#usize)
    (_positive : 0 < natDenote denominator) (output : U128)
    (actual : kernel.inverse_root numerator denominator = ok (.Ok output)) :
    output.val ≤ 2 ^ 64 ∧
      output.val ^ 2 * (natDenote denominator + natDenote numerator) ≤ 2 ^ 128 * natDenote denominator := by
  unfold kernel.inverse_root at actual
  obtain ⟨answer,called,actual⟩ := bind_success _ _ _ actual
  have specification := is_zero_spec numerator
  have meaning : answer = true ↔ natDenote numerator = 0 := by
    simpa only [called,spec_ok] using specification
  cases answer with
  | false =>
    simp only [Bool.false_eq_true,reduceIte] at actual
    rw [nonzero_register_call,bind_tc_ok] at actual
    extract_checked (add numerator denominator) as total,totalCall at actual
    extract_checked (kernel.times_q128 denominator) as target,targetCall at actual
    obtain ⟨bounded,outward⟩ := lower_search_successful total target output actual
    have totalValue := SharedArithmetic.add_successful numerator denominator total totalCall
    have targetValue := times_q128_successful denominator target targetCall
    refine ⟨bounded,?_⟩
    simpa only [totalValue,targetValue,Nat.add_comm] using outward
  | true =>
    have numeratorZero := meaning.mp rfl
    simp only [reduceIte,unit_call,bind_tc_ok] at actual
    cases actual
    refine ⟨unit_value.le,?_⟩
    have totalValue : natDenote denominator + natDenote numerator = natDenote denominator :=
      (congrArg (fun value => natDenote denominator + value) numeratorZero).trans (Nat.add_zero _)
    have squareValue : unit.val ^ 2 = 2 ^ 128 :=
      (congrArg (fun value : ℕ => value ^ 2) unit_value).trans unit_square
    exact (congrArg₂ Nat.mul squareValue totalValue).le

theorem difference_root_successful (numerator : Natural) (denominator : reference.NonZeroRegister 96#usize)
    (_positive : 0 < natDenote denominator) (output : U128)
    (actual : kernel.difference_root numerator denominator = ok (.Ok output)) :
    output.val ≤ 2 ^ 64 ∧
      min (natDenote numerator) (natDenote denominator) * 2 ^ 128 ≤ output.val ^ 2 * natDenote denominator := by
  unfold kernel.difference_root at actual
  obtain ⟨answer,called,actual⟩ := bind_success _ _ _ actual
  have specification := is_zero_spec numerator
  have meaning : answer = true ↔ natDenote numerator = 0 := by
    simpa only [called,spec_ok] using specification
  cases answer with
  | false =>
    simp only [Bool.false_eq_true,reduceIte] at actual
    rw [nonzero_register_call,bind_tc_ok] at actual
    obtain ⟨order,compared,actual⟩ := bind_success _ _ _ actual
    have specification := compare_spec numerator denominator
    have comparison : Ordered (natDenote numerator) (natDenote denominator) order := by
      simpa only [compared,spec_ok] using specification
    obtain ⟨effective,effectiveCall,actual⟩ := bind_success _ _ _ actual
    have effectiveValue : natDenote effective = min (natDenote numerator) (natDenote denominator) := by
      cases order with
      | lt =>
        cases effectiveCall
        exact (min_eq_left comparison.le).symm
      | eq =>
        cases effectiveCall
        exact (min_eq_right comparison.ge).symm
      | gt =>
        cases effectiveCall
        exact (min_eq_right comparison.le).symm
    extract_checked (kernel.times_q128 effective) as target,targetCall at actual
    have targetValue := times_q128_successful effective target targetCall
    have initial : natDenote target ≤ 2 ^ 128 * natDenote denominator := by
      rw [targetValue,effectiveValue]
      exact Nat.mul_le_mul_left _ (min_le_right _ _)
    obtain ⟨bounded,outward⟩ := upper_search_successful denominator target initial output actual
    refine ⟨bounded,?_⟩
    simpa only [targetValue,effectiveValue,Nat.mul_comm] using outward
  | true =>
    have numeratorZero := meaning.mp rfl
    simp only [reduceIte] at actual
    cases actual
    refine ⟨Nat.zero_le _,?_⟩
    have minimumZero : min (natDenote numerator) (natDenote denominator) = 0 :=
      (congrArg (fun value => min value (natDenote denominator)) numeratorZero).trans
        (Nat.zero_min _)
    have leftZero : min (natDenote numerator) (natDenote denominator) * 2 ^ 128 = 0 :=
      (congrArg (fun value => value * 2 ^ 128) minimumZero).trans (Nat.zero_mul _)
    exact leftZero.le.trans (Nat.zero_le _)

end Navier.FreeSurfaceResponseSurfaceObservationSource.Roots
