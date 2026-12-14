import Navier.FreeSurfaceResponseVerticalEnstrophy.Source.WordArithmetic
import Navier.FreeSurfaceResponseDetailBoundSource.LoopFacts
import Navier.FreeSurfaceResponseDetailSource.ArrayFacts

/-! Exact temporal interpolation on a receipt's original normalized time word. -/

open Aeneas Aeneas.Std Result WP NavierVerticalEnstrophySource

namespace Navier.FreeSurfaceResponseVerticalEnstrophy.Source

open Navier.FreeSurfaceResponse
open Navier.FreeSurfaceResponseDetailSource.ArrayFacts (entry entry_call)
open Navier.FreeSurfaceResponseSurfaceNormalSource.ResultFacts (bind_success)
open Navier.FreeSurfaceResponseSurfaceObservationSource.TimeValues
  (fractional nonpositive_exponent chart_exact)
open SharedArithmetic
open free_surface.response.catalogue_observation (CellLocalTime)
open free_surface.response.vertical_enstrophy
open free_surface.response.residual.arithmetic
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

def weightAt (theta : ℝ) (stages : Usize) (vertex : Fin 3) : ℝ :=
  if stages.val = 1 then
    match vertex.val with
    | 0 => 1 - theta
    | 1 => theta
    | _ => 0
  else
    match vertex.val with
    | 0 => 1 - 4 * theta + 3 * theta ^ 2
    | 1 => 9 * (theta - theta ^ 2) / 2
    | _ => (3 * theta ^ 2 - theta) / 2

def TimeMeaning (time : CellLocalTime) (stages : Usize) (weights : kernel.TimeWeights) : Prop :=
  ∀ vertex : Fin 3, (intDenote (entry weights.values ⟨vertex.val, vertex.isLt⟩) : ℝ) /
    (2 : ℝ) ^ weights.fractional_bits.val = weightAt (wordValue time.bits.val) stages vertex

private theorem entry_three {T : Type} (a b c : T) (vertex : Fin 3) :
    entry (Array.make 3#usize [a, b, c]) ⟨vertex.val, vertex.isLt⟩ =
      match vertex.val with | 0 => a | 1 => b | _ => c := by
  fin_cases vertex <;> rfl

private theorem time_fraction_spec (word : U64) (part : free_surface.response.residual.Parts)
    (decoded : Navier.FreeSurfaceResponseResidualSource.WordAdmission.Decoded word part)
    (admitted : CatalogueObservation.TimeWord.Admitted word.val) :
    (if part.mantissa = 0#u64 then ok 0#i32 else -. part.exponent) ⦃ fraction =>
      fraction.val = (fractional part : ℤ) ∧ fraction.val ≤ 1074 ⦄ := by
  by_cases zero : part.mantissa = 0#u64
  · simp [zero, fractional, spec_ok]
  · have nonzero : part.mantissa.val ≠ 0 := by scalar_tac
    have upper := nonpositive_exponent word part decoded admitted nonzero
    have lower := decoded.lower
    obtain ⟨negative, negated, negativeValue⟩ := spec_imp_exists
      (IScalar.neg_step part.exponent (by scalar_tac))
    change (-. part.exponent) = ok negative at negated
    simp only [if_neg zero, negated, spec_ok, fractional, if_neg nonzero]
    omega

private theorem cast_nonnegative (value : I32) (nonnegative : 0 ≤ value.val) :
    ((IScalar.hcast .Usize value).val : ℤ) = value.val := by
  have cast := IScalar.hcast_inBounds_spec .Usize value (by scalar_tac)
  simpa only [lift, spec_ok] using cast

private theorem scale_real {N : Usize} (value output : Integer N) (factor : U64)
    (call : Integer.scale_word value factor = ok (.Ok output)) :
    (intDenote output : ℝ) = (intDenote value : ℝ) * (factor.val : ℝ) := by
  exact_mod_cast scale_word_successful value output factor call

private theorem add_real {N : Usize} (left right output : Integer N)
    (call : Integer.add left right = ok (.Ok output)) :
    (intDenote output : ℝ) = (intDenote left : ℝ) + (intDenote right : ℝ) := by
  exact_mod_cast signed_add_successful left right output call

private theorem subtract_real {N : Usize} (left right output : Integer N)
    (call : Integer.subtract left right = ok (.Ok output)) :
    (intDenote output : ℝ) = (intDenote left : ℝ) - (intDenote right : ℝ) := by
  exact_mod_cast signed_subtract_successful left right output call

local macro "trace_checked " first:term " as " value:ident ", " called:ident " at " actual:ident : tactic =>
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

theorem time_weights_successful (time : CellLocalTime) (stages : Usize) (weights : kernel.TimeWeights)
    (admitted : CatalogueObservation.TimeWord.Admitted time.bits.val)
    (actual : kernel.time_weights time stages = ok (.Ok weights)) :
    TimeMeaning time stages weights := by
  unfold kernel.time_weights at actual
  simp only [CellLocalTime.impl.bits, bind_tc_ok] at actual
  obtain ⟨decoded, decodedCall, actual⟩ :=
    bind_success (free_surface.response.residual.parts time.bits) _ _ actual
  cases decoded with
  | none =>
    simp [core.option.Option.ok_or, NavierFreeSurfaceResponseSurfaceObservationSource.core.option.Option.ok_or,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from] at actual
  | some part =>
    have meaning := parts_successful time.bits part decodedCall
    obtain ⟨fraction, fractionCall, fractionValue, fractionBound⟩ :=
      spec_imp_exists (time_fraction_spec time.bits part meaning admitted)
    simp only [core.option.Option.ok_or, NavierFreeSurfaceResponseSurfaceObservationSource.core.option.Option.ok_or,
      core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, fractionCall] at actual
    have nonnegative : ¬fraction < 0#i32 := by scalar_tac
    have bounded : ¬fraction > 1074#i32 := by scalar_tac
    rw [if_neg nonnegative, if_neg bounded] at actual
    let f := fractional part
    have fValue : (IScalar.hcast .Usize fraction).val = f := by
      have cast := cast_nonnegative fraction (by scalar_tac)
      exact_mod_cast cast.trans fractionValue
    have theta : (part.mantissa.val : ℝ) / (2 : ℝ) ^ f = wordValue time.bits.val :=
      chart_exact time.bits part meaning admitted
    by_cases euler : stages = 1#usize
    · rw [if_pos euler] at actual
      simp only [lift, bind_tc_ok] at actual
      trace_checked (kernel.shifted_word 34#usize 1#u64 (IScalar.hcast .Usize fraction)) as unitNat, unitCall at actual
      obtain ⟨unit, unitSigned, actual⟩ := bind_success (Integer.signed unitNat false) _ _ actual
      trace_checked (natural 34#usize part.mantissa) as tNat, tCall at actual
      obtain ⟨t, tSigned, actual⟩ := bind_success (Integer.signed tNat false) _ _ actual
      trace_checked (Integer.subtract unit t) as first, firstCall at actual
      cases actual
      have unitValue : (intDenote unit : ℝ) = 2 ^ f := by
        have v := (signed_successful unitNat false unit unitSigned).1
        simp only [Bool.false_eq_true, ↓reduceIte,
          shifted_word_successful _ _ _ _ unitCall, fValue,
          show (1#u64 : U64).val = 1 from rfl, one_mul] at v
        exact_mod_cast v
      have tValue : (intDenote t : ℝ) = part.mantissa.val := by
        have v := (signed_successful tNat false t tSigned).1
        simp only [Bool.false_eq_true, ↓reduceIte, natural_successful _ _ _ tCall] at v
        exact_mod_cast v
      have firstValue : (intDenote first : ℝ) = (intDenote unit : ℝ) - (intDenote t : ℝ) := by
        exact_mod_cast signed_subtract_successful _ _ _ firstCall
      have chart : (2 : ℝ) ^ fraction.val = (2 : ℝ) ^ f := by rw [fractionValue, zpow_natCast]
      have eulerStage : stages.val = 1 := by scalar_tac
      intro vertex
      rw [entry_three]
      fin_cases vertex <;> simp only [weightAt, if_pos eulerStage, chart, firstValue, unitValue,
        tValue, zero_value, Int.cast_zero, zero_div, ← theta]
      rw [sub_div, div_self (by positivity)]
    · rw [if_neg euler] at actual
      by_cases radau : stages = 2#usize
      · have notOne : stages.val ≠ 1 := by scalar_tac
        have notDifferent : ¬(stages != 2#usize) := by simp [radau]
        rw [if_neg notDifferent] at actual
        obtain ⟨double, doubleCall, actual⟩ := bind_success (2#i32 * fraction) _ _ actual
        have doubleValue : double.val = 2 * (f : ℤ) := by
          have v := IScalar.mul_equiv 2#i32 fraction
          change IScalar.mul 2#i32 fraction = ok double at doubleCall
          rw [doubleCall] at v
          simpa only [fractionValue, show (2#i32 : I32).val = 2 from rfl] using v.2.2.1
        have doubleCast : (IScalar.hcast .Usize double).val = 2 * f := by
          have v := cast_nonnegative double (by omega)
          exact_mod_cast v.trans doubleValue
        simp only [lift, bind_tc_ok] at actual
        trace_checked (kernel.shifted_word 34#usize 1#u64 (IScalar.hcast .Usize double)) as u2Nat, u2Call at actual
        obtain ⟨u2, u2Signed, actual⟩ := bind_success (Integer.signed u2Nat false) _ _ actual
        trace_checked (kernel.shifted_word 34#usize part.mantissa (IScalar.hcast .Usize fraction)) as tuNat, tuCall at actual
        obtain ⟨tu, tuSigned, actual⟩ := bind_success (Integer.signed tuNat false) _ _ actual
        simp only [reference.Register.from_limbs, bind_tc_ok] at actual
        trace_checked (multiply 34#usize (singleRegister part.mantissa) (singleRegister part.mantissa)) as t2Nat, t2Call at actual
        obtain ⟨t2, t2Signed, actual⟩ := bind_success (Integer.signed t2Nat false) _ _ actual
        trace_checked (Integer.scale_word tu 4#u64) as tu4, tu4Call at actual
        trace_checked (Integer.subtract u2 tu4) as first0, first0Call at actual
        trace_checked (Integer.scale_word t2 3#u64) as t23, t23Call at actual
        trace_checked (Integer.add first0 t23) as first1, first1Call at actual
        trace_checked (Integer.scale_word first1 2#u64) as first, firstCall at actual
        trace_checked (Integer.subtract tu t2) as middle0, middle0Call at actual
        trace_checked (Integer.scale_word middle0 9#u64) as middle, middleCall at actual
        trace_checked (Integer.subtract t23 tu) as last, lastCall at actual
        obtain ⟨finalFraction, finalFractionCall, actual⟩ := bind_success (double + 1#i32) _ _ actual
        cases actual
        have finalFractionValue : finalFraction.val = 2 * (f : ℤ) + 1 := by
          have v := IScalar.add_equiv double 1#i32
          rw [finalFractionCall] at v
          simpa only [doubleValue, show (1#i32 : I32).val = 1 from rfl] using v.2.1
        let u : ℝ := (2 : ℝ) ^ f
        let t : ℝ := part.mantissa.val
        have uPositive : 0 < u := by dsimp [u]; positivity
        have u2Value : (intDenote u2 : ℝ) = u ^ 2 := by
          have v := (signed_successful u2Nat false u2 u2Signed).1
          simp only [Bool.false_eq_true, ↓reduceIte, shifted_word_successful _ _ _ _ u2Call,
            doubleCast, show (1#u64 : U64).val = 1 from rfl, one_mul] at v
          unfold u
          rw [← pow_mul, Nat.mul_comm]
          exact_mod_cast v
        have tuValue : (intDenote tu : ℝ) = t * u := by
          have v := (signed_successful tuNat false tu tuSigned).1
          simp only [Bool.false_eq_true, ↓reduceIte, shifted_word_successful _ _ _ _ tuCall, fValue] at v
          dsimp only [t, u]
          exact_mod_cast v
        have t2Value : (intDenote t2 : ℝ) = t ^ 2 := by
          have v := (signed_successful t2Nat false t2 t2Signed).1
          simp only [Bool.false_eq_true, ↓reduceIte, multiply_successful _ _ _ _ t2Call,
            singleRegister_value] at v
          rw [pow_two]
          dsimp only [t]
          exact_mod_cast v
        have chart : (2 : ℝ) ^ finalFraction.val = 2 * u ^ 2 := by
          unfold u
          rw [finalFractionValue, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one,
            Int.mul_comm, zpow_mul, zpow_natCast, zpow_two, mul_comm]
          ring
        have firstEq : (intDenote first : ℝ) = 2 * (u ^ 2 - 4 * (t * u) + 3 * t ^ 2) := by
          rw [scale_real _ _ _ firstCall, add_real _ _ _ first1Call, subtract_real _ _ _ first0Call,
            scale_real _ _ _ tu4Call, scale_real _ _ _ t23Call, u2Value, tuValue, t2Value,
            show ((2#u64 : U64).val : ℝ) = 2 from rfl,
            show ((3#u64 : U64).val : ℝ) = 3 from rfl,
            show ((4#u64 : U64).val : ℝ) = 4 from rfl]
          ring
        have middleEq : (intDenote middle : ℝ) = 9 * (t * u - t ^ 2) := by
          rw [scale_real _ _ _ middleCall, subtract_real _ _ _ middle0Call, tuValue, t2Value,
            show ((9#u64 : U64).val : ℝ) = 9 from rfl]
          ring
        have lastEq : (intDenote last : ℝ) = 3 * t ^ 2 - t * u := by
          rw [subtract_real _ _ _ lastCall, scale_real _ _ _ t23Call, tuValue, t2Value,
            show ((3#u64 : U64).val : ℝ) = 3 from rfl]
          ring
        have thetaValue : wordValue time.bits.val = t / u := theta.symm
        intro vertex
        rw [entry_three]
        fin_cases vertex <;>
          simp only [weightAt, if_neg notOne, thetaValue, chart, firstEq, middleEq, lastEq]
        all_goals field_simp [uPositive.ne']
      · have different : stages != 2#usize := by simp [radau]
        rw [if_pos different] at actual
        cases actual

private abbrev Coordinate := Integer 67#usize

private def vertexTerm (words : Array U64 3#usize) (weights : kernel.TimeWeights) (vertex : Fin 3) : ℝ :=
  wordValue (entry words ⟨vertex.val, vertex.isLt⟩).val *
    (intDenote (entry weights.values ⟨vertex.val, vertex.isLt⟩) : ℝ)

local macro "trace_flow " first:term " as " value:ident ", " called:ident " at " actual:ident " excluding " forbidden:ident : tactic =>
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
         exact False.elim ($forbidden error ($actual).symm)
     obtain ⟨$value, reply_value⟩ := has_value
     rw [reply_value] at $called:ident $actual:ident
     simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at $actual:ident))

private theorem vertexAdvance (words : Array U64 3#usize) (exponent : I32)
    (weights : kernel.TimeWeights) (current final : Coordinate) (vertex : Usize)
    (inside : vertex.val < 3)
    (actual : kernel.interpolate_loop words exponent weights current vertex = ok (.Ok final)) :
    ∃ updated next, next.val = vertex.val + 1 ∧
      (intDenote updated : ℝ) * (2 : ℝ) ^ exponent.val =
        (intDenote current : ℝ) * (2 : ℝ) ^ exponent.val + vertexTerm words weights ⟨_, inside⟩ ∧
      kernel.interpolate_loop words exponent weights updated next = ok (.Ok final) := by
  unfold kernel.interpolate_loop at actual
  obtain ⟨flow, called, tail⟩ := Navier.FreeSurfaceResponseDetailBoundSource.LoopFacts.step
    (fun (c, v) => kernel.interpolate_loop.body words exponent weights c v)
    (current, vertex) (.Ok final) actual
  have excluded (error : Capacity) : flow ≠ .done (.Err error) := by
    intro refused
    rw [refused] at tail
    cases tail
  have sliceLength : Slice.len (Array.to_slice words) = 3#usize := by
    apply UScalar.eq_imp
    simp
  have condition : vertex < 3#usize := by scalar_tac
  simp only [kernel.interpolate_loop.body, lift, bind_tc_ok, sliceLength, if_pos condition] at called
  rw [entry_call words vertex inside, bind_tc_ok] at called
  trace_flow (kernel.scaled_coefficient (entry words ⟨vertex.val, inside⟩) exponent) as word, wordCall at called excluding excluded
  rw [entry_call weights.values vertex inside, bind_tc_ok] at called
  trace_flow (Integer.multiply 67#usize word (entry weights.values ⟨vertex.val, inside⟩)) as product, productCall at called excluding excluded
  trace_flow (Integer.add current product) as updated, updateCall at called excluding excluded
  obtain ⟨next, nextCall, called⟩ := bind_success (vertex + 1#usize) _ _ called
  have successor : next.val = vertex.val + 1 := by
    have v := UScalar.add_equiv vertex 1#usize
    rw [nextCall] at v
    exact v.2.1
  cases called
  refine ⟨updated, next, successor, ?_, tail⟩
  have productValue : (intDenote product : ℝ) =
      (intDenote word : ℝ) * (intDenote (entry weights.values ⟨vertex.val, inside⟩) : ℝ) := by
    exact_mod_cast signed_multiply_successful _ _ _ _ productCall
  have updatedValue : (intDenote updated : ℝ) = (intDenote current : ℝ) + (intDenote product : ℝ) := by
    exact_mod_cast signed_add_successful _ _ _ updateCall
  have wordValueEq := scaled_coefficient_successful _ exponent word wordCall
  rw [updatedValue, productValue, vertexTerm, ← wordValueEq]
  ring

private theorem vertexFinish (words : Array U64 3#usize) (exponent : I32)
    (weights : kernel.TimeWeights) (current final : Coordinate)
    (actual : kernel.interpolate_loop words exponent weights current 3#usize = ok (.Ok final)) :
    final = current := by
  unfold kernel.interpolate_loop at actual
  obtain ⟨flow, called, tail⟩ := Navier.FreeSurfaceResponseDetailBoundSource.LoopFacts.step
    (fun (c, v) => kernel.interpolate_loop.body words exponent weights c v)
    (current, 3#usize) (.Ok final) actual
  have sliceLength : Slice.len (Array.to_slice words) = 3#usize := by
    apply UScalar.eq_imp
    simp
  have finished : ¬(3#usize : Usize) < 3#usize := by scalar_tac
  simp only [kernel.interpolate_loop.body, lift, bind_tc_ok, sliceLength, if_neg finished] at called
  cases called
  cases tail
  rfl

theorem interpolate_scaled_successful (words : Array U64 3#usize) (exponent : I32)
    (weights : kernel.TimeWeights) (returned : Integer 67#usize)
    (actual : kernel.interpolate words exponent weights = ok (.Ok returned)) :
    (intDenote returned : ℝ) * (2 : ℝ) ^ exponent.val =
      ∑ vertex : Fin 3, wordValue (entry words ⟨vertex.val, vertex.isLt⟩).val *
        (intDenote (entry weights.values ⟨vertex.val, vertex.isLt⟩) : ℝ) := by
  unfold kernel.interpolate at actual
  obtain ⟨first, next, index, firstValue, actual⟩ := vertexAdvance words exponent weights
    (Integer.ZERO 67#usize) returned 0#usize (by decide) actual
  have one : next = 1#usize := by scalar_tac
  subst next
  obtain ⟨second, next, index, secondValue, actual⟩ := vertexAdvance words exponent weights
    first returned 1#usize (by decide) actual
  have two : next = 2#usize := by scalar_tac
  subst next
  obtain ⟨third, next, index, thirdValue, actual⟩ := vertexAdvance words exponent weights
    second returned 2#usize (by decide) actual
  have three : next = 3#usize := by scalar_tac
  subst next
  rw [vertexFinish words exponent weights third returned actual, thirdValue, secondValue, firstValue,
    zero_value, Int.cast_zero, zero_mul, zero_add, Fin.sum_univ_three]
  rfl

theorem interpolate_successful (words : Array U64 3#usize) (exponent : I32)
    (weights : kernel.TimeWeights) (time : CellLocalTime) (stages : Usize)
    (meaning : TimeMeaning time stages weights) (returned : Integer 67#usize)
    (actual : kernel.interpolate words exponent weights = ok (.Ok returned)) :
    (intDenote returned : ℝ) * (2 : ℝ) ^ (exponent.val - weights.fractional_bits.val) =
      ∑ vertex : Fin 3, weightAt (wordValue time.bits.val) stages vertex *
        wordValue (entry words ⟨vertex.val, vertex.isLt⟩).val := by
  have scaled := interpolate_scaled_successful words exponent weights returned actual
  rw [sub_eq_add_neg, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_neg, ← mul_assoc,
    ← div_eq_mul_inv, scaled, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro vertex _
  rw [mul_div_assoc, meaning vertex, mul_comm]

end
end Navier.FreeSurfaceResponseVerticalEnstrophy.Source
