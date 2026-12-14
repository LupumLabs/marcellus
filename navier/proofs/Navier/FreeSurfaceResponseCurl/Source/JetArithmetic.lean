import Navier.FreeSurfaceResponseCurl.Source.SharedArithmetic
import Navier.FreeSurfaceResponseCurl.Source.ShiftArithmetic
import Navier.FreeSurfaceResponseCurl.Source.JetValue
import Navier.FreeSurfaceResponseSurfaceNormalSource.LoopFacts
import Navier.FreeSurfaceResponseSurfaceObservationSource.TimeValues
import Navier.FreeSurfaceResponseResidualSource.PhysicalBasis

/-! Decoding and evaluating the actual depth jets used in the curl coefficients. -/

open Aeneas Aeneas.Std Result WP NavierCurlSource

namespace Navier.FreeSurfaceResponseCurl.Source.JetArithmetic

open Navier.FreeSurfaceResponse
open Navier.FreeSurfaceResponseDetail (shape spatial Sector)
open Navier.FreeSurfaceResponseDetailSource.ArrayFacts (entry entry_call)
open Navier.FreeSurfaceResponseSurfaceNormalSource
open Navier.FreeSurfaceResponseSurfaceNormalSource.ResultFacts (bind_success)
open Navier.FreeSurfaceResponseSurfaceObservationSource.TimeValues
  (fractional nonpositive_exponent chart_exact)
open free_surface.response.residual.arithmetic
open free_surface.response.vorticity
open free_surface.response.vertical_enstrophy.kernel (CellInterpolation)
open SharedArithmetic ShiftArithmetic
open scoped BigOperators Navier.FreeSurfaceResponseVerticalEnstrophy.Source.SharedArithmetic

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

noncomputable section

theorem depth_parts_successful (depth : VorticityDepth) (coordinate : kernel.Depth)
    (admitted : CatalogueObservation.TimeWord.Admitted depth.bits.val)
    (actual : kernel.depth_parts depth = ok (.Ok coordinate)) :
    (coordinate.mantissa.val : ℝ) = wordValue depth.bits.val * (2 : ℝ) ^ coordinate.fraction.val ∧
      coordinate.fraction.val ≤ 1074 := by
  unfold kernel.depth_parts at actual
  simp only [VorticityDepth.impl.bits, bind_tc_ok] at actual
  obtain ⟨decoded, decodedCall, actual⟩ := bind_success
    (free_surface.response.residual.parts depth.bits) _ _ actual
  cases decoded with
  | none =>
    simp [core.option.Option.ok_or, NavierVerticalEnstrophySource.core.option.Option.ok_or,
      NavierFreeSurfaceResponseSurfaceObservationSource.core.option.Option.ok_or,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from] at actual
  | some part =>
    have meaning := parts_successful depth.bits part decodedCall
    simp only [core.option.Option.ok_or, NavierVerticalEnstrophySource.core.option.Option.ok_or,
      NavierFreeSurfaceResponseSurfaceObservationSource.core.option.Option.ok_or,
      core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at actual
    obtain ⟨fraction, fractionCall, actual⟩ := bind_success
      (if part.mantissa = 0#u64 then ok 0#i32 else -. part.exponent) _ _ actual
    by_cases negative : fraction < 0#i32
    · simp [negative] at actual
    rw [if_neg negative] at actual
    by_cases beyond : fraction > 1074#i32
    · simp [beyond] at actual
    rw [if_neg beyond] at actual
    simp only [lift, bind_tc_ok] at actual
    cases actual
    have nonnegative : 0 ≤ fraction.val := by scalar_tac
    have cast : ((IScalar.hcast .Usize fraction).val : ℤ) = fraction.val := by
      have valid := IScalar.hcast_inBounds_spec .Usize fraction (by scalar_tac)
      simpa only [lift, spec_ok] using valid
    have scale : (IScalar.hcast .Usize fraction).val = fractional part := by
      by_cases zero : part.mantissa = 0#u64
      · simp only [if_pos zero] at fractionCall
        cases fractionCall
        have zeroMeaning : part.mantissa.val = 0 := by scalar_tac
        rw [fractional, if_pos zeroMeaning]
        exact_mod_cast (show ((IScalar.hcast .Usize 0#i32).val : ℤ) = 0 from cast)
      · have nonzero : part.mantissa.val ≠ 0 := by scalar_tac
        have ceiling := nonpositive_exponent depth.bits part meaning admitted nonzero
        have floor := meaning.lower
        rw [if_neg zero] at fractionCall
        obtain ⟨result, negated, resultValue⟩ := spec_imp_exists
          (IScalar.neg_step part.exponent (by scalar_tac))
        change (-. part.exponent) = ok result at negated
        rw [negated] at fractionCall
        cases fractionCall
        unfold fractional
        rw [if_neg nonzero]
        omega
    have original := chart_exact depth.bits part meaning admitted
    rw [← scale] at original
    refine ⟨(div_eq_iff (by positivity)).mp original, ?_⟩
    change (IScalar.hcast .Usize fraction).val ≤ 1074
    rw [scale]
    exact Navier.FreeSurfaceResponseSurfaceObservationSource.TimeValues.fractional_bound
      depth.bits part meaning admitted


private abbrev PlacePolynomial := Array (Integer 68#usize) 10#usize
private abbrev JetInteger := Integer 220#usize

local instance : Inhabited (Integer 68#usize) := ⟨Integer.ZERO 68#usize⟩
private abbrev HornerState := Usize × Usize × JetInteger
private abbrev HornerFlow := ControlFlow HornerState (core.result.Result JetInteger Capacity)

private def falling (derivative power : ℕ) : ℕ :=
  if derivative = 0 then 1 else if derivative = 1 then power else power * (power - 1)

private def placesHorner (polynomial : PlacePolynomial) (derivative : ℕ) (r : ℝ) : ℕ → ℝ
  | 0 => 0
  | count + 1 =>
    placesHorner polynomial derivative r count * r +
      (intDenote polynomial.val[9 - count]! : ℝ) * (falling derivative (9 - count) : ℝ)

private def DepthInvariant (polynomial : PlacePolynomial) (depth : kernel.Depth)
    (r : ℝ) (derivative : Usize) (state : HornerState) : Prop :=
  let (power, shift, value) := state
  derivative.val ≤ power.val ∧ power.val ≤ 10 ∧
    shift.val = depth.fraction.val * (10 - power.val) ∧
    (intDenote value : ℝ) * (2 : ℝ) ^ depth.fraction.val =
      placesHorner polynomial derivative.val r (10 - power.val) *
        ((2 : ℝ) ^ depth.fraction.val) ^ (10 - power.val)

private def ActiveDepthStep (polynomial : PlacePolynomial) (depth : kernel.Depth)
    (r : ℝ) (derivative power : Usize) (flow : HornerFlow) : Prop :=
  match flow with
  | .done (.Err _) => True
  | .done (.Ok _) => False
  | .cont state => DepthInvariant polynomial depth r derivative state ∧ state.1.val < power.val

local macro "step_checked " first:term " as " value:ident ", " called:ident " at " actual:ident : tactic =>
  `(tactic|
    (have saved := $actual
     clear $actual
     obtain ⟨reply, $called, $actual⟩ := bind_success $first _ _ saved
     clear saved
     by_cases succeeded : ∃ input, reply = core.result.Result.Ok input
     swap
     · cases reply with
       | Ok input => exact False.elim (succeeded ⟨input, rfl⟩)
       | Err error =>
         simp only [core.result.Result.Insts.CoreOpsTry.branch,
           core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
           core.convert.FromSame.from, bind_tc_ok] at $actual:ident
         cases $actual:ident
         trivial
     obtain ⟨$value, same⟩ := succeeded
     rw [same] at $called:ident $actual:ident
     clear reply same
     simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at $actual:ident))

private theorem falling_call (derivative power : Usize) (inside : derivative.val ≤ power.val)
    (ceiling : power.val < 10) :
    (if derivative = 0#usize then ok 1#usize else if derivative = 1#usize then ok power else do
      let before ← power - 1#usize
      power * before) ⦃ factor => factor.val = falling derivative.val power.val ⦄ := by
  by_cases noDerivative : derivative = 0#usize
  · subst derivative
    change ok (1#usize : Usize) ⦃ factor => factor.val = 1 ⦄
    simp only [spec_ok]; rfl
  · rw [if_neg noDerivative]
    have nonzero : derivative.val ≠ 0 := by scalar_tac
    by_cases firstDerivative : derivative = 1#usize
    · subst derivative
      simp [falling]
    · rw [if_neg firstDerivative]
      have notFirst : derivative.val ≠ 1 := by scalar_tac
      obtain ⟨before, decremented, value⟩ := spec_imp_exists
        (Usize.sub_spec (x := power) (y := 1#usize) (by scalar_tac))
      simp only [decremented, bind_tc_ok]
      have bounded : power.val * before.val ≤ Usize.max := by
        have beforeValue : before.val = power.val - 1 := value.1
        have product : power.val * before.val ≤ 9 * 8 := Nat.mul_le_mul (by omega) (by omega)
        exact product.trans (by change 72 ≤ Usize.max; scalar_tac)
      obtain ⟨factor, multiplied, meaning⟩ := spec_imp_exists
        (Usize.mul_spec (x := power) (y := before) bounded)
      simp only [multiplied, spec_ok, falling, if_neg nonzero, if_neg notFirst]
      have beforeValue : before.val = power.val - 1 := value.1
      rw [beforeValue] at meaning
      exact meaning

private theorem depth_step (polynomial : PlacePolynomial) (depth : kernel.Depth)
    (r : ℝ) (mantissa : (depth.mantissa.val : ℝ) = r * (2 : ℝ) ^ depth.fraction.val)
    (derivative power shift : Usize) (value : JetInteger) (active : derivative < power)
    (invariant : DepthInvariant polynomial depth r derivative (power, shift, value))
    (flow : HornerFlow) (actual :
      kernel.depth_jet_loop.body polynomial depth derivative power shift value = ok flow) :
    ActiveDepthStep polynomial depth r derivative power flow := by
  obtain ⟨_, upper, shiftValue, valueMeaning⟩ := invariant
  obtain ⟨previous, decreased, previousValue⟩ := spec_imp_exists
    (Usize.sub_spec (x := power) (y := 1#usize) (by scalar_tac))
  have previousIndex : previous.val = power.val - 1 := previousValue.1
  have before : derivative.val ≤ previous.val := by scalar_tac
  have positive : 0 < power.val := by scalar_tac
  have strict : previous.val < power.val := by omega
  have within : previous.val < 10 := by scalar_tac
  obtain ⟨factor, factorCall, factorValue⟩ := spec_imp_exists (falling_call derivative previous before within)
  have factorCast : (UScalar.cast .U64 factor).val = factor.val := by
    apply UScalar.cast_val_mod_pow_of_inBounds_eq
    have small : factor.val ≤ 72 := by
      rw [factorValue, falling]
      split_ifs <;> try omega
      have factorBound : previous.val * (previous.val - 1) ≤ 9 * 8 :=
        Nat.mul_le_mul (show previous.val ≤ 9 by omega) (show previous.val - 1 ≤ 8 by omega)
      exact factorBound
    exact small.trans_lt (by decide)
  let place := entry polynomial ⟨previous.val, within⟩
  have read := entry_call polynomial previous within
  have placeValue : place = polynomial.val[previous.val]! := by
    have allowed : previous.val < polynomial.val.length := by rw [polynomial.property]; exact within
    show entry polynomial _ = _
    rw [getElem!_pos polynomial.val previous.val allowed]
    rfl
  simp only [kernel.depth_jet_loop.body, if_pos active, decreased, bind_tc_ok,
    factorCall, read, ← show place = entry polynomial ⟨previous.val, within⟩ from rfl, lift] at actual
  step_checked (Integer.scale_word place (UScalar.cast .U64 factor)) as coefficient, coefficientCall at actual
  step_checked (kernel.shifted 220#usize coefficient shift) as term, termCall at actual
  step_checked (Integer.scale_word value depth.mantissa) as product, productCall at actual
  step_checked (Integer.add product term) as updated, updatedCall at actual
  obtain ⟨newShift, advanced, advancedValue⟩ := bind_success (shift + depth.fraction) _ _ actual
  cases advancedValue
  have successor : 10 - previous.val = 10 - power.val + 1 := by omega
  have newShiftValue : newShift.val = depth.fraction.val * (10 - previous.val) := by
    have added := UScalar.add_equiv shift depth.fraction
    rw [advanced] at added
    rw [added.2.1, shiftValue, successor, Nat.mul_add, Nat.mul_one]
  refine ⟨⟨before, by omega, newShiftValue, ?_⟩, strict⟩
  have coefficientMeaning : (intDenote coefficient : ℝ) =
      (intDenote place : ℝ) * (falling derivative.val previous.val : ℝ) := by
    rw [← factorValue, ← factorCast]
    exact_mod_cast scale_word_successful _ _ _ coefficientCall
  have termMeaning : (intDenote term : ℝ) =
      (intDenote coefficient : ℝ) * (2 : ℝ) ^ shift.val := by
    exact_mod_cast shifted_successful _ _ _ _ termCall
  have productMeaning : (intDenote product : ℝ) =
      (intDenote value : ℝ) * (depth.mantissa.val : ℝ) := by
    exact_mod_cast scale_word_successful _ _ _ productCall
  have updatedMeaning : (intDenote updated : ℝ) =
      (intDenote product : ℝ) + (intDenote term : ℝ) := by
    exact_mod_cast signed_add_successful _ _ _ updatedCall
  have placeIndex : previous.val = 9 - (10 - power.val) := by omega
  change (intDenote updated : ℝ) * _ = _
  rw [updatedMeaning, productMeaning, termMeaning, coefficientMeaning, shiftValue, pow_mul, successor,
    placesHorner, pow_succ, placeValue, ← placeIndex, mantissa]
  calc
    _ = ((intDenote value : ℝ) * (2 : ℝ) ^ depth.fraction.val) *
        (r * (2 : ℝ) ^ depth.fraction.val) +
        (intDenote polynomial.val[previous.val]! : ℝ) *
          (falling derivative.val previous.val : ℝ) *
          (((2 : ℝ) ^ depth.fraction.val) ^ (10 - power.val) * (2 : ℝ) ^ depth.fraction.val) := by ring
    _ = _ := by rw [valueMeaning]; ring

private def DepthResult (polynomial : PlacePolynomial) (depth : kernel.Depth) (r : ℝ)
    (derivative : Usize) (returned : core.result.Result JetInteger Capacity) : Prop :=
  match returned with
  | .Err _ => True
  | .Ok exactValue =>
    (intDenote exactValue : ℝ) =
      placesHorner polynomial derivative.val r (10 - derivative.val) *
        (2 : ℝ) ^ (9 * depth.fraction.val)

theorem depth_jet_successful (polynomial : PlacePolynomial) (depth : kernel.Depth) (r : ℝ)
    (mantissa : (depth.mantissa.val : ℝ) = r * (2 : ℝ) ^ depth.fraction.val)
    (derivative : Usize) (admitted : derivative.val ≤ 2) (returned : JetInteger)
    (actual : kernel.depth_jet polynomial depth derivative = ok (.Ok returned)) :
    (intDenote returned : ℝ) =
      placesHorner polynomial derivative.val r (10 - derivative.val) *
        (2 : ℝ) ^ (9 * depth.fraction.val) := by
  have powers : kernel.POWERS = ok 10#usize := by
    unfold kernel.POWERS kernel.DEGREE free_surface.response.MAX_VERTICAL
    obtain ⟨degree, degreeCall, degreeValue⟩ := spec_imp_exists
      (Usize.add_spec (x := 8#usize) (y := 1#usize) (by scalar_tac))
    have nine : degree = 9#usize := UScalar.eq_imp _ _ degreeValue
    rw [degreeCall, bind_tc_ok, nine]
    obtain ⟨count, countCall, countValue⟩ := spec_imp_exists
      (Usize.add_spec (x := 9#usize) (y := 1#usize) (by scalar_tac))
    have ten : count = 10#usize := UScalar.eq_imp _ _ countValue
    rw [countCall, ten]
  unfold kernel.depth_jet kernel.depth_jet_loop at actual
  simp only [powers, bind_tc_ok] at actual
  refine LoopFacts.successful
    (body := fun (power, shift, value) =>
      kernel.depth_jet_loop.body polynomial depth derivative power shift value)
    (invariant := DepthInvariant polynomial depth r derivative)
    (measure := fun state => state.1.val)
    (post := DepthResult polynomial depth r derivative)
    ?_ ?_ (10#usize, 0#usize, Integer.ZERO 220#usize) ?_ (.Ok returned) actual
  · rintro ⟨power, shift, value⟩ next invariant called
    by_cases active : derivative < power
    · exact depth_step polynomial depth r mantissa derivative power shift value active invariant (.cont next) called
    · simp only [kernel.depth_jet_loop.body, if_neg active] at called
      obtain ⟨_, _, called⟩ := bind_success _ _ _ called
      obtain ⟨_, _, called⟩ := bind_success _ _ _ called
      cases called
  · rintro ⟨power, shift, value⟩ output invariant called
    cases output with
    | Err _ => trivial
    | Ok output =>
      by_cases active : derivative < power
      · exact False.elim (depth_step polynomial depth r mantissa derivative power shift value
          active invariant (.done (.Ok output)) called)
      · obtain ⟨lower, _, _, accumulator⟩ := invariant
        have limit : power.val = derivative.val := by scalar_tac
        rw [limit] at accumulator
        simp only [kernel.depth_jet_loop.body, if_neg active] at called
        obtain ⟨finalShift, multiplied, called⟩ := bind_success
          (derivative * depth.fraction) _ _ called
        obtain ⟨result, shiftedCall, doneCall⟩ := bind_success
          (kernel.shifted 220#usize value finalShift) _ _ called
        cases doneCall
        have finalShiftValue : finalShift.val = derivative.val * depth.fraction.val := by
          have spec := UScalar.mul_equiv derivative depth.fraction
          change UScalar.mul derivative depth.fraction = ok finalShift at multiplied
          rw [multiplied] at spec
          exact spec.2.1
        have shiftedValue : (intDenote output : ℝ) =
            (intDenote value : ℝ) * (2 : ℝ) ^ finalShift.val := by
          exact_mod_cast shifted_successful _ _ _ _ shiftedCall
        let u : ℝ := (2 : ℝ) ^ depth.fraction.val
        have positive : 0 < u := by dsimp [u]; positivity
        have finalPower : 10 - derivative.val + derivative.val = 9 + 1 := by omega
        change (intDenote output : ℝ) = _
        apply mul_right_cancel₀ positive.ne'
        rw [shiftedValue, finalShiftValue, Nat.mul_comm derivative.val, pow_mul]
        rw [show 9 * depth.fraction.val = depth.fraction.val * 9 by omega, pow_mul]
        change ((intDenote value : ℝ) * u ^ derivative.val) * u =
          (placesHorner polynomial derivative.val r (10 - derivative.val) * u ^ 9) * u
        calc
          _ = ((intDenote value : ℝ) * u) * u ^ derivative.val := by ring
          _ = _ := by
            rw [show (intDenote value : ℝ) * u = _ from accumulator,
              mul_assoc, ← pow_add, finalPower, pow_succ]
            ring
  · simp [DepthInvariant, zero_value, placesHorner, show derivative.val ≤ 10 by omega]


private theorem placesHorner_scaled (words : PlacePolynomial) (polynomial : Polynomial ℝ)
    (scale r : ℝ) (derivative count : ℕ) (bounded : count ≤ 10)
    (meaning : ∀ p : Fin 10, (intDenote (entry words p) : ℝ) * scale = polynomial.coeff p.val) :
    placesHorner words derivative r count * scale =
      ∑ j ∈ Finset.range count,
        polynomial.coeff (10 - count + j) * (falling derivative (10 - count + j) : ℝ) * r ^ j := by
  induction count with
  | zero => simp [placesHorner]
  | succ count ih =>
    have top : 9 - count < 10 := by omega
    let power : Fin (10#usize : Usize).val := ⟨9 - count, top⟩
    have covered : (intDenote (entry words power) : ℝ) * scale = polynomial.coeff (9 - count) :=
      meaning power
    have within : 9 - count < words.val.length := by rw [words.property]; exact top
    have actualWord : words.val[9 - count]! = entry words power := by
      rw [getElem!_pos words.val (9 - count) within]
      rfl
    have adjusted : 10 - (count + 1) = 9 - count := by omega
    rw [placesHorner, Finset.sum_range_succ', adjusted]
    calc
      _ = (placesHorner words derivative r count * scale) * r +
          ((intDenote words.val[9 - count]! : ℝ) * scale) * (falling derivative (9 - count) : ℝ) := by ring
      _ = _ := by
        rw [ih (by omega), actualWord, covered, Finset.sum_mul, Nat.add_zero, pow_zero, mul_one]
        congr 1
        apply Finset.sum_congr rfl
        intro j jIn
        have jAdjusted : 9 - count + (j + 1) = 10 - count + j := by omega
        rw [jAdjusted, pow_succ, mul_assoc]

theorem rowPolynomial_degree (row : free_surface.response.words.RowWords)
    (theta : ℝ) (sector : Sector) :
    (rowPolynomial sector row theta).natDegree ≤ 9 := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro power outside
  unfold rowPolynomial spatial
  rw [Polynomial.finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro i _
  cases sector with
  | poloidal =>
    simp [shape, realPolynomial,
      Navier.FreeSurfaceResponseResidualSource.PhysicalBasis.poloidal_support i power (by omega)]
  | transverse =>
    simp [shape, realPolynomial, Polynomial.derivative_map, Polynomial.coeff_derivative,
      Navier.FreeSurfaceResponseResidualSource.PhysicalBasis.zeta_support i (power + 1) (by omega)]

private def orderOf : DepthJet → ℕ
  | .poloidalValue | .transverseValue => 0
  | .poloidalCurvature => 2
  | .transverseGradient => 1

private theorem derivative_value (jet : DepthJet) (polynomial : Polynomial ℝ) (degree : polynomial.natDegree ≤ 9)
    (r : ℝ) :
    (jet.differentiate polynomial).eval r =
      ∑ j ∈ Finset.range (10 - orderOf jet),
        polynomial.coeff (orderOf jet + j) * (falling (orderOf jet) (orderOf jet + j) : ℝ) * r ^ j := by
  have first := Polynomial.natDegree_derivative_le polynomial
  have second := Polynomial.natDegree_derivative_le polynomial.derivative
  have fits : (jet.differentiate polynomial).natDegree < 10 - orderOf jet := by
    cases jet <;> simp only [DepthJet.differentiate, orderOf] <;> omega
  rw [Polynomial.eval_eq_sum_range' fits]
  apply Finset.sum_congr rfl
  intro j _
  cases jet <;>
    simp [DepthJet.differentiate, orderOf, falling, Polynomial.coeff_derivative,
      Nat.add_comm, Nat.add_left_comm]
  all_goals ring_nf
  all_goals simp


private theorem jet_from_places (row : free_surface.response.words.RowWords)
    (weights : CellInterpolation) (depth : kernel.Depth) (theta r : ℝ)
    (mantissa : (depth.mantissa.val : ℝ) = r * (2 : ℝ) ^ depth.fraction.val)
    (jet : DepthJet) (places : PlacePolynomial) (derivative : Usize)
    (derivativeValue : derivative.val = orderOf jet)
    (meaning : ∀ power : Fin 10, (intDenote (entry places power) : ℝ) *
      (2 : ℝ) ^ ((-1074 : ℤ) - weights.fractional_bits.val) / 2520 =
      (rowPolynomial jet.sector row theta).coeff power.val)
    (output : JetInteger) (actual : kernel.depth_jet places depth derivative = ok (.Ok output)) :
    (intDenote output : ℝ) * (2 : ℝ) ^ fieldExponent weights depth / 2520 = jet.value row theta r := by
  have admitted : orderOf jet ≤ 2 := by cases jet <;> decide
  let exponent : ℤ := (-1074 : ℤ) - weights.fractional_bits.val
  let scale : ℝ := (2 : ℝ) ^ exponent / 2520
  let count := 10 - orderOf jet
  let depthBits := 9 * depth.fraction.val
  let polynomial := rowPolynomial jet.sector row theta
  have covered (power : Fin 10) :
      (intDenote (entry places power) : ℝ) * scale = polynomial.coeff power.val := by
    simpa only [scale, ← mul_div_assoc] using meaning power
  have horner := placesHorner_scaled places polynomial scale r (orderOf jet) count (by omega) covered
  have countValue : 10 - count = orderOf jet := by dsimp [count]; omega
  rw [countValue] at horner
  have depthValue := depth_jet_successful places depth r mantissa derivative (by omega) output actual
  rw [derivativeValue] at depthValue
  have power : (2 : ℝ) ^ fieldExponent weights depth = (2 : ℝ) ^ exponent / (2 : ℝ) ^ depthBits := by
    have index : fieldExponent weights depth = exponent - (depthBits : ℤ) := by
      simp [fieldExponent, exponent, depthBits]
    rw [index, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
  rw [depthValue, power]
  change (placesHorner places (orderOf jet) r count * (2 : ℝ) ^ depthBits) *
    ((2 : ℝ) ^ exponent / (2 : ℝ) ^ depthBits) / 2520 = _
  calc
    _ = placesHorner places (orderOf jet) r count * scale := by
      unfold scale
      field_simp
    _ = _ := by
      rw [horner]
      exact (derivative_value jet polynomial (rowPolynomial_degree row theta jet.sector) r).symm


theorem phase_jets_from_polynomials (row : free_surface.response.words.RowWords)
    (weights : CellInterpolation) (depth : kernel.Depth) (theta r : ℝ)
    (mantissa : (depth.mantissa.val : ℝ) = r * (2 : ℝ) ^ depth.fraction.val)
    (phaseMeaning : ∀ (transverse : Bool) (places : PlacePolynomial),
      (entry row.order (if transverse then (1 : Fin 2) else (0 : Fin 2))).val ≤ 8 →
      kernel.phase_polynomial row weights transverse = ok (.Ok places) →
      ∀ power : Fin 10, (intDenote (entry places power) : ℝ) *
          (2 : ℝ) ^ ((-1074 : ℤ) - weights.fractional_bits.val) / 2520 =
        (rowPolynomial (if transverse then .transverse else .poloidal) row theta).coeff power.val)
    (output : kernel.Jets) (actual : kernel.phase_jets row weights depth = ok (.Ok output)) :
    ∀ jet, jetValue output jet (fieldExponent weights depth) = jet.value row theta r := by
  let poloidalOrder := entry row.order (0 : Fin 2)
  let transverseOrder := entry row.order (1 : Fin 2)
  have poRead : Array.index_usize row.order 0#usize = ok poloidalOrder := entry_call _ _ (by decide)
  have trRead : Array.index_usize row.order 1#usize = ok transverseOrder := entry_call _ _ (by decide)
  unfold kernel.phase_jets at actual
  have maximum : free_surface.response.MAX_VERTICAL = 8#usize := by with_unfolding_all rfl
  simp only [poRead, bind_tc_ok, maximum] at actual
  by_cases poBad : poloidalOrder > 8#usize
  · simp [poBad] at actual
  rw [if_neg poBad] at actual
  simp only [trRead, bind_tc_ok] at actual
  by_cases trBad : transverseOrder > 8#usize
  · simp [trBad] at actual
  rw [if_neg trBad] at actual
  unwrap_checked (kernel.phase_polynomial row weights false) as poloidal, poloidalCall at actual
  unwrap_checked (kernel.phase_polynomial row weights true) as transverse, transverseCall at actual
  unwrap_checked (kernel.depth_jet poloidal depth 0#usize) as w, wCall at actual
  unwrap_checked (kernel.depth_jet poloidal depth 2#usize) as w_rr, wrrCall at actual
  unwrap_checked (kernel.depth_jet transverse depth 0#usize) as b, bCall at actual
  unwrap_checked (kernel.depth_jet transverse depth 1#usize) as b_r, brCall at actual
  cases actual
  have poloidalMeaning := phaseMeaning false poloidal (by change poloidalOrder.val ≤ 8; scalar_tac) poloidalCall
  have transverseMeaning := phaseMeaning true transverse (by change transverseOrder.val ≤ 8; scalar_tac) transverseCall
  intro jet
  cases jet with
  | poloidalValue =>
    exact jet_from_places row weights depth theta r mantissa .poloidalValue poloidal 0#usize rfl poloidalMeaning w wCall
  | poloidalCurvature =>
    exact jet_from_places row weights depth theta r mantissa .poloidalCurvature poloidal 2#usize rfl poloidalMeaning w_rr wrrCall
  | transverseValue =>
    exact jet_from_places row weights depth theta r mantissa .transverseValue transverse 0#usize rfl transverseMeaning b bCall
  | transverseGradient =>
    exact jet_from_places row weights depth theta r mantissa .transverseGradient transverse 1#usize rfl transverseMeaning b_r brCall

end
end Navier.FreeSurfaceResponseCurl.Source.JetArithmetic
