import Navier.DriftRisingAffineBoundCapture.Funs
import Navier.DriftRisingMomentPilot.Meaning

open Aeneas Aeneas.Std Result WP

/-! Additional source contract for the isolated affine evaluator. The unchanged
inherited word admission lemmas identify the same decoded operands and survival row. -/

namespace Navier.DriftRisingMomentPilot

open NavierDriftRisingMomentPilot.free_surface.response.piecewise_flow.charge
open NavierDriftRisingMomentPilot.free_surface.response.piecewise_flow.charge.radius.kernel.drift.moment
open NavierDriftRisingMomentPilot.free_surface.response.piecewise_flow.charge.radius.kernel.drift.moment.rising
open Navier.FreeSurfaceResponseSurfaceNormalSource.ResultFacts
open Navier.FreeSurfaceResponsePiecewiseChargeSource.RadiusCalls
open Navier.FreeSurfaceResponsePiecewiseChargeSource.WordMeaning (natDenote)
open Navier.DriftBaseWindowPilot (stressWord stressValue durationValue densityValue momentValue)

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

noncomputable section

private abbrev exponent := Navier.SourceProofs.Word.exponent

private theorem affine_clone {N : Usize} (value : NavierArithmeticSource.reference.Register N) :
    NavierFreeSurfaceResponsePiecewiseChargeSource.reference.Register.Insts.CoreCloneClone.clone value =
      ok value := by
  change NavierArithmeticSource.reference.Register.Insts.CoreCloneClone.clone value = ok value
  exact Navier.SourceProofs.Arithmetic.clone_spec value

private theorem scaled_numerator (input : Ratio) (num : NavierArithmeticSource.reference.Register 160#usize)
    (factor : U64) (value : natDenote num = natDenote input.numerator * factor.val) :
    ratioValue { input with numerator := num } = (factor.val : ℚ) * ratioValue input := by
  simp only [ratioValue, value, Nat.cast_mul]
  rw [mul_comm (natDenote input.numerator : ℚ) (factor.val : ℚ), mul_div_assoc]

private theorem scale_successful (ctx : arithmetic.Context) (input output : Ratio) (factor : U64)
    (positive : PositiveDenominator input) (next : arithmetic.Context)
    (actual : affine_bound.scale ctx input factor = ok (.Ok output, next)) :
    PositiveDenominator output ∧ ratioValue output = (factor.val : ℚ) * ratioValue input := by
  unfold affine_bound.scale at actual
  radius_context_step numerator after numeratorCall tail at actual
  rw [affine_clone, bind_tc_ok] at tail
  have same : ({input with numerator} : Ratio) = output :=
    core.result.Result.Ok.inj (Prod.mk.inj (Result.ok.inj tail)).1
  rw [word_nat_eq] at numeratorCall
  have value := Navier.FreeSurfaceResponsePiecewiseChargeSource.ArithmeticFacts.word_nat_successful
    ctx input.numerator numerator factor after numeratorCall
  rw [← same]
  exact ⟨positive, scaled_numerator input numerator factor value⟩

/-- The emitted quotient uses the three exact decoded physical words. -/
theorem injected_impulse_successful (ctx : arithmetic.Context)
    (stress duration density output : Ratio) (next : arithmetic.Context)
    (stressDen : PositiveDenominator stress) (durationDen : PositiveDenominator duration)
    (densityDen : PositiveDenominator density) (densityPos : 0 < ratioValue density)
    (actual : affine_bound.injected_impulse ctx stress duration density = ok (.Ok output, next)) :
    PositiveDenominator output ∧
      ratioValue output = ratioValue stress * ratioValue duration / (2 * ratioValue density) := by
  unfold affine_bound.injected_impulse at actual
  radius_context_step total afterTotal totalCall tail at actual
  radius_context_step numerator afterNum numeratorCall tail at tail
  radius_context_step den afterDen denCall tail at tail
  radius_context_step doubled afterDouble doubleCall tail at tail
  have same : ({numerator, denominator := doubled} : Ratio) = output :=
    core.result.Result.Ok.inj (Prod.mk.inj (Result.ok.inj tail)).1
  rw [product_eq] at totalCall
  obtain ⟨totalDen, totalValue⟩ :=
    product_successful ctx stress duration total stressDen durationDen afterTotal totalCall
  rw [mul_nat_eq] at numeratorCall denCall
  rw [word_nat_eq] at doubleCall
  have n := Navier.FreeSurfaceResponsePiecewiseChargeSource.ArithmeticFacts.mul_nat_successful
    160#usize afterTotal total.numerator density.denominator numerator afterNum numeratorCall
  have d := Navier.FreeSurfaceResponsePiecewiseChargeSource.ArithmeticFacts.mul_nat_successful
    160#usize afterNum total.denominator density.numerator den afterDen denCall
  have double := Navier.FreeSurfaceResponsePiecewiseChargeSource.ArithmeticFacts.word_nat_successful
    afterDen den doubled 2#u64 afterDouble doubleCall
  have two : (2#u64 : U64).val = 2 := rfl
  have densityNumerator : 0 < natDenote density.numerator := by
    by_contra nonpositive
    have zero : natDenote density.numerator = 0 := by omega
    exact (ne_of_gt densityPos) ((ratio_zero_iff density densityDen).mpr zero)
  rw [← same]
  refine ⟨?_, ?_⟩
  · change 0 < natDenote doubled
    rw [double, d, two]
    exact Nat.mul_pos (Nat.mul_pos totalDen densityNumerator) (by decide)
  · have totalNe : (natDenote total.denominator : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt totalDen
    have densityDNe : (natDenote density.denominator : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt densityDen
    have densityNNe : (natDenote density.numerator : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt densityNumerator
    rw [← totalValue]
    simp only [ratioValue, n, double, d, two, Nat.cast_mul, Nat.cast_ofNat]
    field_simp

/-- The accepted emitted comparison uses the fixed affine constants, squared
before the exact positive-denominator comparison. -/
theorem check_affine_moment_successful (ctx : arithmetic.Context)
    (impulse surviving moment : Ratio) (next : arithmetic.Context)
    (impulseDen : PositiveDenominator impulse) (survivingDen : PositiveDenominator surviving)
    (momentDen : PositiveDenominator moment)
    (actual : affine_bound.check_affine_moment ctx impulse surviving moment = ok (.Ok true, next)) :
    (115817705300 * ratioValue impulse + 462522886962 * ratioValue surviving) ^ 2 ≤
      (10 : ℚ) ^ 24 * ratioValue moment := by
  unfold affine_bound.check_affine_moment at actual
  radius_context_step cq afterCq cqCall tail at actual
  radius_context_step di afterDi diCall tail at tail
  radius_context_step sum afterSum sumCall tail at tail
  radius_context_step squared afterSquare squareCall tail at tail
  radius_context_step first afterFirst firstCall tail at tail
  radius_context_step second afterSecond secondCall tail at tail
  rw [affine_clone, bind_tc_ok, at_least_eq] at tail
  obtain ⟨cqDen, cqValue⟩ := scale_successful ctx impulse cq affine_bound.INTERCEPT impulseDen afterCq cqCall
  obtain ⟨diDen, diValue⟩ := scale_successful afterCq surviving di affine_bound.SLOPE survivingDen afterDi diCall
  obtain ⟨sumDen, sumValue⟩ := add_successful afterDi cq di sum cqDen diDen afterSum sumCall
  rw [square_eq] at squareCall
  obtain ⟨squareDen, squareValue⟩ := square_successful afterSum sum squared sumDen afterSquare squareCall
  rw [word_nat_eq] at firstCall secondCall
  have x := Navier.FreeSurfaceResponsePiecewiseChargeSource.ArithmeticFacts.word_nat_successful
    afterSquare moment.numerator first affine_bound.SCALE afterFirst firstCall
  have y := Navier.FreeSurfaceResponsePiecewiseChargeSource.ArithmeticFacts.word_nat_successful
    afterFirst first second affine_bound.SCALE afterSecond secondCall
  have cmp := at_least_successful afterSecond {moment with numerator := second} squared momentDen squareDen next tail
  have scaleWord : (affine_bound.SCALE.val : ℚ) = 1000000000000 := by rw [affine_bound.SCALE]; rfl
  have cWord : (affine_bound.INTERCEPT.val : ℚ) = 115817705300 := by rw [affine_bound.INTERCEPT]; rfl
  have dWord : (affine_bound.SLOPE.val : ℚ) = 462522886962 := by rw [affine_bound.SLOPE]; rfl
  have scaled : ratioValue {moment with numerator := second} = (10 : ℚ) ^ 24 * ratioValue moment := by
    calc
      _ = (affine_bound.SCALE.val : ℚ) * ratioValue {moment with numerator := first} :=
        scaled_numerator {moment with numerator := first} second affine_bound.SCALE y
      _ = (10 : ℚ) ^ 24 * ratioValue moment := by
        rw [scaled_numerator moment first affine_bound.SCALE x, scaleWord, ← mul_assoc]
        norm_num
  rw [squareValue, sumValue, cqValue, diValue, cWord, dWord, scaled] at cmp
  exact cmp

/-- The exact impulse injected by the original zero-start affine stress. -/
def injectedValue (ramp : RisingRampWords) : ℚ :=
  stressValue ramp.stress_window 1 * durationValue ramp.stress_window / (2 * densityValue ramp.stress_window)

structure AffineRisingMeaning (ramp : RisingRampWords) (surviving : SurvivingUpperWords)
    (moment : MomentUpperWords) : Prop where
  duration_finite : exponent ramp.stress_window.duration < 2047
  density_finite : exponent ramp.stress_window.density < 2047
  first_zero : SignedZero (stressWord ramp.stress_window 0)
  first_value : stressValue ramp.stress_window 0 = 0
  last_finite : exponent (stressWord ramp.stress_window 1) < 2047
  depth_finite : exponent ramp.depth < 2047
  viscosity_finite : exponent ramp.dynamic_viscosity < 2047
  duration_pos : 0 < durationValue ramp.stress_window
  density_pos : 0 < densityValue ramp.stress_window
  last_nonneg : 0 ≤ stressValue ramp.stress_window 1
  depth_pos : 0 < depthValue ramp
  viscosity_pos : 0 < viscosityValue ramp
  surviving_canonical : Canonical ⟨surviving.significand, surviving.exponent⟩
  moment_canonical : Canonical ⟨moment.significand, moment.exponent⟩
  surviving_le : stressValue ramp.stress_window 1 * depthValue ramp ^ 2 ≤
    viscosityValue ramp * survivingValue surviving
  moment_le : (115817705300 * injectedValue ramp + 462522886962 * survivingValue surviving) ^ 2 ≤
    (10 : ℚ) ^ 24 * momentValue moment

/-- Successful source admission retains every word, admits the same surviving
upper and checks the affine moment on the exact original injected impulse. -/
theorem evaluate_rising_affine_bound_successful (ramp : RisingRampWords) (surviving : SurvivingUpperWords)
    (moment : MomentUpperWords) (out : affine_bound.AffineBoundAssessment)
    (actual : affine_bound.evaluate_rising_affine_bound ramp surviving moment = ok (.Ok out)) :
    out = ⟨ramp, surviving, moment⟩ ∧ AffineRisingMeaning ramp surviving moment := by
  unfold affine_bound.evaluate_rising_affine_bound at actual
  obtain ⟨ctx, _, tail⟩ := bind_success _ _ _ actual
  radius_context_result_step duration ctx₁ durationCall tail at tail
  radius_context_result_step density ctx₂ densityCall tail at tail
  rw [stress_read ramp.stress_window 0#usize 0 rfl, bind_tc_ok] at tail
  radius_context_result_step first ctx₃ firstCall tail at tail
  rw [stress_read ramp.stress_window 1#usize 1 rfl, bind_tc_ok] at tail
  radius_context_result_step last ctx₄ lastCall tail at tail
  radius_context_result_step depth ctx₅ depthCall tail at tail
  radius_context_result_step viscosity ctx₆ viscosityCall tail at tail
  obtain ⟨⟨decoded, ctx₇⟩, survivingCall, tail⟩ := bind_success _ _ _ tail
  simp only [uncurry_apply_pair] at tail
  cases decoded with
  | Err error => simp at tail
  | Ok upper =>
    radius_context_result_step depthSquared ctx₈ depthSquaredCall tail at tail
    radius_context_result_step target ctx₉ targetCall tail at tail
    radius_context_result_step limit ctx₁₀ limitCall tail at tail
    radius_context_result_step enough ctx₁₁ survivingCmp tail at tail
    cases enough with
    | false => simp at tail
    | true =>
      simp only [↓reduceIte] at tail
      obtain ⟨⟨decoded, ctx₁₂⟩, momentCall, tail⟩ := bind_success _ _ _ tail
      simp only [uncurry_apply_pair] at tail
      cases decoded with
      | Err error => simp at tail
      | Ok bound =>
        radius_context_result_step impulse ctx₁₃ impulseCall tail at tail
        radius_context_result_step admitted ctx₁₄ momentCmp tail at tail
        cases admitted with
        | false => simp at tail
        | true =>
          have returned : (⟨ramp, surviving, moment⟩ : affine_bound.AffineBoundAssessment) = out :=
            core.result.Result.Ok.inj (Result.ok.inj tail)
          have durationData := positive_parameter_successful ctx _ .Duration duration ctx₁ durationCall
          have densityData := positive_parameter_successful ctx₁ _ .Density density ctx₂ densityCall
          have firstData := initial_stress_successful ctx₂ _ first ctx₃ firstCall
          have lastData := terminal_stress_successful ctx₃ _ last ctx₄ lastCall
          have depthData := positive_parameter_successful ctx₄ _ .Depth depth ctx₅ depthCall
          have viscosityData := positive_parameter_successful ctx₅ _ .DynamicViscosity viscosity ctx₆ viscosityCall
          have survivingData := decode_successful ctx₆ _ _ upper ctx₇ survivingCall
          have momentData := decode_successful ctx₁₁ _ _ bound ctx₁₂ momentCall
          have densityPos : 0 < ratioValue density := by rw [densityData.2.2.2]; exact densityData.2.1
          obtain ⟨impulseDen, impulseValue⟩ := injected_impulse_successful ctx₁₂ last duration density impulse ctx₁₃
            lastData.2.2.1 durationData.2.2.1 densityData.2.2.1 densityPos impulseCall
          rw [square_eq] at depthSquaredCall
          rw [product_eq] at targetCall limitCall
          rw [at_least_eq] at survivingCmp
          have depthSquaredData := square_successful ctx₇ depth depthSquared depthData.2.2.1 ctx₈ depthSquaredCall
          have targetData := product_successful ctx₈ last depthSquared target lastData.2.2.1 depthSquaredData.1 ctx₉ targetCall
          have limitData := product_successful ctx₉ viscosity upper limit viscosityData.2.2.1 survivingData.2.1 ctx₁₀ limitCall
          have survivingChecked := at_least_successful ctx₁₀ limit target limitData.1 targetData.1 ctx₁₁ survivingCmp
          have momentChecked := check_affine_moment_successful ctx₁₃ impulse upper bound ctx₁₄
            impulseDen survivingData.2.1 momentData.2.1 momentCmp
          rw [targetData.2, limitData.2, lastData.2.2.2, depthSquaredData.2, depthData.2.2.2,
            viscosityData.2.2.2, survivingData.2.2] at survivingChecked
          rw [impulseValue, lastData.2.2.2, durationData.2.2.2, densityData.2.2.2,
            survivingData.2.2, momentData.2.2] at momentChecked
          exact ⟨returned.symm, ⟨durationData.1, densityData.1, firstData, (signed_zero_value _ firstData).2,
            lastData.1, depthData.1, viscosityData.1, durationData.2.1, densityData.2.1,
            lastData.2.1, depthData.2.1, viscosityData.2.1, survivingData.1, momentData.1,
            survivingChecked, momentChecked⟩⟩

end

end Navier.DriftRisingMomentPilot

/-- info: 'Navier.DriftRisingMomentPilot.injected_impulse_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.DriftRisingMomentPilot.injected_impulse_successful

/-- info: 'Navier.DriftRisingMomentPilot.check_affine_moment_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.DriftRisingMomentPilot.check_affine_moment_successful

/-- info: 'Navier.DriftRisingMomentPilot.evaluate_rising_affine_bound_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.DriftRisingMomentPilot.evaluate_rising_affine_bound_successful
