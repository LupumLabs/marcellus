import Navier.FreeSurfaceResponseDetailBoundSource.Powers
import Navier.FreeSurfaceResponseDetailBoundSource.ResultFacts
import Navier.FreeSurfaceResponseDetailBoundSource.Quotients
import Navier.FreeSurfaceResponseDetail.ExactComponents
import Navier.FreeSurfaceResponseDetailSource.ArrayFacts

/-! Successful calls of the emitted assembly helpers construct the signed
component numerators and their positive common denominator. The magnitude
radii are read only after the source has performed signed cancellation. -/

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceResponseDetailBoundSource

namespace Navier.FreeSurfaceResponseDetailBoundSource.Assembly

open Navier.FreeSurfaceResponseResidualSource
open Navier.FreeSurfaceResponseDetailSource.ArrayFacts
open SharedArithmetic ResultFacts
open free_surface.response.observation_bound
open free_surface.response.residual.arithmetic

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

local instance : NeZero (8#usize).val := ⟨by decide⟩

/-- Decompose the actual emitted checked call before its continuation is
elaborated. The concrete Rust result decides whether that continuation runs. -/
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

/-- The actual eight-word register chart; slot seven is its common scale. -/
def inputValue (inputs : kernel.Inputs) (index : Fin 8) : ℕ :=
  natDenote (entry inputs.values index)

structure FactorsMeaning (inputs : kernel.Inputs) (m : U64) (output : kernel.Factors) : Prop where
  mode : m.val = 1 ∨ m.val = 4 ∨ m.val = 5
  h3 : natDenote output.h3 = inputValue inputs 0 ^ 3
  k2 : natDenote output.k2 = m.val * inputValue inputs 3 ^ 2
  ab : natDenote output.ab = inputValue inputs 4 * inputValue inputs 5
  third : natDenote output.third_factor =
    2 * inputValue inputs 4 * inputValue inputs 5 * inputValue inputs 2 * inputValue inputs 7 ^ 4
  slope : natDenote output.slope_factor =
    2 * inputValue inputs 4 * inputValue inputs 5 * inputValue inputs 2 *
      m.val * inputValue inputs 3 ^ 2 * inputValue inputs 0 ^ 2
  rate : natDenote output.rate_factor =
    inputValue inputs 1 * inputValue inputs 0 ^ 2 * inputValue inputs 7 ^ 3
  old_rate : natDenote output.old_rate_factor =
    inputValue inputs 5 * inputValue inputs 1 * inputValue inputs 0 ^ 2 * inputValue inputs 7 ^ 3

/-- Successful source calls, including their checked capacity continuations,
force the exact seven natural factor polynomials. -/
theorem factors_successful (inputs : kernel.Inputs) (m : U64) (output : kernel.Factors)
    (actual : kernel.factors inputs m = ok (.Ok output)) : FactorsMeaning inputs m output := by
  have accepted : m = 1#u64 ∨ m = 4#u64 ∨ m = 5#u64 := by
    by_contra refused
    have one : m ≠ 1#u64 := by tauto
    have four : m ≠ 4#u64 := by tauto
    have five : m ≠ 5#u64 := by tauto
    simp [kernel.factors, one, four, five] at actual
  rcases accepted with rfl | rfl | rfl
  all_goals
    simp only [kernel.factors,
      show (1#u64 != 1#u64) = false from rfl,
      show (4#u64 != 1#u64) = true from rfl,
      show (4#u64 != 4#u64) = false from rfl,
      show (5#u64 != 1#u64) = true from rfl,
      show (5#u64 != 4#u64) = true from rfl,
      show (5#u64 != 5#u64) = false from rfl, Bool.false_eq_true, ↓reduceIte] at actual
    rw [entry_call inputs.values 0#usize (by decide), bind_tc_ok,
      entry_call inputs.values 1#usize (by decide), bind_tc_ok,
      entry_call inputs.values 2#usize (by decide), bind_tc_ok,
      entry_call inputs.values 3#usize (by decide), bind_tc_ok,
      entry_call inputs.values 4#usize (by decide), bind_tc_ok,
      entry_call inputs.values 5#usize (by decide), bind_tc_ok,
      entry_call inputs.values 7#usize (by decide), bind_tc_ok] at actual
    extract_checked (multiply 160#usize (entry inputs.values 0) (entry inputs.values 0)) as h2, h2_call at actual
    extract_checked (multiply 160#usize h2 (entry inputs.values 0)) as h3, h3_call at actual
    extract_checked (multiply 160#usize (entry inputs.values 3) (entry inputs.values 3)) as k0sq, k0sq_call at actual
    extract_checked (mul_word k0sq _) as k2, k2_call at actual
    extract_checked (multiply 160#usize (entry inputs.values 4) (entry inputs.values 5)) as ab, ab_call at actual
    extract_checked (mul_word ab 2#u64) as twice_ab, twice_ab_call at actual
    extract_checked (multiply 160#usize twice_ab (entry inputs.values 2)) as viscosity, viscosity_call at actual
    extract_checked (kernel.power (entry inputs.values 7) 4#usize) as s4, s4_call at actual
    extract_checked (multiply 160#usize viscosity s4) as third, third_call at actual
    extract_checked (multiply 160#usize viscosity k2) as slope0, slope0_call at actual
    extract_checked (multiply 160#usize slope0 h2) as slope, slope_call at actual
    extract_checked (multiply 160#usize (entry inputs.values 1) h2) as rate0, rate0_call at actual
    extract_checked (kernel.power (entry inputs.values 7) 3#usize) as s3, s3_call at actual
    extract_checked (multiply 160#usize rate0 s3) as rate, rate_call at actual
    extract_checked (multiply 160#usize rate (entry inputs.values 5)) as old_rate, old_rate_call at actual
    cases actual
    have h2_exact := multiply_successful 160#usize _ _ _ h2_call
    have h3_exact := multiply_successful 160#usize _ _ _ h3_call
    have k0sq_exact := multiply_successful 160#usize _ _ _ k0sq_call
    have k2_exact := mul_word_successful _ _ _ k2_call
    have ab_exact := multiply_successful 160#usize _ _ _ ab_call
    have twice_ab_exact := mul_word_successful _ _ _ twice_ab_call
    have viscosity_exact := multiply_successful 160#usize _ _ _ viscosity_call
    have s4_exact := (Powers.power_successful _ _ _ s4_call).1
    have third_exact := multiply_successful 160#usize _ _ _ third_call
    have slope0_exact := multiply_successful 160#usize _ _ _ slope0_call
    have slope_exact := multiply_successful 160#usize _ _ _ slope_call
    have rate0_exact := multiply_successful 160#usize _ _ _ rate0_call
    have s3_exact := (Powers.power_successful _ _ _ s3_call).1
    have rate_exact := multiply_successful 160#usize _ _ _ rate_call
    have old_rate_exact := multiply_successful 160#usize _ _ _ old_rate_call
    constructor
    · decide
    all_goals
      simp only [inputValue, entry, h2_exact, h3_exact, k0sq_exact, k2_exact, ab_exact,
        twice_ab_exact, viscosity_exact, s4_exact, third_exact, slope0_exact,
        slope_exact, rate0_exact, s3_exact, rate_exact, old_rate_exact,
        show (2#u64 : U64).val = 2 from rfl,
        show (3#usize : Usize).val = 3 from rfl,
        show (4#usize : Usize).val = 4 from rfl,
        show (1#u64 : U64).val = 1 from rfl,
        show (4#u64 : U64).val = 4 from rfl,
        show (5#u64 : U64).val = 5 from rfl]
      ring_nf
      all_goals ac_rfl

structure NumeratorsMeaning (inputs : kernel.Inputs) (jets : kernel.Jets)
    (factors : kernel.Factors) (output : kernel.Numerators) : Prop where
  pressure : intDenote output.discarded_pressure =
    intDenote jets.discarded_third * (natDenote factors.third_factor : ℤ) -
    intDenote jets.discarded_slope * (natDenote factors.slope_factor : ℤ) -
    intDenote jets.discarded_rate * (natDenote factors.old_rate_factor : ℤ)
  stress : intDenote output.discarded_normal_stress =
    3 * (intDenote jets.discarded_slope * (natDenote factors.slope_factor : ℤ)) -
    intDenote jets.discarded_third * (natDenote factors.third_factor : ℤ) +
    intDenote jets.discarded_rate * (natDenote factors.old_rate_factor : ℤ)
  correction : intDenote output.signed_rate_jump =
    (intDenote jets.successor_rate * (inputValue inputs 4 : ℤ) -
      intDenote jets.retained_rate * (inputValue inputs 5 : ℤ)) *
      (natDenote factors.rate_factor : ℤ)
  pressure_jump : intDenote output.pressure_jump =
    -intDenote output.discarded_pressure - intDenote output.signed_rate_jump
  stress_jump : intDenote output.normal_stress_jump =
    -intDenote output.discarded_normal_stress + intDenote output.signed_rate_jump
  pressure_radius : natDenote output.pressure_jump_radius =
    natDenote output.discarded_pressure.magnitude + natDenote output.signed_rate_jump.magnitude
  stress_radius : natDenote output.normal_stress_jump_radius =
    natDenote output.discarded_normal_stress.magnitude + natDenote output.signed_rate_jump.magnitude

/-- The actual signed operations determine both cancellation-sensitive jumps
and the two conservative sums of component magnitudes. -/
theorem numerators_successful (inputs : kernel.Inputs) (jets : kernel.Jets)
    (factors : kernel.Factors) (output : kernel.Numerators)
    (actual : kernel.numerators inputs jets factors = ok (.Ok output)) :
    NumeratorsMeaning inputs jets factors output := by
  unfold kernel.numerators at actual
  rw [entry_call inputs.values 4#usize (by decide), bind_tc_ok,
    entry_call inputs.values 5#usize (by decide), bind_tc_ok] at actual
  extract_checked (Integer.scale 160#usize jets.discarded_third factors.third_factor) as third, third_call at actual
  extract_checked (Integer.scale 160#usize jets.discarded_slope factors.slope_factor) as slope, slope_call at actual
  extract_checked (Integer.scale 160#usize jets.discarded_rate factors.old_rate_factor) as old_rate, old_rate_call at actual
  extract_checked (Integer.subtract third slope) as pressure0, pressure0_call at actual
  extract_checked (Integer.subtract pressure0 old_rate) as pressure, pressure_call at actual
  extract_checked (Integer.scale_word slope 3#u64) as slope3, slope3_call at actual
  extract_checked (Integer.subtract slope3 third) as stress0, stress0_call at actual
  extract_checked (Integer.add stress0 old_rate) as stress, stress_call at actual
  extract_checked (Integer.scale 160#usize jets.successor_rate (entry inputs.values 4)) as next_rate, next_rate_call at actual
  extract_checked (Integer.scale 160#usize jets.retained_rate (entry inputs.values 5)) as kept_rate, kept_rate_call at actual
  extract_checked (Integer.subtract next_rate kept_rate) as difference, difference_call at actual
  extract_checked (Integer.scale 160#usize difference factors.rate_factor) as correction, correction_call at actual
  obtain ⟨negative_pressure, negative_pressure_call, actual⟩ := bind_success (Integer.negate pressure) _ _ actual
  extract_checked (Integer.subtract negative_pressure correction) as pressure_jump, pressure_jump_call at actual
  obtain ⟨negative_stress, negative_stress_call, actual⟩ := bind_success (Integer.negate stress) _ _ actual
  extract_checked (Integer.add negative_stress correction) as stress_jump, stress_jump_call at actual
  extract_checked (add pressure.magnitude correction.magnitude) as pressure_radius, pressure_radius_call at actual
  extract_checked (add stress.magnitude correction.magnitude) as stress_radius, stress_radius_call at actual
  cases actual
  have third_exact := scale_successful 160#usize _ _ _ third_call
  have slope_exact := scale_successful 160#usize _ _ _ slope_call
  have old_rate_exact := scale_successful 160#usize _ _ _ old_rate_call
  have pressure0_exact := signed_subtract_successful _ _ _ pressure0_call
  have pressure_exact := signed_subtract_successful _ _ _ pressure_call
  have slope3_exact := scale_word_successful _ _ _ slope3_call
  have stress0_exact := signed_subtract_successful _ _ _ stress0_call
  have stress_exact := signed_add_successful _ _ _ stress_call
  have next_rate_exact := scale_successful 160#usize _ _ _ next_rate_call
  have kept_rate_exact := scale_successful 160#usize _ _ _ kept_rate_call
  have difference_exact := signed_subtract_successful _ _ _ difference_call
  have correction_exact := scale_successful 160#usize _ _ _ correction_call
  have negative_pressure_exact := negate_successful _ _ negative_pressure_call
  have pressure_jump_exact := signed_subtract_successful _ _ _ pressure_jump_call
  have negative_stress_exact := negate_successful _ _ negative_stress_call
  have stress_jump_exact := signed_add_successful _ _ _ stress_jump_call
  have pressure_radius_exact := add_successful _ _ _ pressure_radius_call
  have stress_radius_exact := add_successful _ _ _ stress_radius_call
  constructor
  all_goals
    simp only [inputValue, entry, third_exact, slope_exact, old_rate_exact, pressure0_exact,
      pressure_exact, slope3_exact, stress0_exact, stress_exact, next_rate_exact,
      kept_rate_exact, difference_exact, correction_exact, negative_pressure_exact,
      pressure_jump_exact, negative_stress_exact, stress_jump_exact,
      pressure_radius_exact, stress_radius_exact,
      show (3#u64 : U64).val = 3 from rfl] <;>
      norm_num only [Fin.val_natCast, show (8#usize : Usize).val = 8 from rfl] <;> ring_nf
    all_goals ac_rfl

/-- A successful denominator call retains its checked nonzero constructor. -/
theorem denominator_successful (inputs : kernel.Inputs) (factors : kernel.Factors)
    (output : reference.NonZeroRegister 160#usize)
    (actual : kernel.denominator inputs factors = ok (.Ok output)) :
    natDenote output = 10080 * natDenote factors.ab * natDenote factors.k2 *
      natDenote factors.h3 * inputValue inputs 7 ^ 9 ∧ 0 < natDenote output := by
  unfold kernel.denominator at actual
  have basis : (2#u64 * kernel.BASIS_DENOMINATOR) = ok (10080#u64 : U64) := by
    obtain ⟨product, called, value⟩ := spec_imp_exists
      (U64.mul_spec (x := 2#u64) (y := kernel.BASIS_DENOMINATOR)
        (by unfold kernel.BASIS_DENOMINATOR; scalar_tac))
    have same : product = 10080#u64 := by
      apply UScalar.eq_imp
      simpa only [show (2#u64 : U64).val = 2 from rfl,
        show kernel.BASIS_DENOMINATOR.val = 5040 from (by unfold kernel.BASIS_DENOMINATOR; rfl),
        show (10080#u64 : U64).val = 10080 from rfl] using value
    simpa only [same] using called
  rw [basis, bind_tc_ok] at actual
  extract_checked (mul_word factors.ab 10080#u64) as twice_ab, twice_ab_call at actual
  extract_checked (multiply 160#usize twice_ab factors.k2) as wave, wave_call at actual
  extract_checked (multiply 160#usize wave factors.h3) as depth, depth_call at actual
  rw [entry_call inputs.values 7#usize (by decide), bind_tc_ok] at actual
  extract_checked (kernel.power (entry inputs.values 7) 9#usize) as s9, s9_call at actual
  extract_checked (multiply 160#usize depth s9) as denominator, denominator_call at actual
  obtain ⟨nonzero, nonzero_call, actual⟩ := bind_success (reference.NonZeroRegister.new denominator) _ _ actual
  have returned := ok_or_success nonzero () output actual
  rw [returned] at nonzero_call
  obtain ⟨same, positive⟩ := nonzero_successful denominator output nonzero_call
  have twice_ab_exact := mul_word_successful _ _ _ twice_ab_call
  have wave_exact := multiply_successful 160#usize _ _ _ wave_call
  have depth_exact := multiply_successful 160#usize _ _ _ depth_call
  have s9_exact := (Powers.power_successful _ _ _ s9_call).1
  have denominator_exact := multiply_successful 160#usize _ _ _ denominator_call
  refine ⟨?_, positive⟩
  rw [same, denominator_exact, depth_exact, wave_exact, twice_ab_exact, s9_exact]
  simp only [inputValue, entry, show (10080#u64 : U64).val = 10080 from rfl,
    show (9#usize : Usize).val = 9 from rfl]
  ring_nf
  rfl

def pressureNumerator (inputs : kernel.Inputs) (m : U64) (jets : kernel.Jets) : ℝ :=
  Navier.FreeSurfaceResponseDetail.ExactComponents.pressureNumerator
    (inputValue inputs 4) (inputValue inputs 5) (inputValue inputs 2)
    m.val (inputValue inputs 3) (inputValue inputs 0) (inputValue inputs 1)
    (inputValue inputs 7) (intDenote jets.discarded_slope)
    (intDenote jets.discarded_third) (intDenote jets.discarded_rate)

def stressNumerator (inputs : kernel.Inputs) (m : U64) (jets : kernel.Jets) : ℝ :=
  Navier.FreeSurfaceResponseDetail.ExactComponents.stressNumerator
    (inputValue inputs 4) (inputValue inputs 5) (inputValue inputs 2)
    m.val (inputValue inputs 3) (inputValue inputs 0) (inputValue inputs 1)
    (inputValue inputs 7) (intDenote jets.discarded_slope)
    (intDenote jets.discarded_third) (intDenote jets.discarded_rate)

def correctionNumerator (inputs : kernel.Inputs) (jets : kernel.Jets) : ℝ :=
  Navier.FreeSurfaceResponseDetail.ExactComponents.correctionNumerator
    (inputValue inputs 4) (inputValue inputs 5) (inputValue inputs 1)
    (inputValue inputs 0) (inputValue inputs 7)
    (intDenote jets.retained_rate) (intDenote jets.successor_rate)

def denominatorValue (inputs : kernel.Inputs) (m : U64) : ℕ :=
  2 * inputValue inputs 4 * inputValue inputs 5 * 5040 * m.val *
    inputValue inputs 3 ^ 2 * inputValue inputs 0 ^ 3 * inputValue inputs 7 ^ 9

theorem denominator_cast (inputs : kernel.Inputs) (m : U64) :
    (denominatorValue inputs m : ℝ) =
      Navier.FreeSurfaceResponseDetail.ExactComponents.denominator
        (inputValue inputs 4) (inputValue inputs 5) m.val
        (inputValue inputs 3) (inputValue inputs 0) (inputValue inputs 7) := by
  simp only [denominatorValue, Navier.FreeSurfaceResponseDetail.ExactComponents.denominator,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]

structure ComponentsMeaning (inputs : kernel.Inputs) (m : U64) (jets : kernel.Jets)
    (output : Components) : Prop where
  mode : m.val = 1 ∨ m.val = 4 ∨ m.val = 5
  pressure : (intDenote output.discarded_pressure : ℝ) = pressureNumerator inputs m jets
  stress : (intDenote output.discarded_normal_stress : ℝ) = stressNumerator inputs m jets
  correction : (intDenote output.signed_rate_jump : ℝ) = correctionNumerator inputs jets
  pressure_jump : intDenote output.pressure_jump =
    -intDenote output.discarded_pressure - intDenote output.signed_rate_jump
  stress_jump : intDenote output.normal_stress_jump =
    -intDenote output.discarded_normal_stress + intDenote output.signed_rate_jump
  pressure_radius : natDenote output.pressure_jump_radius =
    natDenote output.discarded_pressure.magnitude + natDenote output.signed_rate_jump.magnitude
  stress_radius : natDenote output.normal_stress_jump_radius =
    natDenote output.discarded_normal_stress.magnitude + natDenote output.signed_rate_jump.magnitude
  denominator : natDenote output.denominator = denominatorValue inputs m
  positive : 0 < natDenote output.denominator

/-- The assembly theorem consumes the emitted call itself. Factor and component
equations are consequences of its successful internal calls. -/
theorem assemble_successful (inputs : kernel.Inputs) (m : U64) (jets : kernel.Jets)
    (output : Components) (actual : kernel.assemble inputs m jets = ok (.Ok output)) :
    ComponentsMeaning inputs m jets output := by
  unfold kernel.assemble at actual
  extract_checked (kernel.factors inputs m) as factors, factors_call at actual
  extract_checked (kernel.numerators inputs jets factors) as numerators, numerators_call at actual
  extract_checked (kernel.denominator inputs factors) as denominator, denominator_call at actual
  cases actual
  have factor_exact := factors_successful inputs m factors factors_call
  have numerator_exact := numerators_successful inputs jets factors numerators numerators_call
  have denominator_exact := denominator_successful inputs factors denominator denominator_call
  refine {
    mode := factor_exact.mode
    pressure := ?_
    stress := ?_
    correction := ?_
    pressure_jump := numerator_exact.pressure_jump
    stress_jump := numerator_exact.stress_jump
    pressure_radius := numerator_exact.pressure_radius
    stress_radius := numerator_exact.stress_radius
    denominator := ?_
    positive := denominator_exact.2
  }
  · calc
      (intDenote numerators.discarded_pressure : ℝ) =
          (intDenote jets.discarded_third : ℝ) * natDenote factors.third_factor -
          (intDenote jets.discarded_slope : ℝ) * natDenote factors.slope_factor -
          (intDenote jets.discarded_rate : ℝ) * natDenote factors.old_rate_factor := by
        exact_mod_cast numerator_exact.pressure
      _ = pressureNumerator inputs m jets := by
        rw [factor_exact.third, factor_exact.slope, factor_exact.old_rate]
        simp only [pressureNumerator, Navier.FreeSurfaceResponseDetail.ExactComponents.pressureNumerator,
          Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        ring
  · calc
      (intDenote numerators.discarded_normal_stress : ℝ) =
          3 * ((intDenote jets.discarded_slope : ℝ) * natDenote factors.slope_factor) -
          (intDenote jets.discarded_third : ℝ) * natDenote factors.third_factor +
          (intDenote jets.discarded_rate : ℝ) * natDenote factors.old_rate_factor := by
        exact_mod_cast numerator_exact.stress
      _ = stressNumerator inputs m jets := by
        rw [factor_exact.slope, factor_exact.third, factor_exact.old_rate]
        simp only [stressNumerator, Navier.FreeSurfaceResponseDetail.ExactComponents.stressNumerator,
          Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        ring
  · calc
      (intDenote numerators.signed_rate_jump : ℝ) =
          ((intDenote jets.successor_rate : ℝ) * inputValue inputs 4 -
            (intDenote jets.retained_rate : ℝ) * inputValue inputs 5) *
              natDenote factors.rate_factor := by
        exact_mod_cast numerator_exact.correction
      _ = correctionNumerator inputs jets := by
        rw [factor_exact.rate]
        simp only [correctionNumerator, Navier.FreeSurfaceResponseDetail.ExactComponents.correctionNumerator,
          Nat.cast_mul, Nat.cast_pow]
        ring
  · rw [denominator_exact.1, factor_exact.ab, factor_exact.k2, factor_exact.h3]
    unfold denominatorValue
    ring

/-- All three source components use precisely the denominator of the existing
common-D identity, without first taking absolute values. -/
theorem assemble_quotients (inputs : kernel.Inputs) (m : U64) (jets : kernel.Jets)
    (output : Components) (actual : kernel.assemble inputs m jets = ok (.Ok output)) :
    Quotients.signed output.discarded_pressure output.denominator =
        pressureNumerator inputs m jets / (denominatorValue inputs m : ℝ) ∧
      Quotients.signed output.discarded_normal_stress output.denominator =
        stressNumerator inputs m jets / (denominatorValue inputs m : ℝ) ∧
      Quotients.signed output.signed_rate_jump output.denominator =
        correctionNumerator inputs jets / (denominatorValue inputs m : ℝ) ∧
      0 < natDenote output.denominator := by
  have exact_output := assemble_successful inputs m jets output actual
  refine ⟨?_, ?_, ?_, exact_output.positive⟩
  · change (intDenote output.discarded_pressure : ℝ) / (natDenote output.denominator : ℝ) = _
    rw [exact_output.pressure, exact_output.denominator]
  · change (intDenote output.discarded_normal_stress : ℝ) / (natDenote output.denominator : ℝ) = _
    rw [exact_output.stress, exact_output.denominator]
  · change (intDenote output.signed_rate_jump : ℝ) / (natDenote output.denominator : ℝ) = _
    rw [exact_output.correction, exact_output.denominator]

/-- The source's two signed jump quotients preserve their component signs. -/
theorem assemble_jumps (inputs : kernel.Inputs) (m : U64) (jets : kernel.Jets)
    (output : Components) (actual : kernel.assemble inputs m jets = ok (.Ok output)) :
    Quotients.signed output.pressure_jump output.denominator =
        -Quotients.signed output.discarded_pressure output.denominator -
          Quotients.signed output.signed_rate_jump output.denominator ∧
      Quotients.signed output.normal_stress_jump output.denominator =
        -Quotients.signed output.discarded_normal_stress output.denominator +
          Quotients.signed output.signed_rate_jump output.denominator := by
  have exact_output := assemble_successful inputs m jets output actual
  constructor
  · unfold Quotients.signed
    change (intDenote output.pressure_jump : ℝ) / (natDenote output.denominator : ℝ) = _
    rw [exact_output.pressure_jump]
    push_cast
    ring
  · unfold Quotients.signed
    change (intDenote output.normal_stress_jump : ℝ) / (natDenote output.denominator : ℝ) = _
    rw [exact_output.stress_jump]
    push_cast
    ring

structure ChartPositive (inputs : kernel.Inputs) (m : U64) : Prop where
  depth : 0 < inputValue inputs 0
  wave : 0 < m.val
  frequency : 0 < inputValue inputs 3
  previous : 0 < inputValue inputs 4
  successor : 0 < inputValue inputs 5
  scale : 0 < inputValue inputs 7

/-- Successful nonzero denominator construction proves every factor needed
for the common-D division identity is positive. -/
theorem assemble_chart_positive (inputs : kernel.Inputs) (m : U64) (jets : kernel.Jets)
    (output : Components) (actual : kernel.assemble inputs m jets = ok (.Ok output)) :
    ChartPositive inputs m := by
  have exact_output := assemble_successful inputs m jets output actual
  have nonzero : denominatorValue inputs m ≠ 0 := by
    rw [← exact_output.denominator]
    exact Nat.ne_of_gt exact_output.positive
  constructor
  all_goals
    apply Nat.pos_of_ne_zero
    intro zero
    simp only [denominatorValue, zero, zero_pow (by decide : 2 ≠ 0),
      zero_pow (by decide : 3 ≠ 0), zero_pow (by decide : 9 ≠ 0),
      mul_zero, zero_mul, ne_eq, not_true_eq_false] at nonzero

/-- The emitted assembly yields the exact physical component formulas after
substituting its scaled input chart and reconstructed integer jets. -/
theorem assemble_cleared_components (inputs : kernel.Inputs) (m : U64) (jets : kernel.Jets)
    (output : Components) (actual : kernel.assemble inputs m jets = ok (.Ok output)) :
    let A : ℝ := inputValue inputs 4
    let B : ℝ := inputValue inputs 5
    let S : ℝ := inputValue inputs 7
    let h : ℝ := (inputValue inputs 0 : ℝ) / S
    let q : ℝ := m.val * ((inputValue inputs 3 : ℝ) / S) ^ 2
    let mu : ℝ := (inputValue inputs 2 : ℝ) / S
    let rho : ℝ := (inputValue inputs 1 : ℝ) / S
    let w1 : ℝ := (intDenote jets.discarded_slope : ℝ) / (5040 * S ^ 9)
    let w3 : ℝ := (intDenote jets.discarded_third : ℝ) / (5040 * S ^ 9)
    let oldRate : ℝ := (intDenote jets.discarded_rate : ℝ) / (2 * A * 5040 * S ^ 8)
    let keptRate : ℝ := (intDenote jets.retained_rate : ℝ) / (2 * A * 5040 * S ^ 8)
    let nextRate : ℝ := (intDenote jets.successor_rate : ℝ) / (2 * B * 5040 * S ^ 8)
    let pressure := mu / h * ((q * h ^ 2)⁻¹ * w3 - w1) - rho / (q * h) * oldRate
    Quotients.signed output.discarded_pressure output.denominator = pressure ∧
      Quotients.signed output.discarded_normal_stress output.denominator = 2 * mu / h * w1 - pressure ∧
      Quotients.signed output.signed_rate_jump output.denominator =
        rho / (q * h) * (nextRate - keptRate) := by
  have chart := assemble_chart_positive inputs m jets output actual
  have previous : (inputValue inputs 4 : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt chart.previous)
  have successor : (inputValue inputs 5 : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt chart.successor)
  have wave : (m.val : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt chart.wave)
  have frequency : (inputValue inputs 3 : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt chart.frequency)
  have depth : (inputValue inputs 0 : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt chart.depth)
  have scale : (inputValue inputs 7 : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt chart.scale)
  have cleared := Navier.FreeSurfaceResponseDetail.ExactComponents.cleared_components
    (inputValue inputs 4) (inputValue inputs 5) (inputValue inputs 2) m.val
    (inputValue inputs 3) (inputValue inputs 0) (inputValue inputs 1) (inputValue inputs 7)
    (intDenote jets.discarded_slope) (intDenote jets.discarded_third)
    (intDenote jets.discarded_rate) (intDenote jets.retained_rate) (intDenote jets.successor_rate)
    previous successor wave frequency depth scale
  have quotients := assemble_quotients inputs m jets output actual
  dsimp only at cleared ⊢
  rw [quotients.1, quotients.2.1, quotients.2.2.1, denominator_cast]
  exact ⟨cleared.1.symm, cleared.2.1.symm, cleared.2.2.symm⟩

/-- Source radius registers are the sum of the absolute signed component
quotients. The actual signed jumps satisfy these conservative bounds. -/
theorem assemble_radii (inputs : kernel.Inputs) (m : U64) (jets : kernel.Jets)
    (output : Components) (actual : kernel.assemble inputs m jets = ok (.Ok output)) :
    (natDenote output.pressure_jump_radius : ℝ) / natDenote output.denominator =
        Quotients.radius output.discarded_pressure output.denominator +
          Quotients.radius output.signed_rate_jump output.denominator ∧
      (natDenote output.normal_stress_jump_radius : ℝ) / natDenote output.denominator =
        Quotients.radius output.discarded_normal_stress output.denominator +
          Quotients.radius output.signed_rate_jump output.denominator ∧
      |Quotients.signed output.pressure_jump output.denominator| ≤
        (natDenote output.pressure_jump_radius : ℝ) / natDenote output.denominator ∧
      |Quotients.signed output.normal_stress_jump output.denominator| ≤
        (natDenote output.normal_stress_jump_radius : ℝ) / natDenote output.denominator := by
  have exact_output := assemble_successful inputs m jets output actual
  have jumps := assemble_jumps inputs m jets output actual
  have pressure_radius :
      (natDenote output.pressure_jump_radius : ℝ) / natDenote output.denominator =
        Quotients.radius output.discarded_pressure output.denominator +
          Quotients.radius output.signed_rate_jump output.denominator := by
    simp only [exact_output.pressure_radius, Nat.cast_add, add_div, Quotients.radius,
      SharedArithmetic.natDenote]
  have stress_radius :
      (natDenote output.normal_stress_jump_radius : ℝ) / natDenote output.denominator =
        Quotients.radius output.discarded_normal_stress output.denominator +
          Quotients.radius output.signed_rate_jump output.denominator := by
    simp only [exact_output.stress_radius, Nat.cast_add, add_div, Quotients.radius,
      SharedArithmetic.natDenote]
  refine ⟨pressure_radius, stress_radius, ?_, ?_⟩
  · rw [pressure_radius]
    rw [jumps.1]
    exact Quotients.pressure_radius _ _ _ exact_output.positive
  · rw [stress_radius]
    rw [jumps.2]
    exact Quotients.stress_radius _ _ _ exact_output.positive

end
end Navier.FreeSurfaceResponseDetailBoundSource.Assembly
