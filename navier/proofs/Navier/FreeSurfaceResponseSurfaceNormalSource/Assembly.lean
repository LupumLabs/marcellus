import Navier.FreeSurfaceResponseSurfaceNormalSource.Powers
import Navier.FreeSurfaceResponseSurfaceNormalSource.ResultFacts
import Navier.FreeSurfaceResponseSurfaceNormalSource.Quotients
import Navier.FreeSurfaceResponseSurfaceNormalSource.Cleared
import Navier.FreeSurfaceResponseDetailSource.ArrayFacts

/-! Actual emitted successful assembly determines the signed numerators and
positive denominator. Cancellation precedes every magnitude interpretation. -/

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceResponseSurfaceNormalSource

namespace Navier.FreeSurfaceResponseSurfaceNormalSource.Assembly

open Navier.FreeSurfaceResponseResidualSource
open Navier.FreeSurfaceResponseDetailSource.ArrayFacts
open SharedArithmetic ResultFacts
open free_surface.response.surface_normal
open free_surface.response.residual.arithmetic

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

local instance : NeZero (8#usize).val := ⟨by decide⟩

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

def inputValue (inputs : kernel.Inputs) (index : Fin 8) : ℕ := natDenote (entry inputs.values index)

structure FactorsMeaning (inputs : kernel.Inputs) (m : U64) (output : kernel.Factors) : Prop where
  mode : m.val = 1 ∨ m.val = 4 ∨ m.val = 5
  normal : natDenote output.normal =
    2 * m.val * inputValue inputs 5 ^ 2 * inputValue inputs 0 ^ 3 * inputValue inputs 6 * inputValue inputs 7 ^ 3
  restoring : natDenote output.restoring =
    2 * m.val * inputValue inputs 5 ^ 2 * inputValue inputs 0 ^ 3 * inputValue inputs 6 *
      (inputValue inputs 1 * inputValue inputs 3 * inputValue inputs 7 +
        inputValue inputs 4 * m.val * inputValue inputs 5 ^ 2)
  slope : natDenote output.slope =
    6 * inputValue inputs 2 * m.val * inputValue inputs 5 ^ 2 * inputValue inputs 0 ^ 2 *
      inputValue inputs 6 * inputValue inputs 7 ^ 3
  third : natDenote output.third = 2 * inputValue inputs 2 * inputValue inputs 6 * inputValue inputs 7 ^ 7
  rate : natDenote output.rate = inputValue inputs 1 * inputValue inputs 0 ^ 2 * inputValue inputs 7 ^ 6
  denominator : natDenote output.denominator =
    2 * m.val * inputValue inputs 5 ^ 2 * inputValue inputs 0 ^ 3 * inputValue inputs 6 * inputValue inputs 7 ^ 4

theorem factors_admitted_successful (inputs : kernel.Inputs) (m : U64) (output : kernel.Factors)
    (accepted : m.val = 1 ∨ m.val = 4 ∨ m.val = 5)
    (actual : kernel.factors_admitted inputs m = ok (.Ok output)) : FactorsMeaning inputs m output := by
  unfold kernel.factors_admitted at actual
  rw [entry_call inputs.values 0#usize (by decide), bind_tc_ok,
    entry_call inputs.values 1#usize (by decide), bind_tc_ok,
    entry_call inputs.values 2#usize (by decide), bind_tc_ok,
    entry_call inputs.values 3#usize (by decide), bind_tc_ok,
    entry_call inputs.values 4#usize (by decide), bind_tc_ok,
    entry_call inputs.values 5#usize (by decide), bind_tc_ok,
    entry_call inputs.values 6#usize (by decide), bind_tc_ok,
    entry_call inputs.values 7#usize (by decide), bind_tc_ok] at actual
  extract_checked (multiply 160#usize (entry inputs.values 0) (entry inputs.values 0)) as h2, h2Call at actual
  extract_checked (multiply 160#usize h2 (entry inputs.values 0)) as h3, h3Call at actual
  extract_checked (multiply 160#usize (entry inputs.values 5) (entry inputs.values 5)) as k0sq, k0sqCall at actual
  extract_checked (mul_word k0sq m) as k2, k2Call at actual
  extract_checked (multiply 160#usize k2 h3) as base0, base0Call at actual
  extract_checked (multiply 160#usize base0 (entry inputs.values 6)) as base1, base1Call at actual
  extract_checked (mul_word base1 2#u64) as base, baseCall at actual
  extract_checked (kernel.power (entry inputs.values 7) 3#usize) as s3, s3Call at actual
  extract_checked (multiply 160#usize base s3) as normal, normalCall at actual
  extract_checked (multiply 160#usize (entry inputs.values 1) (entry inputs.values 3)) as mass0, mass0Call at actual
  extract_checked (multiply 160#usize mass0 (entry inputs.values 7)) as mass, massCall at actual
  extract_checked (multiply 160#usize (entry inputs.values 4) k2) as capillary, capillaryCall at actual
  extract_checked (add mass capillary) as restoring0, restoring0Call at actual
  extract_checked (multiply 160#usize base restoring0) as restoring, restoringCall at actual
  extract_checked (multiply 160#usize k2 h2) as slope0, slope0Call at actual
  extract_checked (multiply 160#usize slope0 (entry inputs.values 6)) as slope1, slope1Call at actual
  extract_checked (multiply 160#usize slope1 (entry inputs.values 2)) as slope2, slope2Call at actual
  extract_checked (multiply 160#usize slope2 s3) as slope3, slope3Call at actual
  extract_checked (mul_word slope3 6#u64) as slope, slopeCall at actual
  extract_checked (multiply 160#usize (entry inputs.values 2) (entry inputs.values 6)) as third0, third0Call at actual
  extract_checked (kernel.power (entry inputs.values 7) 7#usize) as s7, s7Call at actual
  extract_checked (multiply 160#usize third0 s7) as third1, third1Call at actual
  extract_checked (mul_word third1 2#u64) as third, thirdCall at actual
  extract_checked (multiply 160#usize (entry inputs.values 1) h2) as rate0, rate0Call at actual
  extract_checked (kernel.power (entry inputs.values 7) 6#usize) as s6, s6Call at actual
  extract_checked (multiply 160#usize rate0 s6) as rate, rateCall at actual
  extract_checked (kernel.power (entry inputs.values 7) 4#usize) as s4, s4Call at actual
  extract_checked (multiply 160#usize base s4) as denominator, denominatorCall at actual
  cases actual
  have h2Eq := multiply_successful 160#usize _ _ _ h2Call
  have h3Eq := multiply_successful 160#usize _ _ _ h3Call
  have k0sqEq := multiply_successful 160#usize _ _ _ k0sqCall
  have k2Eq := mul_word_successful _ _ _ k2Call
  have base0Eq := multiply_successful 160#usize _ _ _ base0Call
  have base1Eq := multiply_successful 160#usize _ _ _ base1Call
  have baseEq := mul_word_successful _ _ _ baseCall
  have s3Eq := (Powers.power_successful _ _ _ s3Call).1
  have normalEq := multiply_successful 160#usize _ _ _ normalCall
  have mass0Eq := multiply_successful 160#usize _ _ _ mass0Call
  have massEq := multiply_successful 160#usize _ _ _ massCall
  have capillaryEq := multiply_successful 160#usize _ _ _ capillaryCall
  have restoring0Eq := add_successful _ _ _ restoring0Call
  have restoringEq := multiply_successful 160#usize _ _ _ restoringCall
  have slope0Eq := multiply_successful 160#usize _ _ _ slope0Call
  have slope1Eq := multiply_successful 160#usize _ _ _ slope1Call
  have slope2Eq := multiply_successful 160#usize _ _ _ slope2Call
  have slope3Eq := multiply_successful 160#usize _ _ _ slope3Call
  have slopeEq := mul_word_successful _ _ _ slopeCall
  have third0Eq := multiply_successful 160#usize _ _ _ third0Call
  have s7Eq := (Powers.power_successful _ _ _ s7Call).1
  have third1Eq := multiply_successful 160#usize _ _ _ third1Call
  have thirdEq := mul_word_successful _ _ _ thirdCall
  have rate0Eq := multiply_successful 160#usize _ _ _ rate0Call
  have s6Eq := (Powers.power_successful _ _ _ s6Call).1
  have rateEq := multiply_successful 160#usize _ _ _ rateCall
  have s4Eq := (Powers.power_successful _ _ _ s4Call).1
  have denominatorEq := multiply_successful 160#usize _ _ _ denominatorCall
  constructor
  · exact accepted
  all_goals
    simp only [inputValue, entry, h2Eq, h3Eq, k0sqEq, k2Eq, base0Eq, base1Eq, baseEq,
      s3Eq, normalEq, mass0Eq, massEq, capillaryEq, restoring0Eq, restoringEq,
      slope0Eq, slope1Eq, slope2Eq, slope3Eq, slopeEq, third0Eq, s7Eq,
      third1Eq, thirdEq, rate0Eq, s6Eq, rateEq, s4Eq, denominatorEq,
      show (2#u64 : U64).val = 2 from rfl,
      show (6#u64 : U64).val = 6 from rfl,
      show (3#usize : Usize).val = 3 from rfl, show (4#usize : Usize).val = 4 from rfl,
      show (6#usize : Usize).val = 6 from rfl, show (7#usize : Usize).val = 7 from rfl]
    ring_nf
    all_goals ac_rfl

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
    apply factors_admitted_successful inputs _ output (by decide)
    simpa [kernel.factors] using actual

structure ComponentsMeaning (inputs : kernel.Inputs) (m : U64) (jets : kernel.Jets)
    (output : Components) : Prop where
  factors : ∃ factors : kernel.Factors, FactorsMeaning inputs m factors ∧
    (intDenote output.applied_normal : ℝ) = (intDenote jets.normal : ℝ) * natDenote factors.normal ∧
    (intDenote output.restoring_normal : ℝ) = (intDenote jets.height : ℝ) * natDenote factors.restoring ∧
    (intDenote output.reference_stress : ℝ) =
      (intDenote jets.slope : ℝ) * natDenote factors.slope -
        (intDenote jets.third : ℝ) * natDenote factors.third +
        (intDenote jets.rate_slope : ℝ) * natDenote factors.rate ∧
    natDenote output.denominator = natDenote factors.denominator
  center : intDenote output.balance_center = intDenote output.applied_normal - intDenote output.restoring_normal
  defect : intDenote output.normal_defect = intDenote output.balance_center - intDenote output.reference_stress
  positive : 0 < natDenote output.denominator

theorem successful (inputs : kernel.Inputs) (m : U64) (jets : kernel.Jets)
    (output : Components) (actual : kernel.assemble inputs m jets = ok (.Ok output)) :
    ComponentsMeaning inputs m jets output := by
  unfold kernel.assemble at actual
  extract_checked (kernel.factors inputs m) as factors, factorsCall at actual
  extract_checked (Integer.scale 160#usize jets.normal factors.normal) as applied, appliedCall at actual
  extract_checked (Integer.scale 160#usize jets.height factors.restoring) as restoring, restoringCall at actual
  extract_checked (Integer.scale 160#usize jets.slope factors.slope) as slope, slopeCall at actual
  extract_checked (Integer.scale 160#usize jets.third factors.third) as third, thirdCall at actual
  extract_checked (Integer.scale 160#usize jets.rate_slope factors.rate) as rate, rateCall at actual
  extract_checked (Integer.subtract slope third) as stress0, stress0Call at actual
  extract_checked (Integer.add stress0 rate) as stress, stressCall at actual
  extract_checked (Integer.subtract applied restoring) as center, centerCall at actual
  extract_checked (Integer.subtract center stress) as defect, defectCall at actual
  obtain ⟨nonzero, nonzeroCall, actual⟩ := bind_success (reference.NonZeroRegister.new factors.denominator) _ _ actual
  obtain ⟨reply, optionCall, actual⟩ := bind_success _ _ _ actual
  cases reply with
  | Err error => simp_all [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  | Ok denominator =>
    have exactOption := ok_or_success nonzero () denominator optionCall
    simp only [bind_tc_ok] at actual
    cases actual
    rw [exactOption] at nonzeroCall
    have denominatorMeaning := nonzero_successful factors.denominator denominator nonzeroCall
    have appliedEq := scale_successful 160#usize _ _ _ appliedCall
    have restoringEq := scale_successful 160#usize _ _ _ restoringCall
    have slopeEq := scale_successful 160#usize _ _ _ slopeCall
    have thirdEq := scale_successful 160#usize _ _ _ thirdCall
    have rateEq := scale_successful 160#usize _ _ _ rateCall
    have stress0Eq := signed_subtract_successful _ _ _ stress0Call
    have stressEq := signed_add_successful _ _ _ stressCall
    refine ⟨⟨factors, factors_successful inputs m factors factorsCall, ?_, ?_, ?_, ?_⟩,
      signed_subtract_successful _ _ _ centerCall,
      signed_subtract_successful _ _ _ defectCall, denominatorMeaning.2⟩
    · exact_mod_cast appliedEq
    · exact_mod_cast restoringEq
    · rw [stressEq, stress0Eq, slopeEq, thirdEq, rateEq]
      push_cast
      rfl
    · rw [denominatorMeaning.1]

end
end Navier.FreeSurfaceResponseSurfaceNormalSource.Assembly
