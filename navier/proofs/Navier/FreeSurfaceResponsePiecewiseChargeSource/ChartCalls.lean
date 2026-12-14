import Navier.FreeSurfaceResponsePiecewiseChargeSource.ReconstructionOperations
import Navier.FreeSurfaceResponseSurfaceNormalSource.LoopFacts
import Navier.FreeSurface.PiecewiseCharge.ChartAlgebra

/-! Successful actual integer-chart calls. Resource and capacity refusals are
preserved; a successful arithmetic path has its full integer meaning.
-/

open Aeneas Aeneas.Std Result WP
open NavierFreeSurfaceResponsePiecewiseChargeSource

namespace Navier.FreeSurfaceResponsePiecewiseChargeSource.ChartCalls

open WordMeaning
open Navier.FreeSurfaceResponseSurfaceNormalSource
open Navier.FreeSurfaceResponseSurfaceNormalSource.ResultFacts
open Navier.FreeSurfaceResponseDetailSource.ArrayFacts
open free_surface.response.piecewise_flow.charge

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

private abbrev PowerState := Context × Register 160#usize × U8
private abbrev PowerReturn := core.result.Result Unit Refusal × Context × Register 160#usize

private def powerStep (input : Register 160#usize) (parameter1 : Integer 16#usize)
    (power index : U8) : ControlFlow PowerState PowerReturn → Prop
  | .cont (_,output,next) => index.val < power.val ∧ next.val = index.val+1 ∧
      natDenote output = natDenote input * natDenote parameter1.magnitude
  | .done (returned,_,output) => returned = .Ok () →
      power.val ≤ index.val ∧ natDenote output = natDenote input

private theorem power_body_successful (ctx : Context) (input : Register 160#usize)
    (parameter1 : Integer 16#usize) (power index : U8)
    (flow : ControlFlow PowerState PowerReturn)
    (actual : kernel.monomial_power_loop.body parameter1 power ctx input index = ok flow) :
    powerStep input parameter1 power index flow := by
  unfold kernel.monomial_power_loop.body at actual
  by_cases inside : index < power
  · simp only [if_pos inside] at actual
    obtain ⟨⟨product,after⟩,multiplied,tail⟩ := bind_success _ _ _ actual
    simp only [uncurry_apply_pair] at tail
    cases product with
    | Err error =>
      have same : flow = .done (.Err error,after,input) := by
        simpa [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] using tail.symm
      simp [same,powerStep]
    | Ok product =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok] at tail
      obtain ⟨next,advanced,tail⟩ := bind_success _ _ _ tail
      have addition := UScalar.add_equiv index 1#u8
      rw [advanced] at addition
      have successor : next.val = index.val+1 := by simpa using addition.2.1
      have same : flow = .cont (after,product,next) := (Result.ok.inj tail).symm
      rw [same]
      exact ⟨by scalar_tac,successor,
        ArithmeticFacts.verified.mul_nat 160#usize ctx input parameter1.magnitude product after multiplied⟩
  · have same : flow = .done (.Ok (),ctx,input) := by
      simpa only [if_neg inside,Result.ok.injEq] using actual.symm
    rw [same]
    exact fun _ => ⟨by scalar_tac,rfl⟩

theorem monomial_power_successful (ctx : Context) (input : Register 160#usize)
    (parameter1 : Integer 16#usize) (power : U8) (output : Register 160#usize)
    (next : Context)
    (actual : kernel.monomial_power ctx input parameter1 power = ok (.Ok (),next,output)) :
    natDenote output = natDenote input * natDenote parameter1.magnitude ^ power.val := by
  let base := natDenote parameter1.magnitude
  let goal := natDenote input * base^power.val
  let inv := fun state : PowerState => state.2.2.val ≤ power.val ∧
    natDenote state.2.1 * base^(power.val-state.2.2.val) = goal
  let post := fun returned : PowerReturn => ∀ after value,
    returned = (.Ok (),after,value) → natDenote value = goal
  unfold kernel.monomial_power kernel.monomial_power_loop at actual
  have checked : post (.Ok (),next,output) := LoopFacts.successful
    (fun (context,value,index) => kernel.monomial_power_loop.body parameter1 power context value index)
    inv (fun state => power.val-state.2.2.val) post
    (by
      rintro ⟨context,value,index⟩ ⟨after,product,nextIndex⟩ ⟨bound,identity⟩ called
      obtain ⟨inside,advanced,multiplied⟩ :=
        power_body_successful context value parameter1 power index (.cont (after,product,nextIndex)) called
      change nextIndex.val = index.val+1 at advanced
      change natDenote product = natDenote value*base at multiplied
      change natDenote value*base^(power.val-index.val) = goal at identity
      refine ⟨⟨?_,?_⟩,?_⟩
      · change nextIndex.val ≤ power.val
        omega
      · change natDenote product*base^(power.val-nextIndex.val) = goal
        have exponent : power.val-index.val = (power.val-nextIndex.val)+1 := by omega
        calc
          _ = natDenote value*base^(power.val-index.val) := by
            rw [multiplied,exponent,pow_succ]
            ac_rfl
          _ = goal := identity
      · change power.val-nextIndex.val < power.val-index.val
        omega)
    (by
      rintro ⟨context,value,index⟩ returned ⟨bound,identity⟩ called after result same
      subst returned
      obtain ⟨finished,unchanged⟩ :=
        power_body_successful context value parameter1 power index (.done (.Ok (),after,result)) called rfl
      change natDenote result = natDenote value at unchanged
      change natDenote value*base^(power.val-index.val) = goal at identity
      rw [Nat.sub_eq_zero_of_le finished,pow_zero,mul_one] at identity
      exact unchanged.trans identity)
    (ctx,input,0#u8)
    (by
      refine ⟨?_,?_⟩
      · change 0 ≤ power.val
        exact Nat.zero_le _
      · change natDenote input*base^(power.val-0) = goal
        simp only [Nat.sub_zero]
        rfl)
    (.Ok (),next,output) actual
  exact checked next output rfl

def parameterFactor (parameters1 : Array (Integer 16#usize) 7#usize)
    (powers : Array U8 7#usize) (index : Nat) : Nat :=
  if inside : index < 7 then
    natDenote (entry parameters1 ⟨index,inside⟩).magnitude ^
      (entry powers ⟨index,inside⟩).val
  else 1

private abbrev FactorState := Context × Register 160#usize × Usize
private abbrev FactorReturn := core.result.Result Unit Refusal × Context × Register 160#usize

private def factorStep (parameters1 : Array (Integer 16#usize) 7#usize)
    (powers : Array U8 7#usize) (input : Register 160#usize) (index : Usize) :
    ControlFlow FactorState FactorReturn → Prop
  | .cont (_,output,next) => index.val < 7 ∧ next.val = index.val+1 ∧
      natDenote output = natDenote input * parameterFactor parameters1 powers index.val
  | .done (returned,_,output) => returned = .Ok () →
      7 ≤ index.val ∧ natDenote output = natDenote input

private theorem factors_body_successful (ctx : Context) (input : Register 160#usize)
    (parameters1 : Array (Integer 16#usize) 7#usize) (powers : Array U8 7#usize)
    (index : Usize) (flow : ControlFlow FactorState FactorReturn)
    (actual : kernel.monomial_factors_loop.body parameters1 powers ctx input index = ok flow) :
    factorStep parameters1 powers input index flow := by
  unfold kernel.monomial_factors_loop.body at actual
  by_cases inside : index < 7#usize
  · simp only [if_pos inside] at actual
    have within : index.val < 7 := by scalar_tac
    rw [entry_call parameters1 index within,bind_tc_ok,
      entry_call powers index within,bind_tc_ok] at actual
    obtain ⟨⟨powered,after,value⟩,poweredCall,tail⟩ := bind_success _ _ _ actual
    simp only [uncurry_apply_pair] at tail
    cases powered with
    | Err error =>
      have same : flow = .done (.Err error,after,value) := by
        simpa [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] using tail.symm
      simp [same,factorStep]
    | Ok token =>
      cases token
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok] at tail
      have advanced := add_one index (by omega : index.val < 8)
      rw [advanced,bind_tc_ok] at tail
      have same : flow = .cont (after,value,small (index.val+1) (by omega)) :=
        (Result.ok.inj tail).symm
      have multiplied := monomial_power_successful ctx input
        (entry parameters1 ⟨index.val,within⟩) (entry powers ⟨index.val,within⟩)
        value after poweredCall
      rw [same]
      refine ⟨within,rfl,?_⟩
      simpa only [parameterFactor,dif_pos within] using multiplied
  · have same : flow = .done (.Ok (),ctx,input) := by
      simpa only [if_neg inside,Result.ok.injEq] using actual.symm
    rw [same]
    exact fun _ => ⟨by scalar_tac,rfl⟩

theorem monomial_factors_successful (ctx : Context) (input : Register 160#usize)
    (parameters1 : Array (Integer 16#usize) 7#usize) (powers : Array U8 7#usize)
    (output : Register 160#usize) (next : Context)
    (actual : kernel.monomial_factors ctx input parameters1 powers = ok (.Ok (),next,output)) :
    natDenote output = natDenote input *
      ∏ index ∈ Finset.range 7, parameterFactor parameters1 powers index := by
  let term := parameterFactor parameters1 powers
  let inv := fun state : FactorState => state.2.2.val ≤ 7 ∧
    natDenote state.2.1 = natDenote input * ∏ index ∈ Finset.range state.2.2.val,term index
  let goal := natDenote input * ∏ index ∈ Finset.range 7,term index
  let post := fun returned : FactorReturn => ∀ after value,
    returned = (.Ok (),after,value) → natDenote value = goal
  unfold kernel.monomial_factors kernel.monomial_factors_loop at actual
  have checked : post (.Ok (),next,output) := LoopFacts.successful
    (fun (context,value,index) => kernel.monomial_factors_loop.body parameters1 powers context value index)
    inv (fun state => 7-state.2.2.val) post
    (by
      rintro ⟨context,value,index⟩ ⟨after,product,nextIndex⟩ ⟨bound,identity⟩ called
      obtain ⟨inside,advanced,multiplied⟩ :=
        factors_body_successful context value parameters1 powers index (.cont (after,product,nextIndex)) called
      change nextIndex.val = index.val+1 at advanced
      change natDenote product = natDenote value*term index.val at multiplied
      change natDenote value = natDenote input*∏ query ∈ Finset.range index.val,term query at identity
      refine ⟨⟨?_,?_⟩,?_⟩
      · change nextIndex.val ≤ 7
        omega
      · change natDenote product = natDenote input*∏ query ∈ Finset.range nextIndex.val,term query
        rw [multiplied,identity,advanced,Finset.prod_range_succ,mul_assoc]
      · change 7-nextIndex.val < 7-index.val
        omega)
    (by
      rintro ⟨context,value,index⟩ returned ⟨bound,identity⟩ called after result same
      subst returned
      obtain ⟨finished,unchanged⟩ :=
        factors_body_successful context value parameters1 powers index (.done (.Ok (),after,result)) called rfl
      change index.val ≤ 7 at bound
      change natDenote result = natDenote value at unchanged
      change natDenote value = natDenote input*∏ query ∈ Finset.range index.val,term query at identity
      have last : index.val = 7 := by omega
      rw [last] at identity
      exact unchanged.trans identity)
    (ctx,input,0#usize)
    (by
      refine ⟨?_,?_⟩
      · change 0 ≤ 7
        decide
      · change natDenote input = natDenote input*∏ query ∈ Finset.range 0,term query
        simp)
    (.Ok (),next,output) actual
  exact checked next output rfl

theorem parameter_product (parameters1 : Array (Integer 16#usize) 7#usize)
    (powers : Array U8 7#usize) :
    (∏ index ∈ Finset.range 7, parameterFactor parameters1 powers index) =
      ∏ index : Fin 7, natDenote (entry parameters1 index).magnitude ^ (entry powers index).val := by
  rw [← Fin.prod_univ_eq_prod_range (parameterFactor parameters1 powers) 7]
  apply Finset.prod_congr rfl
  intro index _
  simp only [parameterFactor,dif_pos index.isLt]
  cases index
  rfl

theorem monomial_successful (ctx : Context)
    (parameters1 : Array (Integer 16#usize) 7#usize) (fractional : U32)
    (powers : Array U8 7#usize) (pPower : U32) (multiplier : U64)
    (output : Register 160#usize) (next : Context)
    (actual : kernel.monomial ctx parameters1 fractional powers pPower multiplier = ok (.Ok output,next)) :
    natDenote output = multiplier.val *
      (∏ index : Fin 7, natDenote (entry parameters1 index).magnitude ^ (entry powers index).val) *
      2^(fractional.val*pPower.val) := by
  unfold kernel.monomial at actual
  obtain ⟨⟨initial,after⟩,initialized,tail⟩ := bind_success _ _ _ actual
  simp only [uncurry_apply_pair] at tail
  cases initial with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at tail
  | Ok initial =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok] at tail
    obtain ⟨⟨factors,afterFactors,product⟩,factored,tail⟩ := bind_success _ _ _ tail
    simp only [uncurry_apply_pair] at tail
    cases factors with
    | Err error =>
      simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at tail
    | Ok token =>
      cases token
      simp only [bind_tc_ok,lift] at tail
      obtain ⟨shift,shiftCall,tail⟩ := bind_success _ _ _ tail
      have multiplication := UScalar.mul_equiv (UScalar.cast .Usize fractional) (UScalar.cast .Usize pPower)
      change UScalar.mul (UScalar.cast .Usize fractional) (UScalar.cast .Usize pPower) = ok shift at shiftCall
      rw [shiftCall] at multiplication
      have fractionalCast : (UScalar.cast .Usize fractional).val = fractional.val := by
        apply UScalar.cast_val_mod_pow_of_inBounds_eq
        scalar_tac
      have powerCast : (UScalar.cast .Usize pPower).val = pPower.val := by
        apply UScalar.cast_val_mod_pow_of_inBounds_eq
        scalar_tac
      have shiftValue : shift.val = fractional.val*pPower.val := by
        rw [multiplication.2.1,fractionalCast,powerCast]
      have meaning := ReconstructionOperations.verified.shift afterFactors product shift output next tail
      rw [meaning,shiftValue,monomial_factors_successful after initial parameters1 powers product afterFactors factored,
        ArithmeticFacts.verified.natural 160#usize ctx multiplier initial after initialized,
        parameter_product]

def chartOfWords (fractional : U32) (parameters1 : Array (Integer 16#usize) 7#usize) :
    Navier.FreeSurface.PiecewiseCharge.ChartAlgebra.Chart :=
  Navier.FreeSurface.PiecewiseCharge.ChartAlgebra.ofNumerators fractional.val
    (fun index => (natDenote (entry parameters1 index).magnitude : ℚ))

theorem monomial_rational_successful (ctx : Context)
    (parameters1 : Array (Integer 16#usize) 7#usize) (fractional : U32)
    (powers : Array U8 7#usize) (pPower : U32) (multiplier : U64)
    (output : Register 160#usize) (next : Context)
    (actual : kernel.monomial ctx parameters1 fractional powers pPower multiplier = ok (.Ok output,next)) :
    (natDenote output : ℚ) = Navier.FreeSurface.PiecewiseCharge.ChartAlgebra.monomial
      (chartOfWords fractional parameters1) (fun index => (entry powers index).val) pPower.val multiplier.val := by
  rw [monomial_successful ctx parameters1 fractional powers pPower multiplier output next actual,
    Navier.FreeSurface.PiecewiseCharge.ChartAlgebra.monomial_product]
  simp only [chartOfWords,Navier.FreeSurface.PiecewiseCharge.ChartAlgebra.ofNumerators,
    Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_prod,pow_mul]
  ring

end Navier.FreeSurfaceResponsePiecewiseChargeSource.ChartCalls
