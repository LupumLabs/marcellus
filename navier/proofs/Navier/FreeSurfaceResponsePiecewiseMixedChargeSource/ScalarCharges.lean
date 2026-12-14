import Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.ScalarCalls
import Navier.FreeSurfaceResponsePiecewiseChargeSource.ArithmeticFacts
import Navier.FreeSurfaceResponsePiecewiseChargeSource.ReconstructionOperations
import Navier.FreeSurfaceResponsePiecewiseChargeSource.FluxCalls
import Navier.FreeSurfaceResponsePiecewiseChargeSource.FluxInterface
import Navier.FreeSurface.PiecewiseMixedCharge.ChartAlgebra

/-! Meanings of actual mixed scalar returns and their normal accumulator
segment. All arithmetic and moment facts come from emitted call equations.
Block/ModeMeaning are existing local graph invariants, to be constructed by
the complete producer from the original words and actual common calls. -/

open Aeneas Aeneas.Std Result
open NavierFreeSurfaceResponsePiecewiseMixedChargeSource

namespace Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.ScalarCharges

open Navier.FreeSurfaceResponsePiecewiseChargeSource
open WordMeaning ReconstructionInterface FluxInterface
open Navier.FreeSurfaceResponseDetailSource.ArrayFacts
open Navier.FreeSurface
open Navier.FreeSurface.PiecewiseCharge
open free_surface.response.piecewise_flow.charge

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

noncomputable section

private theorem divide_three_successful {N : Usize} (ctx : Context)
    (input output : Integer N) (next : Context)
    (actual : arithmetic.Context.divide_word ctx input 3#u64=ok (.Ok output,next)) :
    intDenote output*3=intDenote input := by
  rw [CommonCalls.arithmetic_divide_word_call] at actual
  have value := (ReconstructionOperations.verified.divide_word ctx input 3#u64 output next actual).2
  change intDenote output*(3 : ℤ)=intDenote input at value
  exact value

private theorem minus_four_successful {N : Usize} (ctx : Context)
    (input output : Integer N) (next : Context)
    (actual : arithmetic.Context.signed_scale ctx input (-4)#i64=ok (.Ok output,next)) :
    intDenote output=intDenote input*(-4) := by
  rw [CommonCalls.arithmetic_signed_scale_call] at actual
  have value := ArithmeticFacts.verified.signed_scale ctx input (-4)#i64 output next actual
  change intDenote output=intDenote input*(-4 : ℤ) at value
  exact value

private theorem mul_nat_successful {L R : Usize} (O : Usize) (ctx : Context)
    (left : Register L) (right : Register R) (output : Register O) (next : Context)
    (actual : arithmetic.Context.mul_nat O ctx left right=ok (.Ok output,next)) :
    natDenote output=natDenote left*natDenote right := by
  rw [CommonCalls.arithmetic_mul_nat_call] at actual
  exact ArithmeticFacts.verified.mul_nat O ctx left right output next actual

private theorem word_nat_successful {N : Usize} (ctx : Context) (input : Register N)
    (word : U64) (output : Register N) (next : Context)
    (actual : arithmetic.Context.word_nat ctx input word=ok (.Ok output,next)) :
    natDenote output=natDenote input*word.val := by
  rw [CommonCalls.arithmetic_word_nat_call] at actual
  exact ArithmeticFacts.verified.word_nat ctx input word output next actual

private theorem add_positive_successful (ctx : Context)
    (initial value output : Register 160#usize) (next : Context)
    (actual : kernel.add_positive ctx initial value=ok (.Ok (),next,output)) :
    natDenote output=natDenote initial+natDenote value := by
  rw [CommonCalls.add_positive_call] at actual
  exact FluxCalls.add_positive_successful ctx initial value output next actual

/-- Exact divisibility is a consequence of the actual checked return. -/
theorem split_polynomial_exact_third (ctx : Context) (block : kernel.BlockValues)
    (output : TimeValues) (next : Context)
    (actual : kernel.mixed.split_polynomial ctx block=ok (.Ok output,next)) :
    intDenote (entry output (0 : Fin 3))*3=intDenote (entry block.eta (2 : Fin 3)) := by
  obtain ⟨calls⟩ := ScalarCalls.split_polynomial_calls ctx block output next actual
  rw [calls.outcome]
  exact divide_three_successful ctx _ calls.third calls.afterDivide calls.divide

theorem split_polynomial_divisible (ctx : Context) (block : kernel.BlockValues)
    (output : TimeValues) (next : Context)
    (actual : kernel.mixed.split_polynomial ctx block=ok (.Ok output,next)) :
    (3 : ℤ) ∣ intDenote (entry block.eta (2 : Fin 3)) := by
  have third := split_polynomial_exact_third ctx block output next actual
  refine ⟨intDenote (entry output (0 : Fin 3)),?_⟩
  rw [← third]
  ring

theorem split_polynomial_successful (ctx : Context) (block : kernel.BlockValues)
    (output : TimeValues) (next : Context)
    (actual : kernel.mixed.split_polynomial ctx block=ok (.Ok output,next)) :
    timeRational output=PiecewiseMixedCharge.ChartAlgebra.splitL (timeRational block.eta 2) := by
  obtain ⟨calls⟩ := ScalarCalls.split_polynomial_calls ctx block output next actual
  have third := divide_three_successful ctx _ calls.third calls.afterDivide calls.divide
  have thirdQ : (intDenote calls.third : ℚ)*3=timeRational block.eta 2 := by
    change (intDenote calls.third : ℚ)*(3 : ℚ)=(intDenote (entry block.eta (2 : Fin 3)) : ℚ)
    exact_mod_cast third
  have thirdValue : (intDenote calls.third : ℚ)=timeRational block.eta 2/3 :=
    (eq_div_iff (by norm_num : (3 : ℚ)≠0)).2 thirdQ
  have linear := minus_four_successful calls.afterDivide calls.third calls.linear next calls.scale
  have linearQ : (intDenote calls.linear : ℚ)=(intDenote calls.third : ℚ)*(-4) := by
    exact_mod_cast linear
  funext time
  rw [calls.outcome]
  fin_cases time
  · change (intDenote calls.third : ℚ)=timeRational block.eta 2/3
    exact thirdValue
  · change (intDenote calls.linear : ℚ)=(-4)*(timeRational block.eta 2/3)
    rw [linearQ,thirdValue]
    ring
  · rfl

/-- The native curvature comes from the actual eta row in the existing block
meaning; it is not an independently supplied split coefficient. -/
theorem split_polynomial_block_successful (c : ChartAlgebra.Chart) (mode : Fin 3)
    (b : BlockData) (fractional : U32) (block : kernel.BlockValues)
    (rawS rawT : Fin 2 → ℚ) (meaning : BlockMeaning c mode b fractional block rawS rawT)
    (ctx : Context) (output : TimeValues) (next : Context)
    (actual : kernel.mixed.split_polynomial ctx block=ok (.Ok output,next)) :
    timeRational output=PiecewiseMixedCharge.ChartAlgebra.splitL
      (shapeDenominator fractional*PiecewiseMixedCharge.betaEta b) := by
  have height := meaning.eta (2 : Fin 3)
  change timeRational block.eta 2=shapeDenominator fractional*PiecewiseMixedCharge.betaEta b at height
  rw [split_polynomial_successful ctx block output next actual,height]

theorem split_polynomial_lambda_successful (c : ChartAlgebra.Chart) (mode : Fin 3)
    (b : BlockData) (fractional : U32) (block : kernel.BlockValues)
    (rawS rawT : Fin 2 → ℚ) (meaning : BlockMeaning c mode b fractional block rawS rawT)
    (ctx : Context) (output : TimeValues) (next : Context)
    (actual : kernel.mixed.split_polynomial ctx block=ok (.Ok output,next)) :
    PiecewiseMixedCharge.lambdaPowers b=fun time =>
      -b.physical.R*(timeRational output time/shapeDenominator fractional) := by
  rw [split_polynomial_block_successful c mode b fractional block rawS rawT meaning ctx output next actual]
  exact PiecewiseMixedCharge.ChartAlgebra.lambda_from_split b (shapeDenominator fractional)
    (shapeDenominator fractional*PiecewiseMixedCharge.betaEta b)
    (ne_of_gt (shapeDenominator_positive fractional)) rfl

theorem normal_weight_successful (ctx : Context) (chart : kernel.Chart) (n : U64)
    (restoring output : Register 160#usize) (next : Context)
    (actual : kernel.mixed.normal_weight ctx chart n restoring=ok (.Ok output,next)) :
    natDenote output=n.val*(natDenote (entry chart.«parameters» (5 : Fin 7)).magnitude)^2*
      natDenote (entry chart.«parameters» (0 : Fin 7)).magnitude*(natDenote restoring)^2 := by
  obtain ⟨calls⟩ := ScalarCalls.normal_weight_calls ctx chart n restoring output next actual
  have squareK := mul_nat_successful 160#usize ctx _ _ calls.squareK calls.c1 calls.squareK_call
  have timesH := mul_nat_successful 160#usize calls.c1 _ _ calls.timesH calls.c2 calls.timesH_call
  have timesWave := word_nat_successful calls.c2 calls.timesH n calls.timesWave calls.c3 calls.timesWave_call
  have squareR := mul_nat_successful 160#usize calls.c3 restoring restoring calls.squareR calls.c4 calls.squareR_call
  have result := mul_nat_successful 160#usize calls.c4 calls.timesWave calls.squareR output next calls.final_call
  rw [result,timesWave,timesH,squareK,squareR]
  ring

theorem normal_weight_rational_successful (ctx : Context) (chart : kernel.Chart) (n : U64)
    (restoring output : Register 160#usize) (next : Context)
    (actual : kernel.mixed.normal_weight ctx chart n restoring=ok (.Ok output,next)) :
    (natDenote output : ℚ)=(n.val : ℚ)*
      (natDenote (entry chart.«parameters» (5 : Fin 7)).magnitude : ℚ)^2*
      (natDenote (entry chart.«parameters» (0 : Fin 7)).magnitude : ℚ)*
      (natDenote restoring : ℚ)^2 := by
  exact_mod_cast normal_weight_successful ctx chart n restoring output next actual

theorem normal_weight_mode_successful (ctx : Context) (chart : kernel.Chart)
    (c : ChartAlgebra.Chart) (mode : Fin 3) (n : U64) (data : kernel.ModeData)
    (parameters : ∀ i : Fin 7,(natDenote (entry chart.«parameters» i).magnitude : ℚ)=c.a i)
    (wave : n.val=ChartAlgebra.n mode) (meaning : ModeMeaning c mode data)
    (output : Register 160#usize) (next : Context)
    (actual : kernel.mixed.normal_weight ctx chart n data.restoring=ok (.Ok output,next)) :
    (natDenote output : ℚ)=PiecewiseMixedCharge.ChartAlgebra.normalWeight c mode := by
  have result := normal_weight_rational_successful ctx chart n data.restoring output next actual
  rw [parameters 5,parameters 0,wave,meaning.restoring] at result
  exact result

/-- Actual adjacent moment, multiplication and mutation calls imply the
normal increment, with no caller-supplied moment or nonnegativity premise. -/
theorem normal_accumulation_successful (ctx : Context) (split : TimeValues)
    (weight initial output : Register 160#usize) (next : Context)
    (calls : ScalarCalls.NormalAccumulationCalls ctx split weight initial output next) :
    (natDenote output : ℚ)=(natDenote initial : ℚ)+
      (natDenote weight : ℚ)*ChartMoments.timeSquare (timeRational split) := by
  have moment := CommonCalls.time_square_successful ctx split calls.moment calls.afterMoment calls.moment_call
  have multiplied := mul_nat_successful 160#usize calls.afterMoment calls.moment weight calls.weighted
    calls.afterMultiply calls.multiply_call
  have added := add_positive_successful calls.afterMultiply initial calls.weighted output next calls.positive_call
  have multiplyQ : (natDenote calls.weighted : ℚ)=
      (natDenote calls.moment : ℚ)*(natDenote weight : ℚ) := by exact_mod_cast multiplied
  have addQ : (natDenote output : ℚ)=(natDenote initial : ℚ)+(natDenote calls.weighted : ℚ) := by
    exact_mod_cast added
  rw [addQ,multiplyQ,moment]
  ring

/-- Complete scalar composition on the actual shared split/weight values.
The producer supplies these return equations from its emitted phase path. -/
theorem normal_charge_successful (chart : kernel.Chart) (c : ChartAlgebra.Chart)
    (mode : Fin 3) (n : U64) (data : kernel.ModeData)
    (parameters : ∀ i : Fin 7,(natDenote (entry chart.«parameters» i).magnitude : ℚ)=c.a i)
    (wave : n.val=ChartAlgebra.n mode) (modeMeaning : ModeMeaning c mode data)
    (b : BlockData) (fractional : U32) (block : kernel.BlockValues)
    (rawS rawT : Fin 2 → ℚ) (blockMeaning : BlockMeaning c mode b fractional block rawS rawT)
    (splitCtx splitNext : Context) (split : TimeValues)
    (splitCall : kernel.mixed.split_polynomial splitCtx block=ok (.Ok split,splitNext))
    (weightCtx weightNext : Context) (weight : Register 160#usize)
    (weightCall : kernel.mixed.normal_weight weightCtx chart n data.restoring=ok (.Ok weight,weightNext))
    (ctx : Context) (initial output : Register 160#usize) (next : Context)
    (calls : ScalarCalls.NormalAccumulationCalls ctx split weight initial output next) :
    (natDenote output : ℚ)=(natDenote initial : ℚ)+
      PiecewiseMixedCharge.ChartAlgebra.normalWeight c mode*
        ChartMoments.timeSquare (PiecewiseMixedCharge.ChartAlgebra.splitL
          (shapeDenominator fractional*PiecewiseMixedCharge.betaEta b)) := by
  rw [normal_accumulation_successful ctx split weight initial output next calls,
    normal_weight_mode_successful weightCtx chart c mode n data parameters wave modeMeaning weight weightNext weightCall,
    split_polynomial_block_successful c mode b fractional block rawS rawT blockMeaning splitCtx split splitNext splitCall]

end
end Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.ScalarCharges

/-- info: 'Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.ScalarCharges.split_polynomial_exact_third' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.ScalarCharges.split_polynomial_exact_third

/-- info: 'Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.ScalarCharges.split_polynomial_divisible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.ScalarCharges.split_polynomial_divisible

/-- info: 'Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.ScalarCharges.split_polynomial_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.ScalarCharges.split_polynomial_successful

/-- info: 'Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.ScalarCharges.split_polynomial_block_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.ScalarCharges.split_polynomial_block_successful

/-- info: 'Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.ScalarCharges.split_polynomial_lambda_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.ScalarCharges.split_polynomial_lambda_successful

/-- info: 'Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.ScalarCharges.normal_weight_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.ScalarCharges.normal_weight_successful

/-- info: 'Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.ScalarCharges.normal_weight_rational_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.ScalarCharges.normal_weight_rational_successful

/-- info: 'Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.ScalarCharges.normal_weight_mode_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.ScalarCharges.normal_weight_mode_successful

/-- info: 'Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.ScalarCharges.normal_accumulation_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.ScalarCharges.normal_accumulation_successful

/-- info: 'Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.ScalarCharges.normal_charge_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.ScalarCharges.normal_charge_successful
