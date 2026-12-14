import Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.ModeEvaluation
import Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.Interface
import Navier.FreeSurfaceResponsePiecewiseChargeSource.ChargeNormalization
import Navier.FreeSurfaceResponsePiecewiseChargeSource.FluxCalls

/-! The actual complete mixed cell return, including every final numerator,
denominator, power-of-two shift and positive-ratio call. The mode proof supplies
its constructed accumulator meanings; no charge identity is a caller premise. -/

open Aeneas Aeneas.Std Result WP
open NavierFreeSurfaceResponsePiecewiseMixedChargeSource

namespace Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.ChargeNormalization

open Navier.FreeSurfaceResponsePiecewiseChargeSource
open WordMeaning ReconstructionInterface
open Navier.FreeSurfaceResponseDetailSource.ArrayFacts
open Navier.FreeSurfaceResponseSurfaceNormalSource.ResultFacts
open Navier.FreeSurface.PiecewiseCharge
open free_surface.response.piecewise_flow.charge

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

noncomputable section

theorem positive_ratio_successful (ctx : Context) (numerator denominator : Register 160#usize)
    (output : ExactChargeRatio) (next : Context)
    (actual : arithmetic.Context.positive_ratio ctx numerator denominator=ok (.Ok output,next)) :
    output.numerator=numerator ∧ output.denominator=denominator ∧ 0<natDenote output.denominator := by
  rw [CommonCalls.arithmetic_positive_ratio_call] at actual
  exact Navier.FreeSurfaceResponsePiecewiseChargeSource.ChargeCalls.positive_ratio_successful
    ctx numerator denominator output next actual

theorem mul_nat_rational {L R : Usize} (ctx : Context) (a : Register L) (b : Register R)
    (output : Register 160#usize) (next : Context)
    (actual : arithmetic.Context.mul_nat 160#usize ctx a b=ok (.Ok output,next)) :
    (natDenote output : ℚ)=(natDenote a : ℚ)*(natDenote b : ℚ) := by
  rw [CommonCalls.arithmetic_mul_nat_call] at actual
  exact Navier.FreeSurfaceResponsePiecewiseChargeSource.ChargeNormalization.mul_nat_rational
    ctx a b output next actual

theorem word_nat_rational (ctx : Context) (input : Register 160#usize) (word : U64)
    (output : Register 160#usize) (next : Context)
    (actual : arithmetic.Context.word_nat ctx input word=ok (.Ok output,next)) :
    (natDenote output : ℚ)=(natDenote input : ℚ)*(word.val : ℚ) := by
  rw [CommonCalls.arithmetic_word_nat_call] at actual
  exact_mod_cast ArithmeticFacts.verified.word_nat ctx input word output next actual

theorem add_positive_rational (ctx : Context) (initial value output : Register 160#usize) (next : Context)
    (actual : kernel.add_positive ctx initial value=ok (.Ok (),next,output)) :
    (natDenote output : ℚ)=(natDenote initial : ℚ)+(natDenote value : ℚ) := by
  rw [CommonCalls.add_positive_call] at actual
  exact_mod_cast Navier.FreeSurfaceResponsePiecewiseChargeSource.FluxCalls.add_positive_successful
    ctx initial value output next actual

structure CellCalls (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (output : Interface.Charge) where
  context : Context
  fractional : U32
  integer : U32
  chart : kernel.Chart
  accumulated : kernel.mixed.MixedAccumulated
  totalI : Register 160#usize
  commonSquare : Register 160#usize
  physicalSquare : Register 160#usize
  iBase : Register 160#usize
  iNorm : Register 160#usize
  iWeight : Register 160#usize
  iDenominator : Register 160#usize
  one : Register 160#usize
  amount5 : Usize
  p5 : Register 160#usize
  rhoP5 : Register 160#usize
  kinematicProduct : Register 160#usize
  durationSquare : Register 160#usize
  normalProduct : Register 160#usize
  totalJ : Register 160#usize
  amount9 : Usize
  p9 : Register 160#usize
  jBase : Register 160#usize
  jRho : Register 160#usize
  jProduct : Register 160#usize
  jDenominator : Register 160#usize
  eBase : Register 160#usize
  eDenominator : Register 160#usize
  strain : ExactChargeRatio
  hilbert : ExactChargeRatio
  energy : ExactChargeRatio
  c1 : Context
  c2 : Context
  c3 : Context
  c4 : Context
  c5 : Context
  c6 : Context
  c7 : Context
  c8 : Context
  c9 : Context
  c10 : Context
  c11 : Context
  c12 : Context
  c13 : Context
  c14 : Context
  c15 : Context
  c16 : Context
  c17 : Context
  c18 : Context
  c19 : Context
  c20 : Context
  c21 : Context
  c22 : Context
  c23 : Context
  c24 : Context
  c25 : Context
  c26 : Context
  c27 : Context
  new_call : arithmetic.Context.new=ok context
  admission : kernel.admission context packet dual=ok (.Ok (fractional,integer),c1)
  chart_call : kernel.chart {c1 with stage := .Factors} packet fractional=ok (.Ok chart,c2)
  modes : kernel.mixed.evaluate_modes c2 packet dual chart=ok (.Ok accumulated,c3)
  total_i : arithmetic.Context.mul_nat 160#usize {c3 with stage := .Combine}
    accumulated.base.momentum (entry chart.«parameters» (6 : Fin 7)).magnitude=ok (.Ok totalI,c4)
  common_square : arithmetic.Context.mul_nat 160#usize c4 chart.common chart.common=ok (.Ok commonSquare,c5)
  physical_square : arithmetic.Context.mul_nat 160#usize c5 chart.physical chart.physical=ok (.Ok physicalSquare,c6)
  i_base : arithmetic.Context.mul_nat 160#usize c6 commonSquare physicalSquare=ok (.Ok iBase,c7)
  i_norm : arithmetic.Context.mul_nat 160#usize c7 iBase chart.norm=ok (.Ok iNorm,c8)
  i_weight : arithmetic.Context.mul_nat 160#usize c8 iNorm chart.weight_denominator=ok (.Ok iWeight,c9)
  i_denominator : arithmetic.Context.mul_nat 160#usize c9 iWeight chart.p=ok (.Ok iDenominator,c10)
  one_call : arithmetic.Context.natural 160#usize c10 1#u64=ok (.Ok one,c11)
  amount5_call : 5#usize*(UScalar.cast .Usize fractional)=ok amount5
  p5_call : arithmetic.Context.shift c11 one amount5=ok (.Ok p5,c12)
  rho_p5 : arithmetic.Context.mul_nat 160#usize c12
    (entry chart.«parameters» (1 : Fin 7)).magnitude p5=ok (.Ok rhoP5,c13)
  kinematic_product : arithmetic.Context.mul_nat 160#usize c13 accumulated.base.kinematic rhoP5=ok (.Ok kinematicProduct,c14)
  duration_square : arithmetic.Context.mul_nat 160#usize c14
    (entry chart.«parameters» (6 : Fin 7)).magnitude
    (entry chart.«parameters» (6 : Fin 7)).magnitude=ok (.Ok durationSquare,c15)
  normal_product : arithmetic.Context.mul_nat 160#usize c15 accumulated.normal durationSquare=ok (.Ok normalProduct,c16)
  total_j : kernel.add_positive c16 kinematicProduct normalProduct=ok (.Ok (),c17,totalJ)
  amount9_call : 9#usize*(UScalar.cast .Usize fractional)=ok amount9
  p9_call : arithmetic.Context.shift c17 one amount9=ok (.Ok p9,c18)
  j_base : arithmetic.Context.mul_nat 160#usize c18 commonSquare
    (entry chart.«parameters» (6 : Fin 7)).magnitude=ok (.Ok jBase,c19)
  j_rho : arithmetic.Context.mul_nat 160#usize c19 jBase
    (entry chart.«parameters» (1 : Fin 7)).magnitude=ok (.Ok jRho,c20)
  j_product : arithmetic.Context.mul_nat 160#usize c20 jRho p9=ok (.Ok jProduct,c21)
  j_denominator : arithmetic.Context.word_nat c21 jProduct 540#u64=ok (.Ok jDenominator,c22)
  e_base : arithmetic.Context.mul_nat 160#usize c22 commonSquare chart.norm=ok (.Ok eBase,c23)
  e_denominator : arithmetic.Context.mul_nat 160#usize c23 eBase chart.energy_denominator=ok (.Ok eDenominator,c24)
  strain_ratio : arithmetic.Context.positive_ratio c24 totalI iDenominator=ok (.Ok strain,c25)
  hilbert_ratio : arithmetic.Context.positive_ratio c25 totalJ jDenominator=ok (.Ok hilbert,c26)
  energy_ratio : arithmetic.Context.positive_ratio c26 accumulated.base.energy eDenominator=ok (.Ok energy,c27)
  returned : output={strain_dual := strain,hilbert,endpoint_energy := energy,statistics := c27.stats}

private theorem six_index : (⟨(6#usize).val,by decide⟩ : Fin 7)=(6 : Fin 7) := Fin.ext (by scalar_tac)
private theorem one_index : (⟨(1#usize).val,by decide⟩ : Fin 7)=(1 : Fin 7) := Fin.ext (by scalar_tac)

private theorem converted_error_impossible {B : Type} (error : Refusal) (value : B)
    (actual : core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual B
      (core.convert.FromSame Refusal) (.Err error)=ok (.Ok value)) : False := by
  change ok (core.result.Result.Err error : core.result.Result B Refusal)=ok (.Ok value) at actual
  cases actual

/-- Extract the sole actual top call, including the mutation that adds the two
Hilbert numerators. No numerator, normalizer or returned ratio is guessed. -/
theorem evaluate_cell_calls (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (output : Interface.Charge) (actual : kernel.mixed.evaluate_cell packet dual=ok (.Ok output)) :
    Nonempty (CellCalls packet dual output) := by
  unfold kernel.mixed.evaluate_cell at actual
  obtain ⟨context,newCall,tail⟩ := bind_success _ _ _ actual
  charge_context_step admitted c1 admissionCall tail at tail
  rcases admitted with ⟨fractional,integer⟩
  charge_context_step chart c2 chartCall tail at tail
  charge_context_step accumulated c3 modesCall tail at tail
  rw [entry_call chart.«parameters» 6#usize (by decide),bind_tc_ok,six_index] at tail
  charge_context_step totalI c4 totalICall tail at tail
  charge_context_step commonSquare c5 commonSquareCall tail at tail
  charge_context_step physicalSquare c6 physicalSquareCall tail at tail
  charge_context_step iBase c7 iBaseCall tail at tail
  charge_context_step iNorm c8 iNormCall tail at tail
  charge_context_step iWeight c9 iWeightCall tail at tail
  charge_context_step iDenominator c10 iDenominatorCall tail at tail
  charge_context_step one c11 oneCall tail at tail
  rw [lift,bind_tc_ok] at tail
  obtain ⟨amount5,amount5Call,tail⟩ := bind_success _ _ _ tail
  charge_context_step p5 c12 p5Call tail at tail
  rw [entry_call chart.«parameters» 1#usize (by decide),bind_tc_ok,one_index] at tail
  charge_context_step rhoP5 c13 rhoP5Call tail at tail
  charge_context_step kinematicProduct c14 kinematicProductCall tail at tail
  charge_context_step durationSquare c15 durationSquareCall tail at tail
  charge_context_step normalProduct c16 normalProductCall tail at tail
  obtain ⟨⟨returned,c17,totalJ⟩,totalJCall,tail⟩ := bind_success _ _ _ tail
  simp only [uncurry_apply_pair] at tail
  have has_value : ∃ value,returned=core.result.Result.Ok value := by
    cases returned with
    | Ok value => exact ⟨value,rfl⟩
    | Err error =>
      rw [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok] at tail
      exact False.elim (converted_error_impossible _ _ tail)
  obtain ⟨added,returnedEq⟩ := has_value
  cases added
  rw [returnedEq] at totalJCall tail
  rw [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok] at tail
  dsimp! only at tail
  rw [bind_tc_ok] at tail
  obtain ⟨amount9,amount9Call,tail⟩ := bind_success _ _ _ tail
  charge_context_step p9 c18 p9Call tail at tail
  charge_context_step jBase c19 jBaseCall tail at tail
  charge_context_step jRho c20 jRhoCall tail at tail
  charge_context_step jProduct c21 jProductCall tail at tail
  charge_context_step jDenominator c22 jDenominatorCall tail at tail
  charge_context_step eBase c23 eBaseCall tail at tail
  charge_context_step eDenominator c24 eDenominatorCall tail at tail
  charge_context_step strain c25 strainCall tail at tail
  charge_context_step hilbert c26 hilbertCall tail at tail
  charge_context_step energy c27 energyCall tail at tail
  have outputEq := (core.result.Result.Ok.inj (Result.ok.inj tail)).symm
  exact ⟨{
    context,fractional,integer,chart,accumulated,totalI,commonSquare,physicalSquare,iBase,iNorm,iWeight,iDenominator,
    one,amount5,p5,rhoP5,kinematicProduct,durationSquare,normalProduct,totalJ,amount9,p9,jBase,jRho,jProduct,jDenominator,
    eBase,eDenominator,strain,hilbert,energy,
    c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,c24,c25,c26,c27
    new_call := newCall
    admission := admissionCall
    chart_call := chartCall
    modes := modesCall
    total_i := totalICall
    common_square := commonSquareCall
    physical_square := physicalSquareCall
    i_base := iBaseCall
    i_norm := iNormCall
    i_weight := iWeightCall
    i_denominator := iDenominatorCall
    one_call := oneCall
    amount5_call := amount5Call
    p5_call := p5Call
    rho_p5 := rhoP5Call
    kinematic_product := kinematicProductCall
    duration_square := durationSquareCall
    normal_product := normalProductCall
    total_j := totalJCall
    amount9_call := amount9Call
    p9_call := p9Call
    j_base := jBaseCall
    j_rho := jRhoCall
    j_product := jProductCall
    j_denominator := jDenominatorCall
    e_base := eBaseCall
    e_denominator := eDenominatorCall
    strain_ratio := strainCall
    hilbert_ratio := hilbertCall
    energy_ratio := energyCall
    returned := outputEq
  }⟩

theorem original_chart (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (output : Interface.Charge) (calls : CellCalls packet dual output) :
    ChartResults.OriginalChart packet dual calls.fractional calls.chart := by
  have admission := calls.admission
  have chart := calls.chart_call
  rw [CommonCalls.admission_call] at admission
  rw [CommonCalls.chart_call] at chart
  exact ChartResults.original_chart_successful calls.context packet dual calls.fractional calls.integer
    calls.c1 {calls.c1 with stage := .Factors} calls.chart calls.c2 admission chart

/-- Both native shift amounts come from their successful usize multiplication.
The actual input register is one; the original admission bounds its cast. -/
theorem power_value (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (output : Interface.Charge) (calls : CellCalls packet dual output)
    (original : ChartResults.OriginalChart packet dual calls.fractional calls.chart)
    (factor amount : Usize) (ctx : Context) (value : Register 160#usize) (next : Context)
    (multiplied : factor*(UScalar.cast .Usize calls.fractional)=ok amount)
    (actual : arithmetic.Context.shift ctx calls.one amount=ok (.Ok value,next)) :
    (natDenote value : ℚ)=(ChartMeaning.model calls.chart).P^factor.val := by
  have oneCall := calls.one_call
  rw [CommonCalls.arithmetic_natural_call] at oneCall
  have oneValue := ArithmeticFacts.verified.natural 160#usize calls.c10 1#u64 calls.one calls.c11 oneCall
  change natDenote calls.one=1 at oneValue
  have castValue : (UScalar.cast .Usize calls.fractional).val=calls.fractional.val := by
    apply UScalar.cast_val_mod_pow_of_inBounds_eq
    have bounded := original.bounded
    scalar_tac
  have multiplication := UScalar.mul_equiv factor (UScalar.cast .Usize calls.fractional)
  change UScalar.mul factor (UScalar.cast .Usize calls.fractional)=ok amount at multiplied
  rw [multiplied] at multiplication
  have amountValue : amount.val=factor.val*calls.fractional.val := by
    simpa only [castValue] using multiplication.2.1
  rw [CommonCalls.arithmetic_shift_call] at actual
  have shifted := ReconstructionOperations.verified.shift ctx calls.one amount value next actual
  rw [oneValue,one_mul,amountValue] at shifted
  change (natDenote value : ℚ)=((2 : ℚ)^calls.chart.fractional.val)^factor.val
  rw [original.meaning.fractional_value,←pow_mul,Nat.mul_comm]
  exact_mod_cast shifted

structure Normalized (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (output : Interface.Charge) (calls : CellCalls packet dual output) : Prop where
  original : ChartResults.OriginalChart packet dual calls.fractional calls.chart
  strain_denominator : 0<natDenote output.strain_dual.denominator
  hilbert_denominator : 0<natDenote output.hilbert.denominator
  energy_denominator : 0<natDenote output.endpoint_energy.denominator
  strain_denominator_value : (natDenote output.strain_dual.denominator : ℚ)=
    ChartAlgebra.iDenominator (ChartMeaning.model calls.chart) (shapeDenominator calls.chart.fractional) ChartMoments.normDenominator
  hilbert_denominator_value : (natDenote output.hilbert.denominator : ℚ)=
    Navier.FreeSurface.PiecewiseMixedCharge.ChartAlgebra.jDenominator
      (ChartMeaning.model calls.chart) (shapeDenominator calls.chart.fractional)
  energy_denominator_value : (natDenote output.endpoint_energy.denominator : ℚ)=
    ChartAlgebra.eDenominator (ChartMeaning.model calls.chart) (shapeDenominator calls.chart.fractional) ChartMoments.normDenominator
  strain : OriginalWords.quotient output.strain_dual=
    (ChartMeaning.model calls.chart).a 6*(natDenote calls.accumulated.base.momentum : ℚ)/
      ChartAlgebra.iDenominator (ChartMeaning.model calls.chart) (shapeDenominator calls.chart.fractional) ChartMoments.normDenominator
  hilbert : OriginalWords.quotient output.hilbert=
    Navier.FreeSurface.PiecewiseMixedCharge.ChartAlgebra.jRatio (ChartMeaning.model calls.chart)
      (shapeDenominator calls.chart.fractional) (natDenote calls.accumulated.base.kinematic : ℚ)
      (natDenote calls.accumulated.normal : ℚ)
  energy : OriginalWords.quotient output.endpoint_energy=(natDenote calls.accumulated.base.energy : ℚ)/
    ChartAlgebra.eDenominator (ChartMeaning.model calls.chart) (shapeDenominator calls.chart.fractional) ChartMoments.normDenominator

theorem normalize_calls (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (output : Interface.Charge) (calls : CellCalls packet dual output)
    (original : ChartResults.OriginalChart packet dual calls.fractional calls.chart) :
    Normalized packet dual output calls := by
  have totalI := mul_nat_rational _ _ _ _ _ calls.total_i
  have commonSquare := mul_nat_rational _ _ _ _ _ calls.common_square
  have physicalSquare := mul_nat_rational _ _ _ _ _ calls.physical_square
  have iBase := mul_nat_rational _ _ _ _ _ calls.i_base
  have iNorm := mul_nat_rational _ _ _ _ _ calls.i_norm
  have iWeight := mul_nat_rational _ _ _ _ _ calls.i_weight
  have iDenominator := mul_nat_rational _ _ _ _ _ calls.i_denominator
  have p5 := power_value packet dual output calls original 5#usize calls.amount5
    calls.c11 calls.p5 calls.c12 calls.amount5_call calls.p5_call
  change (natDenote calls.p5 : ℚ)=(ChartMeaning.model calls.chart).P^5 at p5
  have rhoP5 := mul_nat_rational _ _ _ _ _ calls.rho_p5
  have kinematicProduct := mul_nat_rational _ _ _ _ _ calls.kinematic_product
  have durationSquare := mul_nat_rational _ _ _ _ _ calls.duration_square
  have normalProduct := mul_nat_rational _ _ _ _ _ calls.normal_product
  have totalJ := add_positive_rational _ _ _ _ _ calls.total_j
  have p9 := power_value packet dual output calls original 9#usize calls.amount9
    calls.c17 calls.p9 calls.c18 calls.amount9_call calls.p9_call
  change (natDenote calls.p9 : ℚ)=(ChartMeaning.model calls.chart).P^9 at p9
  have jBase := mul_nat_rational _ _ _ _ _ calls.j_base
  have jRho := mul_nat_rational _ _ _ _ _ calls.j_rho
  have jProduct := mul_nat_rational _ _ _ _ _ calls.j_product
  have jDenominator := word_nat_rational _ _ _ _ _ calls.j_denominator
  change (natDenote calls.jDenominator : ℚ)=(natDenote calls.jProduct : ℚ)*540 at jDenominator
  have eBase := mul_nat_rational _ _ _ _ _ calls.e_base
  have eDenominator := mul_nat_rational _ _ _ _ _ calls.e_denominator
  have parameter6 : (natDenote (entry calls.chart.«parameters» (6 : Fin 7)).magnitude : ℚ)=
      (ChartMeaning.model calls.chart).a 6 := rfl
  have parameter1 : (natDenote (entry calls.chart.«parameters» (1 : Fin 7)).magnitude : ℚ)=
      (ChartMeaning.model calls.chart).a 1 := rfl
  have commonValue : (natDenote calls.chart.common : ℚ)=shapeDenominator calls.chart.fractional := by
    rw [original.meaning.fractional_value]
    exact original.meaning.common
  have totalIValue : (natDenote calls.totalI : ℚ)=(ChartMeaning.model calls.chart).a 6*
      (natDenote calls.accumulated.base.momentum : ℚ) := by
    rw [totalI,parameter6]
    ring
  have iValue : (natDenote calls.iDenominator : ℚ)=ChartAlgebra.iDenominator
      (ChartMeaning.model calls.chart) (shapeDenominator calls.chart.fractional) ChartMoments.normDenominator := by
    rw [iDenominator,iWeight,iNorm,iBase,commonSquare,physicalSquare,
      commonValue,original.meaning.physical,original.meaning.norm,original.meaning.weight,original.meaning.p]
    unfold ChartAlgebra.iDenominator
    ring
  have totalJValue : (natDenote calls.totalJ : ℚ)=
      Navier.FreeSurface.PiecewiseMixedCharge.ChartAlgebra.jNumerator (ChartMeaning.model calls.chart)
        (natDenote calls.accumulated.base.kinematic : ℚ) (natDenote calls.accumulated.normal : ℚ) := by
    rw [totalJ,kinematicProduct,rhoP5,normalProduct,durationSquare,parameter1,parameter6,p5]
    unfold Navier.FreeSurface.PiecewiseMixedCharge.ChartAlgebra.jNumerator
    ring
  have jValue : (natDenote calls.jDenominator : ℚ)=
      Navier.FreeSurface.PiecewiseMixedCharge.ChartAlgebra.jDenominator
        (ChartMeaning.model calls.chart) (shapeDenominator calls.chart.fractional) := by
    rw [jDenominator,jProduct,jRho,jBase,commonSquare,commonValue,parameter6,parameter1,p9]
    unfold Navier.FreeSurface.PiecewiseMixedCharge.ChartAlgebra.jDenominator
    ring
  have eValue : (natDenote calls.eDenominator : ℚ)=ChartAlgebra.eDenominator
      (ChartMeaning.model calls.chart) (shapeDenominator calls.chart.fractional) ChartMoments.normDenominator := by
    rw [eDenominator,eBase,commonSquare,commonValue,original.meaning.norm,original.meaning.energy]
    unfold ChartAlgebra.eDenominator
    ring
  have strain := positive_ratio_successful calls.c24 calls.totalI calls.iDenominator calls.strain calls.c25 calls.strain_ratio
  have hilbert := positive_ratio_successful calls.c25 calls.totalJ calls.jDenominator calls.hilbert calls.c26 calls.hilbert_ratio
  have energy := positive_ratio_successful calls.c26 calls.accumulated.base.energy calls.eDenominator calls.energy calls.c27 calls.energy_ratio
  have strainReturned : output.strain_dual=calls.strain := congrArg (fun value => value.strain_dual) calls.returned
  have hilbertReturned : output.hilbert=calls.hilbert := congrArg (fun value => value.hilbert) calls.returned
  have energyReturned : output.endpoint_energy=calls.energy := congrArg (fun value => value.endpoint_energy) calls.returned
  refine {
    original := original
    strain_denominator := by rw [strainReturned]; exact strain.2.2
    hilbert_denominator := by rw [hilbertReturned]; exact hilbert.2.2
    energy_denominator := by rw [energyReturned]; exact energy.2.2
    strain_denominator_value := by rw [strainReturned,strain.2.1]; exact iValue
    hilbert_denominator_value := by rw [hilbertReturned,hilbert.2.1]; exact jValue
    energy_denominator_value := by rw [energyReturned,energy.2.1]; exact eValue
    strain := ?_
    hilbert := ?_
    energy := ?_
  }
  · rw [strainReturned]
    unfold OriginalWords.quotient
    rw [strain.1,strain.2.1,totalIValue,iValue]
  · rw [hilbertReturned]
    unfold OriginalWords.quotient Navier.FreeSurface.PiecewiseMixedCharge.ChartAlgebra.jRatio
    rw [hilbert.1,hilbert.2.1,totalJValue,jValue]
  · rw [energyReturned]
    unfold OriginalWords.quotient
    rw [energy.1,energy.2.1,eValue]

theorem evaluate_cell_normalized (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (output : Interface.Charge) (actual : kernel.mixed.evaluate_cell packet dual=ok (.Ok output)) :
    ∃ calls : CellCalls packet dual output,Normalized packet dual output calls := by
  obtain ⟨calls⟩ := evaluate_cell_calls packet dual output actual
  exact ⟨calls,normalize_calls packet dual output calls (original_chart packet dual output calls)⟩

/-- All three physical quotients and validity follow from the actual complete
call. Mode normalization is a proved source theorem, never a caller premise. -/
theorem evaluate_cell_successful (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (output : Interface.Charge) (actual : kernel.mixed.evaluate_cell packet dual=ok (.Ok output)) :
    (Interface.cellData packet dual).Valid ∧ Interface.ChargesMeaning packet dual output := by
  obtain ⟨calls,normalized⟩ := evaluate_cell_normalized packet dual output actual
  have admission := calls.admission
  rw [CommonCalls.admission_call] at admission
  have admitted := Admission.admission_successful calls.context packet dual calls.fractional calls.integer calls.c1 admission
  have modes := ModeEvaluation.modes_normalized calls.c2 packet dual calls.fractional calls.chart
    normalized.original calls.accumulated calls.c3 calls.modes
  refine ⟨⟨admitted.2.2.1,admitted.2.2.2⟩,?_⟩
  exact ⟨normalized.strain_denominator,normalized.hilbert_denominator,normalized.energy_denominator,
    normalized.strain.trans modes.1,normalized.hilbert.trans modes.2.1,normalized.energy.trans modes.2.2⟩

end
end Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.ChargeNormalization

/-- info: 'Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.ChargeNormalization.positive_ratio_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.ChargeNormalization.positive_ratio_successful

/-- info: 'Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.ChargeNormalization.evaluate_cell_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.ChargeNormalization.evaluate_cell_calls

/-- info: 'Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.ChargeNormalization.power_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.ChargeNormalization.power_value

/-- info: 'Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.ChargeNormalization.normalize_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.ChargeNormalization.normalize_calls

/-- info: 'Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.ChargeNormalization.evaluate_cell_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.ChargeNormalization.evaluate_cell_successful
