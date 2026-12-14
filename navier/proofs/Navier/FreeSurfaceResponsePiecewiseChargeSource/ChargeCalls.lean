import Navier.FreeSurfaceResponsePiecewiseChargeSource.ReconstructionOperations

/-! The complete successful emitted cell call and exact positive-ratio custody.
No accumulator, denominator or output-ratio identity is supplied by a caller. -/

open Aeneas Aeneas.Std Result WP
open NavierFreeSurfaceResponsePiecewiseChargeSource

namespace Navier.FreeSurfaceResponsePiecewiseChargeSource.ChargeCalls

open WordMeaning
open Navier.FreeSurfaceResponseDetailSource.ArrayFacts
open Navier.FreeSurfaceResponseSurfaceNormalSource.ResultFacts
open free_surface.response.piecewise_flow.charge

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

theorem positive_ratio_successful (ctx : Context) (numerator denominator : Register 160#usize)
    (output : ExactChargeRatio) (next : Context)
    (actual : arithmetic.Context.positive_ratio ctx numerator denominator=ok (.Ok output,next)) :
    output.numerator=numerator ∧ output.denominator=denominator ∧ 0<natDenote output.denominator := by
  unfold arithmetic.Context.positive_ratio at actual
  obtain ⟨⟨noted,afterNumerator⟩,_,tail⟩ := bind_success _ _ _ actual
  simp only [uncurry_apply_pair] at tail
  cases noted with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at tail
  | Ok _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok] at tail
    obtain ⟨⟨noted,afterDenominator⟩,_,tail⟩ := bind_success _ _ _ tail
    simp only [uncurry_apply_pair] at tail
    cases noted with
    | Err error =>
      simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at tail
    | Ok _ =>
      simp only [bind_tc_ok] at tail
      obtain ⟨nonzero,nonzeroCall,tail⟩ := bind_success _ _ _ tail
      cases nonzero with
      | none =>
        simp [core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at tail
      | some value =>
        simp only [core.option.Option.ok_or,bind_tc_ok] at tail
        have returned : {numerator,denominator := value}=output := by
          exact core.result.Result.Ok.inj (Prod.mk.inj (Result.ok.inj tail)).1
        have bodySame : reference.NonZeroRegister.new denominator=
            NavierArithmeticSource.reference.NonZeroRegister.new denominator := rfl
        rw [bodySame] at nonzeroCall
        obtain ⟨same,positive⟩ := Navier.SourceProofs.Arithmetic.nonzero_new_positive denominator value nonzeroCall
        rw [←returned]
        exact ⟨rfl,same,positive⟩

structure CellCalls (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords) (output : ExactCellCharge) where
  context : Context
  fractional : U32
  integer : U32
  chart : kernel.Chart
  accumulated : kernel.Accumulated
  totalI : Register 160#usize
  commonSquare : Register 160#usize
  physicalSquare : Register 160#usize
  iBase : Register 160#usize
  iNorm : Register 160#usize
  iWeight : Register 160#usize
  iDenominator : Register 160#usize
  one : Register 160#usize
  amount : Usize
  p4 : Register 160#usize
  kBase : Register 160#usize
  kProduct : Register 160#usize
  kDenominator : Register 160#usize
  eBase : Register 160#usize
  eDenominator : Register 160#usize
  momentum : ExactChargeRatio
  kinematic : ExactChargeRatio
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
  new_call : arithmetic.Context.new=ok context
  admission : kernel.admission context packet dual=ok (.Ok (fractional,integer),c1)
  chart_call : kernel.chart {c1 with stage := .Factors} packet fractional=ok (.Ok chart,c2)
  modes : kernel.evaluate_modes c2 packet dual chart=ok (.Ok accumulated,c3)
  total_i : arithmetic.Context.mul_nat 160#usize {c3 with stage := .Combine}
    accumulated.momentum (entry chart.«parameters» (6 : Fin 7)).magnitude=ok (.Ok totalI,c4)
  common_square : arithmetic.Context.mul_nat 160#usize c4 chart.common chart.common=ok (.Ok commonSquare,c5)
  physical_square : arithmetic.Context.mul_nat 160#usize c5 chart.physical chart.physical=ok (.Ok physicalSquare,c6)
  i_base : arithmetic.Context.mul_nat 160#usize c6 commonSquare physicalSquare=ok (.Ok iBase,c7)
  i_norm : arithmetic.Context.mul_nat 160#usize c7 iBase chart.norm=ok (.Ok iNorm,c8)
  i_weight : arithmetic.Context.mul_nat 160#usize c8 iNorm chart.weight_denominator=ok (.Ok iWeight,c9)
  i_denominator : arithmetic.Context.mul_nat 160#usize c9 iWeight chart.p=ok (.Ok iDenominator,c10)
  one_call : arithmetic.Context.natural 160#usize c10 1#u64=ok (.Ok one,c11)
  amount_call : 4#usize*(UScalar.cast .Usize fractional)=ok amount
  p4_call : arithmetic.Context.shift c11 one amount=ok (.Ok p4,c12)
  k_base : arithmetic.Context.mul_nat 160#usize c12 commonSquare
    (entry chart.«parameters» (6 : Fin 7)).magnitude=ok (.Ok kBase,c13)
  k_product : arithmetic.Context.mul_nat 160#usize c13 kBase p4=ok (.Ok kProduct,c14)
  k_denominator : arithmetic.Context.word_nat c14 kProduct 540#u64=ok (.Ok kDenominator,c15)
  e_base : arithmetic.Context.mul_nat 160#usize c15 commonSquare chart.norm=ok (.Ok eBase,c16)
  e_denominator : arithmetic.Context.mul_nat 160#usize c16 eBase chart.energy_denominator=ok (.Ok eDenominator,c17)
  momentum_ratio : arithmetic.Context.positive_ratio c17 totalI iDenominator=ok (.Ok momentum,c18)
  kinematic_ratio : arithmetic.Context.positive_ratio c18 accumulated.kinematic kDenominator=ok (.Ok kinematic,c19)
  energy_ratio : arithmetic.Context.positive_ratio c19 accumulated.energy eDenominator=ok (.Ok energy,c20)
  returned : output={momentum,kinematic,endpoint_energy := energy,statistics := c20.stats}

private theorem converted_error_impossible {B : Type} (error : Refusal) (value : B)
    (actual : core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual B
      (core.convert.FromSame Refusal) (.Err error)=ok (.Ok value)) : False := by
  change ok (core.result.Result.Err error : core.result.Result B Refusal)=ok (.Ok value) at actual
  cases actual

syntax "charge_context_step " ident ident ident ident " at " ident : tactic
macro_rules
  | `(tactic| charge_context_step $value:ident $context:ident $called:ident $tail:ident at $actual:ident) =>
    `(tactic|
      (obtain ⟨⟨returned,$context⟩,$called,$tail⟩ := bind_success _ _ _ $actual
       simp only [uncurry_apply_pair] at $tail:ident
       have has_value : ∃ input,returned=core.result.Result.Ok input := by
         cases returned with
         | Ok input => exact ⟨input,rfl⟩
         | Err error =>
           rw [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok] at $tail:ident
           exact False.elim (converted_error_impossible _ _ $tail)
       obtain ⟨$value,returnedEq⟩ := has_value
       rw [returnedEq] at $called:ident $tail:ident
       rw [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok] at $tail:ident
       dsimp! only at $tail:ident))

private theorem six_index : (⟨(6#usize).val,by decide⟩ : Fin 7)=(6 : Fin 7) := Fin.ext (by scalar_tac)

/-- The sole whole-cell extraction, including actual initialized context,
admission F/B, chart, mode accumulator, final arithmetic and returned ratios. -/
theorem evaluate_cell_calls (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (output : ExactCellCharge) (actual : kernel.evaluate_cell packet dual=ok (.Ok output)) :
    Nonempty (CellCalls packet dual output) := by
  unfold kernel.evaluate_cell at actual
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
  obtain ⟨amount,amountCall,tail⟩ := bind_success _ _ _ tail
  charge_context_step p4 c12 p4Call tail at tail
  charge_context_step kBase c13 kBaseCall tail at tail
  charge_context_step kProduct c14 kProductCall tail at tail
  charge_context_step kDenominator c15 kDenominatorCall tail at tail
  charge_context_step eBase c16 eBaseCall tail at tail
  charge_context_step eDenominator c17 eDenominatorCall tail at tail
  charge_context_step momentum c18 momentumCall tail at tail
  charge_context_step kinematic c19 kinematicCall tail at tail
  charge_context_step energy c20 energyCall tail at tail
  have outputEq := (core.result.Result.Ok.inj (Result.ok.inj tail)).symm
  exact ⟨{
    context,fractional,integer,chart,accumulated,totalI,commonSquare,physicalSquare,iBase,iNorm,iWeight,iDenominator,
    one,amount,p4,kBase,kProduct,kDenominator,eBase,eDenominator,momentum,kinematic,energy,
    c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20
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
    amount_call := amountCall
    p4_call := p4Call
    k_base := kBaseCall
    k_product := kProductCall
    k_denominator := kDenominatorCall
    e_base := eBaseCall
    e_denominator := eDenominatorCall
    momentum_ratio := momentumCall
    kinematic_ratio := kinematicCall
    energy_ratio := energyCall
    returned := outputEq
  }⟩

end Navier.FreeSurfaceResponsePiecewiseChargeSource.ChargeCalls

/-- info: 'Navier.FreeSurfaceResponsePiecewiseChargeSource.ChargeCalls.positive_ratio_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseChargeSource.ChargeCalls.positive_ratio_successful

/-- info: 'Navier.FreeSurfaceResponsePiecewiseChargeSource.ChargeCalls.evaluate_cell_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseChargeSource.ChargeCalls.evaluate_cell_calls
