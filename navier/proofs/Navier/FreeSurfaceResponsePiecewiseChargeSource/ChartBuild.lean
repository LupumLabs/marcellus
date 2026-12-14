import Navier.FreeSurfaceResponsePiecewiseChargeSource.ModeFactors

/-! Actual common-chart construction calls and exact fixed normalizer. -/

open Aeneas Aeneas.Std Result
open NavierFreeSurfaceResponsePiecewiseChargeSource

namespace Navier.FreeSurfaceResponsePiecewiseChargeSource.ChartBuild

open WordMeaning ChartCalls
open Navier.FreeSurfaceResponseSurfaceNormalSource.ResultFacts
open Navier.FreeSurfaceResponseDetailSource.ArrayFacts
open free_surface.response.piecewise_flow.charge
open Navier.FreeSurface.PiecewiseCharge

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

structure FinishCalls (ctx : Context) (packet : OriginalWords.CellWords)
    (fractional : U32) (parameters1 : Array (Integer 16#usize) 7#usize)
    (output : kernel.Chart) (next : Context) where
  duration : Integer 16#usize
  one : Register 160#usize
  p : Register 160#usize
  initialShape : Register 160#usize
  shape : Register 160#usize
  firstCommon : Register 160#usize
  common : Register 160#usize
  physical : Register 160#usize
  weight : Register 160#usize
  energy : Register 160#usize
  norm : Register 160#usize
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
  durationCall : arithmetic.decoded ctx packet.duration fractional = ok (core.result.Result.Ok duration,c1)
  oneCall : arithmetic.Context.natural 160#usize c1 1#u64 = ok (.Ok one,c2)
  pCall : arithmetic.Context.shift c2 one (UScalar.cast .Usize fractional) = ok (.Ok p,c3)
  initialShapeCall : arithmetic.Context.natural 160#usize c3 590587200#u64 = ok (.Ok initialShape,c4)
  shapeCall : arithmetic.Context.shift c4 initialShape polynomial.SHAPE_SHIFT = ok (.Ok shape,c5)
  firstCommonCall : arithmetic.Context.mul_nat 160#usize c5 p shape = ok (.Ok firstCommon,c6)
  commonCall : arithmetic.Context.word_nat c6 firstCommon 2#u64 = ok (.Ok common,c7)
  physicalCall : kernel.monomial c7 (parameters1.set 6#usize duration) fractional
    (Array.make 7#usize [3#u8,0#u8,0#u8,0#u8,0#u8,2#u8,1#u8]) 6#u32 20#u64 = ok (.Ok physical,c8)
  weightCall : kernel.monomial c8 (parameters1.set 6#usize duration) fractional
    (Array.make 7#usize [1#u8,0#u8,1#u8,0#u8,0#u8,4#u8,0#u8]) 4#u32 1600#u64 = ok (.Ok weight,c9)
  energyCall : kernel.monomial c9 (parameters1.set 6#usize duration) fractional
    (Array.make 7#usize [1#u8,0#u8,0#u8,0#u8,0#u8,2#u8,0#u8]) 4#u32 40#u64 = ok (.Ok energy,c10)
  normCall : polynomial.norm_denominator c10 = ok (.Ok norm,next)
  returned : output = {
    fractional := fractional
    «parameters» := parameters1.set 6#usize duration
    p := p
    common := common
    physical := physical
    norm := norm
    weight_denominator := weight
    energy_denominator := energy }

theorem finish_calls_successful (ctx : Context) (packet : OriginalWords.CellWords)
    (fractional : U32) (parameters1 : Array (Integer 16#usize) 7#usize) (index : Usize)
    (outside : ¬ index < 6#usize) (output : kernel.Chart) (next : Context)
    (actual : kernel.chart_loop.body packet fractional ctx parameters1 index = ok (.done (.Ok output,next))) :
    Nonempty (FinishCalls ctx packet fractional parameters1 output next) := by
  unfold kernel.chart_loop.body at actual
  rw [if_neg outside] at actual
  obtain ⟨⟨duration,c1⟩,durationCall,tail⟩ := bind_success _ _ _ actual
  simp only [uncurry_apply_pair] at tail
  cases duration with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at tail
  | Ok duration =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok] at tail
    rw [FieldCalls.index_mut_call parameters1 6#usize (by decide),bind_tc_ok] at tail
    simp only [uncurry_apply_pair] at tail
    obtain ⟨⟨one,c2⟩,oneCall,tail⟩ := bind_success _ _ _ tail
    simp only [uncurry_apply_pair] at tail
    cases one with
    | Err error =>
      simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at tail
    | Ok one =>
      simp only [bind_tc_ok] at tail
      simp only [lift,bind_tc_ok] at tail
      obtain ⟨⟨p,c3⟩,pCall,tail⟩ := bind_success _ _ _ tail
      simp only [uncurry_apply_pair] at tail
      cases p with
      | Err error =>
        simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at tail
      | Ok p =>
        simp only [bind_tc_ok] at tail
        rw [FieldCalls.shape_odd_call,bind_tc_ok] at tail
        obtain ⟨⟨initialShape,c4⟩,initialShapeCall,tail⟩ := bind_success _ _ _ tail
        simp only [uncurry_apply_pair] at tail
        cases initialShape with
        | Err error =>
          simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at tail
        | Ok initialShape =>
          simp only [bind_tc_ok] at tail
          obtain ⟨⟨shape,c5⟩,shapeCall,tail⟩ := bind_success _ _ _ tail
          simp only [uncurry_apply_pair] at tail
          cases shape with
          | Err error =>
            simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at tail
          | Ok shape =>
            simp only [bind_tc_ok] at tail
            obtain ⟨⟨firstCommon,c6⟩,firstCommonCall,tail⟩ := bind_success _ _ _ tail
            simp only [uncurry_apply_pair] at tail
            cases firstCommon with
            | Err error =>
              simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at tail
            | Ok firstCommon =>
              simp only [bind_tc_ok] at tail
              obtain ⟨⟨common,c7⟩,commonCall,tail⟩ := bind_success _ _ _ tail
              simp only [uncurry_apply_pair] at tail
              cases common with
              | Err error =>
                simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at tail
              | Ok common =>
                simp only [bind_tc_ok] at tail
                obtain ⟨⟨physical,c8⟩,physicalCall,tail⟩ := bind_success _ _ _ tail
                simp only [uncurry_apply_pair] at tail
                cases physical with
                | Err error =>
                  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at tail
                | Ok physical =>
                  simp only [bind_tc_ok] at tail
                  obtain ⟨⟨weight,c9⟩,weightCall,tail⟩ := bind_success _ _ _ tail
                  simp only [uncurry_apply_pair] at tail
                  cases weight with
                  | Err error =>
                    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at tail
                  | Ok weight =>
                    simp only [bind_tc_ok] at tail
                    obtain ⟨⟨energy,c10⟩,energyCall,tail⟩ := bind_success _ _ _ tail
                    simp only [uncurry_apply_pair] at tail
                    cases energy with
                    | Err error =>
                      simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at tail
                    | Ok energy =>
                      simp only [bind_tc_ok] at tail
                      obtain ⟨⟨norm,afterNorm⟩,normCall,tail⟩ := bind_success _ _ _ tail
                      simp only [uncurry_apply_pair] at tail
                      cases norm with
                      | Err error =>
                        simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at tail
                      | Ok norm =>
                        simp only [bind_tc_ok] at tail
                        have same := Prod.mk.inj (ControlFlow.done.inj (Result.ok.inj tail))
                        have returned := (core.result.Result.Ok.inj same.1).symm
                        have contextReturned := same.2.symm
                        subst output
                        subst next
                        exact ⟨{
                          duration := duration
                          one := one
                          p := p
                          initialShape := initialShape
                          shape := shape
                          firstCommon := firstCommon
                          common := common
                          physical := physical
                          weight := weight
                          energy := energy
                          norm := norm
                          c1 := c1
                          c2 := c2
                          c3 := c3
                          c4 := c4
                          c5 := c5
                          c6 := c6
                          c7 := c7
                          c8 := c8
                          c9 := c9
                          c10 := c10
                          durationCall := durationCall
                          oneCall := oneCall
                          pCall := pCall
                          initialShapeCall := initialShapeCall
                          shapeCall := shapeCall
                          firstCommonCall := firstCommonCall
                          commonCall := commonCall
                          physicalCall := physicalCall
                          weightCall := weightCall
                          energyCall := energyCall
                          normCall := normCall
                          returned := rfl }⟩

theorem norm_denominator_successful (ctx : Context) (output : Register 160#usize) (next : Context)
    (actual : polynomial.norm_denominator ctx = ok (.Ok output,next)) :
    (natDenote output : ℚ) = ChartMoments.normDenominator := by
  unfold polynomial.norm_denominator at actual
  obtain ⟨⟨space,c1⟩,spaceCall,tail⟩ := bind_success _ _ _ actual
  simp only [uncurry_apply_pair] at tail
  cases space with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at tail
  | Ok space =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok] at tail
    obtain ⟨⟨square,c2⟩,squareCall,tail⟩ := bind_success _ _ _ tail
    simp only [uncurry_apply_pair] at tail
    cases square with
    | Err error =>
      simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at tail
    | Ok square =>
      simp only [bind_tc_ok] at tail
      obtain ⟨⟨time,c3⟩,timeCall,tail⟩ := bind_success _ _ _ tail
      simp only [uncurry_apply_pair] at tail
      cases time with
      | Err error =>
        simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at tail
      | Ok time =>
        simp only [bind_tc_ok] at tail
        obtain ⟨⟨odd,c4⟩,oddCall,tail⟩ := bind_success _ _ _ tail
        simp only [uncurry_apply_pair] at tail
        cases odd with
        | Err error =>
          simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at tail
        | Ok odd =>
          simp only [bind_tc_ok] at tail
          have shifted := ReconstructionOperations.verified.shift c4 odd 32#usize output next tail
          have first := ArithmeticFacts.verified.natural 160#usize ctx polynomial.SPACE_SCALE space c1 spaceCall
          have second := ArithmeticFacts.verified.word_nat c1 space polynomial.SPACE_SCALE square c2 squareCall
          have third := ArithmeticFacts.verified.word_nat c2 square 36#u64 time c3 timeCall
          have fourth := ArithmeticFacts.verified.word_nat c3 time polynomial.ODD_SCALE odd c4 oddCall
          rw [shifted,fourth,third,second,first]
          norm_num [polynomial.SPACE_SCALE,polynomial.ODD_SCALE,ChartMoments.normDenominator,
            ChartMoments.spatialNorm,ChartMoments.oddScale]

end Navier.FreeSurfaceResponsePiecewiseChargeSource.ChartBuild
