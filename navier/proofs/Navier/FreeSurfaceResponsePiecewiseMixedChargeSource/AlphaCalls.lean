import Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.Funs
import Navier.FreeSurfaceResponsePiecewiseChargeSource.WordMeaning
import Navier.FreeSurfaceResponseSurfaceNormalSource.ResultFacts

/-! The actual changed mixed-alpha call path, including its positive restoring
factor times the exact split surface polynomial. No flux identity is assumed. -/

open Aeneas Aeneas.Std Result
open NavierFreeSurfaceResponsePiecewiseMixedChargeSource

namespace Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.AlphaCalls

open Navier.FreeSurfaceResponsePiecewiseChargeSource.WordMeaning
open Navier.FreeSurfaceResponseDetailSource.ArrayFacts
open Navier.FreeSurfaceResponseSurfaceNormalSource
open free_surface.response.piecewise_flow.charge

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

structure Calls (ctx : Context) (shapes : kernel.ElementShapes) (block : kernel.BlockValues) (split : TimeValues)
    (data : kernel.ModeData) (accumulated out : kernel.Accumulated) (e : Usize) (next : Context) where
  f0 : Flux
  normal : Raw
  f1 : Flux
  eta : Raw
  f2 : Flux
  correction : Raw
  f3 : Flux
  rateV : Raw
  f4 : Flux
  f5 : Flux
  rateTail : Raw
  f6 : Flux
  qs : Raw
  f7 : Flux
  zprime : Raw
  f8 : Flux
  flux : Flux
  moment : Register 160#usize
  weighted : Register 160#usize
  sum : Register 160#usize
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
  zero : polynomial.flux_zero=ok f0
  surfaceN : kernel.surface_polynomial block.normal=ok normal
  addN : polynomial.add_flux { ctx with stage := .Flux } f0 normal (entry data.factors ⟨0,by decide⟩) false=ok (.Ok (),c1,f1)
  surfaceEta : kernel.surface_polynomial block.eta=ok eta
  addEta : polynomial.add_flux c1 f1 eta (entry data.factors ⟨1,by decide⟩) true=ok (.Ok (),c2,f2)
  surfaceSplit : kernel.surface_polynomial split=ok correction
  addSplit : polynomial.add_flux c2 f2 correction (entry data.factors ⟨1,by decide⟩) false=ok (.Ok (),c3,f3)
  thetaV : polynomial.theta_derivative c3 shapes.v=ok (.Ok rateV,c4)
  addRateV : polynomial.add_flux c4 f3 rateV (entry data.factors ⟨2,by decide⟩) true=ok (.Ok (),c5,f4)
  addV : polynomial.add_flux c5 f4 shapes.v (entry data.factors ⟨3,by decide⟩) true=ok (.Ok (),c6,f5)
  thetaTail : polynomial.theta_derivative c6 shapes.tail_w=ok (.Ok rateTail,c7)
  addRateTail : polynomial.add_flux c7 f5 rateTail (entry data.factors ⟨4,by decide⟩) true=ok (.Ok (),c8,f6)
  oneMinusR : kernel.times_one_minus_r c8 block.longitudinal e=ok (.Ok qs,c9)
  addQS : polynomial.add_flux c9 f6 qs (entry data.factors ⟨5,by decide⟩) true=ok (.Ok (),c10,f7)
  derivativeZ : polynomial.derivative c10 shapes.zeta e=ok (.Ok zprime,c11)
  addZprime : polynomial.add_flux c11 f7 zprime (entry data.factors ⟨0,by decide⟩) false=ok (.Ok (),c12,f8)
  addTailZ : polynomial.add_flux c12 f8 shapes.tail_z (entry data.factors ⟨6,by decide⟩) true=ok (.Ok (),c13,flux)
  square : polynomial.square { c13 with stage := .Moments } flux e=ok (.Ok moment,c14)
  multiply : arithmetic.Context.mul_nat 160#usize c14 moment (entry data.weights ⟨0,by decide⟩)=ok (.Ok weighted,c15)
  positive : kernel.add_positive c15 accumulated.momentum weighted=ok (.Ok (),next,sum)
  outcome : out={ accumulated with momentum := sum }

theorem alpha_calls (ctx : Context) (shapes : kernel.ElementShapes) (block : kernel.BlockValues) (split : TimeValues)
    (data : kernel.ModeData) (accumulated out : kernel.Accumulated) (e : Usize) (next : Context)
    (actual : kernel.mixed.charge_alpha ctx shapes block split data accumulated e=ok (.Ok (),next,out)) :
    Nonempty (Calls ctx shapes block split data accumulated out e next) := by
  unfold kernel.mixed.charge_alpha at actual
  simp only [entry_call data.factors 0#usize (by decide),
    entry_call data.factors 1#usize (by decide),
    entry_call data.factors 2#usize (by decide),
    entry_call data.factors 3#usize (by decide),
    entry_call data.factors 4#usize (by decide),
    entry_call data.factors 5#usize (by decide),
    entry_call data.factors 6#usize (by decide),
    entry_call data.weights 0#usize (by decide),bind_tc_ok] at actual
  obtain ⟨f0,zero,actual⟩ := ResultFacts.bind_success _ _ _ actual
  obtain ⟨normal,surfaceN,actual⟩ := ResultFacts.bind_success _ _ _ actual
  obtain ⟨⟨returned,c1,f1⟩,addN,actual⟩ := ResultFacts.bind_success _ _ _ actual
  simp only [uncurry_apply_pair] at actual
  cases returned with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
  | Ok successfulUnit =>
    cases successfulUnit
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok] at actual
    obtain ⟨eta,surfaceEta,actual⟩ := ResultFacts.bind_success _ _ _ actual
    obtain ⟨⟨returned,c2,f2⟩,addEta,actual⟩ := ResultFacts.bind_success _ _ _ actual
    simp only [uncurry_apply_pair] at actual
    cases returned with
    | Err error =>
      simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
    | Ok successfulUnit =>
      cases successfulUnit
      simp only [bind_tc_ok] at actual
      obtain ⟨correction,surfaceSplit,actual⟩ := ResultFacts.bind_success _ _ _ actual
      obtain ⟨⟨returned,c3,f3⟩,addSplit,actual⟩ := ResultFacts.bind_success _ _ _ actual
      simp only [uncurry_apply_pair] at actual
      cases returned with
      | Err error =>
        simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
      | Ok successfulUnit =>
        cases successfulUnit
        simp only [bind_tc_ok] at actual
        obtain ⟨⟨returned,c4⟩,thetaV,actual⟩ := ResultFacts.bind_success _ _ _ actual
        simp only [uncurry_apply_pair] at actual
        cases returned with
        | Err error =>
          simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
        | Ok rateV =>
          simp only [bind_tc_ok] at actual
          obtain ⟨⟨returned,c5,f4⟩,addRateV,actual⟩ := ResultFacts.bind_success _ _ _ actual
          simp only [uncurry_apply_pair] at actual
          cases returned with
          | Err error =>
            simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
          | Ok successfulUnit =>
            cases successfulUnit
            simp only [bind_tc_ok] at actual
            obtain ⟨⟨returned,c6,f5⟩,addV,actual⟩ := ResultFacts.bind_success _ _ _ actual
            simp only [uncurry_apply_pair] at actual
            cases returned with
            | Err error =>
              simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
            | Ok successfulUnit =>
              cases successfulUnit
              simp only [bind_tc_ok] at actual
              obtain ⟨⟨returned,c7⟩,thetaTail,actual⟩ := ResultFacts.bind_success _ _ _ actual
              simp only [uncurry_apply_pair] at actual
              cases returned with
              | Err error =>
                simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
              | Ok rateTail =>
                simp only [bind_tc_ok] at actual
                obtain ⟨⟨returned,c8,f6⟩,addRateTail,actual⟩ := ResultFacts.bind_success _ _ _ actual
                simp only [uncurry_apply_pair] at actual
                cases returned with
                | Err error =>
                  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
                | Ok successfulUnit =>
                  cases successfulUnit
                  simp only [bind_tc_ok] at actual
                  obtain ⟨⟨returned,c9⟩,oneMinusR,actual⟩ := ResultFacts.bind_success _ _ _ actual
                  simp only [uncurry_apply_pair] at actual
                  cases returned with
                  | Err error =>
                    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
                  | Ok qs =>
                    simp only [bind_tc_ok] at actual
                    obtain ⟨⟨returned,c10,f7⟩,addQS,actual⟩ := ResultFacts.bind_success _ _ _ actual
                    simp only [uncurry_apply_pair] at actual
                    cases returned with
                    | Err error =>
                      simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
                    | Ok successfulUnit =>
                      cases successfulUnit
                      simp only [bind_tc_ok] at actual
                      obtain ⟨⟨returned,c11⟩,derivativeZ,actual⟩ := ResultFacts.bind_success _ _ _ actual
                      simp only [uncurry_apply_pair] at actual
                      cases returned with
                      | Err error =>
                        simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
                      | Ok zprime =>
                        simp only [bind_tc_ok] at actual
                        obtain ⟨⟨returned,c12,f8⟩,addZprime,actual⟩ := ResultFacts.bind_success _ _ _ actual
                        simp only [uncurry_apply_pair] at actual
                        cases returned with
                        | Err error =>
                          simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
                        | Ok successfulUnit =>
                          cases successfulUnit
                          simp only [bind_tc_ok] at actual
                          obtain ⟨⟨returned,c13,flux⟩,addTailZ,actual⟩ := ResultFacts.bind_success _ _ _ actual
                          simp only [uncurry_apply_pair] at actual
                          cases returned with
                          | Err error =>
                            simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
                          | Ok successfulUnit =>
                            cases successfulUnit
                            simp only [bind_tc_ok] at actual
                            obtain ⟨⟨returned,c14⟩,square,actual⟩ := ResultFacts.bind_success _ _ _ actual
                            simp only [uncurry_apply_pair] at actual
                            cases returned with
                            | Err error =>
                              simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
                            | Ok moment =>
                              simp only [bind_tc_ok] at actual
                              obtain ⟨⟨returned,c15⟩,multiply,actual⟩ := ResultFacts.bind_success _ _ _ actual
                              simp only [uncurry_apply_pair] at actual
                              cases returned with
                              | Err error =>
                                simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
                              | Ok weighted =>
                                simp only [bind_tc_ok] at actual
                                obtain ⟨⟨returned,c16,sum⟩,positive,actual⟩ := ResultFacts.bind_success _ _ _ actual
                                simp only [uncurry_apply_pair] at actual
                                cases returned with
                                | Err error =>
                                  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
                                | Ok successfulUnit =>
                                  cases successfulUnit
                                  simp only [bind_tc_ok] at actual
                                  cases actual
                                  exact ⟨{
                                    f0,normal,f1,eta,f2,correction,f3,rateV,f4,f5,
                                    rateTail,f6,qs,f7,zprime,f8,flux,moment,
                                    weighted,sum,c1,c2,c3,c4,c5,c6,c7,
                                    c8,c9,c10,c11,c12,c13,c14,c15,
                                    zero,surfaceN,addN,surfaceEta,addEta,surfaceSplit,addSplit,thetaV,addRateV,addV,
                                    thetaTail,addRateTail,oneMinusR,addQS,derivativeZ,addZprime,addTailZ,square,
                                    multiply,positive,outcome := rfl
                                  }⟩

end Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.AlphaCalls
