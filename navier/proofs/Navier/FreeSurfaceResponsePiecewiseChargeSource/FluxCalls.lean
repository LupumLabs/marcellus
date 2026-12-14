import Navier.FreeSurfaceResponsePiecewiseChargeSource.ArithmeticFacts
import Navier.FreeSurfaceResponsePiecewiseChargeSource.MomentCalls
import Navier.FreeSurfaceResponseSurfaceNormalSource.ResultFacts

/-! Actual successful call paths for the four flux charges and endpoint energy. -/
open Aeneas Aeneas.Std Result WP
open NavierFreeSurfaceResponsePiecewiseChargeSource
namespace Navier.FreeSurfaceResponsePiecewiseChargeSource.FluxCalls
open WordMeaning
open Navier.FreeSurfaceResponseDetailSource.ArrayFacts
open Navier.FreeSurfaceResponseSurfaceNormalSource
open free_surface.response.piecewise_flow.charge
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

private theorem register_clone_call {N : Usize} (value : Register N) :
    reference.Register.Insts.CoreCloneClone.clone value=ok value := by
  have same : reference.Register.Insts.CoreCloneClone.clone value=
      NavierArithmeticSource.reference.Register.Insts.CoreCloneClone.clone value := rfl
  rw [same]
  exact Navier.SourceProofs.Arithmetic.clone_spec value

theorem add_positive_successful (ctx : Context) (initial value out : Register 160#usize) (next : Context)
    (actual : kernel.add_positive ctx initial value=ok (.Ok (),next,out)) :
    natDenote out=natDenote initial+natDenote value := by
  unfold kernel.add_positive at actual
  simp only [register_clone_call,bind_tc_ok] at actual
  obtain ⟨left,leftCall,actual⟩ := ResultFacts.bind_success _ _ _ actual
  obtain ⟨right,rightCall,actual⟩ := ResultFacts.bind_success _ _ _ actual
  obtain ⟨⟨returned,middle⟩,added,actual⟩ := ResultFacts.bind_success _ _ _ actual
  simp only [uncurry_apply_pair] at actual
  cases returned with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
  | Ok sum =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok] at actual
    cases actual
    have leftMeaning := ArithmeticFacts.verified.signed initial false left leftCall
    have rightMeaning := ArithmeticFacts.verified.signed value false right rightCall
    simp only [Bool.false_eq_true,if_false] at leftMeaning rightMeaning
    have sumMeaning := ArithmeticFacts.verified.add ctx left right sum next added
    rw [leftMeaning,rightMeaning] at sumMeaning
    have nonnegative : 0 ≤ intDenote sum := by rw [sumMeaning]; positivity
    have magnitude := MomentCalls.nonneg_magnitude sum nonnegative
    rw [sumMeaning] at magnitude
    exact_mod_cast magnitude

structure AlphaCalls (ctx : Context) (shapes : kernel.ElementShapes) (block : kernel.BlockValues)
    (data : kernel.ModeData) (accumulated out : kernel.Accumulated) (e : Usize) (next : Context) where
  f0 : Flux
  normal : Raw
  f1 : Flux
  eta : Raw
  f2 : Flux
  rateV : Raw
  f3 : Flux
  f4 : Flux
  rateTail : Raw
  f5 : Flux
  qs : Raw
  f6 : Flux
  zprime : Raw
  f7 : Flux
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
  zero : polynomial.flux_zero=ok f0
  surfaceN : kernel.surface_polynomial block.normal=ok normal
  addN : polynomial.add_flux { ctx with stage := .Flux } f0 normal (entry data.factors ⟨0,by decide⟩) false=ok (.Ok (),c1,f1)
  surfaceEta : kernel.surface_polynomial block.eta=ok eta
  addEta : polynomial.add_flux c1 f1 eta (entry data.factors ⟨1,by decide⟩) true=ok (.Ok (),c2,f2)
  thetaV : polynomial.theta_derivative c2 shapes.v=ok (.Ok rateV,c3)
  addRateV : polynomial.add_flux c3 f2 rateV (entry data.factors ⟨2,by decide⟩) true=ok (.Ok (),c4,f3)
  addV : polynomial.add_flux c4 f3 shapes.v (entry data.factors ⟨3,by decide⟩) true=ok (.Ok (),c5,f4)
  thetaTail : polynomial.theta_derivative c5 shapes.tail_w=ok (.Ok rateTail,c6)
  addRateTail : polynomial.add_flux c6 f4 rateTail (entry data.factors ⟨4,by decide⟩) true=ok (.Ok (),c7,f5)
  oneMinusR : kernel.times_one_minus_r c7 block.longitudinal e=ok (.Ok qs,c8)
  addQS : polynomial.add_flux c8 f5 qs (entry data.factors ⟨5,by decide⟩) true=ok (.Ok (),c9,f6)
  derivativeZ : polynomial.derivative c9 shapes.zeta e=ok (.Ok zprime,c10)
  addZprime : polynomial.add_flux c10 f6 zprime (entry data.factors ⟨0,by decide⟩) false=ok (.Ok (),c11,f7)
  addTailZ : polynomial.add_flux c11 f7 shapes.tail_z (entry data.factors ⟨6,by decide⟩) true=ok (.Ok (),c12,flux)
  square : polynomial.square { c12 with stage := .Moments } flux e=ok (.Ok moment,c13)
  multiply : arithmetic.Context.mul_nat 160#usize c13 moment (entry data.weights ⟨0,by decide⟩)=ok (.Ok weighted,c14)
  positive : kernel.add_positive c14 accumulated.momentum weighted=ok (.Ok (),next,sum)
  outcome : out={ accumulated with momentum := sum }

theorem alpha_calls (ctx : Context) (shapes : kernel.ElementShapes) (block : kernel.BlockValues)
    (data : kernel.ModeData) (accumulated out : kernel.Accumulated) (e : Usize) (next : Context)
    (actual : kernel.charge_alpha ctx shapes block data accumulated e=ok (.Ok (),next,out)) :
    Nonempty (AlphaCalls ctx shapes block data accumulated out e next) := by
  unfold kernel.charge_alpha at actual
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
      obtain ⟨⟨returned,c3⟩,thetaV,actual⟩ := ResultFacts.bind_success _ _ _ actual
      simp only [uncurry_apply_pair] at actual
      cases returned with
      | Err error =>
        simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
      | Ok rateV =>
        simp only [bind_tc_ok] at actual
        obtain ⟨⟨returned,c4,f3⟩,addRateV,actual⟩ := ResultFacts.bind_success _ _ _ actual
        simp only [uncurry_apply_pair] at actual
        cases returned with
        | Err error =>
          simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
        | Ok successfulUnit =>
          cases successfulUnit
          simp only [bind_tc_ok] at actual
          obtain ⟨⟨returned,c5,f4⟩,addV,actual⟩ := ResultFacts.bind_success _ _ _ actual
          simp only [uncurry_apply_pair] at actual
          cases returned with
          | Err error =>
            simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
          | Ok successfulUnit =>
            cases successfulUnit
            simp only [bind_tc_ok] at actual
            obtain ⟨⟨returned,c6⟩,thetaTail,actual⟩ := ResultFacts.bind_success _ _ _ actual
            simp only [uncurry_apply_pair] at actual
            cases returned with
            | Err error =>
              simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
            | Ok rateTail =>
              simp only [bind_tc_ok] at actual
              obtain ⟨⟨returned,c7,f5⟩,addRateTail,actual⟩ := ResultFacts.bind_success _ _ _ actual
              simp only [uncurry_apply_pair] at actual
              cases returned with
              | Err error =>
                simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
              | Ok successfulUnit =>
                cases successfulUnit
                simp only [bind_tc_ok] at actual
                obtain ⟨⟨returned,c8⟩,oneMinusR,actual⟩ := ResultFacts.bind_success _ _ _ actual
                simp only [uncurry_apply_pair] at actual
                cases returned with
                | Err error =>
                  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
                | Ok qs =>
                  simp only [bind_tc_ok] at actual
                  obtain ⟨⟨returned,c9,f6⟩,addQS,actual⟩ := ResultFacts.bind_success _ _ _ actual
                  simp only [uncurry_apply_pair] at actual
                  cases returned with
                  | Err error =>
                    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
                  | Ok successfulUnit =>
                    cases successfulUnit
                    simp only [bind_tc_ok] at actual
                    obtain ⟨⟨returned,c10⟩,derivativeZ,actual⟩ := ResultFacts.bind_success _ _ _ actual
                    simp only [uncurry_apply_pair] at actual
                    cases returned with
                    | Err error =>
                      simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
                    | Ok zprime =>
                      simp only [bind_tc_ok] at actual
                      obtain ⟨⟨returned,c11,f7⟩,addZprime,actual⟩ := ResultFacts.bind_success _ _ _ actual
                      simp only [uncurry_apply_pair] at actual
                      cases returned with
                      | Err error =>
                        simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
                      | Ok successfulUnit =>
                        cases successfulUnit
                        simp only [bind_tc_ok] at actual
                        obtain ⟨⟨returned,c12,flux⟩,addTailZ,actual⟩ := ResultFacts.bind_success _ _ _ actual
                        simp only [uncurry_apply_pair] at actual
                        cases returned with
                        | Err error =>
                          simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
                        | Ok successfulUnit =>
                          cases successfulUnit
                          simp only [bind_tc_ok] at actual
                          obtain ⟨⟨returned,c13⟩,square,actual⟩ := ResultFacts.bind_success _ _ _ actual
                          simp only [uncurry_apply_pair] at actual
                          cases returned with
                          | Err error =>
                            simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
                          | Ok moment =>
                            simp only [bind_tc_ok] at actual
                            obtain ⟨⟨returned,c14⟩,multiply,actual⟩ := ResultFacts.bind_success _ _ _ actual
                            simp only [uncurry_apply_pair] at actual
                            cases returned with
                            | Err error =>
                              simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
                            | Ok weighted =>
                              simp only [bind_tc_ok] at actual
                              obtain ⟨⟨returned,c15,sum⟩,positive,actual⟩ := ResultFacts.bind_success _ _ _ actual
                              simp only [uncurry_apply_pair] at actual
                              cases returned with
                              | Err error =>
                                simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
                              | Ok successfulUnit =>
                                cases successfulUnit
                                simp only [bind_tc_ok] at actual
                                cases actual
                                exact ⟨{
                                  f0,normal,f1,eta,f2,rateV,f3,f4,
                                  rateTail,f5,qs,f6,zprime,f7,flux,moment,
                                  weighted,sum,c1,c2,c3,c4,c5,c6,
                                  c7,c8,c9,c10,c11,c12,c13,c14,
                                  zero,surfaceN,addN,surfaceEta,addEta,thetaV,addRateV,addV,
                                  thetaTail,addRateTail,oneMinusR,addQS,derivativeZ,addZprime,addTailZ,square,
                                  multiply,positive,outcome := rfl
                                }⟩

structure BetaCalls (ctx : Context) (shapes : kernel.ElementShapes) (block : kernel.BlockValues)
    (data : kernel.ModeData) (accumulated out : kernel.Accumulated) (e : Usize) (next : Context) where
  f0 : Flux
  longitudinal : Raw
  f1 : Flux
  vprime : Raw
  f2 : Flux
  f3 : Flux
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
  zero : polynomial.flux_zero=ok f0
  surfaceL : kernel.surface_polynomial block.longitudinal=ok longitudinal
  addL : polynomial.add_flux { ctx with stage := .Flux } f0 longitudinal (entry data.factors ⟨7,by decide⟩) false=ok (.Ok (),c1,f1)
  derivativeV : polynomial.derivative c1 shapes.v e=ok (.Ok vprime,c2)
  addVprime : polynomial.add_flux c2 f1 vprime (entry data.factors ⟨8,by decide⟩) true=ok (.Ok (),c3,f2)
  addW : polynomial.add_flux c3 f2 shapes.w (entry data.factors ⟨9,by decide⟩) true=ok (.Ok (),c4,f3)
  addZ : polynomial.add_flux c4 f3 shapes.zeta (entry data.factors ⟨0,by decide⟩) false=ok (.Ok (),c5,flux)
  square : polynomial.square { c5 with stage := .Moments } flux e=ok (.Ok moment,c6)
  multiply : arithmetic.Context.mul_nat 160#usize c6 moment (entry data.weights ⟨1,by decide⟩)=ok (.Ok weighted,c7)
  positive : kernel.add_positive c7 accumulated.momentum weighted=ok (.Ok (),next,sum)
  outcome : out={ accumulated with momentum := sum }

theorem beta_calls (ctx : Context) (shapes : kernel.ElementShapes) (block : kernel.BlockValues)
    (data : kernel.ModeData) (accumulated out : kernel.Accumulated) (e : Usize) (next : Context)
    (actual : kernel.charge_beta ctx shapes block data accumulated e=ok (.Ok (),next,out)) :
    Nonempty (BetaCalls ctx shapes block data accumulated out e next) := by
  unfold kernel.charge_beta at actual
  simp only [entry_call data.factors 0#usize (by decide),
    entry_call data.factors 7#usize (by decide),
    entry_call data.factors 8#usize (by decide),
    entry_call data.factors 9#usize (by decide),
    entry_call data.weights 1#usize (by decide),bind_tc_ok] at actual
  obtain ⟨f0,zero,actual⟩ := ResultFacts.bind_success _ _ _ actual
  obtain ⟨longitudinal,surfaceL,actual⟩ := ResultFacts.bind_success _ _ _ actual
  obtain ⟨⟨returned,c1,f1⟩,addL,actual⟩ := ResultFacts.bind_success _ _ _ actual
  simp only [uncurry_apply_pair] at actual
  cases returned with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
  | Ok successfulUnit =>
    cases successfulUnit
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok] at actual
    obtain ⟨⟨returned,c2⟩,derivativeV,actual⟩ := ResultFacts.bind_success _ _ _ actual
    simp only [uncurry_apply_pair] at actual
    cases returned with
    | Err error =>
      simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
    | Ok vprime =>
      simp only [bind_tc_ok] at actual
      obtain ⟨⟨returned,c3,f2⟩,addVprime,actual⟩ := ResultFacts.bind_success _ _ _ actual
      simp only [uncurry_apply_pair] at actual
      cases returned with
      | Err error =>
        simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
      | Ok successfulUnit =>
        cases successfulUnit
        simp only [bind_tc_ok] at actual
        obtain ⟨⟨returned,c4,f3⟩,addW,actual⟩ := ResultFacts.bind_success _ _ _ actual
        simp only [uncurry_apply_pair] at actual
        cases returned with
        | Err error =>
          simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
        | Ok successfulUnit =>
          cases successfulUnit
          simp only [bind_tc_ok] at actual
          obtain ⟨⟨returned,c5,flux⟩,addZ,actual⟩ := ResultFacts.bind_success _ _ _ actual
          simp only [uncurry_apply_pair] at actual
          cases returned with
          | Err error =>
            simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
          | Ok successfulUnit =>
            cases successfulUnit
            simp only [bind_tc_ok] at actual
            obtain ⟨⟨returned,c6⟩,square,actual⟩ := ResultFacts.bind_success _ _ _ actual
            simp only [uncurry_apply_pair] at actual
            cases returned with
            | Err error =>
              simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
            | Ok moment =>
              simp only [bind_tc_ok] at actual
              obtain ⟨⟨returned,c7⟩,multiply,actual⟩ := ResultFacts.bind_success _ _ _ actual
              simp only [uncurry_apply_pair] at actual
              cases returned with
              | Err error =>
                simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
              | Ok weighted =>
                simp only [bind_tc_ok] at actual
                obtain ⟨⟨returned,c8,sum⟩,positive,actual⟩ := ResultFacts.bind_success _ _ _ actual
                simp only [uncurry_apply_pair] at actual
                cases returned with
                | Err error =>
                  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
                | Ok successfulUnit =>
                  cases successfulUnit
                  simp only [bind_tc_ok] at actual
                  cases actual
                  exact ⟨{
                    f0,longitudinal,f1,vprime,f2,f3,flux,moment,
                    weighted,sum,c1,c2,c3,c4,c5,c6,
                    c7,zero,surfaceL,addL,derivativeV,addVprime,addW,addZ,
                    square,multiply,positive,outcome := rfl
                  }⟩

structure TransverseACalls (ctx : Context) (shapes : kernel.ElementShapes) (block : kernel.BlockValues)
    (data : kernel.ModeData) (accumulated out : kernel.Accumulated) (e : Usize) (next : Context) where
  f0 : Flux
  transverse : Raw
  f1 : Flux
  bprime : Raw
  f2 : Flux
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
  zero : polynomial.flux_zero=ok f0
  surfaceT : kernel.surface_polynomial block.transverse=ok transverse
  addT : polynomial.add_flux { ctx with stage := .Flux } f0 transverse (entry data.factors ⟨10,by decide⟩) false=ok (.Ok (),c1,f1)
  derivativeB : polynomial.derivative c1 shapes.b e=ok (.Ok bprime,c2)
  addBprime : polynomial.add_flux c2 f1 bprime (entry data.factors ⟨11,by decide⟩) true=ok (.Ok (),c3,f2)
  addZB : polynomial.add_flux c3 f2 shapes.zb (entry data.factors ⟨0,by decide⟩) false=ok (.Ok (),c4,flux)
  square : polynomial.square { c4 with stage := .Moments } flux e=ok (.Ok moment,c5)
  multiply : arithmetic.Context.mul_nat 160#usize c5 moment (entry data.weights ⟨2,by decide⟩)=ok (.Ok weighted,c6)
  positive : kernel.add_positive c6 accumulated.momentum weighted=ok (.Ok (),next,sum)
  outcome : out={ accumulated with momentum := sum }

theorem transverse_a_calls (ctx : Context) (shapes : kernel.ElementShapes) (block : kernel.BlockValues)
    (data : kernel.ModeData) (accumulated out : kernel.Accumulated) (e : Usize) (next : Context)
    (actual : kernel.charge_transverse_a ctx shapes block data accumulated e=ok (.Ok (),next,out)) :
    Nonempty (TransverseACalls ctx shapes block data accumulated out e next) := by
  unfold kernel.charge_transverse_a at actual
  simp only [entry_call data.factors 0#usize (by decide),
    entry_call data.factors 10#usize (by decide),
    entry_call data.factors 11#usize (by decide),
    entry_call data.weights 2#usize (by decide),bind_tc_ok] at actual
  obtain ⟨f0,zero,actual⟩ := ResultFacts.bind_success _ _ _ actual
  obtain ⟨transverse,surfaceT,actual⟩ := ResultFacts.bind_success _ _ _ actual
  obtain ⟨⟨returned,c1,f1⟩,addT,actual⟩ := ResultFacts.bind_success _ _ _ actual
  simp only [uncurry_apply_pair] at actual
  cases returned with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
  | Ok successfulUnit =>
    cases successfulUnit
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok] at actual
    obtain ⟨⟨returned,c2⟩,derivativeB,actual⟩ := ResultFacts.bind_success _ _ _ actual
    simp only [uncurry_apply_pair] at actual
    cases returned with
    | Err error =>
      simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
    | Ok bprime =>
      simp only [bind_tc_ok] at actual
      obtain ⟨⟨returned,c3,f2⟩,addBprime,actual⟩ := ResultFacts.bind_success _ _ _ actual
      simp only [uncurry_apply_pair] at actual
      cases returned with
      | Err error =>
        simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
      | Ok successfulUnit =>
        cases successfulUnit
        simp only [bind_tc_ok] at actual
        obtain ⟨⟨returned,c4,flux⟩,addZB,actual⟩ := ResultFacts.bind_success _ _ _ actual
        simp only [uncurry_apply_pair] at actual
        cases returned with
        | Err error =>
          simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
        | Ok successfulUnit =>
          cases successfulUnit
          simp only [bind_tc_ok] at actual
          obtain ⟨⟨returned,c5⟩,square,actual⟩ := ResultFacts.bind_success _ _ _ actual
          simp only [uncurry_apply_pair] at actual
          cases returned with
          | Err error =>
            simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
          | Ok moment =>
            simp only [bind_tc_ok] at actual
            obtain ⟨⟨returned,c6⟩,multiply,actual⟩ := ResultFacts.bind_success _ _ _ actual
            simp only [uncurry_apply_pair] at actual
            cases returned with
            | Err error =>
              simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
            | Ok weighted =>
              simp only [bind_tc_ok] at actual
              obtain ⟨⟨returned,c7,sum⟩,positive,actual⟩ := ResultFacts.bind_success _ _ _ actual
              simp only [uncurry_apply_pair] at actual
              cases returned with
              | Err error =>
                simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
              | Ok successfulUnit =>
                cases successfulUnit
                simp only [bind_tc_ok] at actual
                cases actual
                exact ⟨{
                  f0,transverse,f1,bprime,f2,flux,moment,weighted,
                  sum,c1,c2,c3,c4,c5,c6,zero,
                  surfaceT,addT,derivativeB,addBprime,addZB,square,multiply,positive,
                  outcome := rfl
                }⟩

structure TransverseBCalls (ctx : Context) (shapes : kernel.ElementShapes)
    (data : kernel.ModeData) (accumulated out : kernel.Accumulated) (e : Usize) (next : Context) where
  f0 : Flux
  rateB : Raw
  f1 : Flux
  f2 : Flux
  zbprime : Raw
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
  zero : polynomial.flux_zero=ok f0
  thetaB : polynomial.theta_derivative { ctx with stage := .Flux } shapes.b=ok (.Ok rateB,c1)
  addRateB : polynomial.add_flux c1 f0 rateB (entry data.factors ⟨12,by decide⟩) true=ok (.Ok (),c2,f1)
  addB : polynomial.add_flux c2 f1 shapes.b (entry data.factors ⟨13,by decide⟩) true=ok (.Ok (),c3,f2)
  derivativeZB : polynomial.derivative c3 shapes.zb e=ok (.Ok zbprime,c4)
  addZBprime : polynomial.add_flux c4 f2 zbprime (entry data.factors ⟨0,by decide⟩) false=ok (.Ok (),c5,flux)
  square : polynomial.square { c5 with stage := .Moments } flux e=ok (.Ok moment,c6)
  multiply : arithmetic.Context.mul_nat 160#usize c6 moment (entry data.weights ⟨3,by decide⟩)=ok (.Ok weighted,c7)
  positive : kernel.add_positive c7 accumulated.momentum weighted=ok (.Ok (),next,sum)
  outcome : out={ accumulated with momentum := sum }

theorem transverse_b_calls (ctx : Context) (shapes : kernel.ElementShapes)
    (data : kernel.ModeData) (accumulated out : kernel.Accumulated) (e : Usize) (next : Context)
    (actual : kernel.charge_transverse_b ctx shapes data accumulated e=ok (.Ok (),next,out)) :
    Nonempty (TransverseBCalls ctx shapes data accumulated out e next) := by
  unfold kernel.charge_transverse_b at actual
  simp only [entry_call data.factors 0#usize (by decide),
    entry_call data.factors 12#usize (by decide),
    entry_call data.factors 13#usize (by decide),
    entry_call data.weights 3#usize (by decide),bind_tc_ok] at actual
  obtain ⟨f0,zero,actual⟩ := ResultFacts.bind_success _ _ _ actual
  obtain ⟨⟨returned,c1⟩,thetaB,actual⟩ := ResultFacts.bind_success _ _ _ actual
  simp only [uncurry_apply_pair] at actual
  cases returned with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
  | Ok rateB =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok] at actual
    obtain ⟨⟨returned,c2,f1⟩,addRateB,actual⟩ := ResultFacts.bind_success _ _ _ actual
    simp only [uncurry_apply_pair] at actual
    cases returned with
    | Err error =>
      simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
    | Ok successfulUnit =>
      cases successfulUnit
      simp only [bind_tc_ok] at actual
      obtain ⟨⟨returned,c3,f2⟩,addB,actual⟩ := ResultFacts.bind_success _ _ _ actual
      simp only [uncurry_apply_pair] at actual
      cases returned with
      | Err error =>
        simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
      | Ok successfulUnit =>
        cases successfulUnit
        simp only [bind_tc_ok] at actual
        obtain ⟨⟨returned,c4⟩,derivativeZB,actual⟩ := ResultFacts.bind_success _ _ _ actual
        simp only [uncurry_apply_pair] at actual
        cases returned with
        | Err error =>
          simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
        | Ok zbprime =>
          simp only [bind_tc_ok] at actual
          obtain ⟨⟨returned,c5,flux⟩,addZBprime,actual⟩ := ResultFacts.bind_success _ _ _ actual
          simp only [uncurry_apply_pair] at actual
          cases returned with
          | Err error =>
            simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
          | Ok successfulUnit =>
            cases successfulUnit
            simp only [bind_tc_ok] at actual
            obtain ⟨⟨returned,c6⟩,square,actual⟩ := ResultFacts.bind_success _ _ _ actual
            simp only [uncurry_apply_pair] at actual
            cases returned with
            | Err error =>
              simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
            | Ok moment =>
              simp only [bind_tc_ok] at actual
              obtain ⟨⟨returned,c7⟩,multiply,actual⟩ := ResultFacts.bind_success _ _ _ actual
              simp only [uncurry_apply_pair] at actual
              cases returned with
              | Err error =>
                simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
              | Ok weighted =>
                simp only [bind_tc_ok] at actual
                obtain ⟨⟨returned,c8,sum⟩,positive,actual⟩ := ResultFacts.bind_success _ _ _ actual
                simp only [uncurry_apply_pair] at actual
                cases returned with
                | Err error =>
                  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
                | Ok successfulUnit =>
                  cases successfulUnit
                  simp only [bind_tc_ok] at actual
                  cases actual
                  exact ⟨{
                    f0,rateB,f1,f2,zbprime,flux,moment,weighted,
                    sum,c1,c2,c3,c4,c5,c6,c7,
                    zero,thetaB,addRateB,addB,derivativeZB,addZBprime,square,multiply,
                    positive,outcome := rfl
                  }⟩

structure EndpointCalls (ctx : Context) (shapes : kernel.ElementShapes)
    (data : kernel.ModeData) (accumulated out : kernel.Accumulated) (e : Usize) (next : Context) where
  endpointW : Raw
  endpointV : Raw
  endpointB : Raw
  wflux : Flux
  vflux : Flux
  bflux : Flux
  enW : Register 160#usize
  enV : Register 160#usize
  enB : Register 160#usize
  ew : Register 160#usize
  ev : Register 160#usize
  eb : Register 160#usize
  sumW : Register 160#usize
  sumV : Register 160#usize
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
  endpointWCall : polynomial.endpoint { ctx with stage := .Energy } shapes.w=ok (.Ok endpointW,c1)
  endpointVCall : polynomial.endpoint c1 shapes.v=ok (.Ok endpointV,c2)
  endpointBCall : polynomial.endpoint c2 shapes.b=ok (.Ok endpointB,c3)
  promoteW : polynomial.promote c3 endpointW=ok (.Ok wflux,c4)
  promoteV : polynomial.promote c4 endpointV=ok (.Ok vflux,c5)
  promoteB : polynomial.promote c5 endpointB=ok (.Ok bflux,c6)
  squareW : polynomial.square c6 wflux e=ok (.Ok enW,c7)
  squareV : polynomial.square c7 vflux e=ok (.Ok enV,c8)
  squareB : polynomial.square c8 bflux e=ok (.Ok enB,c9)
  multiplyW : arithmetic.Context.mul_nat 160#usize c9 enW (entry data.energy_weights ⟨0,by decide⟩)=ok (.Ok ew,c10)
  multiplyV : arithmetic.Context.mul_nat 160#usize c10 enV (entry data.energy_weights ⟨1,by decide⟩)=ok (.Ok ev,c11)
  multiplyB : arithmetic.Context.mul_nat 160#usize c11 enB (entry data.energy_weights ⟨2,by decide⟩)=ok (.Ok eb,c12)
  positiveW : kernel.add_positive c12 accumulated.energy ew=ok (.Ok (),c13,sumW)
  positiveV : kernel.add_positive c13 sumW ev=ok (.Ok (),c14,sumV)
  positiveB : kernel.add_positive c14 sumV eb=ok (.Ok (),next,sum)
  outcome : out={ accumulated with energy := sum }

theorem endpoint_energy_calls (ctx : Context) (shapes : kernel.ElementShapes)
    (data : kernel.ModeData) (accumulated out : kernel.Accumulated) (e : Usize) (next : Context)
    (actual : kernel.charge_endpoint_energy ctx shapes data accumulated e=ok (.Ok (),next,out)) :
    Nonempty (EndpointCalls ctx shapes data accumulated out e next) := by
  unfold kernel.charge_endpoint_energy at actual
  simp only [entry_call data.energy_weights 0#usize (by decide),
    entry_call data.energy_weights 1#usize (by decide),
    entry_call data.energy_weights 2#usize (by decide),bind_tc_ok] at actual
  obtain ⟨⟨returned,c1⟩,endpointWCall,actual⟩ := ResultFacts.bind_success _ _ _ actual
  simp only [uncurry_apply_pair] at actual
  cases returned with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
  | Ok endpointW =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok] at actual
    obtain ⟨⟨returned,c2⟩,endpointVCall,actual⟩ := ResultFacts.bind_success _ _ _ actual
    simp only [uncurry_apply_pair] at actual
    cases returned with
    | Err error =>
      simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
    | Ok endpointV =>
      simp only [bind_tc_ok] at actual
      obtain ⟨⟨returned,c3⟩,endpointBCall,actual⟩ := ResultFacts.bind_success _ _ _ actual
      simp only [uncurry_apply_pair] at actual
      cases returned with
      | Err error =>
        simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
      | Ok endpointB =>
        simp only [bind_tc_ok] at actual
        obtain ⟨⟨returned,c4⟩,promoteW,actual⟩ := ResultFacts.bind_success _ _ _ actual
        simp only [uncurry_apply_pair] at actual
        cases returned with
        | Err error =>
          simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
        | Ok wflux =>
          simp only [bind_tc_ok] at actual
          obtain ⟨⟨returned,c5⟩,promoteV,actual⟩ := ResultFacts.bind_success _ _ _ actual
          simp only [uncurry_apply_pair] at actual
          cases returned with
          | Err error =>
            simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
          | Ok vflux =>
            simp only [bind_tc_ok] at actual
            obtain ⟨⟨returned,c6⟩,promoteB,actual⟩ := ResultFacts.bind_success _ _ _ actual
            simp only [uncurry_apply_pair] at actual
            cases returned with
            | Err error =>
              simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
            | Ok bflux =>
              simp only [bind_tc_ok] at actual
              obtain ⟨⟨returned,c7⟩,squareW,actual⟩ := ResultFacts.bind_success _ _ _ actual
              simp only [uncurry_apply_pair] at actual
              cases returned with
              | Err error =>
                simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
              | Ok enW =>
                simp only [bind_tc_ok] at actual
                obtain ⟨⟨returned,c8⟩,squareV,actual⟩ := ResultFacts.bind_success _ _ _ actual
                simp only [uncurry_apply_pair] at actual
                cases returned with
                | Err error =>
                  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
                | Ok enV =>
                  simp only [bind_tc_ok] at actual
                  obtain ⟨⟨returned,c9⟩,squareB,actual⟩ := ResultFacts.bind_success _ _ _ actual
                  simp only [uncurry_apply_pair] at actual
                  cases returned with
                  | Err error =>
                    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
                  | Ok enB =>
                    simp only [bind_tc_ok] at actual
                    obtain ⟨⟨returned,c10⟩,multiplyW,actual⟩ := ResultFacts.bind_success _ _ _ actual
                    simp only [uncurry_apply_pair] at actual
                    cases returned with
                    | Err error =>
                      simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
                    | Ok ew =>
                      simp only [bind_tc_ok] at actual
                      obtain ⟨⟨returned,c11⟩,multiplyV,actual⟩ := ResultFacts.bind_success _ _ _ actual
                      simp only [uncurry_apply_pair] at actual
                      cases returned with
                      | Err error =>
                        simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
                      | Ok ev =>
                        simp only [bind_tc_ok] at actual
                        obtain ⟨⟨returned,c12⟩,multiplyB,actual⟩ := ResultFacts.bind_success _ _ _ actual
                        simp only [uncurry_apply_pair] at actual
                        cases returned with
                        | Err error =>
                          simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
                        | Ok eb =>
                          simp only [bind_tc_ok] at actual
                          obtain ⟨⟨returned,c13,sumW⟩,positiveW,actual⟩ := ResultFacts.bind_success _ _ _ actual
                          simp only [uncurry_apply_pair] at actual
                          cases returned with
                          | Err error =>
                            simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
                          | Ok successfulUnit =>
                            cases successfulUnit
                            simp only [bind_tc_ok] at actual
                            obtain ⟨⟨returned,c14,sumV⟩,positiveV,actual⟩ := ResultFacts.bind_success _ _ _ actual
                            simp only [uncurry_apply_pair] at actual
                            cases returned with
                            | Err error =>
                              simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
                            | Ok successfulUnit =>
                              cases successfulUnit
                              simp only [bind_tc_ok] at actual
                              obtain ⟨⟨returned,c15,sum⟩,positiveB,actual⟩ := ResultFacts.bind_success _ _ _ actual
                              simp only [uncurry_apply_pair] at actual
                              cases returned with
                              | Err error =>
                                simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
                              | Ok successfulUnit =>
                                cases successfulUnit
                                simp only [bind_tc_ok] at actual
                                cases actual
                                exact ⟨{
                                  endpointW,endpointV,endpointB,wflux,vflux,bflux,enW,enV,
                                  enB,ew,ev,eb,sumW,sumV,sum,c1,
                                  c2,c3,c4,c5,c6,c7,c8,c9,
                                  c10,c11,c12,c13,c14,endpointWCall,endpointVCall,endpointBCall,
                                  promoteW,promoteV,promoteB,squareW,squareV,squareB,multiplyW,multiplyV,
                                  multiplyB,positiveW,positiveV,positiveB,outcome := rfl
                                }⟩

end Navier.FreeSurfaceResponsePiecewiseChargeSource.FluxCalls
