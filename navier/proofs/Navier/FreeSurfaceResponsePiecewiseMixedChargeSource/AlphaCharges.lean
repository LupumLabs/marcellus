import Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.AlphaCalls
import Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.ScalarCharges
import Navier.FreeSurfaceResponsePiecewiseChargeSource.FluxCharges

/-! The actual mixed alpha polynomial and its complete signed weighted square.
The positive split term is accounted for algebraically before squaring. The
split is bound by its actual successful return, not a supplied flux identity. -/

open Aeneas Aeneas.Std Result
open NavierFreeSurfaceResponsePiecewiseMixedChargeSource

namespace Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.AlphaCharges

open Navier.FreeSurfaceResponsePiecewiseChargeSource
open WordMeaning ReconstructionInterface FluxInterface ShapeReconstruction
open Navier.FreeSurfaceResponseDetailSource.ArrayFacts
open Navier.FreeSurface
open Navier.FreeSurface.PiecewiseCharge
open Navier.FreeSurface.PiecewisePolynomial
open Navier.Semantics.FreeSurfacePolynomialDenotation
open free_surface.response.piecewise_flow.charge

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

noncomputable section

private theorem zero_polynomial (value : Flux)
    (actual : polynomial.flux_zero=ok value) (time : Fin 3) :
    tensorPolynomial value time=0 := by
  rw [CommonCalls.flux_zero_call] at actual
  exact FluxCharges.zero_polynomial value actual time

private theorem surface_polynomial (input : TimeValues) (output : Raw)
    (actual : kernel.surface_polynomial input=ok output) (time : Fin 3) :
    tensorPolynomial output time=Polynomial.C (timeRational input time) := by
  rw [CommonCalls.surface_polynomial_call] at actual
  exact LoadCalls.surface_polynomial_successful input output actual time

private theorem theta_shape (ctx : Context) (input output : Raw) (next : Context)
    (p : Fin 3 → Pieces) (C : ℚ) (element : Fin 9)
    (meaning : ∀ time,tensorPolynomial input time=Polynomial.C C*(p time element))
    (actual : polynomial.theta_derivative ctx input=ok (.Ok output,next)) :
    ∀ time,tensorPolynomial output time=Polynomial.C C*(ratePowers 1 p time element) := by
  rw [CommonCalls.theta_derivative_call] at actual
  exact FluxCharges.theta_shape ctx input output next p C element meaning actual

private theorem derivative_shape (ctx : Context) (input output : Raw) (element : Usize)
    (inside : element.val<9) (next : Context) (p : Fin 3 → Pieces) (C : ℚ)
    (meaning : ∀ time,tensorPolynomial input time=Polynomial.C C*(p time ⟨element.val,inside⟩))
    (actual : polynomial.derivative ctx input element=ok (.Ok output,next)) :
    ∀ time,tensorPolynomial output time=Polynomial.C C*(derivativePieces (p time) ⟨element.val,inside⟩) := by
  rw [CommonCalls.derivative_call] at actual
  exact FluxCharges.derivative_shape ctx input output element inside next p C meaning actual

private theorem times_one_minus_r (ctx : Context) (input : TimeValues) (element : Usize)
    (inside : element.val<9) (output : Raw) (next : Context)
    (actual : kernel.times_one_minus_r ctx input element=ok (.Ok output,next)) (time : Fin 3) :
    tensorPolynomial output time=Polynomial.C (timeRational input time)*
      tailPieces (constants 1) ⟨element.val,inside⟩ := by
  rw [CommonCalls.times_one_minus_r_call] at actual
  exact LoadReconstruction.times_one_minus_r_tail ctx input element inside output next actual time

private theorem add_factor (c : ChartAlgebra.Chart) (mode : Fin 3) (data : kernel.ModeData)
    (meaning : ModeMeaning c mode data) (i : Fin 14) (ctx : Context)
    (initial output : Flux) (input : Raw) (negative : Bool) (next : Context)
    (actual : polynomial.add_flux ctx initial input (entry data.factors i) negative=
      ok (.Ok (),next,output)) (time : Fin 3) :
    tensorPolynomial output time=tensorPolynomial initial time+
      Polynomial.C (if negative then -ChartAlgebra.factor c mode i else ChartAlgebra.factor c mode i)*
        tensorPolynomial input time := by
  rw [CommonCalls.add_flux_call] at actual
  exact FluxCharges.add_factor c mode data meaning i ctx initial output input negative next actual time

private theorem mul_nat_rational (ctx : Context) (left right output : Register 160#usize)
    (next : Context)
    (actual : arithmetic.Context.mul_nat 160#usize ctx left right=ok (.Ok output,next)) :
    (natDenote output : ℚ)=(natDenote left : ℚ)*(natDenote right : ℚ) := by
  rw [CommonCalls.arithmetic_mul_nat_call] at actual
  exact FluxCharges.mul_nat_rational ctx left right output next actual

private theorem positive_rational (ctx : Context) (initial value output : Register 160#usize)
    (next : Context) (actual : kernel.add_positive ctx initial value=ok (.Ok (),next,output)) :
    (natDenote output : ℚ)=(natDenote initial : ℚ)+(natDenote value : ℚ) := by
  rw [CommonCalls.add_positive_call] at actual
  exact FluxCharges.positive_rational ctx initial value output next actual

/-- The literal new moment return, converted through the proved complete
Gram identity. All signed spatial and temporal cross terms remain present. -/
private theorem square_shape (ctx : Context) (input : Flux) (element : Usize)
    (inside : element.val<9) (output : Register 160#usize) (next : Context)
    (p : Fin 3 → Pieces) (K : ℚ)
    (meaning : ∀ time,tensorPolynomial input time=Polynomial.C K*(p time ⟨element.val,inside⟩))
    (actual : polynomial.square ctx input element=ok (.Ok output,next)) :
    (natDenote output : ℚ)=ChartMoments.normDenominator*K^2*elementSquare p ⟨element.val,inside⟩ := by
  have coefficients : tensorRational input=fun i => K*elementTensor p ⟨element.val,inside⟩ i := by
    funext i
    have coefficient := congrArg (fun q : Polynomial ℚ => q.coeff i.2.val) (meaning i.1)
    simpa only [tensorPolynomial,FieldCalls.row_coefficient,Polynomial.coeff_C_mul,
      elementTensor,tensorRational,tensorInteger,rowRational,rowInteger] using coefficient
  have moment := CommonCalls.square_successful ctx input element inside output next actual
  have normalized : (natDenote output : ℚ)/ChartMoments.normDenominator=
      width ⟨element.val,inside⟩*TensorMoments.diagonalSquare (tensorRational input) := by
    rw [moment]
    calc
      _=((ChartMoments.widthWord ⟨element.val,inside⟩ : ℚ)/2^32)*
          (ChartMoments.nativeSquare (tensorRational input)/ChartMoments.spatialNorm) := by
        unfold ChartMoments.normDenominator
        ring
      _=_ := by rw [ChartMoments.width_word,ChartMoments.native_square_normalized]
  rw [TensorMoments.diagonal_square_eq_signed,coefficients,FluxCharges.signed_moment_scale] at normalized
  have nonzero : ChartMoments.normDenominator≠0 := by
    norm_num [ChartMoments.normDenominator,ChartMoments.spatialNorm,ChartMoments.oddScale]
  rw [div_eq_iff nonzero] at normalized
  rw [normalized]
  unfold elementSquare
  ring

theorem alpha_polynomial (ctx : Context) (shapes : kernel.ElementShapes)
    (block : kernel.BlockValues) (split : TimeValues) (data : kernel.ModeData)
    (before after : kernel.Accumulated) (element : Usize) (inside : element.val<9)
    (next : Context) (calls : AlphaCalls.Calls ctx shapes block split data before after element next)
    (c : ChartAlgebra.Chart) (valid : c.Valid) (mode : Fin 3) (b : BlockData) (fractional : U32)
    (rawS rawT : Fin 2 → ℚ) (modeMeaning : ModeMeaning c mode data)
    (blockMeaning : BlockMeaning c mode b fractional block rawS rawT)
    (shapeMeaning : ShapesMeaning b fractional ⟨element.val,inside⟩ shapes)
    (splitCtx splitNext : Context)
    (splitCall : kernel.mixed.split_polynomial splitCtx block=ok (.Ok split,splitNext)) :
    ∀ time,tensorPolynomial calls.flux time=Polynomial.C (shapeDenominator fractional*ChartAlgebra.A c)*
      (PiecewiseMixedCharge.alphaMix b time ⟨element.val,inside⟩) := by
  let C := shapeDenominator fractional
  have nonzero : b.duration≠0 := by
    rw [blockMeaning.duration]
    exact ne_of_gt (c.duration_pos valid)
  have normal : ∀ time,tensorPolynomial calls.normal time=
      Polynomial.C C*constants (affinePowers b.N time) ⟨element.val,inside⟩ := by
    intro time
    rw [surface_polynomial _ _ calls.surfaceN time,blockMeaning.normal,map_mul]
    rfl
  have eta : ∀ time,tensorPolynomial calls.eta time=
      Polynomial.C C*constants (scalarPowers b.eta time) ⟨element.val,inside⟩ := by
    intro time
    rw [surface_polynomial _ _ calls.surfaceEta time,blockMeaning.eta,map_mul]
    rfl
  have splitMeaning := ScalarCharges.split_polynomial_block_successful c mode b fractional block
    rawS rawT blockMeaning splitCtx split splitNext splitCall
  have rawRateV := theta_shape _ _ _ _ b.V C ⟨element.val,inside⟩
    (fun time => (shapeMeaning time).1) calls.thetaV
  have rateV : ∀ time,tensorPolynomial calls.rateV time=
      Polynomial.C C*((b.duration • b.Vt time) ⟨element.val,inside⟩) := by
    intro time
    rw [rawRateV time,FluxCharges.rate_one_physical b.duration nonzero]
    rfl
  have rawRateTail := theta_shape _ _ _ _ (fun time => tailPieces (b.W time)) C ⟨element.val,inside⟩
    (fun time => (shapeMeaning time).2.2.1) calls.thetaTail
  have rateTail : ∀ time,tensorPolynomial calls.rateTail time=
      Polynomial.C C*((b.duration • tailPieces (b.Wt time)) ⟨element.val,inside⟩) := by
    intro time
    rw [rawRateTail time,FluxCharges.rate_one_physical b.duration nonzero,FluxCharges.tail_time_rate]
  have qs : ∀ time,tensorPolynomial calls.qs time=
      Polynomial.C C*((affinePowers rawS time • tailPieces (constants 1)) ⟨element.val,inside⟩) := by
    intro time
    rw [times_one_minus_r _ _ element inside _ _ calls.oneMinusR time,blockMeaning.longitudinal,map_mul]
    simp only [C,Pi.smul_apply,Polynomial.smul_eq_C_mul,mul_assoc]
  have zprime := derivative_shape _ _ _ element inside _ b.Z C
    (fun time => (shapeMeaning time).2.2.2.1) calls.derivativeZ
  intro time
  let u : Fin 8 → Pieces := ![constants (affinePowers b.N time),constants (scalarPowers b.eta time),
    b.duration • b.Vt time,b.V time,b.duration • tailPieces (b.Wt time),
    affinePowers rawS time • tailPieces (constants 1),derivativePieces (b.Z time),tailPieces (b.Z time)]
  have normalized := ChartAlgebra.alpha_block c valid mode b blockMeaning.physical blockMeaning.duration time
    (affinePowers rawS time) (FluxCharges.affine_multiply b.S rawS _ blockMeaning.longitudinal_contact time)
  calc
    tensorPolynomial calls.flux time=
        Polynomial.C C*(ChartAlgebra.alphaNumerator c mode u ⟨element.val,inside⟩)+
          Polynomial.C (ChartAlgebra.factor c mode 1)*tensorPolynomial calls.correction time := by
      rw [add_factor c mode data modeMeaning _ _ _ _ _ _ _ calls.addTailZ time,
        add_factor c mode data modeMeaning _ _ _ _ _ _ _ calls.addZprime time,
        add_factor c mode data modeMeaning _ _ _ _ _ _ _ calls.addQS time,
        add_factor c mode data modeMeaning _ _ _ _ _ _ _ calls.addRateTail time,
        add_factor c mode data modeMeaning _ _ _ _ _ _ _ calls.addV time,
        add_factor c mode data modeMeaning _ _ _ _ _ _ _ calls.addRateV time,
        add_factor c mode data modeMeaning _ _ _ _ _ _ _ calls.addSplit time,
        add_factor c mode data modeMeaning _ _ _ _ _ _ _ calls.addEta time,
        add_factor c mode data modeMeaning _ _ _ _ _ _ _ calls.addN time,
        zero_polynomial _ calls.zero time,normal time,eta time,rateV time,rateTail time,qs time,zprime time,
        (shapeMeaning time).1,(shapeMeaning time).2.2.2.2.1]
      simp [ChartAlgebra.alphaNumerator,u,Pi.smul_apply,Polynomial.smul_eq_C_mul,constants]
      dsimp only [C]
      simp only [show (⟨2,by decide⟩ : Fin 14)=2 by decide,show (⟨3,by decide⟩ : Fin 14)=3 by decide,
        show (⟨4,by decide⟩ : Fin 14)=4 by decide,show (⟨5,by decide⟩ : Fin 14)=5 by decide,
        show (⟨6,by decide⟩ : Fin 14)=6 by decide]
      ring
    _=Polynomial.C (C*ChartAlgebra.A c)*(b.alpha time ⟨element.val,inside⟩)+
        Polynomial.C (ChartAlgebra.factor c mode 1)*Polynomial.C
          (PiecewiseMixedCharge.ChartAlgebra.splitL (C*PiecewiseMixedCharge.betaEta b) time) := by
      rw [FluxCharges.normalized_element c valid C _ _ _ normalized,
        surface_polynomial _ _ calls.surfaceSplit time,splitMeaning]
    _=Polynomial.C (C*ChartAlgebra.A c)*(PiecewiseMixedCharge.alphaMix b time ⟨element.val,inside⟩) := by
      have scaled := congrArg (fun p : Pieces => p ⟨element.val,inside⟩)
        (PiecewiseMixedCharge.ChartAlgebra.alpha_mix_scaled c valid mode b blockMeaning.physical C
          (C*PiecewiseMixedCharge.betaEta b) rfl time)
      simpa only [Pi.smul_apply,Pi.add_apply,Polynomial.smul_eq_C_mul,constants] using scaled.symm

theorem charge_alpha_successful (ctx : Context) (shapes : kernel.ElementShapes)
    (block : kernel.BlockValues) (split : TimeValues) (data : kernel.ModeData)
    (before after : kernel.Accumulated) (element : Usize) (inside : element.val<9) (next : Context)
    (c : ChartAlgebra.Chart) (valid : c.Valid) (mode : Fin 3) (b : BlockData) (fractional : U32)
    (rawS rawT : Fin 2 → ℚ) (modeMeaning : ModeMeaning c mode data)
    (blockMeaning : BlockMeaning c mode b fractional block rawS rawT)
    (shapeMeaning : ShapesMeaning b fractional ⟨element.val,inside⟩ shapes)
    (splitCtx splitNext : Context)
    (splitCall : kernel.mixed.split_polynomial splitCtx block=ok (.Ok split,splitNext))
    (actual : kernel.mixed.charge_alpha ctx shapes block split data before element=ok (.Ok (),next,after)) :
    (natDenote after.momentum : ℚ)=(natDenote before.momentum : ℚ)+
        ChartAlgebra.weight c mode 0*momentumScale c fractional*
          elementSquare (PiecewiseMixedCharge.alphaMix b) ⟨element.val,inside⟩ ∧
      after.kinematic=before.kinematic ∧ after.energy=before.energy := by
  obtain ⟨calls⟩ := AlphaCalls.alpha_calls ctx shapes block split data before after element next actual
  have flux := alpha_polynomial ctx shapes block split data before after element inside next calls
    c valid mode b fractional rawS rawT modeMeaning blockMeaning shapeMeaning splitCtx splitNext splitCall
  have moment := square_shape _ calls.flux element inside calls.moment _ (PiecewiseMixedCharge.alphaMix b)
    (shapeDenominator fractional*ChartAlgebra.A c) flux calls.square
  have multiplied := mul_nat_rational _ calls.moment _ calls.weighted _ calls.multiply
  rw [modeMeaning.weights] at multiplied
  have added := positive_rational _ before.momentum calls.weighted calls.sum next calls.positive
  rw [calls.outcome]
  refine ⟨?_,rfl,rfl⟩
  change (natDenote calls.sum : ℚ)=_
  rw [added,multiplied,moment]
  unfold momentumScale
  simp only [show (⟨0,by decide⟩ : Fin 4)=0 by decide]
  ring

/-- charge_alpha receives only the base accumulator. Updating that base in
the actual surrounding mixed record preserves its independent normal sum. -/
theorem charge_alpha_mixed_successful (ctx : Context) (shapes : kernel.ElementShapes)
    (block : kernel.BlockValues) (split : TimeValues) (data : kernel.ModeData)
    (before : kernel.mixed.MixedAccumulated) (after : kernel.Accumulated)
    (element : Usize) (inside : element.val<9) (next : Context)
    (c : ChartAlgebra.Chart) (valid : c.Valid) (mode : Fin 3) (b : BlockData) (fractional : U32)
    (rawS rawT : Fin 2 → ℚ) (modeMeaning : ModeMeaning c mode data)
    (blockMeaning : BlockMeaning c mode b fractional block rawS rawT)
    (shapeMeaning : ShapesMeaning b fractional ⟨element.val,inside⟩ shapes)
    (splitCtx splitNext : Context)
    (splitCall : kernel.mixed.split_polynomial splitCtx block=ok (.Ok split,splitNext))
    (actual : kernel.mixed.charge_alpha ctx shapes block split data before.base element=ok (.Ok (),next,after)) :
    let output : kernel.mixed.MixedAccumulated := {before with base:=after}
    (natDenote output.base.momentum : ℚ)=(natDenote before.base.momentum : ℚ)+
        ChartAlgebra.weight c mode 0*momentumScale c fractional*
          elementSquare (PiecewiseMixedCharge.alphaMix b) ⟨element.val,inside⟩ ∧
      output.base.kinematic=before.base.kinematic ∧ output.base.energy=before.base.energy ∧
        output.normal=before.normal := by
  have result := charge_alpha_successful ctx shapes block split data before.base after element inside next
    c valid mode b fractional rawS rawT modeMeaning blockMeaning shapeMeaning splitCtx splitNext splitCall actual
  exact ⟨result.1,result.2.1,result.2.2,rfl⟩

end
end Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.AlphaCharges

/-- info: 'Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.AlphaCharges.alpha_polynomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.AlphaCharges.alpha_polynomial

/-- info: 'Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.AlphaCharges.charge_alpha_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.AlphaCharges.charge_alpha_successful

/-- info: 'Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.AlphaCharges.charge_alpha_mixed_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.AlphaCharges.charge_alpha_mixed_successful
