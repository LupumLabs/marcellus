import Navier.FreeSurfaceResponsePiecewiseChargeSource.LoadReconstruction
import Navier.FreeSurfaceResponsePiecewiseChargeSource.FluxInterface
import Navier.FreeSurfaceResponsePiecewiseChargeSource.FluxCalls

/-! Exact signed flux polynomials and weighted charge mutations from actual
emitted successful calls. The complete producer constructs local graph meanings. -/
open Aeneas Aeneas.Std Result WP
open NavierFreeSurfaceResponsePiecewiseChargeSource

namespace Navier.FreeSurfaceResponsePiecewiseChargeSource.FluxCharges
open WordMeaning ReconstructionInterface FluxInterface ShapeReconstruction
open Navier.FreeSurfaceResponseDetailSource.ArrayFacts
open free_surface.response.piecewise_flow.charge
open Navier.FreeSurface.PiecewiseCharge
open Navier.FreeSurface.PiecewisePolynomial
open Navier.Semantics.FreeSurfacePolynomialDenotation

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

noncomputable section

private def fluxZero : Flux := Array.repeat 3#usize
  (Array.repeat 10#usize (free_surface.response.residual.arithmetic.Integer.ZERO 160#usize))

private theorem flux_zero_call : polynomial.flux_zero=ok fluxZero := by
  unfold polynomial.flux_zero fluxZero free_surface.response.residual.arithmetic.Integer.ZERO reference.Register.ZERO
  rfl

theorem zero_polynomial (value : Flux) (actual : polynomial.flux_zero=ok value) (t : Fin 3) :
    tensorPolynomial value t=0 := by
  rw [flux_zero_call] at actual
  cases actual
  apply FieldCalls.row_polynomial_zero
  intro i
  simp only [rowRational,rowInteger,fluxZero,entry_repeat,ArithmeticFacts.verified.zero,Int.cast_zero]

theorem increments_smul (r : ℚ) (p : Pieces) : increments (r • p)=fun e => r*increments p e := by
  funext e
  change width e*Navier.Semantics.FreeSurfacePolynomial.moment (r • p e)=r*increments p e
  rw [moment_smul]
  unfold increments
  ring

theorem cumulative_mul (r : ℚ) (f : Fin 9 → ℚ) (n : ℕ) :
    cumulative (fun e => r*f e) n=r*cumulative f n := by
  unfold cumulative
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  split_ifs <;> ring

theorem forward_smul (r : ℚ) (p : Pieces) : forwardPieces (r • p)=r • forwardPieces p := by
  funext e
  change primitive (width e) (cumulative (increments (r • p)) e.val) (r • p e)=
    r • primitive (width e) (cumulative (increments p) e.val) (p e)
  rw [increments_smul,cumulative_mul]
  unfold primitive
  rw [forwardRat_smul]
  simp only [smul_add,Polynomial.smul_eq_C_mul,map_mul]
  ring

theorem forward_zero : forwardPieces 0=0 := by
  simpa only [zero_smul] using forward_smul 0 (0 : Pieces)

theorem tail_smul (r : ℚ) (p : Pieces) : tailPieces (r • p)=r • tailPieces p := by
  change constants (∑ e,increments (r • p) e)-forwardPieces (r • p)=
    r • (constants (∑ e,increments p e)-forwardPieces p)
  rw [increments_smul,←Finset.mul_sum,forward_smul,←ChartAlgebra.constants_smul,smul_sub]

theorem tail_zero : tailPieces 0=0 := by
  simpa only [zero_smul] using tail_smul 0 (0 : Pieces)

theorem rate_one_physical (D : ℚ) (nonzero : D≠0) (p : Fin 3 → Pieces) (t : Fin 3) :
    ratePowers 1 p t=D • ratePowers D p t := by
  have cancel2 : D*(2/D)=2 := by field_simp
  fin_cases t <;> simp [ratePowers,smul_smul,nonzero,cancel2]

theorem tail_time_rate (b : BlockData) (t : Fin 3) :
    ratePowers b.duration (fun i => tailPieces (b.W i)) t=tailPieces (b.Wt t) := by
  fin_cases t <;> simp [ratePowers,BlockData.W,BlockData.Wt,BlockData.Vt,
    forward_smul,tail_smul,forward_zero,tail_zero]

theorem theta_shape (ctx : Context) (value out : Raw) (next : Context) (p : Fin 3 → Pieces)
    (C : ℚ) (e : Fin 9) (input : ∀ t,tensorPolynomial value t=Polynomial.C C*(p t e))
    (actual : polynomial.theta_derivative ctx value=ok (.Ok out,next)) :
    ∀ t,tensorPolynomial out t=Polynomial.C C*(ratePowers 1 p t e) := by
  intro t
  rw [PolynomialOps.Verified.theta_rows ctx value out next actual t]
  fin_cases t <;> norm_num [ratePowers,input,Pi.smul_apply,Polynomial.smul_eq_C_mul]
  ring_nf
  congr 3

theorem derivative_shape (ctx : Context) (value out : Raw) (element : Usize) (inside : element.val < 9)
    (next : Context) (p : Fin 3 → Pieces) (C : ℚ)
    (input : ∀ t,tensorPolynomial value t=Polynomial.C C*(p t ⟨element.val,inside⟩))
    (actual : polynomial.derivative ctx value element=ok (.Ok out,next)) :
    ∀ t,tensorPolynomial out t=Polynomial.C C*(derivativePieces (p t) ⟨element.val,inside⟩) := by
  intro t
  rw [PolynomialOps.Verified.derivative_t9 ctx value out element inside next actual t,input t]
  simp only [Polynomial.derivative_C_mul,derivativePieces]
  ring

theorem add_factor (c : ChartAlgebra.Chart) (mode : Fin 3) (data : kernel.ModeData)
    (meaning : ModeMeaning c mode data) (i : Fin 14) (ctx : Context) (initial out : Flux) (value : Raw)
    (negative : Bool) (next : Context)
    (actual : polynomial.add_flux ctx initial value (entry data.factors i) negative=ok (.Ok (),next,out)) (t : Fin 3) :
    tensorPolynomial out t=tensorPolynomial initial t+
      Polynomial.C (if negative then -ChartAlgebra.factor c mode i else ChartAlgebra.factor c mode i)*tensorPolynomial value t := by
  rw [PolynomialOps.Verified.add_flux ctx initial out value _ negative next actual t]
  rw [PolynomialOps.signedMultiplier,meaning.factors]

theorem unnormalize {E : Type*} [AddCommGroup E] [Module ℚ E] (A : ℚ) (nonzero : A≠0) (p q : E)
    (normalized : A⁻¹ • p=q) : p=A • q := by
  have scaled := congrArg (fun x : E => A • x) normalized
  simpa only [smul_smul,mul_inv_cancel₀ nonzero,one_smul] using scaled

theorem signed_moment_scale (K : ℚ) (a : TensorMoments.Index → ℚ) :
    TensorMoments.signedMoment (fun i => K*a i) (fun i => K*a i)=K^2*TensorMoments.signedMoment a a := by
  unfold TensorMoments.signedMoment
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem square_shape (ctx : Context) (value : Flux) (element : Usize) (inside : element.val < 9)
    (out : Register 160#usize) (next : Context) (p : Fin 3 → Pieces) (K : ℚ)
    (input : ∀ t,tensorPolynomial value t=Polynomial.C K*(p t ⟨element.val,inside⟩))
    (actual : polynomial.square ctx value element=ok (.Ok out,next)) :
    (natDenote out : ℚ)=ChartMoments.normDenominator*K^2*elementSquare p ⟨element.val,inside⟩ := by
  have coefficients : tensorRational value=fun i => K*elementTensor p ⟨element.val,inside⟩ i := by
    funext i
    have coefficient := congrArg (fun q : Polynomial ℚ => q.coeff i.2.val) (input i.1)
    simpa only [tensorPolynomial,FieldCalls.row_coefficient,Polynomial.coeff_C_mul,elementTensor,tensorRational,tensorInteger,rowRational,rowInteger] using coefficient
  have meaning := MomentResults.square_normalized ctx value element inside out next actual
  rw [TensorMoments.diagonal_square_eq_signed,coefficients,signed_moment_scale] at meaning
  have nonzero : ChartMoments.normDenominator≠0 := by norm_num [ChartMoments.normDenominator,ChartMoments.spatialNorm,ChartMoments.oddScale]
  rw [div_eq_iff nonzero] at meaning
  rw [meaning]
  unfold elementSquare
  ring


theorem affine_multiply (f g : Fin 2 → ℚ) (r : ℚ) (contact : ∀ side,f side=r*g side) (t : Fin 3) :
    affinePowers f t=r*affinePowers g t := by
  fin_cases t <;> simp [affinePowers,contact,mul_sub]

theorem normalized_element (c : ChartAlgebra.Chart) (valid : c.Valid) (C : ℚ) (e : Fin 9)
    (numerator field : Pieces) (normalized : (ChartAlgebra.A c)⁻¹ • numerator=field) :
    Polynomial.C C*numerator e=Polynomial.C (C*ChartAlgebra.A c)*field e := by
  rw [unnormalize _ (ne_of_gt (ChartAlgebra.A_pos c valid)) _ _ normalized]
  simp only [Pi.smul_apply,Polynomial.smul_eq_C_mul,map_mul,mul_assoc]

theorem mul_nat_rational (ctx : Context) (left right out : Register 160#usize) (next : Context)
    (actual : arithmetic.Context.mul_nat 160#usize ctx left right=ok (.Ok out,next)) :
    (natDenote out : ℚ)=(natDenote left : ℚ)*(natDenote right : ℚ) := by
  exact_mod_cast ArithmeticFacts.verified.mul_nat 160#usize ctx left right out next actual

theorem positive_rational (ctx : Context) (initial value out : Register 160#usize) (next : Context)
    (actual : kernel.add_positive ctx initial value=ok (.Ok (),next,out)) :
    (natDenote out : ℚ)=(natDenote initial : ℚ)+(natDenote value : ℚ) := by
  exact_mod_cast FluxCalls.add_positive_successful ctx initial value out next actual

theorem momentum_from_calls (c : ChartAlgebra.Chart) (mode : Fin 3) (b : BlockData) (fractional : U32)
    (element : Usize) (inside : element.val < 9) (component : Fin 4) (data : kernel.ModeData)
    (modeMeaning : ModeMeaning c mode data) (before after : kernel.Accumulated)
    (squareContext multiplyContext positiveContext next : Context) (flux : Flux)
    (moment weighted sum : Register 160#usize)
    (polynomialMeaning : ∀ t,tensorPolynomial flux t=Polynomial.C (shapeDenominator fractional*ChartAlgebra.A c)*
      (blockFlux b component t ⟨element.val,inside⟩))
    (squareCall : polynomial.square squareContext flux element=ok (.Ok moment,multiplyContext))
    (multiplyCall : arithmetic.Context.mul_nat 160#usize multiplyContext moment (entry data.weights component)=ok (.Ok weighted,positiveContext))
    (positiveCall : kernel.add_positive positiveContext before.momentum weighted=ok (.Ok (),next,sum))
    (outcome : after={ before with momentum := sum }) :
    MomentumStep c mode b fractional ⟨element.val,inside⟩ component before after := by
  have momentMeaning := square_shape squareContext flux element inside moment multiplyContext (blockFlux b component)
    (shapeDenominator fractional*ChartAlgebra.A c) polynomialMeaning squareCall
  have multiplied := mul_nat_rational multiplyContext moment _ weighted positiveContext multiplyCall
  rw [modeMeaning.weights] at multiplied
  have added := positive_rational positiveContext before.momentum weighted sum next positiveCall
  rw [outcome]
  refine ⟨?_,rfl,rfl⟩
  change (natDenote sum : ℚ)=_
  rw [added,multiplied,momentMeaning]
  unfold momentumScale
  ring

theorem endpoint_shape (ctx : Context) (value out : Raw) (next : Context) (p : Fin 3 → Pieces)
    (C : ℚ) (e : Fin 9) (input : ∀ t,tensorPolynomial value t=Polynomial.C C*(p t e))
    (actual : polynomial.endpoint ctx value=ok (.Ok out,next)) :
    ∀ t,tensorPolynomial out t=Polynomial.C C*(endpointField p t e) := by
  intro t
  rw [PolynomialOps.Verified.endpoint ctx value out next actual t]
  by_cases same : t=0
  · subst t
    simp [endpointField,input,Finset.sum_apply,Finset.mul_sum]
  · have notZero : t.val≠0 := by intro eq; exact same (Fin.ext eq)
    simp only [if_neg notZero,endpointField,if_neg same,Pi.zero_apply,mul_zero]

theorem charge_endpoint_energy_successful (ctx : Context) (shapes : kernel.ElementShapes)
    (data : kernel.ModeData) (before after : kernel.Accumulated) (element : Usize)
    (inside : element.val < 9) (next : Context) (c : ChartAlgebra.Chart) (mode : Fin 3)
    (b : BlockData) (fractional : U32) (modeMeaning : ModeMeaning c mode data)
    (shapeMeaning : ShapesMeaning b fractional ⟨element.val,inside⟩ shapes)
    (actual : kernel.charge_endpoint_energy ctx shapes data before element=ok (.Ok (),next,after)) :
    EnergyStep c mode b fractional ⟨element.val,inside⟩ before after := by
  obtain ⟨calls⟩ := FluxCalls.endpoint_energy_calls ctx shapes data before after element next actual
  let C := shapeDenominator fractional
  have ew := endpoint_shape _ _ _ _ b.W C ⟨element.val,inside⟩ (fun t => (shapeMeaning t).2.1) calls.endpointWCall
  have ev := endpoint_shape _ _ _ _ b.V C ⟨element.val,inside⟩ (fun t => (shapeMeaning t).1) calls.endpointVCall
  have eb := endpoint_shape _ _ _ _ b.rotation C ⟨element.val,inside⟩ (fun t => (shapeMeaning t).2.2.2.2.2.1) calls.endpointBCall
  have wf := fun t => (PolynomialOps.Verified.promote _ _ _ _ calls.promoteW t).trans (ew t)
  have vf := fun t => (PolynomialOps.Verified.promote _ _ _ _ calls.promoteV t).trans (ev t)
  have bf := fun t => (PolynomialOps.Verified.promote _ _ _ _ calls.promoteB t).trans (eb t)
  have wm := square_shape _ _ element inside _ _ (endpointField b.W) C wf calls.squareW
  have vm := square_shape _ _ element inside _ _ (endpointField b.V) C vf calls.squareV
  have bm := square_shape _ _ element inside _ _ (endpointField b.rotation) C bf calls.squareB
  have mw := mul_nat_rational _ _ _ _ _ calls.multiplyW
  have mv := mul_nat_rational _ _ _ _ _ calls.multiplyV
  have mb := mul_nat_rational _ _ _ _ _ calls.multiplyB
  rw [modeMeaning.energy,wm] at mw
  rw [modeMeaning.energy,vm] at mv
  rw [modeMeaning.energy,bm] at mb
  have aw := positive_rational _ _ _ _ _ calls.positiveW
  have av := positive_rational _ _ _ _ _ calls.positiveV
  have ab := positive_rational _ _ _ _ _ calls.positiveB
  rw [calls.outcome]
  refine ⟨?_,rfl,rfl⟩
  change (natDenote calls.sum : ℚ)=_
  rw [ab,av,aw,mw,mv,mb]
  norm_num [energyScale,C,Fin.sum_univ_succ,ChartAlgebra.row3,endpointSquare]
  ring

theorem beta_polynomial (ctx : Context) (shapes : kernel.ElementShapes) (block : kernel.BlockValues)
    (data : kernel.ModeData) (before after : kernel.Accumulated) (element : Usize) (inside : element.val < 9)
    (next : Context) (calls : FluxCalls.BetaCalls ctx shapes block data before after element next)
    (c : ChartAlgebra.Chart) (valid : c.Valid) (mode : Fin 3) (b : BlockData) (fractional : U32)
    (rawS rawT : Fin 2 → ℚ) (modeMeaning : ModeMeaning c mode data)
    (blockMeaning : BlockMeaning c mode b fractional block rawS rawT)
    (shapeMeaning : ShapesMeaning b fractional ⟨element.val,inside⟩ shapes) :
    ∀ t,tensorPolynomial calls.flux t=Polynomial.C (shapeDenominator fractional*ChartAlgebra.A c)*(b.beta t ⟨element.val,inside⟩) := by
  let C := shapeDenominator fractional
  have load : ∀ t,tensorPolynomial calls.longitudinal t=Polynomial.C C*constants (affinePowers rawS t) ⟨element.val,inside⟩ := by
    intro t
    rw [LoadCalls.surface_polynomial_successful _ _ calls.surfaceL t,blockMeaning.longitudinal,map_mul]
    rfl
  have vprime := derivative_shape _ _ _ element inside _ b.V C (fun t => (shapeMeaning t).1) calls.derivativeV
  intro t
  let u : Fin 4 → Pieces := ![constants (affinePowers rawS t),derivativePieces (b.V t),b.W t,b.Z t]
  have normalized := ChartAlgebra.beta_block c valid mode b blockMeaning.physical t (affinePowers rawS t)
    (affine_multiply b.S rawS _ blockMeaning.longitudinal_contact t)
  calc
    tensorPolynomial calls.flux t=Polynomial.C C*(ChartAlgebra.betaNumerator c mode u ⟨element.val,inside⟩) := by
      rw [add_factor c mode data modeMeaning _ _ _ _ _ _ _ calls.addZ t,
        add_factor c mode data modeMeaning _ _ _ _ _ _ _ calls.addW t,
        add_factor c mode data modeMeaning _ _ _ _ _ _ _ calls.addVprime t,
        add_factor c mode data modeMeaning _ _ _ _ _ _ _ calls.addL t,
        zero_polynomial _ calls.zero t,load t,vprime t,(shapeMeaning t).2.1,(shapeMeaning t).2.2.2.1]
      simp [ChartAlgebra.betaNumerator,u,Pi.smul_apply,Polynomial.smul_eq_C_mul,constants]
      dsimp only [C]
      simp only [show (⟨7,by decide⟩ : Fin 14)=7 by decide,show (⟨8,by decide⟩ : Fin 14)=8 by decide,show (⟨9,by decide⟩ : Fin 14)=9 by decide]
      ring
    _=Polynomial.C (C*ChartAlgebra.A c)*(b.beta t ⟨element.val,inside⟩) :=
      normalized_element c valid C _ _ _ normalized

theorem transverse_a_polynomial (ctx : Context) (shapes : kernel.ElementShapes) (block : kernel.BlockValues)
    (data : kernel.ModeData) (before after : kernel.Accumulated) (element : Usize) (inside : element.val < 9)
    (next : Context) (calls : FluxCalls.TransverseACalls ctx shapes block data before after element next)
    (c : ChartAlgebra.Chart) (valid : c.Valid) (mode : Fin 3) (b : BlockData) (fractional : U32)
    (rawS rawT : Fin 2 → ℚ) (modeMeaning : ModeMeaning c mode data)
    (blockMeaning : BlockMeaning c mode b fractional block rawS rawT)
    (shapeMeaning : ShapesMeaning b fractional ⟨element.val,inside⟩ shapes) :
    ∀ t,tensorPolynomial calls.flux t=Polynomial.C (shapeDenominator fractional*ChartAlgebra.A c)*(b.fluxA t ⟨element.val,inside⟩) := by
  let C := shapeDenominator fractional
  have load : ∀ t,tensorPolynomial calls.transverse t=Polynomial.C C*constants (affinePowers rawT t) ⟨element.val,inside⟩ := by
    intro t
    rw [LoadCalls.surface_polynomial_successful _ _ calls.surfaceT t,blockMeaning.transverse,map_mul]
    rfl
  have bprime := derivative_shape _ _ _ element inside _ b.rotation C
    (fun t => (shapeMeaning t).2.2.2.2.2.1) calls.derivativeB
  intro t
  let u : Fin 3 → Pieces := ![constants (affinePowers rawT t),derivativePieces (b.rotation t),b.ZB t]
  have normalized := ChartAlgebra.transverseA_block c valid mode b blockMeaning.physical t (affinePowers rawT t)
    (affine_multiply b.gt rawT _ blockMeaning.transverse_contact t)
  calc
    tensorPolynomial calls.flux t=Polynomial.C C*(ChartAlgebra.transverseANumerator c mode u ⟨element.val,inside⟩) := by
      rw [add_factor c mode data modeMeaning _ _ _ _ _ _ _ calls.addZB t,
        add_factor c mode data modeMeaning _ _ _ _ _ _ _ calls.addBprime t,
        add_factor c mode data modeMeaning _ _ _ _ _ _ _ calls.addT t,
        zero_polynomial _ calls.zero t,load t,bprime t,(shapeMeaning t).2.2.2.2.2.2]
      simp [ChartAlgebra.transverseANumerator,u,Pi.smul_apply,Polynomial.smul_eq_C_mul,constants]
      dsimp only [C]
      simp only [show (⟨10,by decide⟩ : Fin 14)=10 by decide,show (⟨11,by decide⟩ : Fin 14)=11 by decide]
      ring
    _=Polynomial.C (C*ChartAlgebra.A c)*(b.fluxA t ⟨element.val,inside⟩) :=
      normalized_element c valid C _ _ _ normalized

theorem transverse_b_polynomial (ctx : Context) (shapes : kernel.ElementShapes)
    (data : kernel.ModeData) (before after : kernel.Accumulated) (element : Usize) (inside : element.val < 9)
    (next : Context) (calls : FluxCalls.TransverseBCalls ctx shapes data before after element next)
    (c : ChartAlgebra.Chart) (valid : c.Valid) (mode : Fin 3) (b : BlockData) (fractional : U32)
    (physical : b.physical=c.physical mode) (duration : b.duration=c.duration)
    (modeMeaning : ModeMeaning c mode data) (shapeMeaning : ShapesMeaning b fractional ⟨element.val,inside⟩ shapes) :
    ∀ t,tensorPolynomial calls.flux t=Polynomial.C (shapeDenominator fractional*ChartAlgebra.A c)*(b.fluxB t ⟨element.val,inside⟩) := by
  let C := shapeDenominator fractional
  have nonzero : b.duration≠0 := by rw [duration]; exact ne_of_gt (c.duration_pos valid)
  have rateB := theta_shape _ _ _ _ b.rotation C ⟨element.val,inside⟩
    (fun t => (shapeMeaning t).2.2.2.2.2.1) calls.thetaB
  have rate : ∀ t,tensorPolynomial calls.rateB t=Polynomial.C C*((b.duration • b.Bt t) ⟨element.val,inside⟩) := by
    intro t
    rw [rateB t,rate_one_physical b.duration nonzero]
    rfl
  have zprime := derivative_shape _ _ _ element inside _ b.ZB C
    (fun t => (shapeMeaning t).2.2.2.2.2.2) calls.derivativeZB
  intro t
  let u : Fin 3 → Pieces := ![b.duration • b.Bt t,b.rotation t,derivativePieces (b.ZB t)]
  have normalized := ChartAlgebra.transverseB_block c valid mode b physical duration t
  calc
    tensorPolynomial calls.flux t=Polynomial.C C*(ChartAlgebra.transverseBNumerator c mode u ⟨element.val,inside⟩) := by
      rw [add_factor c mode data modeMeaning _ _ _ _ _ _ _ calls.addZBprime t,
        add_factor c mode data modeMeaning _ _ _ _ _ _ _ calls.addB t,
        add_factor c mode data modeMeaning _ _ _ _ _ _ _ calls.addRateB t,
        zero_polynomial _ calls.zero t,rate t,zprime t,(shapeMeaning t).2.2.2.2.2.1]
      simp [ChartAlgebra.transverseBNumerator,u,Pi.smul_apply,Polynomial.smul_eq_C_mul]
      dsimp only [C]
      simp only [show (⟨12,by decide⟩ : Fin 14)=12 by decide,show (⟨13,by decide⟩ : Fin 14)=13 by decide]
      ring
    _=Polynomial.C (C*ChartAlgebra.A c)*(b.fluxB t ⟨element.val,inside⟩) :=
      normalized_element c valid C _ _ _ normalized

theorem charge_beta_successful (ctx : Context) (shapes : kernel.ElementShapes) (block : kernel.BlockValues)
    (data : kernel.ModeData) (before after : kernel.Accumulated) (element : Usize) (inside : element.val < 9) (next : Context)
    (c : ChartAlgebra.Chart) (valid : c.Valid) (mode : Fin 3) (b : BlockData) (fractional : U32)
    (rawS rawT : Fin 2 → ℚ) (modeMeaning : ModeMeaning c mode data)
    (blockMeaning : BlockMeaning c mode b fractional block rawS rawT)
    (shapeMeaning : ShapesMeaning b fractional ⟨element.val,inside⟩ shapes)
    (actual : kernel.charge_beta ctx shapes block data before element=ok (.Ok (),next,after)) :
    MomentumStep c mode b fractional ⟨element.val,inside⟩ ⟨1,by decide⟩ before after := by
  obtain ⟨calls⟩ := FluxCalls.beta_calls ctx shapes block data before after element next actual
  have flux := beta_polynomial ctx shapes block data before after element inside next calls
    c valid mode b fractional rawS rawT modeMeaning blockMeaning shapeMeaning
  exact momentum_from_calls c mode b fractional element inside ⟨1,by decide⟩ data modeMeaning before after
    _ _ _ next calls.flux calls.moment calls.weighted calls.sum
    (by simpa only [blockFlux,ChartAlgebra.row4] using flux) calls.square calls.multiply calls.positive calls.outcome

theorem charge_transverse_a_successful (ctx : Context) (shapes : kernel.ElementShapes) (block : kernel.BlockValues)
    (data : kernel.ModeData) (before after : kernel.Accumulated) (element : Usize) (inside : element.val < 9) (next : Context)
    (c : ChartAlgebra.Chart) (valid : c.Valid) (mode : Fin 3) (b : BlockData) (fractional : U32)
    (rawS rawT : Fin 2 → ℚ) (modeMeaning : ModeMeaning c mode data)
    (blockMeaning : BlockMeaning c mode b fractional block rawS rawT)
    (shapeMeaning : ShapesMeaning b fractional ⟨element.val,inside⟩ shapes)
    (actual : kernel.charge_transverse_a ctx shapes block data before element=ok (.Ok (),next,after)) :
    MomentumStep c mode b fractional ⟨element.val,inside⟩ ⟨2,by decide⟩ before after := by
  obtain ⟨calls⟩ := FluxCalls.transverse_a_calls ctx shapes block data before after element next actual
  have flux := transverse_a_polynomial ctx shapes block data before after element inside next calls
    c valid mode b fractional rawS rawT modeMeaning blockMeaning shapeMeaning
  exact momentum_from_calls c mode b fractional element inside ⟨2,by decide⟩ data modeMeaning before after
    _ _ _ next calls.flux calls.moment calls.weighted calls.sum
    (by simpa only [blockFlux,ChartAlgebra.row4] using flux) calls.square calls.multiply calls.positive calls.outcome

theorem charge_transverse_b_successful (ctx : Context) (shapes : kernel.ElementShapes)
    (data : kernel.ModeData) (before after : kernel.Accumulated) (element : Usize) (inside : element.val < 9) (next : Context)
    (c : ChartAlgebra.Chart) (valid : c.Valid) (mode : Fin 3) (b : BlockData) (fractional : U32)
    (physical : b.physical=c.physical mode) (duration : b.duration=c.duration)
    (modeMeaning : ModeMeaning c mode data) (shapeMeaning : ShapesMeaning b fractional ⟨element.val,inside⟩ shapes)
    (actual : kernel.charge_transverse_b ctx shapes data before element=ok (.Ok (),next,after)) :
    MomentumStep c mode b fractional ⟨element.val,inside⟩ ⟨3,by decide⟩ before after := by
  obtain ⟨calls⟩ := FluxCalls.transverse_b_calls ctx shapes data before after element next actual
  have flux := transverse_b_polynomial ctx shapes data before after element inside next calls
    c valid mode b fractional physical duration modeMeaning shapeMeaning
  exact momentum_from_calls c mode b fractional element inside ⟨3,by decide⟩ data modeMeaning before after
    _ _ _ next calls.flux calls.moment calls.weighted calls.sum
    (by simpa only [blockFlux,ChartAlgebra.row4] using flux) calls.square calls.multiply calls.positive calls.outcome


theorem alpha_polynomial (ctx : Context) (shapes : kernel.ElementShapes) (block : kernel.BlockValues)
    (data : kernel.ModeData) (before after : kernel.Accumulated) (element : Usize) (inside : element.val < 9)
    (next : Context) (calls : FluxCalls.AlphaCalls ctx shapes block data before after element next)
    (c : ChartAlgebra.Chart) (valid : c.Valid) (mode : Fin 3) (b : BlockData) (fractional : U32)
    (rawS rawT : Fin 2 → ℚ) (modeMeaning : ModeMeaning c mode data)
    (blockMeaning : BlockMeaning c mode b fractional block rawS rawT)
    (shapeMeaning : ShapesMeaning b fractional ⟨element.val,inside⟩ shapes) :
    ∀ t,tensorPolynomial calls.flux t=Polynomial.C (shapeDenominator fractional*ChartAlgebra.A c)*(b.alpha t ⟨element.val,inside⟩) := by
  let C := shapeDenominator fractional
  have nonzero : b.duration≠0 := by rw [blockMeaning.duration]; exact ne_of_gt (c.duration_pos valid)
  have normal : ∀ t,tensorPolynomial calls.normal t=Polynomial.C C*constants (affinePowers b.N t) ⟨element.val,inside⟩ := by
    intro t
    rw [LoadCalls.surface_polynomial_successful _ _ calls.surfaceN t,blockMeaning.normal,map_mul]
    rfl
  have eta : ∀ t,tensorPolynomial calls.eta t=Polynomial.C C*constants (scalarPowers b.eta t) ⟨element.val,inside⟩ := by
    intro t
    rw [LoadCalls.surface_polynomial_successful _ _ calls.surfaceEta t,blockMeaning.eta,map_mul]
    rfl
  have rawRateV := theta_shape _ _ _ _ b.V C ⟨element.val,inside⟩ (fun t => (shapeMeaning t).1) calls.thetaV
  have rateV : ∀ t,tensorPolynomial calls.rateV t=Polynomial.C C*((b.duration • b.Vt t) ⟨element.val,inside⟩) := by
    intro t
    rw [rawRateV t,rate_one_physical b.duration nonzero]
    rfl
  have rawRateTail := theta_shape _ _ _ _ (fun t => tailPieces (b.W t)) C ⟨element.val,inside⟩
    (fun t => (shapeMeaning t).2.2.1) calls.thetaTail
  have rateTail : ∀ t,tensorPolynomial calls.rateTail t=Polynomial.C C*((b.duration • tailPieces (b.Wt t)) ⟨element.val,inside⟩) := by
    intro t
    rw [rawRateTail t,rate_one_physical b.duration nonzero,tail_time_rate]
  have qs : ∀ t,tensorPolynomial calls.qs t=Polynomial.C C*((affinePowers rawS t • tailPieces (constants 1)) ⟨element.val,inside⟩) := by
    intro t
    rw [LoadReconstruction.times_one_minus_r_tail _ _ element inside _ _ calls.oneMinusR t,
      blockMeaning.longitudinal,map_mul]
    simp only [C,Pi.smul_apply,Polynomial.smul_eq_C_mul,mul_assoc]
  have zprime := derivative_shape _ _ _ element inside _ b.Z C (fun t => (shapeMeaning t).2.2.2.1) calls.derivativeZ
  intro t
  let u : Fin 8 → Pieces := ![constants (affinePowers b.N t),constants (scalarPowers b.eta t),b.duration • b.Vt t,
    b.V t,b.duration • tailPieces (b.Wt t),affinePowers rawS t • tailPieces (constants 1),
    derivativePieces (b.Z t),tailPieces (b.Z t)]
  have normalized := ChartAlgebra.alpha_block c valid mode b blockMeaning.physical blockMeaning.duration t
    (affinePowers rawS t) (affine_multiply b.S rawS _ blockMeaning.longitudinal_contact t)
  calc
    tensorPolynomial calls.flux t=Polynomial.C C*(ChartAlgebra.alphaNumerator c mode u ⟨element.val,inside⟩) := by
      rw [add_factor c mode data modeMeaning _ _ _ _ _ _ _ calls.addTailZ t,
        add_factor c mode data modeMeaning _ _ _ _ _ _ _ calls.addZprime t,
        add_factor c mode data modeMeaning _ _ _ _ _ _ _ calls.addQS t,
        add_factor c mode data modeMeaning _ _ _ _ _ _ _ calls.addRateTail t,
        add_factor c mode data modeMeaning _ _ _ _ _ _ _ calls.addV t,
        add_factor c mode data modeMeaning _ _ _ _ _ _ _ calls.addRateV t,
        add_factor c mode data modeMeaning _ _ _ _ _ _ _ calls.addEta t,
        add_factor c mode data modeMeaning _ _ _ _ _ _ _ calls.addN t,
        zero_polynomial _ calls.zero t,normal t,eta t,rateV t,rateTail t,qs t,zprime t,
        (shapeMeaning t).1,(shapeMeaning t).2.2.2.2.1]
      simp [ChartAlgebra.alphaNumerator,u,Pi.smul_apply,Polynomial.smul_eq_C_mul,constants]
      dsimp only [C]
      simp only [show (⟨2,by decide⟩ : Fin 14)=2 by decide,show (⟨3,by decide⟩ : Fin 14)=3 by decide,
        show (⟨4,by decide⟩ : Fin 14)=4 by decide,show (⟨5,by decide⟩ : Fin 14)=5 by decide,
        show (⟨6,by decide⟩ : Fin 14)=6 by decide]
      ring
    _=Polynomial.C (C*ChartAlgebra.A c)*(b.alpha t ⟨element.val,inside⟩) :=
      normalized_element c valid C _ _ _ normalized

theorem charge_alpha_successful (ctx : Context) (shapes : kernel.ElementShapes) (block : kernel.BlockValues)
    (data : kernel.ModeData) (before after : kernel.Accumulated) (element : Usize) (inside : element.val < 9) (next : Context)
    (c : ChartAlgebra.Chart) (valid : c.Valid) (mode : Fin 3) (b : BlockData) (fractional : U32)
    (rawS rawT : Fin 2 → ℚ) (modeMeaning : ModeMeaning c mode data)
    (blockMeaning : BlockMeaning c mode b fractional block rawS rawT)
    (shapeMeaning : ShapesMeaning b fractional ⟨element.val,inside⟩ shapes)
    (actual : kernel.charge_alpha ctx shapes block data before element=ok (.Ok (),next,after)) :
    MomentumStep c mode b fractional ⟨element.val,inside⟩ ⟨0,by decide⟩ before after := by
  obtain ⟨calls⟩ := FluxCalls.alpha_calls ctx shapes block data before after element next actual
  have flux := alpha_polynomial ctx shapes block data before after element inside next calls
    c valid mode b fractional rawS rawT modeMeaning blockMeaning shapeMeaning
  exact momentum_from_calls c mode b fractional element inside ⟨0,by decide⟩ data modeMeaning before after
    _ _ _ next calls.flux calls.moment calls.weighted calls.sum
    (by simpa only [blockFlux,ChartAlgebra.row4] using flux) calls.square calls.multiply calls.positive calls.outcome


theorem increments_add (p q : Pieces) : increments (p+q)=fun e => increments p e+increments q e := by
  funext e
  change width e*Navier.Semantics.FreeSurfacePolynomial.moment (p e+q e)=increments p e+increments q e
  rw [Navier.Semantics.FreeSurfacePolynomial.moment_add]
  unfold increments
  ring

theorem cumulative_add (f g : Fin 9 → ℚ) (n : ℕ) :
    cumulative (fun e => f e+g e) n=cumulative f n+cumulative g n := by
  unfold cumulative
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  split_ifs <;> ring

theorem forward_add (p q : Pieces) : forwardPieces (p+q)=forwardPieces p+forwardPieces q := by
  funext e
  change primitive (width e) (cumulative (increments (p+q)) e.val) (p e+q e)=
    primitive (width e) (cumulative (increments p) e.val) (p e)+
      primitive (width e) (cumulative (increments q) e.val) (q e)
  rw [increments_add,cumulative_add]
  unfold primitive
  rw [forwardRat_add]
  simp only [map_add]
  ring

theorem forward_sum (p : Fin 3 → Pieces) : forwardPieces (∑ t,p t)=∑ t,forwardPieces (p t) := by
  simp [Fin.sum_univ_succ,forward_add]

theorem primal_local_neg (a : Primal) : primalLocal (-a)=-primalLocal a := by
  simpa only [neg_one_smul] using primalLocal_smul (-1) a

theorem primal_local_sub (a b : Primal) : primalLocal (a-b)=primalLocal a-primalLocal b := by
  rw [sub_eq_add_neg,show -b=(-1 : ℚ) • b by simp,primalLocal_add,primalLocal_smul]
  simp only [neg_one_smul,sub_eq_add_neg]

theorem primal_endpoint (a : Fin 3 → Primal) : (∑ t,primalPowers a t)=primalLocal (a 2) := by
  norm_num [Fin.sum_univ_succ,primalPowers,TensorCell.interpolate,primalLocal_add,primal_local_sub,primal_local_neg,primalLocal_smul]
  module

/-- The endpoint's sum of three power coefficients is the actual stored
stage2 state. No stage clock or rounded load enters this identity. -/
theorem endpoint_stage2_fields (b : BlockData) :
    endpointField b.W 0=forwardPieces (primalLocal (b.v 2)) ∧
    endpointField b.V 0=primalLocal (b.v 2) ∧
    endpointField b.rotation 0=primalLocal (b.B 2) := by
  have v := primal_endpoint b.v
  have rotation := primal_endpoint b.B
  change (∑ t,b.W t)=forwardPieces (primalLocal (b.v 2)) ∧
    (∑ t,b.V t)=primalLocal (b.v 2) ∧ (∑ t,b.rotation t)=primalLocal (b.B 2)
  refine ⟨?_,v,rotation⟩
  change (∑ t,forwardPieces (b.V t))=forwardPieces (primalLocal (b.v 2))
  rw [←forward_sum]
  change forwardPieces (∑ t,primalPowers b.v t)=forwardPieces (primalLocal (b.v 2))
  rw [v]

end
end Navier.FreeSurfaceResponsePiecewiseChargeSource.FluxCharges

/-- info: 'Navier.FreeSurfaceResponsePiecewiseChargeSource.FluxCalls.add_positive_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseChargeSource.FluxCalls.add_positive_successful

/-- info: 'Navier.FreeSurfaceResponsePiecewiseChargeSource.FluxCalls.alpha_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseChargeSource.FluxCalls.alpha_calls

/-- info: 'Navier.FreeSurfaceResponsePiecewiseChargeSource.FluxCalls.beta_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseChargeSource.FluxCalls.beta_calls

/-- info: 'Navier.FreeSurfaceResponsePiecewiseChargeSource.FluxCalls.transverse_a_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseChargeSource.FluxCalls.transverse_a_calls

/-- info: 'Navier.FreeSurfaceResponsePiecewiseChargeSource.FluxCalls.transverse_b_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseChargeSource.FluxCalls.transverse_b_calls

/-- info: 'Navier.FreeSurfaceResponsePiecewiseChargeSource.FluxCalls.endpoint_energy_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseChargeSource.FluxCalls.endpoint_energy_calls

/-- info: 'Navier.FreeSurfaceResponsePiecewiseChargeSource.FluxCharges.charge_alpha_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseChargeSource.FluxCharges.charge_alpha_successful

/-- info: 'Navier.FreeSurfaceResponsePiecewiseChargeSource.FluxCharges.charge_beta_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseChargeSource.FluxCharges.charge_beta_successful

/-- info: 'Navier.FreeSurfaceResponsePiecewiseChargeSource.FluxCharges.charge_transverse_a_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseChargeSource.FluxCharges.charge_transverse_a_successful

/-- info: 'Navier.FreeSurfaceResponsePiecewiseChargeSource.FluxCharges.charge_transverse_b_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseChargeSource.FluxCharges.charge_transverse_b_successful

/-- info: 'Navier.FreeSurfaceResponsePiecewiseChargeSource.FluxCharges.charge_endpoint_energy_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseChargeSource.FluxCharges.charge_endpoint_energy_successful

/-- info: 'Navier.FreeSurfaceResponsePiecewiseChargeSource.FluxCharges.alpha_polynomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseChargeSource.FluxCharges.alpha_polynomial

/-- info: 'Navier.FreeSurfaceResponsePiecewiseChargeSource.FluxCharges.beta_polynomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseChargeSource.FluxCharges.beta_polynomial

/-- info: 'Navier.FreeSurfaceResponsePiecewiseChargeSource.FluxCharges.transverse_a_polynomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseChargeSource.FluxCharges.transverse_a_polynomial

/-- info: 'Navier.FreeSurfaceResponsePiecewiseChargeSource.FluxCharges.transverse_b_polynomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseChargeSource.FluxCharges.transverse_b_polynomial

/-- info: 'Navier.FreeSurfaceResponsePiecewiseChargeSource.FluxCharges.square_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseChargeSource.FluxCharges.square_shape

/-- info: 'Navier.FreeSurfaceResponsePiecewiseChargeSource.FluxCharges.endpoint_stage2_fields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseChargeSource.FluxCharges.endpoint_stage2_fields
