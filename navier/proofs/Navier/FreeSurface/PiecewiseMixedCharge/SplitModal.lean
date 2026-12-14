import Navier.FreeSurface.PiecewiseMixedCharge.Charges
import Navier.FreeSurface.PiecewiseMixedCharge.NormalKinetic
import Navier.FreeSurface.PiecewiseMixedCharge.WeakStability

/-! Mixed charges and modal bounds for an arbitrary split row. Admissible means
only that the row is a rational power row in theta for each mode and phase.
The paired subtraction, the trace bound on the kinetic forcing and the moment
meaning of J hold for every such row; vanishing at the stage nodes is not used.
The fixed state split is one instance. -/

namespace Navier.FreeSurface.PiecewiseMixedCharge.Split

open Set Filter MeasureTheory Finset
open Navier.Semantics
open FreeSurfaceVertical FreeSurfacePrimitive FreeSurfaceModeFamily FreeSurfaceModeStateSpace
open FreeSurfaceModeTraction FreeSurfaceModeWeakEnergy FreeSurfaceCellCertificate
open FreeSurfaceHilbertTimeRegularization (timeMeasure)
open Navier.FreeSurface.PiecewiseCharge
open TensorCell PhysicalModeAdapter ModalCandidate

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

/-- A split: theta power coefficients of the normal row, per mode and phase. -/
abbrev Row := Fin 3 → Fin 2 → Fin 3 → ℚ

/-- The state split of the mixed lane. -/
def stateRow (c : CellData) : Row := fun m p => lambdaPowers (c.block m p)

def alphaSplit (b : BlockData) (l : Fin 3 → ℚ) (i : Fin 3) : Pieces :=
  b.alpha i-constants (l i)

theorem alphaSplit_state (b : BlockData) : alphaSplit b (lambdaPowers b)=alphaMix b := rfl

theorem alphaSplit_field (b : BlockData) (l : Fin 3 → ℚ) (theta : ℝ) :
    fieldCurve (alphaSplit b l) theta=fieldCurve b.alpha theta-scalarCurve l theta • one := by
  simp only [fieldCurve,alphaSplit,denote_sub,denote_constant,scalarCurve,powerValue]
  module

theorem alphaSplit_curve (b : BlockData) (hp : b.physical.Positive) (l : Fin 3 → ℚ)
    (theta : ℝ) :
    fieldCurve (alphaSplit b l) theta=PiecewiseCharge.alpha (b.physical.real hp)
      (powerValue b.c theta) (powerValue b.ct theta) (powerValue b.z theta)
      (scalarCurve (scalarPowers b.eta) theta)
      (scalarCurve (affinePowers b.N) theta-scalarCurve l theta)
      (scalarCurve (affinePowers b.S) theta) := by
  rw [alphaSplit_field,b.alpha_curve hp,alpha_shift]

def splitDelta2 (b : BlockData) (hp : b.physical.Positive) (l : Fin 3 → ℚ) (theta : ℝ) : ℝ :=
  deltaW2 (b.physical.real hp) (powerValue b.c theta) (powerValue b.ct theta)
      (powerValue b.z theta) (scalarCurve (scalarPowers b.eta) theta)
      (scalarCurve (affinePowers b.N) theta-scalarCurve l theta)
      (scalarCurve (affinePowers b.S) theta)+
    deltaB2 (b.physical.real hp) (powerValue b.d theta) (powerValue b.dt theta)
      (powerValue b.zB theta) (scalarCurve (affinePowers b.gt) theta)

theorem splitDelta2_flux (b : BlockData) (hp : b.physical.Positive) (l : Fin 3 → ℚ)
    (theta : ℝ) :
    splitDelta2 b hp l theta=(b.physical.real hp).h/(b.physical.real hp).mu*
      (‖fieldCurve (alphaSplit b l) theta‖^2/4+
        (b.physical.real hp).Q*‖fieldCurve b.beta theta‖^2)+
      (b.physical.real hp).h/((b.physical.real hp).mu*(b.physical.real hp).q2)*
        (‖fieldCurve b.fluxA theta‖^2+‖fieldCurve b.fluxB theta‖^2/(b.physical.real hp).Q) := by
  rw [alphaSplit_curve b hp,b.beta_curve hp,b.fluxA_curve hp,b.fluxB_curve hp]
  rfl

theorem splitDelta2_nonneg (b : BlockData) (hp : b.physical.Positive) (l : Fin 3 → ℚ)
    (theta : ℝ) : 0≤splitDelta2 b hp l theta :=
  add_nonneg (deltaW2_nonneg _ _ _ _ _ _ _) (deltaB2_nonneg _ _ _ _ _)

theorem splitDelta2_continuous (b : BlockData) (hp : b.physical.Positive) (l : Fin 3 → ℚ) :
    Continuous (splitDelta2 b hp l) := by
  have h : Continuous (fun theta => (b.physical.real hp).h/(b.physical.real hp).mu*
      (‖fieldCurve (alphaSplit b l) theta‖^2/4+
        (b.physical.real hp).Q*‖fieldCurve b.beta theta‖^2)+
      (b.physical.real hp).h/((b.physical.real hp).mu*(b.physical.real hp).q2)*
        (‖fieldCurve b.fluxA theta‖^2+‖fieldCurve b.fluxB theta‖^2/(b.physical.real hp).Q)) :=
    (continuous_const.mul (((fieldCurve_continuous (alphaSplit b l)).norm.pow 2 |>.div_const 4).add
      (continuous_const.mul ((fieldCurve_continuous b.beta).norm.pow 2)))).add
      (continuous_const.mul (((fieldCurve_continuous b.fluxA).norm.pow 2).add
        (((fieldCurve_continuous b.fluxB).norm.pow 2).div_const _)))
  exact h.congr (fun theta => (splitDelta2_flux b hp l theta).symm)

/-- I of a split row: the old I with alpha replaced by alpha minus the row. -/
def splitI (b : BlockData) (l : Fin 3 → ℚ) : ℚ := b.duration*
  ((b.physical.h/b.physical.mu)*
      (timeProductMoment (alphaSplit b l) (alphaSplit b l)/4+
        b.physical.Q*timeProductMoment b.beta b.beta)+
    b.physical.h/(b.physical.mu*b.physical.q2)*
      (timeProductMoment b.fluxA b.fluxA+timeProductMoment b.fluxB b.fluxB/b.physical.Q))

/-- J of a split row: kinetic row moment plus the kinematic moment. -/
def splitJ (b : BlockData) (l : Fin 3 → ℚ) : ℚ := b.duration*
  (Cbar2 b*scalarTimeMoment l+b.physical.R*scalarTimeMoment b.kappa)

def splitG2 (b : BlockData) (l : Fin 3 → ℚ) (theta : ℝ) : ℝ :=
  (Cbar2 b : ℝ)*(scalarCurve l theta)^2+(b.physical.R : ℝ)*(scalarCurve b.kappa theta)^2

theorem splitI_state (b : BlockData) : splitI b (lambdaPowers b)=blockIMix b := rfl

theorem splitJ_state (b : BlockData) : splitJ b (lambdaPowers b)=blockJ b := rfl

theorem splitJ_zero (b : BlockData) : splitJ b 0=b.K := by
  simp [splitJ,BlockData.K,scalarTimeMoment]
  ring

theorem splitG2_nonneg (b : BlockData) (hp : b.physical.Positive) (l : Fin 3 → ℚ)
    (theta : ℝ) : 0≤splitG2 b l theta := by
  unfold splitG2
  positivity [show (0 : ℝ)<(Cbar2 b : ℝ) by exact_mod_cast Cbar2_pos b hp,
    show (0 : ℝ)<(b.physical.R : ℝ) by exact_mod_cast hp.2.2.2.2]

theorem splitG2_continuous (b : BlockData) (l : Fin 3 → ℚ) : Continuous (splitG2 b l) := by
  unfold splitG2
  exact (continuous_const.mul ((scalarCurve_continuous _).pow 2)).add
    (continuous_const.mul ((scalarCurve_continuous _).pow 2))

theorem splitI_denotes (b : BlockData) (hp : b.physical.Positive) (l : Fin 3 → ℚ) :
    (splitI b l : ℝ)=(b.duration : ℝ)*∫ theta in (0 : ℝ)..1,splitDelta2 b hp l theta := by
  have int (a : Fin 3 → Pieces) : IntervalIntegrable (fun theta => ‖fieldCurve a theta‖^2)
      volume 0 1 := ((fieldCurve_continuous a).norm.pow 2).intervalIntegrable _ _
  simp_rw [splitDelta2_flux b hp l]
  rw [intervalIntegral.integral_add
    ((((int (alphaSplit b l)).div_const 4).add ((int b.beta).const_mul _)).const_mul _)
    (((int b.fluxA).add ((int b.fluxB).div_const _)).const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add ((int (alphaSplit b l)).div_const 4) ((int b.beta).const_mul _),
    intervalIntegral.integral_add (int b.fluxA) ((int b.fluxB).div_const _),
    intervalIntegral.integral_div,intervalIntegral.integral_div,
    intervalIntegral.integral_const_mul]
  simp only [← RationalScales.Q_cast]
  simp only [time_square_denotes,splitI,Rat.cast_mul,Rat.cast_add,Rat.cast_div,
    Rat.cast_ofNat,RationalScales.real]

/-- The identity the J term needs, for every row. -/
theorem splitJ_denotes (b : BlockData) (l : Fin 3 → ℚ) :
    (splitJ b l : ℝ)=(b.duration : ℝ)*∫ theta in (0 : ℝ)..1,splitG2 b l theta := by
  unfold splitG2
  rw [intervalIntegral.integral_add
    ((((scalarCurve_continuous _).pow 2).intervalIntegrable _ _).const_mul _)
    ((((scalarCurve_continuous _).pow 2).intervalIntegrable _ _).const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    scalar_time_denotes,scalar_time_denotes]
  simp only [splitJ,Rat.cast_mul,Rat.cast_add]

theorem splitI_nonneg (b : BlockData) (hb : b.Valid) (l : Fin 3 → ℚ) : 0≤splitI b l := by
  have hQ : 0<b.physical.Q := by
    unfold RationalScales.Q
    positivity [hb.1.1,hb.1.2.2.2.1]
  unfold splitI
  exact mul_nonneg hb.2.le (add_nonneg
    (mul_nonneg (div_nonneg hb.1.1.le hb.1.2.2.1.le)
      (add_nonneg (div_nonneg (time_square_nonneg (alphaSplit b l)) (by norm_num))
        (mul_nonneg hQ.le (time_square_nonneg b.beta))))
    (mul_nonneg (div_nonneg hb.1.1.le (mul_pos hb.1.2.2.1 hb.1.2.2.2.1).le)
      (add_nonneg (time_square_nonneg b.fluxA)
        (div_nonneg (time_square_nonneg b.fluxB) hQ.le))))

theorem splitJ_nonneg (b : BlockData) (hb : b.Valid) (l : Fin 3 → ℚ) : 0≤splitJ b l := by
  unfold splitJ
  exact mul_nonneg hb.2.le (add_nonneg
    (mul_nonneg (Cbar2_pos b hb.1).le (scalar_time_nonneg _))
    (mul_nonneg hb.1.2.2.2.2.le (scalar_time_nonneg _)))

def modeISplit (c : CellData) (s : Row) (m : Fin 3) : ℚ := ∑ p,splitI (c.block m p) (s m p)
def modeJSplit (c : CellData) (s : Row) (m : Fin 3) : ℚ := ∑ p,splitJ (c.block m p) (s m p)
def cellISplit (c : CellData) (s : Row) : ℚ := ∑ m,modeISplit c s m
def cellJSplit (c : CellData) (s : Row) : ℚ := ∑ m,modeJSplit c s m

theorem cellISplit_state (c : CellData) : cellISplit c (stateRow c)=cellIMix c := rfl

theorem cellJSplit_state (c : CellData) : cellJSplit c (stateRow c)=cellJ c := rfl

theorem modeISplit_nonneg (c : CellData) (hc : c.Valid) (s : Row) (m : Fin 3) :
    0≤modeISplit c s m :=
  sum_nonneg (fun p _ => splitI_nonneg _ (c.block_valid hc m p) _)
theorem modeJSplit_nonneg (c : CellData) (hc : c.Valid) (s : Row) (m : Fin 3) :
    0≤modeJSplit c s m :=
  sum_nonneg (fun p _ => splitJ_nonneg _ (c.block_valid hc m p) _)
theorem cellISplit_nonneg (c : CellData) (hc : c.Valid) (s : Row) : 0≤cellISplit c s :=
  sum_nonneg (fun m _ => modeISplit_nonneg c hc s m)
theorem cellJSplit_nonneg (c : CellData) (hc : c.Valid) (s : Row) : 0≤cellJSplit c s :=
  sum_nonneg (fun m _ => modeJSplit_nonneg c hc s m)

/-! Modal split of the actual reference residual. -/

def splitVector (s : Row) (m : Fin 3) (theta : ℝ) : PhaseVector :=
  WithLp.toLp 2 (fun phase => scalarCurve (s m phase) theta)

theorem splitVector_continuous (s : Row) (m : Fin 3) : Continuous (splitVector s m) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi (fun _ => scalarCurve_continuous _))

def splitRemainder (c : CellData) (hc : c.Valid) (s : Row) (m : Fin 3) (start t : ℝ) :
    StrongDual ℝ (V (point c hc) (frequency m)) :=
  ModalCandidate.residual c hc m start (load c hc m start) t-
    normalLoad (point c hc) (frequency m) (splitVector s m ((t-start)/(c.duration : ℝ)))

def splitForcing (c : CellData) (hc : c.Valid) (s : Row) (m : Fin 3) (start t : ℝ) :
    X (point c hc) (frequency m) :=
  encodeState (point c hc) (frequency m)
    (normalKineticInsert (point c hc) (frequency m)
      (splitVector s m ((t-start)/(c.duration : ℝ))))
    (-discrepancy c hc m start t)

theorem splitRemainder_continuous (c : CellData) (hc : c.Valid) (s : Row) (m : Fin 3)
    (start : ℝ) : Continuous (splitRemainder c hc s m start) :=
  (residual_continuous c hc m start _ (ModalMoments.load_continuous c hc m start)).sub
    ((normalLoad _ _).continuous.comp ((splitVector_continuous s m).comp (by fun_prop)))

theorem splitForcing_continuous (c : CellData) (hc : c.Valid) (s : Row) (m : Fin 3)
    (start : ℝ) : Continuous (splitForcing c hc s m start) := by
  have kinetic : Continuous (fun t => normalKineticInsert (point c hc) (frequency m)
      (splitVector s m ((t-start)/(c.duration : ℝ)))) :=
    (normalKineticInsert _ _).continuous.comp ((splitVector_continuous s m).comp (by fun_prop))
  have height : Continuous (fun t => heightScale (point c hc) (frequency m) •
      (-discrepancy c hc m start t)) :=
    continuous_const.smul (discrepancy_continuous c hc m start).neg
  unfold splitForcing encodeState energyState
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro component
  cases component
  · exact kinetic
  · exact height

theorem splitForcing_split (c : CellData) (hc : c.Valid) (s : Row) (m : Fin 3)
    (start t : ℝ) :
    splitForcing c hc s m start t=
      encodeState (point c hc) (frequency m)
        (normalKineticInsert (point c hc) (frequency m)
          (splitVector s m ((t-start)/(c.duration : ℝ)))) 0-
      physicalKinematicInsert (point c hc) (frequency m) (discrepancy c hc m start t) := by
  rw [physicalKinematicInsert_apply]
  apply state_ext
  · simp only [splitForcing,map_sub,encodeState_velocity,sub_zero]
  · simp only [splitForcing,map_sub,encodeState_heightEnergy,smul_zero,zero_sub,smul_neg]

/-- The error equation, derived from the actual weak equation for any row. -/
theorem split_error_equation (c : CellData) (hc : c.Valid) (s : Row) (m : Fin 3)
    (start : ℝ) (u : ℝ → W (point c hc) (frequency m))
    (hu : MemLp u 2 (timeMeasure start (start+(c.duration : ℝ))))
    (weak : HasWeakTimeDerivative _ _ start (start+(c.duration : ℝ)) u
      (evolutionRhs _ _ (load c hc m start) u)) :
    HasWeakTimeDerivative _ _ start (start+(c.duration : ℝ)) (u-form c hc m start)
      (WeakStability.mixedDerivative _ _ (u-form c hc m start)
        (splitRemainder c hc s m start) (splitForcing c hc s m start)) := by
  have actual := reference_subtraction c hc m start _ u
    (continuous_time_memLp (ModalMoments.load_continuous c hc m start)) hu weak
  have equation : Navier.Semantics.FreeSurfaceModalCandidateStability.coupledDerivative _ _
      (u-form c hc m start)
      (ModalCandidate.residual c hc m start (load c hc m start))
      (discrepancy c hc m start)=
      WeakStability.mixedDerivative _ _ (u-form c hc m start)
        (splitRemainder c hc s m start) (splitForcing c hc s m start) := by
    funext t
    rw [Navier.Semantics.FreeSurfaceModalCandidateStability.coupledDerivative,
      WeakStability.mixedDerivative,splitForcing_split,map_sub,
      ← NormalKinetic.normal_momentum_pivot]
    simp only [splitRemainder,map_sub]
    abel
  rwa [equation] at actual

theorem splitRemainder_apply_test (c : CellData) (hc : c.Valid) (s : Row) (m : Fin 3)
    (start t : ℝ) (x y : Fin 2 → L2) :
    splitRemainder c hc s m start t (testVelocity c hc m x y)=
      ∑ phase, (
        poloidalResidual ((c.block m phase).physical.real (c.block_positive hc m phase))
          (powerValue (c.block m phase).c ((t-start)/(c.duration : ℝ)))
          (powerValue (c.block m phase).ct ((t-start)/(c.duration : ℝ)))
          (scalarCurve (scalarPowers (c.block m phase).eta) ((t-start)/(c.duration : ℝ)))
          (scalarCurve (affinePowers (c.block m phase).N) ((t-start)/(c.duration : ℝ))-
            scalarCurve (s m phase) ((t-start)/(c.duration : ℝ)))
          (scalarCurve (affinePowers (c.block m phase).S) ((t-start)/(c.duration : ℝ)))
          (x phase)+
        transverseResidual ((c.block m phase).physical.real (c.block_positive hc m phase))
          (powerValue (c.block m phase).d ((t-start)/(c.duration : ℝ)))
          (powerValue (c.block m phase).dt ((t-start)/(c.duration : ℝ)))
          (scalarCurve (affinePowers (c.block m phase).gt) ((t-start)/(c.duration : ℝ)))
          (y phase)) := by
  unfold splitRemainder
  rw [sub_apply,PiecewiseCharge.ModalBounds.residual_apply_test,normalLoad_apply,normal_test]
  simp only [splitVector,traceVector,PiLp.inner_apply,RCLike.inner_apply,
    conj_trivial,← sum_sub_distrib]
  apply sum_congr rfl
  intro phase _
  unfold poloidalResidual
  ring

def splitDelta2Mode (c : CellData) (hc : c.Valid) (s : Row) (m : Fin 3) (theta : ℝ) : ℝ :=
  ∑ p,splitDelta2 (c.block m p) (c.block_positive hc m p) (s m p) theta

theorem splitDelta2Mode_nonneg (c : CellData) (hc : c.Valid) (s : Row) (m : Fin 3)
    (theta : ℝ) : 0≤splitDelta2Mode c hc s m theta :=
  sum_nonneg (fun _ _ => splitDelta2_nonneg _ _ _ _)

theorem splitRemainder_test_bound (c : CellData) (hc : c.Valid) (s : Row) (m : Fin 3)
    (start t : ℝ) (x y : Fin 2 → L2) :
    (splitRemainder c hc s m start t (testVelocity c hc m x y))^2 ≤
      splitDelta2Mode c hc s m ((t-start)/(c.duration : ℝ))*‖testVelocity c hc m x y‖^2 := by
  rw [splitRemainder_apply_test,test_norm]
  let theta := (t-start)/(c.duration : ℝ)
  let p := (parameterScales c.parameters m).real (parameterScales_positive c.parameters hc.1 m)
  let rw := fun i : Fin 2 => poloidalResidual p
    (powerValue (c.block m i).c theta) (powerValue (c.block m i).ct theta)
    (scalarCurve (scalarPowers (c.block m i).eta) theta)
    (scalarCurve (affinePowers (c.block m i).N) theta-scalarCurve (s m i) theta)
    (scalarCurve (affinePowers (c.block m i).S) theta) (x i)
  let rb := fun i : Fin 2 => transverseResidual p
    (powerValue (c.block m i).d theta) (powerValue (c.block m i).dt theta)
    (scalarCurve (affinePowers (c.block m i).gt) theta) (y i)
  let dw := fun i : Fin 2 => deltaW2 p
    (powerValue (c.block m i).c theta) (powerValue (c.block m i).ct theta)
    (powerValue (c.block m i).z theta) (scalarCurve (scalarPowers (c.block m i).eta) theta)
    (scalarCurve (affinePowers (c.block m i).N) theta-scalarCurve (s m i) theta)
    (scalarCurve (affinePowers (c.block m i).S) theta)
  let db := fun i : Fin 2 => deltaB2 p
    (powerValue (c.block m i).d theta) (powerValue (c.block m i).dt theta)
    (powerValue (c.block m i).zB theta) (scalarCurve (affinePowers (c.block m i).gt) theta)
  have each (i : Fin 2) : (rw i+rb i)^2 ≤
      (dw i+db i)*(poloidalDissipation p (x i)+transverseDissipation p (y i)) := by
    have h := sum_dual_bound
      ![rw i,rb i] ![dw i,db i] ![poloidalDissipation p (x i),transverseDissipation p (y i)]
      (by intro j; fin_cases j; exact deltaW2_nonneg _ _ _ _ _ _ _; exact deltaB2_nonneg _ _ _ _ _)
      (by intro j; fin_cases j; exact poloidalDissipation_nonneg _ _;
          exact transverseDissipation_nonneg _ _)
      (by intro j; fin_cases j; exact poloidal_dual_bound _ _ _ _ _ _ _ _;
          exact transverse_dual_bound _ _ _ _ _ _)
    simpa only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] using h
  have h := sum_dual_bound (fun i => rw i+rb i) (fun i => dw i+db i)
    (fun i => poloidalDissipation p (x i)+transverseDissipation p (y i))
    (fun i => add_nonneg (deltaW2_nonneg _ _ _ _ _ _ _) (deltaB2_nonneg _ _ _ _ _))
    (fun i => add_nonneg (poloidalDissipation_nonneg _ _) (transverseDissipation_nonneg _ _)) each
  exact h

theorem splitRemainder_norm_sq (c : CellData) (hc : c.Valid) (s : Row) (m : Fin 3)
    (start t : ℝ) :
    ‖splitRemainder c hc s m start t‖^2 ≤
      splitDelta2Mode c hc s m ((t-start)/(c.duration : ℝ)) := by
  have hd := splitDelta2Mode_nonneg c hc s m ((t-start)/(c.duration : ℝ))
  have bound : ‖splitRemainder c hc s m start t‖ ≤
      Real.sqrt (splitDelta2Mode c hc s m ((t-start)/(c.duration : ℝ))) := by
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro v
    obtain ⟨x,y,rfl⟩ := testVelocity_surjective c hc m v
    have h := splitRemainder_test_bound c hc s m start t x y
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    simpa only [Real.norm_eq_abs,sq_abs,mul_pow,Real.sq_sqrt hd] using h
  exact (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mpr bound |>.trans_eq (Real.sq_sqrt hd)

theorem splitForcing_norm_sq (c : CellData) (hc : c.Valid) (s : Row) (m : Fin 3)
    (start t : ℝ) :
    ‖splitForcing c hc s m start t‖^2≤
      ∑ phase,splitG2 (c.block m phase) (s m phase) ((t-start)/(c.duration : ℝ)) := by
  have kinetic := NormalKinetic.normal_kinetic_norm_sq (point c hc) (frequency m)
    (splitVector s m ((t-start)/(c.duration : ℝ)))
  rw [NormalKinetic.traceWeight_original] at kinetic
  have kinetic' : ‖normalKineticInsert (point c hc) (frequency m)
      (splitVector s m ((t-start)/(c.duration : ℝ)))‖^2≤
      ∑ phase,(Cbar2 (c.block m phase) : ℝ)*
        (scalarCurve (s m phase) ((t-start)/(c.duration : ℝ)))^2 := by
    simpa only [splitVector,PiLp.norm_sq_eq_of_L2,PiLp.toLp_apply,
      Real.norm_eq_abs,sq_abs,mul_sum,Cbar2,CellData.block,Rat.cast_div,Rat.cast_mul] using kinetic
  have height := ModalMoments.kinematic_square c hc m start t
  rw [physicalKinematicInsert_norm,mul_pow,
    Real.sq_sqrt (restoringWeight_pos _ _).le] at height
  rw [splitForcing,encodeState_norm_sq,norm_neg,height]
  simpa only [splitG2,sum_add_distrib] using add_le_add kinetic'
    (le_refl (∑ phase,((c.block m phase).physical.R : ℝ)*
      (scalarCurve (c.block m phase).kappa ((t-start)/(c.duration : ℝ)))^2))

end
end Navier.FreeSurface.PiecewiseMixedCharge.Split
