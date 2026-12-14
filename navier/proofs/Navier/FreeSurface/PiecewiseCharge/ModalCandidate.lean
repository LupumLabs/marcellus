import Navier.FreeSurface.PiecewiseCharge.Charges
import Navier.Semantics.FreeSurfaceModalCandidateStability

/-! The decoded reference as an actual modal form-space polynomial. Its weak
equation and error equation are derived; callers supply only the actual
solution's standard weak equation and energy-class regularity.
-/

namespace Navier.FreeSurface.PiecewiseCharge.ModalCandidate

open Set Filter MeasureTheory
open Navier.Semantics.FreeSurfaceVertical
open Navier.Semantics.FreeSurfacePrimitive
open Navier.Semantics.FreeSurfacePhysical
open Navier.Semantics.FreeSurfaceModeFamily
open Navier.Semantics.FreeSurfaceModeStateSpace
open Navier.Semantics.FreeSurfaceModeTraction
open Navier.Semantics.FreeSurfaceCellCertificate
open Navier.Semantics.FreeSurfaceModeWeakEnergy
open Navier.Semantics.FreeSurfaceHilbertTimeRegularization (timeMeasure)
open TensorCell PhysicalModeAdapter

set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section

def frequency (m : Fin 3) : Frequency where
  wavevector := ![waveX m,waveY m]
  nonzero := by
    intro h
    have hx := congrFun h 0
    have hy := congrFun h 1
    fin_cases m
    · norm_num [waveX,waveY] at hx
    · norm_num [waveX,waveY] at hy
    · norm_num [waveX,waveY] at hx

def originalPoint (c : CellData) (hc : c.Valid) : Point :=
  ⟨{depth := c.parameters 0,density := c.parameters 1,viscosity := c.parameters 2,
    gravity := c.parameters 3,surfaceTension := c.parameters 4},
    by
      constructor <;> dsimp
      · exact_mod_cast hc.1 0
      · exact_mod_cast hc.1 1
      · exact_mod_cast hc.1 2
      · exact_mod_cast hc.1 3
      · exact_mod_cast hc.1 4⟩

def point (c : CellData) (hc : c.Valid) : Point :=
  scaledPoint (originalPoint c hc) (c.parameters 5) (by exact_mod_cast hc.1 5)

def velocityCoefficient (c : CellData) (hc : c.Valid) (m : Fin 3) (i : Fin 3) :
    V (point c hc) (frequency m) :=
  WithLp.toLp 2 (fun p => strainCoordinates (point c hc) (frequency m)
    (data (c.parameters 5) (frequency m) ((c.block m p).c i) ((c.block m p).d i)))

def heightCoefficient (c : CellData) (m i : Fin 3) : PhaseVector :=
  WithLp.toLp 2 (fun p => (scalarPowers (c.block m p).eta i : ℝ))

def coefficient (c : CellData) (hc : c.Valid) (m i : Fin 3) : W (point c hc) (frequency m) :=
  encodeForm (point c hc) (frequency m) (velocityCoefficient c hc m i) (heightCoefficient c m i)

def form (c : CellData) (hc : c.Valid) (m : Fin 3) (start t : ℝ) :
    W (point c hc) (frequency m) :=
  powerValue (coefficient c hc m) ((t-start)/(c.duration : ℝ))

def rate (c : CellData) (hc : c.Valid) (m : Fin 3) (start t : ℝ) :
    W (point c hc) (frequency m) :=
  powerRate (c.duration : ℝ) (coefficient c hc m) ((t-start)/(c.duration : ℝ))

def state (c : CellData) (hc : c.Valid) (m : Fin 3) (start t : ℝ) :
    X (point c hc) (frequency m) := stateInclusion _ _ (form c hc m start t)

theorem form_derivative (c : CellData) (hc : c.Valid) (m : Fin 3) (start t : ℝ) :
    HasDerivAt (form c hc m start) (rate c hc m start t) t :=
  physical_derivative _ _ _ _

theorem form_continuous (c : CellData) (hc : c.Valid) (m : Fin 3) (start : ℝ) :
    Continuous (form c hc m start) :=
  continuous_iff_continuousAt.mpr (fun t => (form_derivative c hc m start t).continuousAt)

theorem rate_continuous (c : CellData) (hc : c.Valid) (m : Fin 3) (start : ℝ) :
    Continuous (rate c hc m start) := by
  unfold rate powerRate
  fun_prop

theorem state_continuous (c : CellData) (hc : c.Valid) (m : Fin 3) (start : ℝ) :
    Continuous (state c hc m start) :=
  (stateInclusion _ _).continuous.comp (form_continuous c hc m start)

def massDual (p : Point) (k : Frequency) (u : H p k) : StrongDual ℝ (V p k) :=
  (innerSL ℝ u).comp (inclusion p k)

def actualResidual (p : Point) (k : Frequency) (load : StrongDual ℝ (V p k))
    (u du : W p k) : StrongDual ℝ (V p k) :=
  load-massDual p k (inclusion p k (formVelocity p k du))-
    innerSL ℝ (formVelocity p k u)-
    normalLoad p k (restoringWeight p k • formPhysicalHeight p k u)

def kinematicDiscrepancy (p : Point) (k : Frequency) (u du : W p k) : PhaseVector :=
  formPhysicalHeight p k du-normalTrace p k (inclusion p k (formVelocity p k u))

/-- This is an algebraic consequence of the concrete mass, strain and skew
surface coupling, with the residual defined above rather than assumed. -/
theorem reconstruction_balance (p : Point) (k : Frequency)
    (load : StrongDual ℝ (V p k)) (u du : W p k) :
    formPivot p k du+coupledForm p k u =
      momentumInsert p k (load-actualResidual p k load u du)+
        pivot p k (physicalKinematicInsert p k (kinematicDiscrepancy p k u du)) := by
  ext w
  simp only [formPivot_apply,coupledForm_apply,momentumInsert_apply,actualResidual,
    massDual,ContinuousLinearMap.comp_apply,sub_apply,add_apply,
    normalLoad_apply,normalVelocityTrace_inclusion,pivot_apply,state_inner,
    stateInclusion_velocity,stateInclusion_heightEnergy,physicalKinematicInsert_apply,
    encodeState_velocity,encodeState_heightEnergy,inner_zero_left,zero_add,
    real_inner_smul_left,inner_smul_right,energyNormalTrace_apply,
    kinematicDiscrepancy,inner_sub_left]
  change _ = load (formVelocity p k w)-
    (load (formVelocity p k w)-inner ℝ (inclusion p k (formVelocity p k du))
      (inclusion p k (formVelocity p k w))-inner ℝ (formVelocity p k u) (formVelocity p k w)-
      restoringWeight p k*inner ℝ (formPhysicalHeight p k u)
        (normalTrace p k (inclusion p k (formVelocity p k w))))+_
  simp only [formPhysicalHeight,smul_apply,real_inner_smul_left]
  rw [← heightScale_sq]
  field_simp [ne_of_gt (heightScale_pos p k)]
  ring

theorem classical_weak_identity (p : Point) (k : Frequency) {a b : ℝ} (hab : a < b)
    (u du : ℝ → W p k) (hd : ∀ t,HasDerivAt u (du t) t) (hc : Continuous du) :
    HasWeakTimeDerivative p k a b u (fun t => formPivot p k (du t)) := by
  apply (hasWeakTimeDerivative_iff p k a b _ _).mpr
  intro theta smooth _ support
  have atA : theta a=0 := image_eq_zero_of_notMem_tsupport (fun h => (lt_irrefl a) (support h).1)
  have atB : theta b=0 := image_eq_zero_of_notMem_tsupport (fun h => (lt_irrefl b) (support h).2)
  have continuousU : Continuous u := continuous_iff_continuousAt.mpr
    (fun t => (hd t).continuousAt)
  have first : Continuous (fun t => deriv theta t • formPivot p k (u t)) :=
    (smooth.continuous_deriv (by norm_num)).smul ((formPivot p k).continuous.comp continuousU)
  have second : Continuous (fun t => theta t • formPivot p k (du t)) :=
    smooth.continuous.smul ((formPivot p k).continuous.comp hc)
  have derivative (t : ℝ) : HasDerivAt (fun s => theta s • formPivot p k (u s))
      (deriv theta t • formPivot p k (u t)+theta t • formPivot p k (du t)) t := by
    have d := ((smooth.differentiable (by norm_num)).differentiableAt.hasDerivAt).smul
      ((formPivot p k).hasFDerivAt.comp_hasDerivAt t (hd t))
    change HasDerivAt (fun s => theta s • formPivot p k (u s))
      (theta t • formPivot p k (du t)+deriv theta t • formPivot p k (u t)) t at d
    simpa only [add_comm] using d
  have ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t (_ : t ∈ uIcc a b) => derivative t) ((first.add second).intervalIntegrable a b)
  rw [intervalIntegral.integral_add (first.intervalIntegrable a b) (second.intervalIntegrable a b)] at ftc
  simp only [atA,atB,zero_smul,sub_self] at ftc
  apply eq_neg_iff_add_eq_zero.mpr
  change (∫ t in Icc a b,deriv theta t • formPivot p k (u t))+
    (∫ t in Icc a b,theta t • formPivot p k (du t))=0
  simpa only [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hab.le] using ftc

theorem candidate_weak (c : CellData) (hc : c.Valid) (m : Fin 3) (start : ℝ) :
    HasWeakTimeDerivative (point c hc) (frequency m) start (start+(c.duration : ℝ))
      (form c hc m start) (fun t => formPivot _ _ (rate c hc m start t)) := by
  apply classical_weak_identity _ _ (by exact_mod_cast lt_add_of_pos_right start (by exact_mod_cast hc.2))
  · exact form_derivative c hc m start
  · exact rate_continuous c hc m start

def massDualMap (p : Point) (k : Frequency) : H p k →L[ℝ] StrongDual ℝ (V p k) :=
  ((ContinuousLinearMap.compL ℝ (V p k) (H p k) ℝ).flip (inclusion p k)).comp (innerSL ℝ)

theorem massDualMap_apply (p : Point) (k : Frequency) (v : H p k) :
    massDualMap p k v=massDual p k v := rfl

theorem continuous_time_memLp {E : Type*} [NormedAddCommGroup E] {a b : ℝ}
    {f : ℝ → E} (hf : Continuous f) : MemLp f 2 (timeMeasure a b) := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc a b) hf.continuousOn
  refine (memLp_const C).mono' hf.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact hC t ht

def residual (c : CellData) (hc : c.Valid) (m : Fin 3) (start : ℝ)
    (load : ℝ → StrongDual ℝ (V (point c hc) (frequency m))) (t : ℝ) :
    StrongDual ℝ (V (point c hc) (frequency m)) :=
  actualResidual _ _ (load t) (form c hc m start t) (rate c hc m start t)

def discrepancy (c : CellData) (hc : c.Valid) (m : Fin 3) (start t : ℝ) : PhaseVector :=
  kinematicDiscrepancy _ _ (form c hc m start t) (rate c hc m start t)

theorem residual_continuous (c : CellData) (hc : c.Valid) (m : Fin 3) (start : ℝ)
    (load : ℝ → StrongDual ℝ (V (point c hc) (frequency m))) (hl : Continuous load) :
    Continuous (residual c hc m start load) := by
  let p := point c hc
  let k := frequency m
  have hu := form_continuous c hc m start
  have hdu := rate_continuous c hc m start
  unfold residual actualResidual
  exact ((hl.sub ((massDualMap p k).continuous.comp
    ((Navier.Semantics.FreeSurfaceModeFamily.inclusion p k).continuous.comp
      ((formVelocity p k).continuous.comp hdu)))).sub
      ((innerSL ℝ).continuous.comp ((formVelocity p k).continuous.comp hu))).sub
    ((normalLoad p k).continuous.comp (continuous_const.smul
      ((formPhysicalHeight p k).continuous.comp hu)))

theorem discrepancy_continuous (c : CellData) (hc : c.Valid) (m : Fin 3) (start : ℝ) :
    Continuous (discrepancy c hc m start) := by
  unfold discrepancy kinematicDiscrepancy
  exact ((formPhysicalHeight _ _).continuous.comp (rate_continuous c hc m start)).sub
    ((normalTrace _ _).continuous.comp ((Navier.Semantics.FreeSurfaceModeFamily.inclusion _ _).continuous.comp
      ((formVelocity _ _).continuous.comp (form_continuous c hc m start))))

theorem reference_subtraction (c : CellData) (hc : c.Valid) (m : Fin 3) (start : ℝ)
    (load : ℝ → StrongDual ℝ (V (point c hc) (frequency m)))
    (u : ℝ → W (point c hc) (frequency m))
    (hl : MemLp load 2 (timeMeasure start (start+(c.duration : ℝ))))
    (hu : MemLp u 2 (timeMeasure start (start+(c.duration : ℝ))))
    (weak : HasWeakTimeDerivative _ _ start (start+(c.duration : ℝ)) u
      (evolutionRhs _ _ load u)) :
    HasWeakTimeDerivative _ _ start (start+(c.duration : ℝ)) (u-form c hc m start)
      (Navier.Semantics.FreeSurfaceModalCandidateStability.coupledDerivative _ _
        (u-form c hc m start) (residual c hc m start load) (discrepancy c hc m start)) := by
  let p := point c hc
  let k := frequency m
  have hd := Navier.Semantics.FreeSurfaceModeWeakUniqueness.weak_derivative_sub
    p k start (start+(c.duration : ℝ)) hu (continuous_time_memLp (form_continuous c hc m start))
    (evolutionRhs_memL2 p k hl hu)
    (continuous_time_memLp ((formPivot p k).continuous.comp (rate_continuous c hc m start)))
    weak (candidate_weak c hc m start)
  have rhs : evolutionRhs p k load u-(fun t => formPivot p k (rate c hc m start t)) =
      Navier.Semantics.FreeSurfaceModalCandidateStability.coupledDerivative p k
        (u-form c hc m start) (residual c hc m start load) (discrepancy c hc m start) := by
    funext t
    have balance := reconstruction_balance p k (load t) (form c hc m start t) (rate c hc m start t)
    have hr := eq_sub_of_add_eq balance
    simp only [Pi.sub_apply,evolutionRhs]
    rw [hr]
    simp only [Navier.Semantics.FreeSurfaceModalCandidateStability.coupledDerivative,
      Pi.sub_apply,map_sub,residual,discrepancy]
    abel
  change HasWeakTimeDerivative p k start (start+(c.duration : ℝ))
    (u-form c hc m start)
    (evolutionRhs p k load u-(fun t => formPivot p k (rate c hc m start t))) at hd
  rwa [rhs] at hd

theorem data_power (k0 : ℝ) (k : Frequency) (a b : Fin 3 → L2) (theta : ℝ) :
    powerValue (fun i => data k0 k (a i) (b i)) theta =
      data k0 k (powerValue a theta) (powerValue b theta) := by
  apply PiLp.ext
  intro j
  fin_cases j <;> simp [data,powerValue,PiLp.add_apply,PiLp.smul_apply]
  module

theorem power_apply {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i,NormedAddCommGroup (E i)] [∀ i,NormedSpace ℝ (E i)]
    (a : Fin 3 → PiLp 2 E) (theta : ℝ) (j : ι) :
    powerValue a theta j=powerValue (fun i => a i j) theta := by
  simp only [powerValue,PiLp.add_apply,PiLp.smul_apply]

theorem velocity_form (c : CellData) (hc : c.Valid) (m : Fin 3) (start t : ℝ) (p : Fin 2) :
    formVelocity _ _ (form c hc m start t) p = strainCoordinates (point c hc) (frequency m)
      (data (c.parameters 5) (frequency m)
        (powerValue (c.block m p).c ((t-start)/(c.duration : ℝ)))
        (powerValue (c.block m p).d ((t-start)/(c.duration : ℝ)))) := by
  unfold form
  rw [← powerValue_map]
  rw [power_apply]
  simp only [coefficient,encodeForm_velocity,velocityCoefficient,PiLp.toLp_apply]
  simpa only [powerValue,map_add,map_smul] using
    congrArg (strainCoordinates (point c hc) (frequency m))
      (data_power (c.parameters 5) (frequency m) (c.block m p).c (c.block m p).d
        ((t-start)/(c.duration : ℝ)))

theorem height_form (c : CellData) (hc : c.Valid) (m : Fin 3) (start t : ℝ) (p : Fin 2) :
    formPhysicalHeight _ _ (form c hc m start t) p =
      scalarCurve (scalarPowers (c.block m p).eta) ((t-start)/(c.duration : ℝ)) := by
  unfold form
  rw [← powerValue_map,power_apply]
  simp only [coefficient,encodeForm_physicalHeight,heightCoefficient,PiLp.toLp_apply]
  rfl

theorem powerRate_map {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F)
    (a : Fin 3 → E) (D theta : ℝ) :
    powerRate D (fun i => L (a i)) theta=L (powerRate D a theta) := by
  simp only [powerRate,map_add,map_smul]

theorem powerRate_apply {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i,NormedAddCommGroup (E i)] [∀ i,NormedSpace ℝ (E i)]
    (a : Fin 3 → PiLp 2 E) (D theta : ℝ) (j : ι) :
    powerRate D a theta j=powerRate D (fun i => a i j) theta := by
  simp only [powerRate,PiLp.add_apply,PiLp.smul_apply]

theorem data_rate (k0 : ℝ) (k : Frequency) (a b : Fin 3 → L2) (D theta : ℝ) :
    powerRate D (fun i => data k0 k (a i) (b i)) theta =
      data k0 k (powerRate D a theta) (powerRate D b theta) := by
  apply PiLp.ext
  intro j
  fin_cases j <;> simp [data,powerRate,PiLp.add_apply,PiLp.smul_apply]
  module

theorem ct_power (b : BlockData) (theta : ℝ) :
    powerValue b.ct theta=powerRate (b.duration : ℝ) b.c theta := by
  simp only [powerValue,powerRate,BlockData.ct,BlockData.c,BlockData.Vt,ratePowers]
  change denote (derivativePieces (b.duration⁻¹ • b.V 1))+
    theta • denote (derivativePieces ((2/b.duration) • b.V 2))+
    theta^2 • denote (derivativePieces (0 : Pieces)) = _
  simp only [derivativePieces_smul,derivativePieces_zero,denote_smul,denote_zero,
    Rat.cast_inv,Rat.cast_div,Rat.cast_ofNat,smul_zero,add_zero]
  module

theorem dt_power (b : BlockData) (theta : ℝ) :
    powerValue b.dt theta=powerRate (b.duration : ℝ) b.d theta := by
  simp only [powerValue,powerRate,BlockData.dt,BlockData.d,BlockData.Bt,ratePowers]
  change denote (derivativePieces (b.duration⁻¹ • b.rotation 1))+
    theta • denote (derivativePieces ((2/b.duration) • b.rotation 2))+
    theta^2 • denote (derivativePieces (0 : Pieces)) = _
  simp only [derivativePieces_smul,derivativePieces_zero,denote_smul,denote_zero,
    Rat.cast_inv,Rat.cast_div,Rat.cast_ofNat,smul_zero,add_zero]
  module

theorem scalar_rate (D : ℚ) (a : Fin 3 → ℚ) (theta : ℝ) :
    scalarCurve (scalarRatePowers D a) theta=powerRate (D : ℝ) (fun i => (a i : ℝ)) theta := by
  simp only [scalarCurve,scalarRatePowers,powerValue,powerRate,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,smul_eq_mul]
  push_cast
  ring

theorem velocity_rate (c : CellData) (hc : c.Valid) (m : Fin 3) (start t : ℝ) (p : Fin 2) :
    formVelocity _ _ (rate c hc m start t) p = strainCoordinates (point c hc) (frequency m)
      (data (c.parameters 5) (frequency m)
        (powerValue (c.block m p).ct ((t-start)/(c.duration : ℝ)))
        (powerValue (c.block m p).dt ((t-start)/(c.duration : ℝ)))) := by
  unfold rate
  rw [← powerRate_map,powerRate_apply]
  simp only [coefficient,encodeForm_velocity,velocityCoefficient,PiLp.toLp_apply]
  rw [ct_power,dt_power]
  simpa only [show (c.block m p).duration=c.duration from rfl,powerRate,map_add,map_smul] using
    congrArg (strainCoordinates (point c hc) (frequency m))
      (data_rate (c.parameters 5) (frequency m) (c.block m p).c (c.block m p).d
        (c.duration : ℝ) ((t-start)/(c.duration : ℝ)))

theorem height_rate (c : CellData) (hc : c.Valid) (m : Fin 3) (start t : ℝ) (p : Fin 2) :
    formPhysicalHeight _ _ (rate c hc m start t) p =
      scalarCurve (scalarRatePowers c.duration (scalarPowers (c.block m p).eta))
        ((t-start)/(c.duration : ℝ)) := by
  unfold rate
  rw [← powerRate_map,powerRate_apply]
  simp only [coefficient,encodeForm_physicalHeight,heightCoefficient,PiLp.toLp_apply]
  rw [scalar_rate]

theorem scales_eq (c : CellData) (hc : c.Valid) (m : Fin 3) :
    (parameterScales c.parameters m).real (parameterScales_positive c.parameters hc.1 m) =
      PhysicalModeAdapter.scales (originalPoint c hc) (c.parameters 5)
        (by exact_mod_cast hc.1 5) (frequency m) := by
  ext <;> simp [parameterScales,RationalScales.real,PhysicalModeAdapter.scales,
    originalPoint,frequency,waveSquare]

def testVelocity (c : CellData) (hc : c.Valid) (m : Fin 3) (x y : Fin 2 → L2) :
    V (point c hc) (frequency m) :=
  WithLp.toLp 2 (fun p => strainCoordinates (point c hc) (frequency m)
    (data (c.parameters 5) (frequency m) (x p) (y p)))

theorem velocity_form_test (c : CellData) (hc : c.Valid) (m : Fin 3) (start t : ℝ) :
    formVelocity _ _ (form c hc m start t)=testVelocity c hc m
      (fun p => powerValue (c.block m p).c ((t-start)/(c.duration : ℝ)))
      (fun p => powerValue (c.block m p).d ((t-start)/(c.duration : ℝ))) := by
  apply PiLp.ext
  intro p
  exact velocity_form c hc m start t p

theorem velocity_rate_test (c : CellData) (hc : c.Valid) (m : Fin 3) (start t : ℝ) :
    formVelocity _ _ (rate c hc m start t)=testVelocity c hc m
      (fun p => powerValue (c.block m p).ct ((t-start)/(c.duration : ℝ)))
      (fun p => powerValue (c.block m p).dt ((t-start)/(c.duration : ℝ))) := by
  apply PiLp.ext
  intro p
  exact velocity_rate c hc m start t p

theorem testVelocity_surjective (c : CellData) (hc : c.Valid) (m : Fin 3)
    (v : V (point c hc) (frequency m)) :
    ∃ x y : Fin 2 → L2,testVelocity c hc m x y=v := by
  let d := fun p => (strainCoordinates (point c hc) (frequency m)).symm (v p)
  let q := PhysicalModeAdapter.q (c.parameters 5) (frequency m)
  have hq : q ≠ 0 := ne_of_gt (q_pos _ (by exact_mod_cast hc.1 5) _)
  dsimp only [q] at hq
  refine ⟨fun p => d p 0,fun p => q⁻¹ • d p 1,?_⟩
  apply PiLp.ext
  intro p
  change strainCoordinates _ _ (data _ _ _ _)=v p
  rw [← (strainCoordinates (point c hc) (frequency m)).apply_symm_apply (v p)]
  congr 1
  apply PiLp.ext
  intro j
  fin_cases j <;> simp [data,d,q,smul_smul,hq]

theorem test_norm (c : CellData) (hc : c.Valid) (m : Fin 3) (x y : Fin 2 → L2) :
    ‖testVelocity c hc m x y‖^2 = ∑ p,
      (poloidalDissipation
        ((parameterScales c.parameters m).real (parameterScales_positive c.parameters hc.1 m)) (x p)+
       transverseDissipation
        ((parameterScales c.parameters m).real (parameterScales_positive c.parameters hc.1 m)) (y p)) := by
  rw [PiLp.norm_sq_eq_of_L2]
  apply Finset.sum_congr rfl
  intro p _
  rw [scales_eq]
  exact strain_norm (originalPoint c hc) (c.parameters 5) (by exact_mod_cast hc.1 5)
    (frequency m) (x p) (y p)

theorem inclusion_data (p : Point) (k0 : ℝ) (k : Frequency) (x y : L2) :
    scalarInclusion p k (strainCoordinates p k (data k0 k x y)) =
      massCoordinates p k (data k0 k (K x) (K y)) := by
  rw [scalarInclusion_coordinates]
  congr 1
  apply PiLp.ext
  intro j
  fin_cases j <;> simp [data,Navier.Semantics.FreeSurfaceHilbert.primitiveData_apply]

theorem test_mass_pair (c : CellData) (hc : c.Valid) (m : Fin 3)
    (a b x y : Fin 2 → L2) :
    inner ℝ (Navier.Semantics.FreeSurfaceModeFamily.inclusion _ _ (testVelocity c hc m a b))
      (Navier.Semantics.FreeSurfaceModeFamily.inclusion _ _ (testVelocity c hc m x y)) =
      ∑ p, (c.parameters 1 : ℝ)*(c.parameters 0 : ℝ)*
        (inner ℝ (K (K (a p))) (K (K (x p)))+
         inner ℝ (K (a p)) (K (x p))/((parameterScales c.parameters m).Q : ℝ)+
         ((parameterScales c.parameters m).q2 : ℝ)*inner ℝ (K (b p)) (K (y p))) := by
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro p _
  change inner ℝ (scalarInclusion _ _ (strainCoordinates _ _ _))
    (scalarInclusion _ _ (strainCoordinates _ _ _)) = _
  rw [inclusion_data,inclusion_data]
  have h := mass_pair (originalPoint c hc) (c.parameters 5) (by exact_mod_cast hc.1 5)
    (frequency m) (K (a p)) (K (b p)) (K (x p)) (K (y p))
  convert h using 1
  all_goals first
    | rfl
    | simp only [← scales_eq c hc m,RationalScales.real,parameterScales,
        Scales.Q,RationalScales.Q,Rat.cast_mul,Rat.cast_pow]

def traceVector (x : Fin 2 → L2) : PhaseVector := WithLp.toLp 2 (fun p => trace (x p))

theorem normal_test (c : CellData) (hc : c.Valid) (m : Fin 3) (x y : Fin 2 → L2) :
    normalVelocityTrace _ _ (testVelocity c hc m x y)=traceVector (fun p => K (x p)) := by
  apply PiLp.ext
  intro p
  simp [normalVelocityTrace_apply,testVelocity,data,traceVector]

theorem longitudinal_test (c : CellData) (hc : c.Valid) (m : Fin 3) (x y : Fin 2 → L2) :
    longitudinalVelocityTrace _ _ (testVelocity c hc m x y)=
      phaseTurn ((PhysicalModeAdapter.q (c.parameters 5) (frequency m)*(c.parameters 0 : ℝ))⁻¹ • traceVector x) := by
  rw [longitudinalVelocityTrace_apply]
  congr 1
  apply PiLp.ext
  intro p
  rw [longitudinalPotentialTrace_apply]
  simp only [testVelocity,PiLp.toLp_apply,ContinuousLinearEquiv.symm_apply_apply,
    data,Matrix.cons_val_zero,PiLp.smul_apply,traceVector]
  simp only [point,scaledPoint,originalPoint,PhysicalModeAdapter.q,div_eq_mul_inv,mul_inv_rev]
  ring

theorem transverse_test (c : CellData) (hc : c.Valid) (m : Fin 3) (x y : Fin 2 → L2) :
    transverseVelocityTrace _ _ (testVelocity c hc m x y)=
      PhysicalModeAdapter.q (c.parameters 5) (frequency m) • traceVector y := by
  apply PiLp.ext
  intro p
  simp [transverseVelocityTrace_apply,testVelocity,data,traceVector]

theorem scalar_affine (a : Fin 2 → ℚ) (theta : ℝ) :
    scalarCurve (affinePowers a) theta=(a 0 : ℝ)+theta*((a 1 : ℝ)-(a 0 : ℝ)) := by
  simp [scalarCurve,affinePowers,powerValue]

def surfaceVector (c : CellData) (m : Fin 3) (j : Fin 3) (theta : ℝ) : PhaseVector :=
  WithLp.toLp 2 (fun p => scalarCurve (affinePowers (fun e => c.endpointLoad e m j p)) theta)

def longitudinalVector (c : CellData) (m : Fin 3) (theta : ℝ) : PhaseVector :=
  WithLp.toLp 2 (fun p => scalarCurve (affinePowers (c.block m p).S) theta)

def transverseVector (c : CellData) (m : Fin 3) (theta : ℝ) : PhaseVector :=
  WithLp.toLp 2 (fun p => scalarCurve (affinePowers (c.block m p).gt) theta)

def kx (c : CellData) (m : Fin 3) : ℝ := (c.parameters 5 : ℝ)*(waveX m : ℝ)
def ky (c : CellData) (m : Fin 3) : ℝ := (c.parameters 5 : ℝ)*(waveY m : ℝ)

theorem q2_parameter (c : CellData) (m : Fin 3) :
    (PhysicalModeAdapter.q (c.parameters 5) (frequency m))^2=
      ((parameterScales c.parameters m).q2 : ℝ) := by
  simp [PhysicalModeAdapter.q,mul_pow,waveNumber_sq,waveSquare,frequency,parameterScales]

theorem longitudinal_original (c : CellData) (hc : c.Valid) (m : Fin 3) (theta : ℝ) :
    longitudinalVector c m theta=longitudinalWork (c.parameters 0)
      ((parameterScales c.parameters m).q2 : ℝ) (kx c m) (ky c m)
      (surfaceVector c m 1 theta) (surfaceVector c m 2 theta) := by
  have hh : (c.parameters 0 : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hc.1 0)
  have hq : ((parameterScales c.parameters m).q2 : ℝ) ≠ 0 := ne_of_gt (by
    exact_mod_cast (parameterScales_positive c.parameters hc.1 m).2.2.2.1)
  rw [longitudinalWork_phases]
  apply PiLp.ext
  intro p
  fin_cases p <;>
    simp [longitudinalVector,surfaceVector,CellData.block,CellData.longitudinal,
      otherPhase,scalar_affine,kx,ky] <;>
    field_simp [hh,hq] <;> ring

theorem transverse_original (c : CellData) (m : Fin 3) (theta : ℝ) :
    transverseVector c m theta=transverseWork (kx c m) (ky c m)
      (surfaceVector c m 1 theta) (surfaceVector c m 2 theta) := by
  apply PiLp.ext
  intro p
  simp [transverseVector,surfaceVector,CellData.block,CellData.transverseLoad,
    transverseWork,scalar_affine,kx,ky]
  ring

/-- The actual affine Cartesian traction, in normalized real phases. -/
def load (c : CellData) (hc : c.Valid) (m : Fin 3) (start t : ℝ) :
    StrongDual ℝ (V (point c hc) (frequency m)) :=
  let theta := (t-start)/(c.duration : ℝ)
  let q := PhysicalModeAdapter.q (c.parameters 5) (frequency m)
  tractionLoad (point c hc) (frequency m) (surfaceVector c m 0 theta)
    (q⁻¹ • (kx c m • surfaceVector c m 1 theta+ky c m • surfaceVector c m 2 theta))
    (q⁻¹ • transverseWork (kx c m) (ky c m) (surfaceVector c m 1 theta) (surfaceVector c m 2 theta))

theorem load_apply_test (c : CellData) (hc : c.Valid) (m : Fin 3) (start t : ℝ)
    (x y : Fin 2 → L2) :
    load c hc m start t (testVelocity c hc m x y)=∑ p, (
      scalarCurve (affinePowers (c.block m p).N) ((t-start)/(c.duration : ℝ))*trace (K (x p))+
      scalarCurve (affinePowers (c.block m p).S) ((t-start)/(c.duration : ℝ))*trace (x p)+
      scalarCurve (affinePowers (c.block m p).gt) ((t-start)/(c.duration : ℝ))*trace (y p)) := by
  have hq : PhysicalModeAdapter.q (c.parameters 5) (frequency m) ≠ 0 :=
    ne_of_gt (q_pos _ (by exact_mod_cast hc.1 5) _)
  simp only [load,tractionLoad_apply,normal_test,longitudinal_test,transverse_test]
  rw [add_assoc,cartesian_work _ _ _ _ hq]
  rw [q2_parameter,← longitudinal_original c hc m,← transverse_original]
  simp only [PiLp.inner_apply,surfaceVector,longitudinalVector,transverseVector,
    traceVector,CellData.block]
  simp only [Finset.sum_add_distrib,RCLike.inner_apply,conj_trivial,mul_comm,add_assoc]

end
end Navier.FreeSurface.PiecewiseCharge.ModalCandidate
